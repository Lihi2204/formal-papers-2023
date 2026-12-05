module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Srikanth Srinivasan, Amir Yehudayoff, "The
   discrepancy of greater-than", arXiv:2309.08703 (v1), https://arxiv.org/abs/2309.08703.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_08703.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Sqrt

/-!
# Insufficiency of Previous Hard Distributions

This module formalizes Section 1.1 ("Insufficiency of previous hard distributions",
`greater_than_discrepancy_2.tex`, lines 327--361) of Srinivasan and Yehudayoff. It defines the
MSB-first binary identification between $\{0,1\}^m$ and $[2^m]$, the Braverman--Weinstein
distribution $\eta$ (`bvPMF`), the explicit $\ell_\infty$-unit witness vectors $x, y$, and
proves that $\mathrm{disc}_\eta(G^{\mathrm{toep}}_{2^m}) = \Omega(1 / \sqrt{\ln(2^m)})$ for all
$m \geq 4$.

## Main declarations

- `bitsToFinEquiv`: MSB-first binary equivalence `(Fin m → Bool) ≃ Fin (2 ^ m)`.
- `bvPMF`: the Braverman--Weinstein distribution $\eta$ on `Fin (2 ^ m) × Fin (2 ^ m)`.
- `bvWitnessX`, `bvWitnessY`: explicit $\ell_\infty$-unit witness vectors achieving the lower
  bound.
- `bvPMF_discrepancy_lower_bound`: existence of $c > 0$ such that
  $c / \sqrt{\ln(2^m)} \leq \mathrm{disc}_{\eta_m}(G^{\mathrm{toep}}_{2^m})$ for all $m \geq 4$.

## Source correspondence

- `bitsToFinEquiv`: MSB-first identification of $[2^m]$ with $\{0,1\}^m$
  (`greater_than_discrepancy_2.tex`, line 339).
- `bvPMF`: Braverman--Weinstein distribution $\eta$ (`greater_than_discrepancy_2.tex`,
  lines 340--342).
- `bvWitnessX`, `bvWitnessY`, `bvPMF_discrepancy_lower_bound`: Claim and proof that
  $\mathrm{disc}_\eta(G) \geq \Omega(1 / \sqrt{\ln n})$ (`greater_than_discrepancy_2.tex`,
  lines 345--361).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2309_08703

open scoped BigOperators ENNReal

/-- MSB-first integer value of a bitstring $b \in \{0, 1\}^m$, where coordinate $0$ carries weight
$2^{m-1}$ and coordinate $m-1$ carries weight $2^0$. -/
@[expose] def bitsToNat (m : ℕ) (b : Fin m → Bool) : ℕ :=
  ∑ i : Fin m, (if b i then 1 else 0) * 2 ^ (m - 1 - i.1)

theorem bitsToNat_def (m : ℕ) (b : Fin m → Bool) :
    bitsToNat m b = ∑ i : Fin m, (if b i then 1 else 0) * 2 ^ (m - 1 - i.1) :=
  rfl

@[simp]
theorem bitsToNat_apply (m : ℕ) (b : Fin m → Bool) :
    bitsToNat m b = ∑ i : Fin m, (if b i then 1 else 0) * 2 ^ (m - 1 - i.1) :=
  rfl

theorem bitsToNat_zero (b : Fin 0 → Bool) : bitsToNat 0 b = 0 := by
  simp [bitsToNat_apply]

theorem bitsToNat_succ (n : ℕ) (b : Fin (n + 1) → Bool) :
    bitsToNat (n + 1) b =
      (if b 0 then 1 else 0) * 2 ^ n + bitsToNat n (fun j ↦ b j.succ) := by
  simp only [bitsToNat_apply, Fin.sum_univ_succ, Fin.val_zero, Nat.add_sub_cancel, Nat.sub_zero,
    Fin.val_succ]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hexp : n - (j.1 + 1) = n - 1 - j.1 := by omega
  rw [hexp]

theorem bitsToNat_lt_two_pow : ∀ (m : ℕ) (b : Fin m → Bool), bitsToNat m b < 2 ^ m
  | 0, _ => by simp
  | n + 1, b => by
      rw [bitsToNat_succ, pow_succ']
      have htail := bitsToNat_lt_two_pow n (fun j ↦ b j.succ)
      cases b 0 <;> simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, one_mul, zero_add] <;>
        omega

/-- Inverse map extracting the $m$ MSB-first bits of a natural number $x < 2^m$. -/
@[expose] def natToBits (m x : ℕ) : Fin m → Bool :=
  fun i ↦ (x / 2 ^ (m - 1 - i.1)) % 2 == 1

theorem natToBits_def (m x : ℕ) :
    natToBits m x = fun i ↦ (x / 2 ^ (m - 1 - i.1)) % 2 == 1 :=
  rfl

@[simp]
theorem natToBits_apply (m x : ℕ) (i : Fin m) :
    natToBits m x i = ((x / 2 ^ (m - 1 - i.1)) % 2 == 1) :=
  rfl

theorem natToBits_bitsToNat :
    ∀ (m : ℕ) (b : Fin m → Bool), natToBits m (bitsToNat m b) = b
  | 0, b => funext fun i ↦ Fin.elim0 i
  | n + 1, b => by
      funext i
      rw [bitsToNat_succ]
      have htail := bitsToNat_lt_two_pow n (fun j ↦ b j.succ)
      refine Fin.cases ?_ ?_ i
      · simp only [natToBits_apply, Fin.val_zero, Nat.add_sub_cancel, Nat.sub_zero]
        cases hb0 : b 0
        · simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, zero_add, Nat.div_eq_of_lt htail,
            Nat.zero_mod]
          rfl
        · have hdiv : (2 ^ n + bitsToNat n fun j ↦ b j.succ) / 2 ^ n = 1 := by
            rw [Nat.add_div_left _ (Nat.two_pow_pos n), Nat.div_eq_of_lt htail, zero_add]
          simp only [↓reduceIte, one_mul, hdiv, Nat.one_mod, beq_self_eq_true]
      · intro j
        have ih := congr_fun (natToBits_bitsToNat n (fun r ↦ b r.succ)) j
        simp only [natToBits_apply, Fin.val_succ] at ih ⊢
        have hexp : n + 1 - 1 - (j.1 + 1) = n - 1 - j.1 := by omega
        have hk : j.1 < n := j.2
        have hpow : 2 ^ n = 2 ^ (n - 1 - j.1) * 2 ^ (j.1 + 1) := by
          rw [← pow_add]; congr 1; omega
        rw [hexp]
        cases hb0 : b 0
        · simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, zero_add, ih]
        · simp only [↓reduceIte, one_mul]
          rw [hpow, Nat.mul_add_div (Nat.two_pow_pos _), pow_succ, mul_comm (2 ^ j.1) 2,
            Nat.mul_add_mod, ih]

theorem bitsToNat_natToBits :
    ∀ (m x : ℕ), x < 2 ^ m → bitsToNat m (natToBits m x) = x
  | 0, x, hx => by simp only [pow_zero] at hx; rw [bitsToNat_zero]; omega
  | n + 1, x, hx => by
      rw [bitsToNat_succ]
      have hhead : (if natToBits (n + 1) x 0 then 1 else 0) = x / 2 ^ n := by
        simp only [natToBits_apply, Fin.val_zero, Nat.add_sub_cancel, Nat.sub_zero]
        have hlt2 : x / 2 ^ n < 2 := by
          rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos n), ← pow_succ']; exact hx
        rw [Nat.mod_eq_of_lt hlt2]
        cases hq : x / 2 ^ n with
        | zero => simp
        | succ k =>
            simp only [hq, Nat.succ_lt_succ_iff, Nat.lt_one_iff] at hlt2
            subst hlt2
            simp
      have htail_bits : (fun j : Fin n ↦ natToBits (n + 1) x j.succ) = natToBits n (x % 2 ^ n) := by
        funext j
        simp only [natToBits_apply, Fin.val_succ]
        have hexp : n + 1 - 1 - (j.1 + 1) = n - 1 - j.1 := by omega
        have hk : j.1 < n := j.2
        have hpow : 2 ^ n = 2 ^ (n - 1 - j.1) * 2 ^ (j.1 + 1) := by
          rw [← pow_add]; congr 1; omega
        rw [hexp, hpow, Nat.mod_mul_right_div_self, pow_succ, mul_comm (2 ^ j.1) 2,
          Nat.mod_mod_of_dvd _ (dvd_mul_right 2 _)]
      rw [hhead, htail_bits, bitsToNat_natToBits n (x % 2 ^ n) (Nat.mod_lt _ (Nat.two_pow_pos n)),
        Nat.div_add_mod']

/-- MSB-first binary equivalence between bitstrings `{0, 1}^m` and `Fin (2 ^ m)`, where coordinate
`0` is the most significant bit ($2^{m-1}$) and coordinate `m - 1` is the least significant bit
($2^0$). -/
@[expose] def bitsToFinEquiv (m : ℕ) : (Fin m → Bool) ≃ Fin (2 ^ m) where
  toFun b := ⟨bitsToNat m b, bitsToNat_lt_two_pow m b⟩
  invFun x := natToBits m x.1
  left_inv b := natToBits_bitsToNat m b
  right_inv x := Fin.ext (bitsToNat_natToBits m x.1 x.2)

theorem bitsToFinEquiv_def (m : ℕ) :
    bitsToFinEquiv m =
      { toFun := fun b ↦ ⟨bitsToNat m b, bitsToNat_lt_two_pow m b⟩
        invFun := fun x ↦ natToBits m x.1
        left_inv := natToBits_bitsToNat m
        right_inv := fun x ↦ Fin.ext (bitsToNat_natToBits m x.1 x.2) } :=
  rfl

@[simp]
theorem bitsToFinEquiv_apply (m : ℕ) (b : Fin m → Bool) :
    (bitsToFinEquiv m b).1 = bitsToNat m b :=
  rfl

@[simp]
theorem bitsToFinEquiv_symm_apply (m : ℕ) (x : Fin (2 ^ m)) :
    (bitsToFinEquiv m).symm x = natToBits m x.1 :=
  rfl

private theorem lex_cons_iff {n : ℕ} (j k : Fin (n + 1) → Bool) (h0 : j 0 = k 0) :
    ((fun r : Fin n ↦ j r.succ) = (fun r : Fin n ↦ k r.succ) ∨
        ∃ r : Fin n, (∀ r' < r, j r'.succ = k r'.succ) ∧ j r.succ = true ∧ k r.succ = false) ↔
      (j = k ∨ ∃ i : Fin (n + 1), (∀ i' < i, j i' = k i') ∧ j i = true ∧ k i = false) := by
  constructor
  · rintro (heq | ⟨r, hr, hjr, hkr⟩)
    · exact Or.inl (funext fun i ↦ Fin.cases h0 (congr_fun heq) i)
    · refine Or.inr ⟨r.succ, fun i' hi' ↦ ?_, hjr, hkr⟩
      rcases Fin.eq_zero_or_eq_succ i' with rfl | ⟨s, rfl⟩
      · exact h0
      · exact hr s (Fin.succ_lt_succ_iff.mp hi')
  · rintro (rfl | ⟨i, hi, hji, hki⟩)
    · exact Or.inl rfl
    · rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨r, rfl⟩
      · rw [h0, hki] at hji; cases hji
      · exact Or.inr ⟨r, fun s hs ↦ hi s.succ (Fin.succ_lt_succ_iff.mpr hs), hji, hki⟩

/-- Lexicographic order characterization of the MSB-first binary representation: $k \leq j$ in
`Fin (2 ^ m)` iff $j = k$ or at the first coordinate $i$ where $j$ and $k$ differ, $j_i = 1$
and $k_i = 0$. -/
theorem bitsToFinEquiv_le_iff :
    ∀ (m : ℕ) (j k : Fin m → Bool),
      bitsToFinEquiv m k ≤ bitsToFinEquiv m j ↔
        j = k ∨ ∃ i : Fin m, (∀ i' < i, j i' = k i') ∧ j i = true ∧ k i = false
  | 0, j, k => by
      have hjk : j = k := funext fun i ↦ Fin.elim0 i
      simp [hjk]
  | n + 1, j, k => by
      simp only [Fin.le_def, bitsToFinEquiv_apply, bitsToNat_succ]
      have hxk := bitsToNat_lt_two_pow n (fun r ↦ k r.succ)
      have hxj := bitsToNat_lt_two_pow n (fun r ↦ j r.succ)
      have ih := bitsToFinEquiv_le_iff n (fun r ↦ j r.succ) (fun r ↦ k r.succ)
      simp only [Fin.le_def, bitsToFinEquiv_apply] at ih
      cases hjb : j 0 <;> cases hkb : k 0
      · simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, zero_add]
        rw [ih, lex_cons_iff j k (hjb.trans hkb.symm)]
      · simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, one_mul, zero_add]
        refine ⟨fun hle ↦ by omega, ?_⟩
        rintro (rfl | ⟨i, hi, hji, _⟩)
        · simp [hjb] at hkb
        · rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨r, rfl⟩
          · simp [hjb] at hji
          · have h0 := hi 0 (Fin.succ_pos r); simp [hjb, hkb] at h0
      · simp only [↓reduceIte, one_mul, Bool.false_eq_true, zero_mul, zero_add]
        exact ⟨fun _ ↦ Or.inr ⟨0, fun _ h ↦ absurd h (Fin.not_lt_zero _), hjb, hkb⟩,
          fun _ ↦ by omega⟩
      · simp only [↓reduceIte, one_mul, add_le_add_iff_left]
        rw [ih, lex_cons_iff j k (hjb.trans hkb.symm)]

/-- Construct the partner bitstring $k$ from $(j, i, w)$ in the Braverman--Weinstein
distribution: $k_{<i} = j_{<i}$, $k_i = !j_i$, and $k_{>i} = w_{>i}$. -/
@[expose] def bvStep {m : ℕ} (j : Fin m → Bool) (i : Fin m) (w : Fin m → Bool) : Fin m → Bool :=
  fun r ↦ if r < i then j r else if r = i then !j i else w r

theorem bvStep_def {m : ℕ} (j : Fin m → Bool) (i : Fin m) (w : Fin m → Bool) :
    bvStep j i w = fun r ↦ if r < i then j r else if r = i then !j i else w r :=
  rfl

@[simp]
theorem bvStep_apply {m : ℕ} (j : Fin m → Bool) (i : Fin m) (w : Fin m → Bool) (r : Fin m) :
    bvStep j i w r = if r < i then j r else if r = i then !j i else w r :=
  rfl

/-- For any $(j, i, w)$, the comparison $\mathrm{bvStep}(j, i, w) \leq j$ holds iff $j_i = 1$. -/
theorem bitsToFinEquiv_bvStep_le_iff {m : ℕ} (j : Fin m → Bool) (i : Fin m)
    (w : Fin m → Bool) :
    bitsToFinEquiv m (bvStep j i w) ≤ bitsToFinEquiv m j ↔ j i = true := by
  rw [bitsToFinEquiv_le_iff]
  constructor
  · rintro (heq | ⟨i', hi', hji', hki'⟩)
    · have h0 := congr_fun heq i
      simp only [bvStep_apply, lt_self_iff_false, ↓reduceIte] at h0
      cases hji : j i <;> simp [hji] at h0
    · by_cases hlt : i < i'
      · have h0 := hi' i hlt
        simp only [bvStep_apply, lt_self_iff_false, ↓reduceIte] at h0
        cases hji : j i <;> simp [hji] at h0
      · by_cases heq : i = i'
        · subst heq; exact hji'
        · have hgt : i' < i := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
          simp only [bvStep_apply, hgt, ↓reduceIte, hji'] at hki'
          cases hki'
  · intro hji
    exact Or.inr ⟨i, fun i' hi' ↦ by simp [bvStep_apply, hi'], hji, by simp [bvStep_apply, hji]⟩

/-- Uniform probability mass function on a finite nonempty type. -/
@[expose] noncomputable def uniformPMF (α : Type*) [Fintype α] [Nonempty α] : PMF α :=
  PMF.ofFintype (fun _ ↦ (Fintype.card α : ℝ≥0∞)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
        (ENNReal.natCast_ne_top _)])

@[simp]
theorem uniformPMF_apply {α : Type*} [Fintype α] [Nonempty α] (a : α) :
    uniformPMF α a = (Fintype.card α : ℝ≥0∞)⁻¹ :=
  PMF.ofFintype_apply _ a

/-- The Braverman--Weinstein distribution $\eta_m$ on `Fin (2 ^ m) × Fin (2 ^ m)`: for $m = 0$, the
point mass at $(0, 0)$; for $m \geq 1$, sample $(j, i, w)$ uniformly in
$\{0,1\}^m \times \mathrm{Fin}\,m \times \{0,1\}^m$ and output $(j, \mathrm{bvStep}(j, i, w))$. -/
@[expose] noncomputable def bvPMF : (m : ℕ) → PMF (Fin (2 ^ m) × Fin (2 ^ m))
  | 0 => PMF.pure (0, 0)
  | m + 1 =>
      (uniformPMF ((Fin (m + 1) → Bool) × Fin (m + 1) × (Fin (m + 1) → Bool))).map
        fun ⟨j, i, w⟩ ↦ (bitsToFinEquiv (m + 1) j, bitsToFinEquiv (m + 1) (bvStep j i w))

theorem bvPMF_zero : bvPMF 0 = PMF.pure (0, 0) :=
  rfl

theorem bvPMF_succ (n : ℕ) :
    bvPMF (n + 1) =
      (uniformPMF ((Fin (n + 1) → Bool) × Fin (n + 1) × (Fin (n + 1) → Bool))).map
        fun ⟨j, i, w⟩ ↦ (bitsToFinEquiv (n + 1) j, bitsToFinEquiv (n + 1) (bvStep j i w)) :=
  rfl

private theorem card_bvTriple (m : ℕ) :
    Fintype.card ((Fin m → Bool) × Fin m × (Fin m → Bool)) = m * 2 ^ (2 * m) := by
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rw [← mul_assoc, mul_comm (2 ^ m) m, mul_assoc, ← pow_add]
  congr 2; omega

private theorem card_bvStep_eq {m : ℕ} (j k : Fin m → Bool) (i : Fin m)
    (hpref : ∀ r < i, k r = j r) (hflip : k i = !j i) :
    (Finset.univ.filter fun w : Fin m → Bool ↦ bvStep j i w = k).card = 2 ^ (i.1 + 1) := by
  let S : Finset (Fin m) := Finset.Iic i
  let φ : (S → Bool) → (Fin m → Bool) := fun u r ↦ if hr : r ∈ S then u ⟨r, hr⟩ else k r
  have hbij :
      Set.BijOn φ Set.univ
        ↑(Finset.univ.filter fun w : Fin m → Bool ↦ bvStep j i w = k) := by
    refine ⟨fun u _ ↦ ?_, fun u₁ _ u₂ _ hu ↦ ?_, fun w hw ↦ ?_⟩
    · simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
      funext r
      simp only [bvStep_apply]
      split_ifs with hlt heq
      · exact (hpref r hlt).symm
      · subst heq; exact hflip.symm
      · have hnot : r ∉ S := by
          simp only [S, Finset.mem_Iic, not_le]
          exact lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
        simp [φ, hnot]
    · funext ⟨r, hr⟩
      have h0 := congr_fun hu r
      simp only [φ, hr, ↓reduceDIte] at h0
      exact h0
    · simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hw
      refine ⟨fun ⟨r, _⟩ ↦ w r, Set.mem_univ _, funext fun r ↦ ?_⟩
      simp only [φ]
      split_ifs with hr
      · rfl
      · simp only [S, Finset.mem_Iic, not_le] at hr
        have h0 := congr_fun hw r
        simp only [bvStep_apply, not_lt.mpr hr.le, ↓reduceIte, ne_of_gt hr] at h0
        exact h0.symm
  have hcard_eq :
      Fintype.card (S → Bool) =
        (Finset.univ.filter fun w : Fin m → Bool ↦ bvStep j i w = k).card := by
    simpa using Fintype.card_of_bijective hbij.bijective
  rw [← hcard_eq, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe S, Fin.card_Iic]

/-- Exact probability mass formula for `bvPMF m` when $m \geq 1$. -/
theorem bvPMF_apply {m : ℕ} (hm : 0 < m) (p : Fin (2 ^ m) × Fin (2 ^ m)) :
    bvPMF m p =
      let j := (bitsToFinEquiv m).symm p.1
      let k := (bitsToFinEquiv m).symm p.2
      if h : j = k then (0 : ℝ≥0∞)
      else
        let i := Finset.min' (Finset.univ.filter fun r : Fin m ↦ j r ≠ k r)
          (Finset.filter_nonempty_iff.mpr
            (let ⟨r, hr⟩ := Function.ne_iff.mp h; ⟨r, Finset.mem_univ r, hr⟩))
        ((m : ℝ≥0∞) * (2 : ℝ≥0∞) ^ (2 * m - 1 - i.1))⁻¹ := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [bvPMF_succ, PMF.map_apply, tsum_fintype]
  simp only [uniformPMF_apply, card_bvTriple, Fintype.sum_prod_type]
  set j₀ := (bitsToFinEquiv (n + 1)).symm p.1
  set k₀ := (bitsToFinEquiv (n + 1)).symm p.2
  have hpair : ∀ (j : Fin (n + 1) → Bool) (i : Fin (n + 1)) (w : Fin (n + 1) → Bool),
      ((bitsToFinEquiv (n + 1) j, bitsToFinEquiv (n + 1) (bvStep j i w)) = p) ↔
        (j = j₀ ∧ bvStep j₀ i w = k₀) := by
    intro j i w
    refine ⟨fun hp ↦ ?_, ?_⟩
    · have hj : j = j₀ := (bitsToFinEquiv (n + 1)).eq_symm_apply.mpr (congr_arg Prod.fst hp)
      subst hj
      exact ⟨rfl, (bitsToFinEquiv (n + 1)).eq_symm_apply.mpr (congr_arg Prod.snd hp)⟩
    · rintro ⟨rfl, hk⟩
      exact Prod.ext ((bitsToFinEquiv (n + 1)).apply_symm_apply p.1)
        (by rw [hk]; exact (bitsToFinEquiv (n + 1)).apply_symm_apply p.2)
  have hsum_j :
      (∑ j : Fin (n + 1) → Bool, ∑ i : Fin (n + 1), ∑ w : Fin (n + 1) → Bool,
          if p = (bitsToFinEquiv (n + 1) j, bitsToFinEquiv (n + 1) (bvStep j i w))
          then (((n + 1) * 2 ^ (2 * (n + 1)) : ℕ) : ℝ≥0∞)⁻¹ else 0) =
      ∑ i : Fin (n + 1), ∑ w : Fin (n + 1) → Bool,
        if bvStep j₀ i w = k₀
        then (((n + 1) * 2 ^ (2 * (n + 1)) : ℕ) : ℝ≥0∞)⁻¹ else 0 := by
    rw [Finset.sum_eq_single j₀]
    · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
      have hiff :
          (p = (bitsToFinEquiv (n + 1) j₀, bitsToFinEquiv (n + 1) (bvStep j₀ i w))) ↔
            bvStep j₀ i w = k₀ := by
        rw [eq_comm, hpair]; simp
      by_cases hw : bvStep j₀ i w = k₀
      · simp [hw, hiff.mpr hw]
      · have hp : p ≠ (bitsToFinEquiv (n + 1) j₀, bitsToFinEquiv (n + 1) (bvStep j₀ i w)) :=
          fun h ↦ hw (hiff.mp h)
        simp [hw, hp]
    · intro j _ hjne
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun w _ ↦ ?_
      have hp : p ≠ (bitsToFinEquiv (n + 1) j, bitsToFinEquiv (n + 1) (bvStep j i w)) :=
        fun h ↦ hjne ((hpair j i w).mp h.symm).1
      simp [hp]
    · intro hmem; exact absurd (Finset.mem_univ j₀) hmem
  rw [hsum_j]
  split_ifs with heq
  · refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun w _ ↦ ?_
    have hw : bvStep j₀ i w ≠ k₀ := by
      intro h; have hi := congr_fun h i
      simp only [bvStep_apply, lt_self_iff_false, ↓reduceIte, heq] at hi
      cases hk : k₀ i <;> simp [hk] at hi
    simp [hw]
  · set Sdiff := Finset.univ.filter fun r : Fin (n + 1) ↦ j₀ r ≠ k₀ r
    have hne : Sdiff.Nonempty := Finset.filter_nonempty_iff.mpr
      (let ⟨r, hr⟩ := Function.ne_iff.mp heq; ⟨r, Finset.mem_univ r, hr⟩)
    set i₀ := Sdiff.min' hne
    have hi₀_mem : i₀ ∈ Sdiff := Finset.min'_mem Sdiff hne
    have hpref₀ : ∀ r < i₀, k₀ r = j₀ r := by
      intro r hr; by_contra hneq
      exact not_lt_of_ge (Finset.min'_le Sdiff r
        (Finset.mem_filter.mpr ⟨Finset.mem_univ r, Ne.symm hneq⟩)) hr
    have hflip₀ : k₀ i₀ = !j₀ i₀ := by
      have hdiff : j₀ i₀ ≠ k₀ i₀ := (Finset.mem_filter.mp hi₀_mem).2
      cases hj : j₀ i₀ <;> cases hk : k₀ i₀ <;> simp_all
    rw [Finset.sum_eq_single i₀]
    · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
        card_bvStep_eq j₀ k₀ i₀ hpref₀ hflip₀]
      have hi_lt : i₀.1 < n + 1 := i₀.2
      have hexp_eq :
          (2 : ℝ≥0∞) ^ (2 * (n + 1)) =
            (2 : ℝ≥0∞) ^ (i₀.1 + 1) * (2 : ℝ≥0∞) ^ (2 * (n + 1) - 1 - i₀.1) := by
        rw [← pow_add]; congr 1; omega
      simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]
      have h2ne : (2 : ℝ≥0∞) ^ (i₀.1 + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
      have h2top : (2 : ℝ≥0∞) ^ (i₀.1 + 1) ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
      rw [hexp_eq, ← mul_assoc ((n : ℝ≥0∞) + 1), mul_comm ((n : ℝ≥0∞) + 1), mul_assoc,
        ENNReal.mul_inv (Or.inl h2ne) (Or.inl h2top), ← mul_assoc,
        ENNReal.mul_inv_cancel h2ne h2top, one_mul, ← Nat.cast_succ]
    · intro i _ hine
      refine Finset.sum_eq_zero fun w _ ↦ ?_
      have hw : bvStep j₀ i w ≠ k₀ := by
        intro h
        by_cases hlt : i < i₀
        · have hi := congr_fun h i
          simp only [bvStep_apply, lt_self_iff_false, ↓reduceIte] at hi
          have hsame := hpref₀ i hlt; rw [← hi] at hsame
          cases hj : j₀ i <;> simp [hj] at hsame
        · have hgt : i₀ < i := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hine)
          have hi := congr_fun h i₀
          simp only [bvStep_apply, hgt, ↓reduceIte] at hi
          exact (Finset.mem_filter.mp hi₀_mem).2 hi
      simp [hw]
    · intro hmem; exact absurd (Finset.mem_univ i₀) hmem

/-- Hamming weight of a bitstring $j \in \{0, 1\}^m$. -/
@[expose] def hammingWeight {m : ℕ} (j : Fin m → Bool) : ℕ :=
  (Finset.univ.filter fun r : Fin m ↦ j r = true).card

theorem hammingWeight_def {m : ℕ} (j : Fin m → Bool) :
    hammingWeight j = (Finset.univ.filter fun r : Fin m ↦ j r = true).card :=
  rfl

@[simp]
theorem hammingWeight_apply {m : ℕ} (j : Fin m → Bool) :
    hammingWeight j = (Finset.univ.filter fun r : Fin m ↦ j r = true).card :=
  rfl

private theorem hammingWeight_all_true (m : ℕ) :
    hammingWeight (fun _ : Fin m ↦ true) = m := by
  simp [hammingWeight_apply]

/-- Indicator vector $x \in \mathbb{C}^{2^m}$ of bitstrings $j \in \{0, 1\}^m$ with Hamming weight
at least $m / 2 + \sqrt{m}$ (`greater_than_discrepancy_2.tex`, line 350). -/
@[expose] noncomputable def bvWitnessX (m : ℕ) : Fin (2 ^ m) → ℂ :=
  fun a ↦
    if (m : ℝ) / 2 + Real.sqrt (m : ℝ) ≤
        (hammingWeight ((bitsToFinEquiv m).symm a) : ℝ) then
      1
    else 0

theorem bvWitnessX_def (m : ℕ) :
    bvWitnessX m = fun a ↦
      if (m : ℝ) / 2 + Real.sqrt (m : ℝ) ≤
          (hammingWeight ((bitsToFinEquiv m).symm a) : ℝ) then
        1
      else 0 :=
  rfl

@[simp]
theorem bvWitnessX_apply (m : ℕ) (a : Fin (2 ^ m)) :
    bvWitnessX m a =
      if (m : ℝ) / 2 + Real.sqrt (m : ℝ) ≤
          (hammingWeight ((bitsToFinEquiv m).symm a) : ℝ) then
        1
      else 0 :=
  rfl

/-- All-ones witness vector $y \in \mathbb{C}^{2^m}$ (`greater_than_discrepancy_2.tex`,
line 350). -/
@[expose] def bvWitnessY (m : ℕ) : Fin (2 ^ m) → ℂ :=
  fun _ ↦ 1

theorem bvWitnessY_def (m : ℕ) : bvWitnessY m = fun _ ↦ 1 :=
  rfl

@[simp]
theorem bvWitnessY_apply (m : ℕ) (a : Fin (2 ^ m)) : bvWitnessY m a = 1 :=
  rfl

theorem isUnitLInf_bvWitnessY (m : ℕ) : IsUnitLInf (bvWitnessY m) :=
  isUnitLInf_one (2 ^ m)

private theorem half_add_sqrt_le_self {m : ℕ} (hm : 4 ≤ m) :
    (m : ℝ) / 2 + Real.sqrt (m : ℝ) ≤ (m : ℝ) := by
  have hmR : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hsq : Real.sqrt (m : ℝ) ≤ (m : ℝ) / 2 := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith
  linarith

theorem isUnitLInf_bvWitnessX {m : ℕ} (hm : 4 ≤ m) : IsUnitLInf (bvWitnessX m) := by
  rw [isUnitLInf_iff]
  refine ⟨fun a ↦ ?_, ⟨bitsToFinEquiv m (fun _ ↦ true), ?_⟩⟩
  · simp only [bvWitnessX_apply]; split_ifs <;> simp
  · simp only [bvWitnessX_apply, Equiv.symm_apply_apply, hammingWeight_all_true]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (half_add_sqrt_le_self hm) h]
    simp

private theorem sum_sign_eq_two_mul_weight {m : ℕ} (j : Fin m → Bool) :
    (∑ i : Fin m, if j i = true then (1 : ℝ) else -1) =
      2 * (hammingWeight j : ℝ) - (m : ℝ) := by
  let S := Finset.univ.filter fun i : Fin m ↦ j i = true
  have hsplit := Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
    (p := fun i : Fin m ↦ j i = true) (f := fun i : Fin m ↦ if j i = true then (1 : ℝ) else -1)
  have h1 : (∑ i ∈ S, if j i = true then (1 : ℝ) else -1) = (S.card : ℝ) := by
    have hc : (∑ i ∈ S, if j i = true then (1 : ℝ) else -1) = ∑ _i ∈ S, (1 : ℝ) :=
      Finset.sum_congr rfl fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
    rw [hc, Finset.sum_const, nsmul_eq_mul, mul_one]
  have h2 :
      (∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ ¬j i = true),
        if j i = true then (1 : ℝ) else -1) =
        -((Finset.univ.filter (fun i : Fin m ↦ ¬j i = true)).card : ℝ) := by
    have hc :
        (∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ ¬j i = true),
          if j i = true then (1 : ℝ) else -1) =
          ∑ _i ∈ Finset.univ.filter (fun i : Fin m ↦ ¬j i = true), (-1 : ℝ) :=
      Finset.sum_congr rfl fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
    rw [hc, Finset.sum_const, nsmul_eq_mul, mul_neg_one]
  have hcardR :
      (S.card : ℝ) + ((Finset.univ.filter (fun i : Fin m ↦ ¬j i = true)).card : ℝ) = (m : ℝ) := by
    simpa [S] using Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin m)))
      (p := fun i : Fin m ↦ j i = true) (f := fun _ : Fin m ↦ (1 : ℝ))
  rw [← hsplit, h1, h2]
  change (S.card : ℝ) + -((Finset.univ.filter (fun i : Fin m ↦ ¬j i = true)).card : ℝ) =
    2 * (S.card : ℝ) - (m : ℝ)
  linarith

/-- Exact identity for the bilinear form of `greaterThanToeplitz (2 ^ m)` against `bvPMF m` at
the witness pair `(bvWitnessX m, bvWitnessY m)` for $m \geq 1$. -/
theorem bilinearForm_bvWitness_eq {m : ℕ} (hm : 0 < m) :
    bilinearForm (greaterThanToeplitz (2 ^ m)) (bvPMF m) (bvWitnessX m) (bvWitnessY m) =
      ((((m : ℝ) * (2 : ℝ) ^ m)⁻¹ *
        ∑ j ∈ Finset.univ.filter (fun j : Fin m → Bool ↦
            (m : ℝ) / 2 + Real.sqrt (m : ℝ) ≤ (hammingWeight j : ℝ)),
          (2 * (hammingWeight j : ℝ) - (m : ℝ)) : ℝ) : ℂ) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  simp only [bilinearForm_apply, bvWitnessY_apply, mul_one, hammingWeight_apply]
  let w0 : ℝ := ((n + 1 : ℝ) * (2 : ℝ) ^ (2 * (n + 1)))⁻¹
  have hexp :
      ∀ f : Fin (2 ^ (n + 1)) × Fin (2 ^ (n + 1)) → ℂ,
        (∑ a : Fin (2 ^ (n + 1)), ∑ b : Fin (2 ^ (n + 1)),
            (((bvPMF (n + 1)) (a, b)).toReal : ℂ) * f (a, b)) =
          (w0 : ℂ) *
            ∑ j : Fin (n + 1) → Bool, ∑ i : Fin (n + 1), ∑ w : Fin (n + 1) → Bool,
              f (bitsToFinEquiv (n + 1) j, bitsToFinEquiv (n + 1) (bvStep j i w)) := by
    intro f
    rw [bvPMF_succ]
    simp only [PMF.map_apply, tsum_fintype, uniformPMF_apply, card_bvTriple]
    have hw0 : ((((n + 1) * 2 ^ (2 * (n + 1)) : ℕ) : ℝ≥0∞)⁻¹).toReal = w0 := by
      rw [ENNReal.toReal_inv, ENNReal.toReal_natCast]; dsimp [w0]; push_cast; rfl
    calc
      (∑ a : Fin (2 ^ (n + 1)), ∑ b : Fin (2 ^ (n + 1)),
          ((∑ x : (Fin (n + 1) → Bool) × Fin (n + 1) × (Fin (n + 1) → Bool),
              if (a, b) = (bitsToFinEquiv (n + 1) x.1,
                  bitsToFinEquiv (n + 1) (bvStep x.1 x.2.1 x.2.2))
              then (((n + 1) * 2 ^ (2 * (n + 1)) : ℕ) : ℝ≥0∞)⁻¹ else 0).toReal : ℂ) *
            f (a, b)) =
          ∑ a : Fin (2 ^ (n + 1)), ∑ b : Fin (2 ^ (n + 1)),
            ∑ x : (Fin (n + 1) → Bool) × Fin (n + 1) × (Fin (n + 1) → Bool),
              (w0 : ℂ) *
                (if (a, b) = (bitsToFinEquiv (n + 1) x.1,
                    bitsToFinEquiv (n + 1) (bvStep x.1 x.2.1 x.2.2))
                 then f (a, b) else 0) := by
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
        rw [ENNReal.toReal_sum (fun x _ ↦ by split_ifs <;> simp), Complex.ofReal_sum,
          Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        split_ifs
        · rw [hw0]
        · simp only [ENNReal.toReal_zero, Complex.ofReal_zero, zero_mul, mul_zero]
      _ = ∑ q : Fin (2 ^ (n + 1)) × Fin (2 ^ (n + 1)),
            ∑ x : (Fin (n + 1) → Bool) × Fin (n + 1) × (Fin (n + 1) → Bool),
              (w0 : ℂ) *
                (if q = (bitsToFinEquiv (n + 1) x.1,
                    bitsToFinEquiv (n + 1) (bvStep x.1 x.2.1 x.2.2))
                 then f q else 0) := by
        simp only [Fintype.sum_prod_type]
      _ = ∑ x : (Fin (n + 1) → Bool) × Fin (n + 1) × (Fin (n + 1) → Bool),
            ∑ q : Fin (2 ^ (n + 1)) × Fin (2 ^ (n + 1)),
              (w0 : ℂ) *
                (if q = (bitsToFinEquiv (n + 1) x.1,
                    bitsToFinEquiv (n + 1) (bvStep x.1 x.2.1 x.2.2))
                 then f q else 0) :=
        Finset.sum_comm
      _ = (w0 : ℂ) *
            ∑ j : Fin (n + 1) → Bool, ∑ i : Fin (n + 1), ∑ w : Fin (n + 1) → Bool,
              f (bitsToFinEquiv (n + 1) j, bitsToFinEquiv (n + 1) (bvStep j i w)) := by
        simp only [Fintype.sum_prod_type, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦
          Finset.sum_congr rfl fun w _ ↦ ?_
        rw [Finset.sum_eq_single (bitsToFinEquiv (n + 1) j),
          Finset.sum_eq_single (bitsToFinEquiv (n + 1) (bvStep j i w))]
        · simp
        · intro b _ hb; simp [Prod.mk.injEq, hb]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
        · intro a _ ha; exact Finset.sum_eq_zero fun b _ ↦ by simp [Prod.mk.injEq, ha]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hcomm :
      (∑ j : Fin (2 ^ (n + 1)), ∑ k : Fin (2 ^ (n + 1)),
          ((greaterThanToeplitz (2 ^ (n + 1)) j k : ℂ) *
            (((bvPMF (n + 1)) (j, k)).toReal : ℂ) * bvWitnessX (n + 1) j)) =
        ∑ a : Fin (2 ^ (n + 1)), ∑ b : Fin (2 ^ (n + 1)),
          (((bvPMF (n + 1)) (a, b)).toReal : ℂ) *
            ((greaterThanToeplitz (2 ^ (n + 1)) a b : ℂ) * bvWitnessX (n + 1) a) :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hcomm, hexp (fun q ↦
    (greaterThanToeplitz (2 ^ (n + 1)) q.1 q.2 : ℂ) * bvWitnessX (n + 1) q.1)]
  simp only [greaterThanToeplitz_apply, bvWitnessX_apply, Equiv.symm_apply_apply, ← Fin.le_def,
    bitsToFinEquiv_bvStep_le_iff, hammingWeight_apply, Nat.cast_add, Nat.cast_one]
  have hinner :
      (∑ j : Fin (n + 1) → Bool, ∑ i : Fin (n + 1), ∑ _w : Fin (n + 1) → Bool,
          ((if j i = true then (1 : ℝ) else -1 : ℝ) : ℂ) *
            if ((n : ℝ) + 1) / 2 + Real.sqrt ((n : ℝ) + 1) ≤
                ((Finset.univ.filter fun r : Fin (n + 1) ↦ j r = true).card : ℝ)
            then 1 else 0) =
        (((2 : ℝ) ^ (n + 1) *
          ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1) → Bool ↦
              ((n : ℝ) + 1) / 2 + Real.sqrt ((n : ℝ) + 1) ≤
                ((Finset.univ.filter fun r : Fin (n + 1) ↦ j r = true).card : ℝ)),
            (2 * ((Finset.univ.filter fun r : Fin (n + 1) ↦ j r = true).card : ℝ) -
              ((n : ℝ) + 1)) : ℝ) : ℂ) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    have h1 :
        (∑ j : Fin (n + 1) → Bool, ∑ i : Fin (n + 1),
            ((2 : ℂ) ^ (n + 1)) *
              (((if j i = true then (1 : ℝ) else -1 : ℝ) : ℂ) *
                if ((n : ℝ) + 1) / 2 + Real.sqrt ((n : ℝ) + 1) ≤
                    ((Finset.univ.filter fun r : Fin (n + 1) ↦ j r = true).card : ℝ)
                then 1 else 0)) =
          ((2 : ℂ) ^ (n + 1)) *
            ∑ j : Fin (n + 1) → Bool,
              (if ((n : ℝ) + 1) / 2 + Real.sqrt ((n : ℝ) + 1) ≤
                  ((Finset.univ.filter fun r : Fin (n + 1) ↦ j r = true).card : ℝ)
               then ∑ i : Fin (n + 1), ((if j i = true then (1 : ℝ) else -1 : ℝ) : ℂ)
               else 0) := by
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> simp [Finset.mul_sum]
    rw [h1, ← Finset.sum_filter, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat,
      Complex.ofReal_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Complex.ofReal_sum, sum_sign_eq_two_mul_weight]
    simp only [hammingWeight_apply, Nat.cast_add, Nat.cast_one]
  rw [hinner, ← Complex.ofReal_mul]
  congr 1
  have hpow : (2 : ℝ) ^ (2 * (n + 1)) = (2 : ℝ) ^ (n + 1) * (2 : ℝ) ^ (n + 1) := by
    rw [← pow_add]; congr 1; omega
  have h2ne : (2 : ℝ) ^ (n + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  dsimp [w0]
  rw [hpow, mul_inv, mul_inv]
  calc
    (((n + 1 : ℝ)⁻¹ * (((2 : ℝ) ^ (n + 1))⁻¹ * ((2 : ℝ) ^ (n + 1))⁻¹)) *
        ((2 : ℝ) ^ (n + 1) *
          ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1) → Bool ↦
              ((n : ℝ) + 1) / 2 + Real.sqrt ((n : ℝ) + 1) ≤
                ((Finset.univ.filter fun r : Fin (n + 1) ↦ j r = true).card : ℝ)),
            (2 * ((Finset.univ.filter fun r : Fin (n + 1) ↦ j r = true).card : ℝ) -
              ((n : ℝ) + 1)))) =
        (((n + 1 : ℝ)⁻¹ * ((2 : ℝ) ^ (n + 1))⁻¹) *
          ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1) → Bool ↦
              ((n : ℝ) + 1) / 2 + Real.sqrt ((n : ℝ) + 1) ≤
                ((Finset.univ.filter fun r : Fin (n + 1) ↦ j r = true).card : ℝ)),
            (2 * ((Finset.univ.filter fun r : Fin (n + 1) ↦ j r = true).card : ℝ) -
              ((n : ℝ) + 1))) *
          ((2 : ℝ) ^ (n + 1) * ((2 : ℝ) ^ (n + 1))⁻¹) := by ring
    _ = ((↑(n.succ) : ℝ) * (2 : ℝ) ^ (n + 1))⁻¹ *
          ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1) → Bool ↦
              ((↑(n.succ) : ℝ) / 2 + Real.sqrt (↑(n.succ) : ℝ) ≤
                ((Finset.univ.filter fun r : Fin (n + 1) ↦ j r = true).card : ℝ))),
            (2 * ((Finset.univ.filter fun r : Fin (n + 1) ↦ j r = true).card : ℝ) -
              (↑(n.succ) : ℝ)) := by
      rw [mul_inv_cancel₀ h2ne, mul_one, ← mul_inv]; simp only [Nat.cast_succ]

/-- Chebyshev's variance identity $\sum_{r=0}^m \binom{m}{r} (2r - m)^2 = m \cdot 2^m$. -/
private theorem sum_choose_mul_sq_dev :
    ∀ m : ℕ,
      (∑ r ∈ Finset.range (m + 1), (m.choose r : ℝ) * (2 * (r : ℝ) - (m : ℝ)) ^ 2) =
        (m : ℝ) * (2 : ℝ) ^ m
  | 0 => by simp
  | m + 1 => by
      have ih := sum_choose_mul_sq_dev m
      have hbin : (∑ r ∈ Finset.range (m + 1), (m.choose r : ℝ)) = (2 : ℝ) ^ m := by
        exact_mod_cast Nat.sum_range_choose m
      rw [Finset.sum_range_succ']
      simp only [Nat.choose_zero_right, Nat.cast_one, Nat.cast_zero, mul_zero, zero_sub, one_mul]
      let g : ℕ → ℝ := fun r ↦ (m.choose r : ℝ) * (2 * (r : ℝ) - ((m + 1 : ℕ) : ℝ)) ^ 2
      have hsplit :
          (∑ k ∈ Finset.range (m + 1),
              ((m + 1).choose (k + 1) : ℝ) * (2 * ((k + 1 : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ)) ^ 2) =
            (∑ k ∈ Finset.range (m + 1),
              (m.choose k : ℝ) * (2 * ((k + 1 : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ)) ^ 2) +
            ∑ k ∈ Finset.range (m + 1), g (k + 1) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by
          dsimp [g]; rw [Nat.choose_succ_succ]; push_cast; ring
      have hshift :
          (∑ k ∈ Finset.range (m + 1), g (k + 1)) + (-(m + 1 : ℕ) : ℝ) ^ 2 =
            ∑ r ∈ Finset.range (m + 1), g r := by
        have h0 : g 0 = (-(m + 1 : ℕ) : ℝ) ^ 2 := by simp [g]
        have htop : g (m + 1) = 0 := by simp [g]
        rw [← h0, ← Finset.sum_range_succ' g (m + 1), Finset.sum_range_succ g (m + 1), htop,
          add_zero]
      have hcomb :
          (∑ k ∈ Finset.range (m + 1),
              (m.choose k : ℝ) * (2 * ((k + 1 : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ)) ^ 2) +
            ∑ r ∈ Finset.range (m + 1), g r =
            2 * (∑ r ∈ Finset.range (m + 1), (m.choose r : ℝ) * (2 * (r : ℝ) - (m : ℝ)) ^ 2) +
              2 * (∑ r ∈ Finset.range (m + 1), (m.choose r : ℝ)) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun r _ ↦ by dsimp [g]; push_cast; ring
      calc
        (∑ k ∈ Finset.range (m + 1),
              ((m + 1).choose (k + 1) : ℝ) * (2 * ((k + 1 : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ)) ^ 2) +
            (-(m + 1 : ℕ) : ℝ) ^ 2 =
            (∑ k ∈ Finset.range (m + 1),
              (m.choose k : ℝ) * (2 * ((k + 1 : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ)) ^ 2) +
            ((∑ k ∈ Finset.range (m + 1), g (k + 1)) + (-(m + 1 : ℕ) : ℝ) ^ 2) := by
          rw [hsplit, add_assoc]
        _ = 2 * ((m : ℝ) * (2 : ℝ) ^ m) + 2 * (2 : ℝ) ^ m := by
          rw [hshift, hcomb, ih, hbin]
        _ = ((m + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (m + 1) := by
          push_cast; rw [pow_succ]; ring

private theorem one_sub_ge_exp_neg_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (-2 * x) ≤ 1 - x := by
  have h2 : 0 < 1 + 2 * x := by linarith
  have hexp : 1 + 2 * x ≤ Real.exp (2 * x) := by linarith [Real.add_one_le_exp (2 * x)]
  have hprod : 1 ≤ (1 - x) * (1 + 2 * x) := by nlinarith
  calc
    Real.exp (-2 * x) = (Real.exp (2 * x))⁻¹ := by rw [← Real.exp_neg]; ring_nf
    _ ≤ (1 + 2 * x)⁻¹ := inv_anti₀ h2 hexp
    _ ≤ ((1 - x) * (1 + 2 * x)) * (1 + 2 * x)⁻¹ := by
      simpa using mul_le_mul_of_nonneg_right hprod (by positivity : (0 : ℝ) ≤ (1 + 2 * x)⁻¹)
    _ = 1 - x := mul_inv_cancel_right₀ h2.ne' _

private theorem choose_ge_exp_step {m u : ℕ} (hu_lo : m / 2 ≤ u) (hu_hi : u < m)
    (hstep : 4 * (u - m / 2) + 4 ≤ m / 2) :
    (m.choose u : ℝ) * Real.exp (-2 * ((4 * ((u - m / 2 : ℕ) : ℝ) + 4) / (m : ℝ))) ≤
      (m.choose (u + 1) : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hrecR :
      (m.choose (u + 1) : ℝ) * ((u + 1 : ℕ) : ℝ) = (m.choose u : ℝ) * ((m - u : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_succ_right_eq m u
  set d : ℕ := u - m / 2
  have hdR : (u : ℝ) = ((m / 2 : ℕ) : ℝ) + (d : ℝ) := by
    exact_mod_cast (Nat.add_sub_of_le hu_lo).symm
  have hm_half : (m : ℝ) ≤ 2 * ((m / 2 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (by omega : m ≤ 2 * (m / 2) + 1)
  have hm_half_le : 2 * ((m / 2 : ℕ) : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast (by omega : 2 * (m / 2) ≤ m)
  set x : ℝ := (4 * (d : ℝ) + 4) / (m : ℝ)
  have hx1 : x ≤ 1 / 2 := by
    have hstepR : 4 * (d : ℝ) + 4 ≤ ((m / 2 : ℕ) : ℝ) := by exact_mod_cast hstep
    rw [div_le_div_iff₀ hm_pos (by norm_num)]; linarith
  have hratio : (1 - x) * ((u + 1 : ℕ) : ℝ) ≤ ((m - u : ℕ) : ℝ) := by
    rw [Nat.cast_sub hu_hi.le, hdR]; push_cast
    have hxm : x * (m : ℝ) = 4 * (d : ℝ) + 4 := div_mul_cancel₀ _ hm_pos.ne'
    have hxm2 : x * ((m / 2 : ℕ) : ℝ) ≤ 2 * (d : ℝ) + 2 := by nlinarith
    have hxd : 0 ≤ x * ((d : ℝ) + 1) := by positivity
    nlinarith
  have hu1_pos : (0 : ℝ) < ((u + 1 : ℕ) : ℝ) := by positivity
  calc
    (m.choose u : ℝ) * Real.exp (-2 * x) ≤ (m.choose u : ℝ) * (1 - x) :=
      mul_le_mul_of_nonneg_left (one_sub_ge_exp_neg_two_mul (by positivity) hx1) (Nat.cast_nonneg _)
    _ = ((m.choose u : ℝ) * ((1 - x) * ((u + 1 : ℕ) : ℝ))) / ((u + 1 : ℕ) : ℝ) := by
      field_simp [hu1_pos.ne']
    _ ≤ ((m.choose u : ℝ) * ((m - u : ℕ) : ℝ)) / ((u + 1 : ℕ) : ℝ) := by gcongr
    _ = (m.choose (u + 1) : ℝ) := by rw [← hrecR]; field_simp [hu1_pos.ne']

private theorem nat_sqrt_le_linear_of_ge600 {m : ℕ} (hm : 600 ≤ m) :
    Nat.sqrt m ≤ 20 + m / 40 := by
  by_contra hgt; push Not at hgt
  have hsq1 := Nat.mul_self_le_mul_self hgt
  have hsq2 := Nat.sqrt_le m
  have hdiv : 40 * (m / 40) + m % 40 = m := Nat.div_add_mod m 40
  have hmod : m % 40 < 40 := Nat.mod_lt m (by norm_num)
  nlinarith

private theorem choose_ge_middle_exp {m t : ℕ} (hm : 600 ≤ m) (ht : t ≤ 2 * Nat.sqrt m + 4) :
    (m.choose (m / 2) : ℝ) * Real.exp (-40) ≤ (m.choose (m / 2 + t) : ℝ) := by
  have hmR : (600 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hsqrt_le : (Nat.sqrt m : ℝ) ≤ Real.sqrt (m : ℝ) := by
    rw [Real.le_sqrt (Nat.cast_nonneg _) (by linarith)]; exact_mod_cast Nat.sqrt_le' m
  have h20_le : (20 : ℝ) ≤ Real.sqrt (m : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
  have htR : (t : ℝ) ≤ 2.2 * Real.sqrt (m : ℝ) := by
    have : (t : ℝ) ≤ 2 * (Nat.sqrt m : ℝ) + 4 := by exact_mod_cast ht
    linarith
  suffices h :
      ∀ k : ℕ, k ≤ 2 * Nat.sqrt m + 4 →
        (m.choose (m / 2) : ℝ) *
            Real.exp (-((k : ℝ) * (8 * (2.2 * Real.sqrt (m : ℝ)) + 8) / (m : ℝ))) ≤
          (m.choose (m / 2 + k) : ℝ) by
    have hexp_bound : -40 ≤ -((t : ℝ) * (8 * (2.2 * Real.sqrt (m : ℝ)) + 8) / (m : ℝ)) := by
      have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
      rw [neg_le_neg_iff, div_le_iff₀ hm_pos]
      have hsq : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) := Real.mul_self_sqrt (by linarith)
      have hprod :
          (t : ℝ) * (8 * (2.2 * Real.sqrt (m : ℝ)) + 8) ≤
            (2.2 * Real.sqrt (m : ℝ)) * (8 * (2.2 * Real.sqrt (m : ℝ)) + 8) :=
        mul_le_mul_of_nonneg_right htR (by positivity)
      have hsqrt_lin : 20 * Real.sqrt (m : ℝ) ≤ (m : ℝ) := by nlinarith
      nlinarith
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_bound) (Nat.cast_nonneg _)).trans
      (h t ht)
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
      intro hk_succ
      have hk : k ≤ 2 * Nat.sqrt m + 4 := Nat.le_of_succ_le hk_succ
      have hsqrt_nat : Nat.sqrt m ≤ 20 + m / 40 := nat_sqrt_le_linear_of_ge600 hm
      have hdiff : (m / 2 + k) - m / 2 = k := Nat.add_sub_cancel_left _ _
      have h1 := choose_ge_exp_step (Nat.le_add_right (m / 2) k) (by omega)
        (by rw [hdiff]; omega)
      rw [hdiff] at h1
      have hkR : (k : ℝ) ≤ 2.2 * Real.sqrt (m : ℝ) := by
        have : (k : ℝ) ≤ 2 * (Nat.sqrt m : ℝ) + 4 := by exact_mod_cast hk
        linarith
      have harg :
          -(((k + 1 : ℕ) : ℝ) * (8 * (2.2 * Real.sqrt (m : ℝ)) + 8) / (m : ℝ)) ≤
            -((k : ℝ) * (8 * (2.2 * Real.sqrt (m : ℝ)) + 8) / (m : ℝ)) +
              -2 * ((4 * (k : ℝ) + 4) / (m : ℝ)) := by
        have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
        have hrew : ∀ x y : ℝ, -(x / (m : ℝ)) + -2 * (y / (m : ℝ)) = (-x + -2 * y) / (m : ℝ) :=
          fun x y ↦ by ring
        rw [hrew, ← neg_div, div_le_div_iff_of_pos_right hm_pos]; push_cast; linarith
      calc
        (m.choose (m / 2) : ℝ) *
            Real.exp (-(((k + 1 : ℕ) : ℝ) * (8 * (2.2 * Real.sqrt (m : ℝ)) + 8) / (m : ℝ))) ≤
            ((m.choose (m / 2) : ℝ) *
              Real.exp (-((k : ℝ) * (8 * (2.2 * Real.sqrt (m : ℝ)) + 8) / (m : ℝ)))) *
              Real.exp (-2 * ((4 * (k : ℝ) + 4) / (m : ℝ))) := by
          rw [mul_assoc, ← Real.exp_add]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) (Nat.cast_nonneg _)
        _ ≤ (m.choose (m / 2 + k) : ℝ) * Real.exp (-2 * ((4 * (k : ℝ) + 4) / (m : ℝ))) :=
          mul_le_mul_of_nonneg_right (ih hk) (Real.exp_nonneg _)
        _ ≤ (m.choose (m / 2 + (k + 1)) : ℝ) := by simpa [Nat.add_assoc] using h1

private theorem card_bitstrings_of_weight (m r : ℕ) :
    (Finset.univ.filter fun j : Fin m → Bool ↦ hammingWeight j = r).card = m.choose r := by
  let e : (Fin m → Bool) ≃ Finset (Fin m) :=
    { toFun := fun j ↦ Finset.univ.filter fun i : Fin m ↦ j i = true
      invFun := fun s i ↦ decide (i ∈ s)
      left_inv := fun j ↦ funext fun i ↦ by cases hji : j i <;> simp [hji]
      right_inv := fun s ↦ by ext i; simp }
  have hcard :
      (Finset.univ.filter fun j : Fin m → Bool ↦ hammingWeight j = r).card =
        (Finset.univ.filter fun s : Finset (Fin m) ↦ s.card = r).card := by
    refine Finset.card_bij (fun j _ ↦ e j)
      (fun j hj ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact hj)
      (fun _ _ _ _ h ↦ e.injective h)
      (fun s hs ↦ ⟨e.symm s, ?_, e.apply_symm_apply s⟩)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
    have heq : (Finset.univ.filter fun i : Fin m ↦ e.symm s i = true) = s := by ext i; simp [e]
    rw [hammingWeight_apply, heq, hs]
  rw [hcard, ← Finset.powerset_univ, ← Finset.powersetCard_eq_filter, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin]

private theorem heavy_bitstrings_fraction_lower_bound {m : ℕ} (hm : 4 ≤ m) :
    (3 / 16 : ℝ) * Real.exp (-40) / (2 : ℝ) ^ 600 ≤
      ((Finset.univ.filter (fun j : Fin m → Bool ↦
          (m : ℝ) / 2 + Real.sqrt (m : ℝ) ≤ (hammingWeight j : ℝ))).card : ℝ) /
        (2 : ℝ) ^ m := by
  let S := Finset.univ.filter fun j : Fin m → Bool ↦
    (m : ℝ) / 2 + Real.sqrt (m : ℝ) ≤ (hammingWeight j : ℝ)
  by_cases hm600 : m < 600
  · have hmem : (fun _ : Fin m ↦ true) ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hammingWeight_all_true]
      exact half_add_sqrt_le_self hm
    have hcard1 : (1 : ℝ) ≤ (S.card : ℝ) := by
      exact_mod_cast Finset.one_le_card.mpr ⟨_, hmem⟩
    have hpow_le : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ 600 := pow_le_pow_right₀ (by norm_num) hm600.le
    calc
      (3 / 16 : ℝ) * Real.exp (-40) / (2 : ℝ) ^ 600 ≤ 1 / (2 : ℝ) ^ 600 := by
        have : Real.exp (-40) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
        gcongr; linarith
      _ ≤ 1 / (2 : ℝ) ^ m := one_div_le_one_div_of_le (by positivity) hpow_le
      _ ≤ (S.card : ℝ) / (2 : ℝ) ^ m := by gcongr
  · push Not at hm600
    have hmR : (600 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm600
    have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
    have hsqrt_le : (Nat.sqrt m : ℝ) ≤ Real.sqrt (m : ℝ) := by
      rw [Real.le_sqrt (Nat.cast_nonneg _) (by linarith)]; exact_mod_cast Nat.sqrt_le' m
    have hlt_sqrt : Real.sqrt (m : ℝ) < (Nat.sqrt m : ℝ) + 1 := by
      rw [Real.sqrt_lt' (by positivity)]
      have hreal : (m : ℝ) < ((Nat.sqrt m + 1 : ℕ) : ℝ) * ((Nat.sqrt m + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.lt_succ_sqrt m
      push_cast at hreal; nlinarith
    have h20_le : (20 : ℝ) ≤ Real.sqrt (m : ℝ) := by
      rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
    have hsqrt_nat : Nat.sqrt m ≤ 20 + m / 40 := nat_sqrt_le_linear_of_ge600 hm600
    let T := (Finset.range (m + 1)).filter fun r : ℕ ↦
      (m : ℝ) / 2 + Real.sqrt (m : ℝ) ≤ (r : ℝ)
    have hScard_sum : (S.card : ℝ) = ∑ r ∈ T, (m.choose r : ℝ) := by
      have hfiber :
          S.card =
            ∑ r ∈ T, (Finset.univ.filter fun j : Fin m → Bool ↦ hammingWeight j = r).card := by
        rw [Finset.card_eq_sum_card_fiberwise (f := hammingWeight) (t := T) (fun j hj ↦ ?_)]
        · refine Finset.sum_congr rfl fun r hr ↦ ?_; congr 1; ext j
          simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨by rw [h]; exact hr.2, h⟩⟩
        · rw [Finset.mem_coe] at hj ⊢; dsimp only [S, T] at hj ⊢; rw [Finset.mem_filter] at hj ⊢
          refine ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ?_), hj.2⟩
          simpa [hammingWeight_apply] using
            (Finset.card_le_univ (Finset.univ.filter fun r : Fin m ↦ j r = true))
      rw [hfiber]; push_cast
      exact Finset.sum_congr rfl fun r _ ↦ by exact_mod_cast card_bitstrings_of_weight m r
    let s : ℕ := Nat.sqrt m + 2
    let I_shift : Finset ℕ := (Finset.range s).image fun t ↦ m / 2 + s + t
    have hsub : I_shift ⊆ T := by
      intro r hr; rcases Finset.mem_image.mp hr with ⟨t, ht, rfl⟩
      have ht_lt : t < s := Finset.mem_range.mp ht
      simp only [T, Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, ?_⟩
      have hm_half : (m : ℝ) ≤ 2 * ((m / 2 : ℕ) : ℝ) + 1 := by
        exact_mod_cast (by omega : m ≤ 2 * (m / 2) + 1)
      have ht0 : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg _
      push_cast [s]; linarith
    have hIcard : I_shift.card = s := by
      rw [Finset.card_image_of_injective _ (fun a b hab ↦ by omega), Finset.card_range]
    have hS_ge_mid :
        Real.sqrt (m : ℝ) * Real.exp (-40) * (m.choose (m / 2) : ℝ) ≤ (S.card : ℝ) := by
      rw [hScard_sum]
      calc
        Real.sqrt (m : ℝ) * Real.exp (-40) * (m.choose (m / 2) : ℝ) ≤
            (s : ℝ) * ((m.choose (m / 2) : ℝ) * Real.exp (-40)) := by
          have hsR : Real.sqrt (m : ℝ) ≤ (s : ℝ) := by push_cast [s]; linarith
          calc
            Real.sqrt (m : ℝ) * Real.exp (-40) * (m.choose (m / 2) : ℝ) =
                Real.sqrt (m : ℝ) * ((m.choose (m / 2) : ℝ) * Real.exp (-40)) := by ring
            _ ≤ (s : ℝ) * ((m.choose (m / 2) : ℝ) * Real.exp (-40)) :=
              mul_le_mul_of_nonneg_right hsR (by positivity)
        _ = ∑ _r ∈ I_shift, (m.choose (m / 2) : ℝ) * Real.exp (-40) := by
          rw [Finset.sum_const, hIcard, nsmul_eq_mul]
        _ ≤ ∑ r ∈ I_shift, (m.choose r : ℝ) := by
          refine Finset.sum_le_sum fun r hr ↦ ?_
          rcases Finset.mem_image.mp hr with ⟨t, ht, rfl⟩
          have ht_lt : t < s := Finset.mem_range.mp ht
          rw [Nat.add_assoc]; exact choose_ge_middle_exp hm600 (by omega)
        _ ≤ ∑ r ∈ T, (m.choose r : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.cast_nonneg _
    let R := Finset.range (m + 1)
    let R_tail := R.filter fun r : ℕ ↦ 4 * Real.sqrt (m : ℝ) < |2 * (r : ℝ) - (m : ℝ)|
    let R_mid := R.filter fun r : ℕ ↦ ¬(4 * Real.sqrt (m : ℝ) < |2 * (r : ℝ) - (m : ℝ)|)
    have htail_le : (∑ r ∈ R_tail, (m.choose r : ℝ)) ≤ (1 / 16 : ℝ) * (2 : ℝ) ^ m := by
      have hsq_bound :
          16 * (m : ℝ) * (∑ r ∈ R_tail, (m.choose r : ℝ)) ≤
            ∑ r ∈ R_tail, (m.choose r : ℝ) * (2 * (r : ℝ) - (m : ℝ)) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun r hr ↦ ?_
        have hgt : 4 * Real.sqrt (m : ℝ) < |2 * (r : ℝ) - (m : ℝ)| := (Finset.mem_filter.mp hr).2
        have h1 : (4 * Real.sqrt (m : ℝ)) ^ 2 ≤ |2 * (r : ℝ) - (m : ℝ)| ^ 2 :=
          sq_le_sq.mpr (by rw [abs_of_pos (by positivity), abs_abs]; exact hgt.le)
        rw [sq_abs, mul_pow, Real.sq_sqrt (by linarith)] at h1
        have hch : 0 ≤ (m.choose r : ℝ) := Nat.cast_nonneg _
        nlinarith
      have hsub_var :
          (∑ r ∈ R_tail, (m.choose r : ℝ) * (2 * (r : ℝ) - (m : ℝ)) ^ 2) ≤
            (m : ℝ) * (2 : ℝ) ^ m := by
        rw [← sum_choose_mul_sq_dev m]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ by
          positivity
      nlinarith
    have hmid_ge : (15 / 16 : ℝ) * (2 : ℝ) ^ m ≤ ∑ r ∈ R_mid, (m.choose r : ℝ) := by
      have htot : (∑ r ∈ R, (m.choose r : ℝ)) = (2 : ℝ) ^ m := by
        exact_mod_cast Nat.sum_range_choose m
      have hpart := Finset.sum_filter_add_sum_filter_not (s := R)
        (p := fun r : ℕ ↦ 4 * Real.sqrt (m : ℝ) < |2 * (r : ℝ) - (m : ℝ)|)
        (f := fun r : ℕ ↦ (m.choose r : ℝ))
      change (∑ r ∈ R_tail, (m.choose r : ℝ)) + (∑ r ∈ R_mid, (m.choose r : ℝ)) =
        ∑ r ∈ R, (m.choose r : ℝ) at hpart
      linarith
    let lo : ℕ := m / 2 - (2 * Nat.sqrt m + 3)
    let hi : ℕ := m / 2 + (2 * Nat.sqrt m + 3)
    have hmid_sub : R_mid ⊆ Finset.Icc lo hi := by
      intro r hr
      have habs := abs_le.mp (not_lt.mp (Finset.mem_filter.mp hr).2)
      have hm_half_lo : 2 * ((m / 2 : ℕ) : ℝ) ≤ (m : ℝ) := by
        exact_mod_cast (by omega : 2 * (m / 2) ≤ m)
      have hm_half_hi : (m : ℝ) ≤ 2 * ((m / 2 : ℕ) : ℝ) + 1 := by
        exact_mod_cast (by omega : m ≤ 2 * (m / 2) + 1)
      have hr_lo : (lo : ℝ) ≤ (r : ℝ) := by
        rw [Nat.cast_sub (by omega : 2 * Nat.sqrt m + 3 ≤ m / 2)]; push_cast; linarith
      have hr_hi : (r : ℝ) ≤ (hi : ℝ) := by push_cast [hi]; linarith
      exact Finset.mem_Icc.mpr ⟨by exact_mod_cast hr_lo, by exact_mod_cast hr_hi⟩
    have hmid_card : (R_mid.card : ℝ) ≤ 5 * Real.sqrt (m : ℝ) := by
      have hcard_nat : R_mid.card ≤ 4 * Nat.sqrt m + 7 := by
        calc
          R_mid.card ≤ (Finset.Icc lo hi).card := Finset.card_le_card hmid_sub
          _ = hi + 1 - lo := Nat.card_Icc lo hi
          _ ≤ 4 * Nat.sqrt m + 7 := by omega
      have hcardR : (R_mid.card : ℝ) ≤ 4 * (Nat.sqrt m : ℝ) + 7 := by exact_mod_cast hcard_nat
      linarith
    have hmid_upper :
        (∑ r ∈ R_mid, (m.choose r : ℝ)) ≤ 5 * Real.sqrt (m : ℝ) * (m.choose (m / 2) : ℝ) := by
      calc
        (∑ r ∈ R_mid, (m.choose r : ℝ)) ≤ ∑ _r ∈ R_mid, (m.choose (m / 2) : ℝ) :=
          Finset.sum_le_sum fun r _ ↦ by exact_mod_cast Nat.choose_le_middle r m
        _ = (R_mid.card : ℝ) * (m.choose (m / 2) : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 5 * Real.sqrt (m : ℝ) * (m.choose (m / 2) : ℝ) :=
          mul_le_mul_of_nonneg_right hmid_card (Nat.cast_nonneg _)
    have hmid_prod : (3 / 16 : ℝ) * (2 : ℝ) ^ m ≤ Real.sqrt (m : ℝ) * (m.choose (m / 2) : ℝ) := by
      linarith
    have hS_bound : (3 / 16 : ℝ) * Real.exp (-40) * (2 : ℝ) ^ m ≤ (S.card : ℝ) := by
      calc
        (3 / 16 : ℝ) * Real.exp (-40) * (2 : ℝ) ^ m =
            Real.exp (-40) * ((3 / 16 : ℝ) * (2 : ℝ) ^ m) := by ring
        _ ≤ Real.exp (-40) * (Real.sqrt (m : ℝ) * (m.choose (m / 2) : ℝ)) :=
          mul_le_mul_of_nonneg_left hmid_prod (Real.exp_nonneg _)
        _ = Real.sqrt (m : ℝ) * Real.exp (-40) * (m.choose (m / 2) : ℝ) := by ring
        _ ≤ (S.card : ℝ) := hS_ge_mid
    calc
      (3 / 16 : ℝ) * Real.exp (-40) / (2 : ℝ) ^ 600 ≤ (3 / 16 : ℝ) * Real.exp (-40) :=
        div_le_self (by positivity) (one_le_pow₀ (by norm_num))
      _ = ((3 / 16 : ℝ) * Real.exp (-40) * (2 : ℝ) ^ m) / (2 : ℝ) ^ m := by field_simp
      _ ≤ (S.card : ℝ) / (2 : ℝ) ^ m := by gcongr

/-- Lower bound on the discrepancy of the Toeplitz greater-than matrix $G^{\mathrm{toep}}_{2^m}$
with respect to the Braverman--Weinstein distribution $\eta_m$: there exists $c > 0$ such that
$c / \sqrt{\ln(2^m)} \leq \mathrm{disc}_{\eta_m}(G^{\mathrm{toep}}_{2^m})$ for all $m \geq 4$
(`greater_than_discrepancy_2.tex`, lines 345--361). -/
theorem bvPMF_discrepancy_lower_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ m : ℕ, 4 ≤ m →
      c / Real.sqrt (Real.log ((2 ^ m : ℕ) : ℝ)) ≤
        matrixDiscrepancyWrt (greaterThanToeplitz (2 ^ m)) (bvPMF m) := by
  let c : ℝ := 2 * Real.sqrt (Real.log 2) * ((3 / 16 : ℝ) * Real.exp (-40) / (2 : ℝ) ^ 600)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨c, by dsimp [c]; positivity, fun m hm ↦ ?_⟩
  have hm_pos : 0 < m := by omega
  have hmR : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hsqrt_m_pos : 0 < Real.sqrt (m : ℝ) := by positivity
  have hsqrt_log_eq :
      Real.sqrt (Real.log ((2 ^ m : ℕ) : ℝ)) = Real.sqrt (m : ℝ) * Real.sqrt (Real.log 2) := by
    have hlog_eq : Real.log ((2 ^ m : ℕ) : ℝ) = (m : ℝ) * Real.log 2 := by
      push_cast; exact Real.log_pow 2 m
    rw [hlog_eq, Real.sqrt_mul (by linarith)]
  let S := Finset.univ.filter fun j : Fin m → Bool ↦
    (m : ℝ) / 2 + Real.sqrt (m : ℝ) ≤ (hammingWeight j : ℝ)
  have hsum_ge :
      (S.card : ℝ) * (2 * Real.sqrt (m : ℝ)) ≤
        ∑ j ∈ S, (2 * (hammingWeight j : ℝ) - (m : ℝ)) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun j hj ↦ by linarith [(Finset.mem_filter.mp hj).2]
  have hbil_val :
      (2 / Real.sqrt (m : ℝ)) * ((S.card : ℝ) / (2 : ℝ) ^ m) ≤
        ‖bilinearForm (greaterThanToeplitz (2 ^ m)) (bvPMF m) (bvWitnessX m) (bvWitnessY m)‖ := by
    rw [bilinearForm_bvWitness_eq hm_pos, Complex.norm_real, Real.norm_eq_abs]
    have hnonneg :
        0 ≤ ((m : ℝ) * (2 : ℝ) ^ m)⁻¹ * ∑ j ∈ S, (2 * (hammingWeight j : ℝ) - (m : ℝ)) := by
      have h1 : 0 ≤ (S.card : ℝ) * (2 * Real.sqrt (m : ℝ)) := by positivity
      exact mul_nonneg (by positivity) (h1.trans hsum_ge)
    rw [abs_of_nonneg hnonneg]
    have hm_eq : (m : ℝ) = Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) :=
      (Real.mul_self_sqrt (by linarith)).symm
    calc
      (2 / Real.sqrt (m : ℝ)) * ((S.card : ℝ) / (2 : ℝ) ^ m) =
          ((Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ)) * (2 : ℝ) ^ m)⁻¹ *
            ((S.card : ℝ) * (2 * Real.sqrt (m : ℝ))) := by field_simp [hsqrt_m_pos.ne']
      _ = ((m : ℝ) * (2 : ℝ) ^ m)⁻¹ * ((S.card : ℝ) * (2 * Real.sqrt (m : ℝ))) := by rw [← hm_eq]
      _ ≤ ((m : ℝ) * (2 : ℝ) ^ m)⁻¹ * ∑ j ∈ S, (2 * (hammingWeight j : ℝ) - (m : ℝ)) :=
        mul_le_mul_of_nonneg_left hsum_ge (by positivity)
  calc
    c / Real.sqrt (Real.log ((2 ^ m : ℕ) : ℝ)) =
        (2 / Real.sqrt (m : ℝ)) * ((3 / 16 : ℝ) * Real.exp (-40) / (2 : ℝ) ^ 600) := by
      rw [hsqrt_log_eq]; dsimp [c]
      field_simp [hsqrt_m_pos.ne', (Real.sqrt_pos.mpr hlog2).ne']
    _ ≤ (2 / Real.sqrt (m : ℝ)) * ((S.card : ℝ) / (2 : ℝ) ^ m) :=
      mul_le_mul_of_nonneg_left (heavy_bitstrings_fraction_lower_bound hm) (by positivity)
    _ ≤ ‖bilinearForm (greaterThanToeplitz (2 ^ m)) (bvPMF m) (bvWitnessX m) (bvWitnessY m)‖ :=
      hbil_val
    _ ≤ matrixDiscrepancyWrt (greaterThanToeplitz (2 ^ m)) (bvPMF m) :=
      norm_bilinearForm_le_matrixDiscrepancyWrt _ _
        (isUnitLInf_bvWitnessX hm) (isUnitLInf_bvWitnessY m)

end Papers.arxiv_2309_08703
