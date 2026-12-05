module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitrii Krachun, Rozalina Mirgalimova,
   "Strong greedoid structure of $r$-removed $P$-orderings", arXiv:2309.10104,
   https://arxiv.org/abs/2309.10104. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Papers.arxiv_2309_10104.PropertyS

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.FinCases

/-!
# $p$-Adic Realization, Converse Characterization, and Boundary Counterexamples

This module establishes the $p$-adic distance realization lemmas on `ℤ`, proves the converse to
the monotone sorted-sum characterization under `IsStrongPropertyS` for odd primes `2 < p`,
disproves the single-set Property `(S)` version using `badPadicDist`, exhibits the empty-set
boundary witness `constOneDist`, provides a `Fin 3` counterexample to the reversed inequality
printed in the proof of Lemma 2, and constructs an explicit joint non-vacuity witness at `p = 3`
and `r = 1`. All declarations reside in `namespace Papers.arxiv_2309_10104.UltraTriple`.

## Main declarations

- **$p$-adic distance and realization**: `padicNegDist`,
  `padicNegDist_def`, `padicNegDist_self`,
  `padicNegDist_symm`, `padicNegDist_nonpos`,
  `padicNegDist_int_le_zero`, `isUltraTriple_padicNegDist`,
  `padicValInt_mul_pow_eq`, `exists_embedding_padicNegDist_eq`,
  `exists_triangle_padicNegDist_eq`.
- **Converse theorem under `IsStrongPropertyS`**:
  `exists_monotone_sortedSumDist_eq_of_nonempty`,
  `exists_monotone_sortedSumDist_eq`.
- **Counterexamples, boundary, and joint witnesses**: `badWeights`,
  `badWeights_def`, `badPadicDist`, `badPadicDist_def`,
  `badPadicDist_empty`, `badPadicDist_depends_on_multiset`,
  `isPropertyS_badPadicDist`,
  `not_exists_monotone_sortedSumDist_eq_badPadicDist`,
  `not_lemma4_literal_p3`, `constOneDist`,
  `constOneDist_def`, `isStrongPropertyS_constOneDist`,
  `constOneDist_depends_on_multiset`,
  `not_exists_sortedSumDist_eq_constOneDist`,
  `not_printed_lemma_greedoid_ineq_fin3`,
  `witness_padicConverse_removedDist_three`.

## Source correspondence

Anchored to `main.tex`:

- Section 5 (lines 451–488), Lemma 4 (under `IsStrongPropertyS`):
  `exists_monotone_sortedSumDist_eq_of_nonempty`,
  `exists_monotone_sortedSumDist_eq`.
- Section 4 (line 394), Lemma 2 proof inequality counterexample:
  `not_printed_lemma_greedoid_ineq_fin3`.
-/

@[expose] public section

namespace Papers.arxiv_2309_10104.UltraTriple

/-! ### 1. $p$-Adic Distance on `ℤ` and Realization Lemmas -/

section PadicDist

/-- The negative $p$-adic valuation distance on `ℤ`, defined by `-(padicValInt p (a - b) : ℝ)`.
Defaults to `0` on the diagonal `a = b` and when `p = 1`. -/
noncomputable def padicNegDist (p : ℕ) (a b : ℤ) : ℝ :=
  -(padicValInt p (a - b) : ℝ)

/-- Definitional unfolding of `UltraTriple.padicNegDist`. -/
theorem padicNegDist_def (p : ℕ) (a b : ℤ) :
    padicNegDist p a b = -(padicValInt p (a - b) : ℝ) :=
  rfl

/-- `padicNegDist` vanishes on the diagonal. -/
@[simp]
lemma padicNegDist_self (p : ℕ) (a : ℤ) : padicNegDist p a a = 0 := by
  simp [padicNegDist_def]

/-- Symmetry of `padicNegDist`. -/
lemma padicNegDist_symm (p : ℕ) (a b : ℤ) :
    padicNegDist p a b = padicNegDist p b a := by
  rw [padicNegDist_def, padicNegDist_def, ← neg_sub b a, padicValInt, padicValInt, Int.natAbs_neg]

/-- `padicNegDist` is always nonpositive. -/
lemma padicNegDist_nonpos (p : ℕ) (a b : ℤ) : padicNegDist p a b ≤ 0 := by
  rw [padicNegDist_def]
  exact neg_nonpos.mpr (Nat.cast_nonneg _)

/-- Every value of `padicNegDist` is the real cast of a nonpositive integer. -/
lemma padicNegDist_int_le_zero (p : ℕ) (a b : ℤ) :
    ∃ d : ℤ, d ≤ 0 ∧ padicNegDist p a b = (d : ℝ) :=
  ⟨-(padicValInt p (a - b) : ℤ), by omega, by rw [padicNegDist_def]; push_cast; rfl⟩

private lemma padicNegDist_eq_intCast (p : ℕ) (a b : ℤ) :
    padicNegDist p a b = Int.cast (-(padicValInt p (a - b) : ℤ)) := by
  rw [padicNegDist_def, Int.cast_neg, Int.cast_natCast]

/-- For any prime `p`, `padicNegDist p` is an ultra triple distance on `ℤ`. -/
theorem isUltraTriple_padicNegDist (p : ℕ) [Fact p.Prime] :
    IsUltraTriple ℤ (padicNegDist p) where
  symm _ _ _ := padicNegDist_symm p _ _
  ultrametric a b c hab _ _ := by
    rw [padicNegDist_def, padicNegDist_def, padicNegDist_def]
    let k := min (padicValInt p (a - c)) (padicValInt p (b - c))
    have hk_ac : (p : ℤ) ^ k ∣ a - c :=
      (pow_dvd_pow (p : ℤ) (min_le_left _ _)).trans (padicValInt_dvd (a - c))
    have hk_bc : (p : ℤ) ^ k ∣ b - c :=
      (pow_dvd_pow (p : ℤ) (min_le_right _ _)).trans (padicValInt_dvd (b - c))
    have hk_ab : (p : ℤ) ^ k ∣ a - b := by
      simpa [sub_sub_sub_cancel_right] using dvd_sub hk_ac hk_bc
    have hle : k ≤ padicValInt p (a - b) := by
      rcases (padicValInt_dvd_iff k (a - b)).mp hk_ab with hzero | hle
      · exact absurd (sub_eq_zero.mp hzero) hab
      · exact hle
    exact le_max_iff.mpr ((min_le_iff.mp hle).imp
      (fun h ↦ neg_le_neg (Nat.cast_le.mpr h)) (fun h ↦ neg_le_neg (Nat.cast_le.mpr h)))

/-- For a prime `p`, an integer `m` not divisible by `p`, and `k : ℕ`, the $p$-adic valuation of
`m * (p : ℤ) ^ k` equals `k`. -/
theorem padicValInt_mul_pow_eq {p : ℕ} (hp : p.Prime) {m : ℤ} (hm : ¬ (p : ℤ) ∣ m) (k : ℕ) :
    padicValInt p (m * (p : ℤ) ^ k) = k := by
  have hfact : Fact p.Prime := ⟨hp⟩
  have hm0 : m ≠ 0 := fun h ↦ hm (h ▸ dvd_zero _)
  have hpk0 : ((p : ℤ) ^ k) ≠ 0 := pow_ne_zero k (Int.natCast_ne_zero.mpr hp.ne_zero)
  rw [padicValInt.mul hm0 hpk0, padicValInt.eq_zero_of_not_dvd hm, zero_add]
  rw [show (p : ℤ) ^ k = ((p ^ k : ℕ) : ℤ) by push_cast; rfl, padicValInt.of_nat,
    Nat.multiplicity_prime_pow]

private lemma not_dvd_const_add_mul_prime {p c : ℕ} (hc0 : 0 < c) (hcp : c < p) (k : ℤ) :
    ¬ (p : ℤ) ∣ (c : ℤ) + k * p := by
  intro h
  have h1 : (p : ℤ) ∣ (c : ℤ) := (Int.dvd_add_left (dvd_mul_left (p : ℤ) k)).mp h
  exact (Nat.le_of_dvd hc0 (Int.natCast_dvd_natCast.mp h1)).not_gt hcp

private lemma pow_inj_mul_padicValInt {p : ℕ} (hp : p.Prime) {m₁ m₂ : ℤ}
    (hm₁ : ¬ (p : ℤ) ∣ m₁) (hm₂ : ¬ (p : ℤ) ∣ m₂) {k₁ k₂ : ℕ}
    (heq : m₁ * (p : ℤ) ^ k₁ = m₂ * (p : ℤ) ^ k₂) : k₁ = k₂ ∧ m₁ = m₂ := by
  have hk : k₁ = k₂ := by
    have hv := congrArg (padicValInt p) heq
    rwa [padicValInt_mul_pow_eq hp hm₁ k₁, padicValInt_mul_pow_eq hp hm₂ k₂] at hv
  subst hk
  have hpk0 : ((p : ℤ) ^ k₁) ≠ 0 := pow_ne_zero k₁ (Int.natCast_ne_zero.mpr hp.ne_zero)
  exact ⟨rfl, mul_right_cancel₀ hpk0 heq⟩

private lemma embedding_inj_of_const_add {p n : ℕ} (hp : p.Prime) {c₀ : ℕ} (hc0 : 0 < c₀)
    (hcp : c₀ < p) (k : Fin n → ℕ) :
    Function.Injective (fun i : Fin n ↦ ((c₀ : ℤ) + (i.1 + 1 : ℤ) * p) * (p : ℤ) ^ k i) := by
  intro i j hij
  have hm : ∀ r : Fin n, ¬ (p : ℤ) ∣ (c₀ : ℤ) + (r.1 + 1 : ℤ) * p :=
    fun r ↦ not_dvd_const_add_mul_prime hc0 hcp (r.1 + 1 : ℤ)
  have ⟨_, hmeq⟩ := pow_inj_mul_padicValInt hp (hm i) (hm j) hij
  have hp0 : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.ne_zero
  have hij_z : (i.1 : ℤ) = j.1 := by
    have hmul : (i.1 + 1 : ℤ) * p = (j.1 + 1 : ℤ) * p := by linarith
    linarith [mul_right_cancel₀ hp0 hmul]
  exact Fin.ext (Int.ofNat.inj hij_z)

private lemma neg_nat_eq_intCast_real {k : ℕ} {d : ℤ} (hk : (k : ℤ) = -d) :
    -(k : ℝ) = (d : ℝ) := by
  rw [← Int.cast_natCast k, hk, Int.cast_neg, neg_neg]

/-- Realization of any tuple of nonpositive integer distances `d_seq : Fin n → ℤ` from `0` by an
injective embedding `c : Fin n ↪ ℤ` disjoint from `0`. -/
theorem exists_embedding_padicNegDist_eq {p : ℕ} (hp : p.Prime) (n : ℕ)
    (d_seq : Fin n → ℤ) (hd : ∀ i, d_seq i ≤ 0) :
    ∃ c : Fin n ↪ ℤ, 0 ∉ Finset.univ.map c ∧ ∀ i, padicNegDist p (c i) 0 = (d_seq i : ℝ) := by
  let k : Fin n → ℕ := fun i ↦ (-d_seq i).toNat
  let m : Fin n → ℤ := fun i ↦ 1 + (i.1 + 1 : ℤ) * p
  have hm : ∀ i, ¬ (p : ℤ) ∣ m i := fun i ↦
    not_dvd_const_add_mul_prime Nat.zero_lt_one hp.one_lt (i.1 + 1 : ℤ)
  let c : Fin n ↪ ℤ :=
    ⟨fun i ↦ m i * (p : ℤ) ^ k i,
      embedding_inj_of_const_add hp Nat.zero_lt_one hp.one_lt k⟩
  refine ⟨c, ?_, ?_⟩
  · simp only [Finset.mem_map, Finset.mem_univ, true_and, not_exists]
    intro i h0
    have hmi_pos : 0 < m i := by dsimp [m]; positivity
    have hc_pos : 0 < c i := mul_pos hmi_pos (pow_pos (Int.natCast_pos.mpr hp.pos) (k i))
    omega
  · intro i
    have hk_eq : (k i : ℤ) = -d_seq i := Int.toNat_of_nonneg (neg_nonneg.mpr (hd i))
    rw [padicNegDist_def, sub_zero]
    change -(padicValInt p (m i * (p : ℤ) ^ k i) : ℝ) = (d_seq i : ℝ)
    rw [padicValInt_mul_pow_eq hp (hm i) (k i)]
    exact neg_nat_eq_intCast_real hk_eq

/-- Odd-prime (`2 < p`) triangle realization lemma: for any nonpositive integers `d_seq i ≤ d_top`
(`d_top ≤ 0`), there exist distinct points `x, y : ℤ` and an embedding `c : Fin n ↪ ℤ` disjoint
from `{x, y}` realizing `padicNegDist p x y = d_top`, `padicNegDist p (c i) x = d_seq i`, and
`padicNegDist p (c i) y = d_top`. -/
theorem exists_triangle_padicNegDist_eq {p : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (n : ℕ) (d_seq : Fin n → ℤ) (hd : ∀ i, d_seq i ≤ 0)
    (d_top : ℤ) (hd_top : d_top ≤ 0) (hle : ∀ i, d_seq i ≤ d_top) :
    ∃ (x y : ℤ) (c : Fin n ↪ ℤ),
      x ≠ y ∧ x ∉ Finset.univ.map c ∧ y ∉ Finset.univ.map c ∧
      padicNegDist p x y = (d_top : ℝ) ∧
      (∀ i, padicNegDist p (c i) x = (d_seq i : ℝ)) ∧
      ∀ i, padicNegDist p (c i) y = (d_top : ℝ) := by
  let kTop : ℕ := (-d_top).toNat
  let k : Fin n → ℕ := fun i ↦ (-d_seq i).toNat
  let m : Fin n → ℤ := fun i ↦ 2 + (i.1 + 1 : ℤ) * p
  have hm : ∀ i, ¬ (p : ℤ) ∣ m i := fun i ↦
    not_dvd_const_add_mul_prime (by decide : 0 < 2) hp2 (i.1 + 1 : ℤ)
  have hm1 : ¬ (p : ℤ) ∣ (1 : ℤ) := by
    simpa using not_dvd_const_add_mul_prime Nat.zero_lt_one hp.one_lt 0
  let y : ℤ := (p : ℤ) ^ kTop
  let c : Fin n ↪ ℤ :=
    ⟨fun i ↦ m i * (p : ℤ) ^ k i,
      embedding_inj_of_const_add hp (by decide : 0 < 2) hp2 k⟩
  have hkTop_eq : (kTop : ℤ) = -d_top := Int.toNat_of_nonneg (neg_nonneg.mpr hd_top)
  have hk_eq : ∀ i, (k i : ℤ) = -d_seq i :=
    fun i ↦ Int.toNat_of_nonneg (neg_nonneg.mpr (hd i))
  have hkTop_le : ∀ i, kTop ≤ k i := fun i ↦ Int.toNat_le_toNat (neg_le_neg (hle i))
  have hy_pos : 0 < y := pow_pos (Int.natCast_pos.mpr hp.pos) kTop
  refine ⟨0, y, c, by omega, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Finset.mem_map, Finset.mem_univ, true_and, not_exists]
    intro i h0
    have hmi_pos : 0 < m i := by dsimp [m]; positivity
    have hc_pos : 0 < c i := mul_pos hmi_pos (pow_pos (Int.natCast_pos.mpr hp.pos) (k i))
    omega
  · simp only [Finset.mem_map, Finset.mem_univ, true_and, not_exists]
    intro i hcy
    have hcy' : m i * (p : ℤ) ^ k i = 1 * (p : ℤ) ^ kTop := by simpa [c, y] using hcy
    have ⟨_, hmeq⟩ := pow_inj_mul_padicValInt hp (hm i) hm1 hcy'
    have hmul_nn : (0 : ℤ) ≤ (i.1 + 1 : ℤ) * p := by positivity
    have hmi_ge : 2 ≤ m i := by dsimp [m]; omega
    omega
  · rw [padicNegDist_symm, padicNegDist_def, sub_zero]
    dsimp only [y]
    rw [← one_mul ((p : ℤ) ^ kTop), padicValInt_mul_pow_eq hp hm1 kTop]
    exact neg_nat_eq_intCast_real hkTop_eq
  · intro i
    rw [padicNegDist_def, sub_zero]
    change -(padicValInt p (m i * (p : ℤ) ^ k i) : ℝ) = (d_seq i : ℝ)
    rw [padicValInt_mul_pow_eq hp (hm i) (k i)]
    exact neg_nat_eq_intCast_real (hk_eq i)
  · intro i
    have hsplit : k i = (k i - kTop) + kTop := (Nat.sub_add_cancel (hkTop_le i)).symm
    let u : ℤ := m i * (p : ℤ) ^ (k i - kTop) - 1
    have hcy_eq : c i - y = u * (p : ℤ) ^ kTop := by
      change m i * (p : ℤ) ^ k i - (p : ℤ) ^ kTop = u * (p : ℤ) ^ kTop
      (conv_lhs => rw [hsplit, pow_add])
      dsimp only [u]; ring
    have hu : ¬ (p : ℤ) ∣ u := by
      rcases Nat.eq_zero_or_pos (k i - kTop) with hz | hpos
      · have hu_eq : u = (1 : ℤ) + (i.1 + 1 : ℤ) * p := by simp [u, hz, m]; ring
        exact hu_eq ▸ not_dvd_const_add_mul_prime Nat.zero_lt_one hp.one_lt (i.1 + 1 : ℤ)
      · obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
        have hu_neg : -u = (1 : ℤ) + (-(m i * (p : ℤ) ^ t)) * p := by simp [u, ht, pow_succ]; ring
        exact fun hdiv ↦ not_dvd_const_add_mul_prime Nat.zero_lt_one hp.one_lt
          (-(m i * (p : ℤ) ^ t)) (hu_neg ▸ dvd_neg.mpr hdiv)
    rw [padicNegDist_def, hcy_eq, padicValInt_mul_pow_eq hp hu kTop]
    exact neg_nat_eq_intCast_real hkTop_eq

end PadicDist

/-! ### 2. Repaired Converse Theorem under Strong Property `(S)` -/

section RepairedConverse

private noncomputable def gFun (p : ℕ) (hp : p.Prime) (dist : Finset ℤ → ℤ → ℝ)
    (n : ℕ) (d_seq : Fin n → ℤ) : ℝ :=
  if h : 1 ≤ n ∧ ∀ i, d_seq i ≤ 0 then
    dist (Finset.univ.map (exists_embedding_padicNegDist_eq hp n d_seq h.2).choose) 0
  else 0

private noncomputable def fnFun (p : ℕ) (hp : p.Prime) (dist : Finset ℤ → ℤ → ℝ) :
    ℕ → ℤ → ℝ
  | 0, _ => 0
  | 1, d => gFun p hp dist 1 (fun _ ↦ d)
  | n + 2, d => gFun p hp dist (n + 2) (fun _ ↦ d) - gFun p hp dist (n + 1) (fun _ ↦ d)

private lemma gFun_eq_of_embedding {p : ℕ} (hp : p.Prime) (dist : Finset ℤ → ℤ → ℝ)
    (hdep : ∀ ⦃C₁ C₂ : Finset ℤ⦄ ⦃x₁ x₂ : ℤ⦄, C₁.Nonempty → C₂.Nonempty →
      x₁ ∉ C₁ → x₂ ∉ C₂ →
      C₁.val.map (fun c ↦ padicNegDist p c x₁) = C₂.val.map (fun c ↦ padicNegDist p c x₂) →
      dist C₁ x₁ = dist C₂ x₂)
    {n : ℕ} (hn : 1 ≤ n) (d_seq : Fin n → ℤ) (hd : ∀ i, d_seq i ≤ 0)
    (c' : Fin n ↪ ℤ) (x : ℤ) (hx : x ∉ Finset.univ.map c')
    (hc' : ∀ i, padicNegDist p (c' i) x = (d_seq i : ℝ)) :
    dist (Finset.univ.map c') x = gFun p hp dist n d_seq := by
  have hne : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hc_spec := (exists_embedding_padicNegDist_eq hp n d_seq hd).choose_spec
  let c := (exists_embedding_padicNegDist_eq hp n d_seq hd).choose
  have hne₁ : (Finset.univ.map c').Nonempty := Finset.map_nonempty.mpr Finset.univ_nonempty
  have hne₂ : (Finset.univ.map c).Nonempty := Finset.map_nonempty.mpr Finset.univ_nonempty
  have hmap :
      (Finset.univ.map c').val.map (fun a ↦ padicNegDist p a x) =
        (Finset.univ.map c).val.map (fun a ↦ padicNegDist p a 0) := by
    simp only [Finset.map_val, Multiset.map_map, Function.comp_def]
    exact Multiset.map_congr rfl fun i _ ↦ (hc' i).trans (hc_spec.2 i).symm
  rw [gFun, dite_eq_left ⟨hn, hd⟩]
  exact hdep hne₁ hne₂ hx hc_spec.1 hmap

private lemma finset_univ_map_snoc {m : ℕ} (c : Fin m ↪ ℤ) {y : ℤ}
    (hy : y ∉ Finset.univ.map c) :
    ∃ c_snoc : Fin (m + 1) ↪ ℤ,
      (∀ i : Fin m, c_snoc i.castSucc = c i) ∧
      c_snoc (Fin.last m) = y ∧
      Finset.univ.map c_snoc = insert y (Finset.univ.map c) := by
  let fsnoc : Fin (m + 1) → ℤ := Fin.snoc (fun i : Fin m ↦ c i) y
  have hinj : Function.Injective fsnoc := by
    intro i j hij
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => rfl
      | cast j' =>
        simp only [fsnoc, Fin.snoc_last, Fin.snoc_castSucc] at hij
        exact absurd (hij ▸ Finset.mem_map_of_mem c (Finset.mem_univ j')) hy
    | cast i' =>
      induction j using Fin.lastCases with
      | last =>
        simp only [fsnoc, Fin.snoc_castSucc, Fin.snoc_last] at hij
        exact absurd (hij.symm ▸ Finset.mem_map_of_mem c (Finset.mem_univ i')) hy
      | cast j' =>
        simp only [fsnoc, Fin.snoc_castSucc] at hij
        exact congrArg Fin.castSucc (c.injective hij)
  let c_snoc : Fin (m + 1) ↪ ℤ := ⟨fsnoc, hinj⟩
  refine ⟨c_snoc, fun i ↦ by simp [c_snoc, fsnoc], by simp [c_snoc, fsnoc], ?_⟩
  ext z
  simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_insert, c_snoc, fsnoc]
  constructor
  · rintro ⟨i, rfl⟩
    induction i using Fin.lastCases with
    | last => exact Or.inl (by simp)
    | cast i' => exact Or.inr ⟨i', by simp⟩
  · rintro (rfl | ⟨i', rfl⟩)
    · exact ⟨Fin.last m, by simp⟩
    · exact ⟨i'.castSucc, by simp⟩

private lemma gFun_eq_sum_fnFun {p : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (dist : Finset ℤ → ℤ → ℝ) [IsStrongPropertyS (padicNegDist p) dist]
    (hdep : ∀ ⦃C₁ C₂ : Finset ℤ⦄ ⦃x₁ x₂ : ℤ⦄, C₁.Nonempty → C₂.Nonempty →
      x₁ ∉ C₁ → x₂ ∉ C₂ →
      C₁.val.map (fun c ↦ padicNegDist p c x₁) = C₂.val.map (fun c ↦ padicNegDist p c x₂) →
      dist C₁ x₁ = dist C₂ x₂) :
    ∀ (n : ℕ), 1 ≤ n → ∀ (d_seq : Fin n → ℤ), Monotone d_seq → (∀ i, d_seq i ≤ 0) →
      gFun p hp dist n d_seq = ∑ i : Fin n, fnFun p hp dist (i.1 + 1) (d_seq i)
  | 0, hn, _, _, _ => by omega
  | 1, _, d_seq, _, _ => by
    have hd_eq : d_seq = fun _ ↦ d_seq 0 := by funext i; rw [Fin.eq_zero i]
    conv_lhs => rw [hd_eq]
    simp [fnFun]
  | k + 2, _, d_seq, hmono, hd => by
    let m := k + 1
    have hm1 : 1 ≤ m := by omega
    let d_seq' : Fin m → ℤ := fun i ↦ d_seq i.castSucc
    let d_top : ℤ := d_seq (Fin.last m)
    have hmono' : Monotone d_seq' := fun i j hij ↦ hmono hij
    have hd' : ∀ i, d_seq' i ≤ 0 := fun i ↦ hd i.castSucc
    have hd_top : d_top ≤ 0 := hd (Fin.last m)
    have hle_top : ∀ i, d_seq' i ≤ d_top := fun i ↦ hmono (Fin.le_last i.castSucc)
    obtain ⟨x, y, c, hxy, hxC, hyC, hpxy, hpcx, hpcy⟩ :=
      exists_triangle_padicNegDist_eq hp hp2 m d_seq' hd' d_top hd_top hle_top
    let C := Finset.univ.map c
    obtain ⟨c_y, hcy_cast, hcy_last, hmap_y⟩ := finset_univ_map_snoc c hyC
    obtain ⟨c_x, hcx_cast, hcx_last, hmap_x⟩ := finset_univ_map_snoc c hxC
    have hx_ins : x ∉ Finset.univ.map c_y := by
      rw [hmap_y, Finset.mem_insert, not_or]; exact ⟨hxy, hxC⟩
    have hy_ins : y ∉ Finset.univ.map c_x := by
      rw [hmap_x, Finset.mem_insert, not_or]; exact ⟨hxy.symm, hyC⟩
    have h1 : dist C x = gFun p hp dist m d_seq' :=
      gFun_eq_of_embedding hp dist hdep hm1 d_seq' hd' c x hxC hpcx
    have h2 : dist C y = gFun p hp dist m (fun _ ↦ d_top) :=
      gFun_eq_of_embedding hp dist hdep hm1 (fun _ ↦ d_top) (fun _ ↦ hd_top) c y hyC hpcy
    have h3 : dist (insert y C) x = gFun p hp dist (k + 2) d_seq := by
      rw [← hmap_y]
      refine gFun_eq_of_embedding hp dist hdep (by omega) d_seq hd c_y x hx_ins fun i ↦ ?_
      induction i using Fin.lastCases with
      | last => rw [hcy_last, padicNegDist_symm, hpxy]
      | cast j => rw [hcy_cast j]; exact hpcx j
    have h4 : dist (insert x C) y = gFun p hp dist (k + 2) (fun _ ↦ d_top) := by
      rw [← hmap_x]
      refine gFun_eq_of_embedding hp dist hdep (by omega) (fun _ ↦ d_top) (fun _ ↦ hd_top)
        c_x y hy_ins fun i ↦ ?_
      induction i using Fin.lastCases with
      | last => rw [hcx_last, hpxy]
      | cast j => rw [hcx_cast j]; exact hpcy j
    have hswap := IsStrongPropertyS.swap_eq (d := padicNegDist p) (dist := dist) hxC hyC
    have ih := gFun_eq_sum_fnFun hp hp2 dist hdep m hm1 d_seq' hmono' hd'
    rw [h1, h2, h3, h4] at hswap
    have hfn_eq : fnFun p hp dist (k + 2) d_top =
        gFun p hp dist (k + 2) (fun _ ↦ d_top) - gFun p hp dist m (fun _ ↦ d_top) := rfl
    rw [Fin.sum_univ_castSucc]
    change gFun p hp dist (k + 2) d_seq =
      (∑ i : Fin m, fnFun p hp dist (i.1 + 1) (d_seq' i)) + fnFun p hp dist (k + 2) d_top
    linarith

private lemma fnFun_monotone {p : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (dist : Finset ℤ → ℤ → ℝ) [IsStrongPropertyS (padicNegDist p) dist]
    (hdep : ∀ ⦃C₁ C₂ : Finset ℤ⦄ ⦃x₁ x₂ : ℤ⦄, C₁.Nonempty → C₂.Nonempty →
      x₁ ∉ C₁ → x₂ ∉ C₂ →
      C₁.val.map (fun c ↦ padicNegDist p c x₁) = C₂.val.map (fun c ↦ padicNegDist p c x₂) →
      dist C₁ x₁ = dist C₂ x₂) :
    ∀ (n : ℕ), 1 ≤ n → ∀ ⦃ℓ₁ ℓ₂ : ℤ⦄, ℓ₁ ≤ ℓ₂ → ℓ₂ ≤ 0 →
      fnFun p hp dist n ℓ₁ ≤ fnFun p hp dist n ℓ₂
  | 0, hn, _, _, _, _ => by omega
  | 1, _, ℓ₁, ℓ₂, h12, h20 => by
    obtain ⟨c₁, hc₁0, hc₁d⟩ :=
      exists_embedding_padicNegDist_eq hp 1 (fun _ ↦ ℓ₁) (fun _ ↦ h12.trans h20)
    obtain ⟨c₂, hc₂0, hc₂d⟩ := exists_embedding_padicNegDist_eq hp 1 (fun _ ↦ ℓ₂) (fun _ ↦ h20)
    have hmono_pair := IsStrongPropertyS.mono_pair (d := padicNegDist p) (dist := dist)
      c₁ c₂ hc₁0 hc₂0 fun i ↦ by rw [hc₁d i, hc₂d i]; exact Int.cast_le.mpr h12
    have h1 := gFun_eq_of_embedding hp dist hdep le_rfl (fun _ ↦ ℓ₁)
      (fun _ ↦ h12.trans h20) c₁ 0 hc₁0 hc₁d
    have h2 := gFun_eq_of_embedding hp dist hdep le_rfl (fun _ ↦ ℓ₂) (fun _ ↦ h20) c₂ 0 hc₂0 hc₂d
    change gFun p hp dist 1 (fun _ ↦ ℓ₁) ≤ gFun p hp dist 1 (fun _ ↦ ℓ₂)
    linarith
  | k + 2, _, ℓ₁, ℓ₂, h12, h20 => by
    let m := k + 1
    let d₁ : Fin (m + 1) → ℤ := fun _ ↦ ℓ₁
    let d₂ : Fin (m + 1) → ℤ := Fin.snoc (fun _ : Fin m ↦ ℓ₁) ℓ₂
    have hmono₁ : Monotone d₁ := fun _ _ _ ↦ le_rfl
    have hmono₂ : Monotone d₂ := by
      intro i j hij
      induction i using Fin.lastCases with
      | last =>
        have hj : j = Fin.last m := Fin.le_antisymm (Fin.le_last j) hij
        subst hj; exact le_rfl
      | cast i' =>
        induction j using Fin.lastCases with
        | last => simp only [d₂, Fin.snoc_castSucc, Fin.snoc_last]; exact h12
        | cast j' => simp only [d₂, Fin.snoc_castSucc, le_rfl]
    have hd₁ : ∀ i, d₁ i ≤ 0 := fun _ ↦ h12.trans h20
    have hd₂ : ∀ i, d₂ i ≤ 0 :=
      Fin.lastCases (by simp [d₂, h20]) (fun _ ↦ by simp [d₂, h12.trans h20])
    have hd₁₂ : ∀ i, d₁ i ≤ d₂ i :=
      Fin.lastCases (by simp [d₁, d₂, h12]) (fun _ ↦ by simp [d₁, d₂])
    obtain ⟨c₁, hc₁0, hc₁d⟩ := exists_embedding_padicNegDist_eq hp (m + 1) d₁ hd₁
    obtain ⟨c₂, hc₂0, hc₂d⟩ := exists_embedding_padicNegDist_eq hp (m + 1) d₂ hd₂
    have hmono_pair := IsStrongPropertyS.mono_pair (d := padicNegDist p) (dist := dist)
      c₁ c₂ hc₁0 hc₂0 fun i ↦ by rw [hc₁d i, hc₂d i]; exact Int.cast_le.mpr (hd₁₂ i)
    have h1 := gFun_eq_of_embedding hp dist hdep (by omega) d₁ hd₁ c₁ 0 hc₁0 hc₁d
    have h2 := gFun_eq_of_embedding hp dist hdep (by omega) d₂ hd₂ c₂ 0 hc₂0 hc₂d
    have hg₁ := gFun_eq_sum_fnFun hp hp2 dist hdep (m + 1) (by omega) d₁ hmono₁ hd₁
    have hg₂ := gFun_eq_sum_fnFun hp hp2 dist hdep (m + 1) (by omega) d₂ hmono₂ hd₂
    rw [Fin.sum_univ_castSucc] at hg₁ hg₂
    simp only [Fin.val_castSucc, Fin.val_last] at hg₁ hg₂
    have hpref :
        (∑ i : Fin m, fnFun p hp dist (i.1 + 1) (d₁ i.castSucc)) =
          ∑ i : Fin m, fnFun p hp dist (i.1 + 1) (d₂ i.castSucc) :=
      Finset.sum_congr rfl fun i _ ↦ by simp [d₁, d₂]
    have hlast₁ : d₁ (Fin.last m) = ℓ₁ := rfl
    have hlast₂ : d₂ (Fin.last m) = ℓ₂ := by simp [d₂]
    rw [hlast₁] at hg₁; rw [hlast₂] at hg₂; linarith

private lemma sortedSumDist_eq_sum_of_sort {d : ℤ → ℤ → ℝ} {f : ℕ → ℝ → ℝ}
    {C : Finset ℤ} {x : ℤ} {l : List ℝ}
    (hl : (C.val.map fun c ↦ d c x).sort (· ≤ ·) = l) :
    sortedSumDist d f C x = ∑ i : Fin l.length, f (i.1 + 1) l[i] := by
  rw [sortedSumDist_def]; dsimp only; subst hl; rfl

private lemma sortedSumDist_congr_sort {d : ℤ → ℤ → ℝ} {f : ℕ → ℝ → ℝ}
    {C : Finset ℤ} {x : ℤ} {n : ℕ} {l : List ℝ}
    (hl : (C.val.map fun c ↦ d c x).sort (· ≤ ·) = l) (hlen : l.length = n) :
    sortedSumDist d f C x = ∑ i : Fin n, f (i.1 + 1) (l[i.1]'(lt_of_lt_of_eq i.2 hlen.symm)) := by
  rw [sortedSumDist_eq_sum_of_sort hl, ← Equiv.sum_comp (finCongr hlen.symm)]
  rfl

/-- Repaired converse of the monotone sorted-sum characterization on `(ℤ, padicNegDist p)` for odd
primes `2 < p` on nonempty finite sets `C`: any `dist` satisfying Strong Property `(S)` and
depending only on the multiset of distances `{padicNegDist p c x | c ∈ C}` coincides with
`sortedSumDist (padicNegDist p) f` for some sequence of monotone functions `f : ℕ → ℝ → ℝ`. -/
theorem exists_monotone_sortedSumDist_eq_of_nonempty
    {p : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (dist : Finset ℤ → ℤ → ℝ) [IsStrongPropertyS (padicNegDist p) dist]
    (hdep : ∀ ⦃C₁ C₂ : Finset ℤ⦄ ⦃x₁ x₂ : ℤ⦄, C₁.Nonempty → C₂.Nonempty →
      x₁ ∉ C₁ → x₂ ∉ C₂ →
      C₁.val.map (fun c ↦ padicNegDist p c x₁) = C₂.val.map (fun c ↦ padicNegDist p c x₂) →
      dist C₁ x₁ = dist C₂ x₂) :
    ∃ f : ℕ → ℝ → ℝ, (∀ n, 1 ≤ n → Monotone (f n)) ∧
      ∀ ⦃C : Finset ℤ⦄ ⦃x : ℤ⦄, C.Nonempty → x ∉ C →
        dist C x = sortedSumDist (padicNegDist p) f C x := by
  let f : ℕ → ℝ → ℝ := fun n t ↦ if t ≤ 0 then fnFun p hp dist n ⌊t⌋ else fnFun p hp dist n 0
  refine ⟨f, fun n hn s t hst ↦ ?_, fun C x hC hx ↦ ?_⟩
  · dsimp only [f]
    by_cases ht : t ≤ 0
    · have hs : s ≤ 0 := hst.trans ht
      simp only [hs, ht, ↓reduceIte]
      exact fnFun_monotone hp hp2 dist hdep n hn (Int.floor_mono hst) (Int.floor_nonpos ht)
    · simp only [ht, ↓reduceIte]
      by_cases hs : s ≤ 0
      · simp only [hs, ↓reduceIte]
        exact fnFun_monotone hp hp2 dist hdep n hn (Int.floor_nonpos hs) le_rfl
      · simp only [hs, ↓reduceIte, le_rfl]
  · let n := C.card
    have hn : 1 ≤ n := Finset.Nonempty.card_pos hC
    let l_int : List ℤ := (C.val.map fun c ↦ -(padicValInt p (c - x) : ℤ)).sort (· ≤ ·)
    have hlen : l_int.length = n := by simp [l_int, n]
    let d_seq : Fin n → ℤ := fun i ↦ l_int[i.1]'(lt_of_lt_of_eq i.2 hlen.symm)
    have hsort_pair : l_int.Pairwise (· ≤ ·) := Multiset.pairwise_sort _ _
    have hmono : Monotone d_seq := fun i j hij ↦ by
      rcases lt_or_eq_of_le hij with hlt | rfl
      · exact (List.pairwise_iff_getElem.mp hsort_pair) i.1 j.1
          (lt_of_lt_of_eq i.2 hlen.symm) (lt_of_lt_of_eq j.2 hlen.symm) hlt
      · exact le_rfl
    have hd : ∀ i, d_seq i ≤ 0 := fun i ↦ by
      have hmem := List.getElem_mem (lt_of_lt_of_eq i.2 hlen.symm)
      rw [Multiset.mem_sort, Multiset.mem_map] at hmem
      obtain ⟨c, _, hc⟩ := hmem
      dsimp only [d_seq]; rw [← hc]; omega
    let c_emb := (exists_embedding_padicNegDist_eq hp n d_seq hd).choose
    have hc_spec := (exists_embedding_padicNegDist_eq hp n d_seq hd).choose_spec
    have hC_map_eq :
        (C.val.map fun c ↦ padicNegDist p c x).sort (· ≤ ·) = l_int.map Int.cast := by
      rw [sort_map_monotone _ Int.cast_mono, Multiset.map_map]
      refine congrArg (fun m ↦ Multiset.sort m (· ≤ ·)) ?_
      simp only [Function.comp_def]
      exact Multiset.map_congr rfl fun c _ ↦ padicNegDist_eq_intCast p c x
    have hl_coe : (l_int : Multiset ℤ) = Finset.univ.val.map d_seq := by
      have hlist : l_int = List.map d_seq (List.finRange n) := by
        rw [← List.ofFn_eq_map, ← List.ofFn_getElem (xs := l_int)]
        exact List.ext_getElem (by simp [hlen]) fun i hi1 hi2 ↦ by simp [d_seq]
      rw [hlist, ← Multiset.map_coe]; rfl
    have hmap_multi :
        C.val.map (fun a ↦ padicNegDist p a x) =
          (Finset.univ.map c_emb).val.map (fun a ↦ padicNegDist p a 0) := by
      rw [← Multiset.sort_eq (C.val.map fun a ↦ padicNegDist p a x) (· ≤ ·), hC_map_eq,
        ← Multiset.map_coe, hl_coe, Multiset.map_map, Finset.map_val, Multiset.map_map]
      exact Multiset.map_congr rfl fun i _ ↦ (hc_spec.2 i).symm
    have hdist_eq : dist C x = gFun p hp dist n d_seq := by
      have hne_emb : (Finset.univ.map c_emb).Nonempty :=
        ⟨c_emb ⟨0, hn⟩, Finset.mem_map_of_mem c_emb (Finset.mem_univ _)⟩
      exact (hdep hC hne_emb hx hc_spec.1 hmap_multi).trans
        (gFun_eq_of_embedding hp dist hdep hn d_seq hd c_emb 0 hc_spec.1 hc_spec.2)
    have hsum_eq : sortedSumDist (padicNegDist p) f C x = gFun p hp dist n d_seq := by
      have hlen_map : (l_int.map (Int.cast : ℤ → ℝ)).length = n := by simp [hlen]
      rw [sortedSumDist_congr_sort hC_map_eq hlen_map]
      have hcongr :
          (∑ i : Fin n, f (i.1 + 1)
              ((l_int.map (Int.cast : ℤ → ℝ))[i.1]'(lt_of_lt_of_eq i.2 hlen_map.symm))) =
            ∑ i : Fin n, fnFun p hp dist (i.1 + 1) (d_seq i) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hle0 : (d_seq i : ℝ) ≤ 0 := Int.cast_nonpos.mpr (hd i)
        rw [List.getElem_map]
        simp only [f, d_seq] at hle0 ⊢
        simp [hle0]
      rw [hcongr]
      exact (gFun_eq_sum_fnFun hp hp2 dist hdep n hn d_seq hmono hd).symm
    exact hdist_eq.trans hsum_eq.symm

/-- Repaired converse of the monotone sorted-sum characterization on `(ℤ, padicNegDist p)` for odd
primes `2 < p` over all finite sets `C` (including `C = ∅`), assuming `∀ x : ℤ, dist ∅ x = 0`. -/
theorem exists_monotone_sortedSumDist_eq
    {p : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (dist : Finset ℤ → ℤ → ℝ) [IsStrongPropertyS (padicNegDist p) dist]
    (hempty : ∀ x : ℤ, dist ∅ x = 0)
    (hdep : ∀ ⦃C₁ C₂ : Finset ℤ⦄ ⦃x₁ x₂ : ℤ⦄, C₁.Nonempty → C₂.Nonempty →
      x₁ ∉ C₁ → x₂ ∉ C₂ →
      C₁.val.map (fun c ↦ padicNegDist p c x₁) = C₂.val.map (fun c ↦ padicNegDist p c x₂) →
      dist C₁ x₁ = dist C₂ x₂) :
    ∃ f : ℕ → ℝ → ℝ, (∀ n, 1 ≤ n → Monotone (f n)) ∧
      ∀ ⦃C : Finset ℤ⦄ ⦃x : ℤ⦄, x ∉ C →
        dist C x = sortedSumDist (padicNegDist p) f C x := by
  obtain ⟨f, hfmono, hne⟩ := exists_monotone_sortedSumDist_eq_of_nonempty hp hp2 dist hdep
  refine ⟨f, hfmono, fun C x hx ↦ ?_⟩
  by_cases hC : C.Nonempty
  · exact hne hC hx
  · rw [Finset.not_nonempty_iff_eq_empty] at hC
    subst hC
    rw [hempty x, sortedSumDist_empty]

end RepairedConverse

/-! ### 3. Literal Property `(S)` Counterexample, Boundary Witness, Lemma 2 Typo, and Joint
Witness -/

section CounterexamplesAndWitness

/-- Non-monotone weights `f 1 t = 2 * t`, `f 2 t = -t`, `f n t = 0` (`n ≥ 3`), used to show that
literal Property `(S)` does not imply a monotone `sortedSumDist` representation. -/
def badWeights (n : ℕ) (t : ℝ) : ℝ :=
  if n = 1 then 2 * t else if n = 2 then -t else 0

/-- Definitional unfolding of `UltraTriple.badWeights`. -/
theorem badWeights_def (n : ℕ) (t : ℝ) :
    badWeights n t = if n = 1 then 2 * t else if n = 2 then -t else 0 :=
  rfl

/-- Point-to-set distance on `ℤ` built from `badWeights` and `padicNegDist p`. -/
noncomputable def badPadicDist (p : ℕ) (C : Finset ℤ) (x : ℤ) : ℝ :=
  sortedSumDist (padicNegDist p) badWeights C x

/-- Definitional unfolding of `UltraTriple.badPadicDist`. -/
theorem badPadicDist_def (p : ℕ) (C : Finset ℤ) (x : ℤ) :
    badPadicDist p C x = sortedSumDist (padicNegDist p) badWeights C x :=
  rfl

/-- `badPadicDist p ∅ x` vanishes for all `p` and `x`. -/
@[simp]
lemma badPadicDist_empty (p : ℕ) (x : ℤ) : badPadicDist p ∅ x = 0 := by
  rw [badPadicDist_def, sortedSumDist_empty]

/-- `badPadicDist p` depends only on the multiset of distances `{padicNegDist p c x | c ∈ C}`. -/
theorem badPadicDist_depends_on_multiset (p : ℕ) :
    ∀ ⦃C₁ C₂ : Finset ℤ⦄ ⦃x₁ x₂ : ℤ⦄,
      C₁.val.map (fun c ↦ padicNegDist p c x₁) =
        C₂.val.map (fun c ↦ padicNegDist p c x₂) →
      badPadicDist p C₁ x₁ = badPadicDist p C₂ x₂ := by
  intro C₁ C₂ x₁ x₂ h
  let l := (C₂.val.map fun c ↦ padicNegDist p c x₂).sort (· ≤ ·)
  have hl₁ : (C₁.val.map fun c ↦ padicNegDist p c x₁).sort (· ≤ ·) = l := by rw [h]
  rw [badPadicDist_def, badPadicDist_def, sortedSumDist_eq_sum_of_sort hl₁,
    sortedSumDist_eq_sum_of_sort (rfl : _ = l)]

private lemma sum_badWeights : ∀ (l : List ℝ),
    (∑ i : Fin l.length, badWeights (i.1 + 1) l[i]) =
      match l with
      | [] => 0
      | [a] => 2 * a
      | a :: b :: _ => 2 * a - b
  | [] => by simp
  | [a] => by simp [badWeights_def]
  | a :: b :: l' => by
    dsimp only [List.length_cons]
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp [badWeights_def]
    ring

private lemma sort_eq_append_of_filter_le {C R : Finset ℤ} (hRC : R ⊆ C) (g : ℤ → ℝ) (z : ℝ)
    (hS : ∀ c ∈ C \ R, g c ≤ z) (hR : ∀ c ∈ R, z ≤ g c) :
    (C.val.map g).sort (· ≤ ·) =
      (((C \ R).val.map g).sort (· ≤ ·)) ++ ((R.val.map g).sort (· ≤ ·)) := by
  let lS := ((C \ R).val.map g).sort (· ≤ ·)
  let lR := (R.val.map g).sort (· ≤ ·)
  have h1 : C = (C \ R).disjUnion R Finset.sdiff_disjoint := by
    rw [Finset.disjUnion_eq_union, Finset.sdiff_union_of_subset hRC]
  have hval : C.val = (C \ R).val + R.val := congrArg Finset.val h1
  have hp : (lS ++ lR).Pairwise (· ≤ ·) := by
    refine List.pairwise_append.mpr ⟨Multiset.pairwise_sort _ _, Multiset.pairwise_sort _ _, ?_⟩
    intro u hu w hw
    rw [Multiset.mem_sort, Multiset.mem_map] at hu hw
    obtain ⟨j₁, hj₁, rfl⟩ := hu
    obtain ⟨j₂, hj₂, rfl⟩ := hw
    exact (hS j₁ hj₁).trans (hR j₂ hj₂)
  have hperm : List.Perm ((C.val.map g).sort (· ≤ ·)) (lS ++ lR) := by
    rw [← Multiset.coe_eq_coe, Multiset.sort_eq, ← Multiset.coe_add, Multiset.sort_eq,
      Multiset.sort_eq, hval, Multiset.map_add]
  exact hperm.eq_of_pairwise' (Multiset.pairwise_sort _ _) hp

private lemma sort_const_eq_replicate (S : Finset ℤ) (g : ℤ → ℝ) (z : ℝ)
    (hz : ∀ c ∈ S, g c = z) :
    (S.val.map g).sort (· ≤ ·) = List.replicate S.card z := by
  have hp : (List.replicate S.card z).Pairwise (· ≤ ·) := by
    rw [List.pairwise_replicate]; exact Or.inr le_rfl
  have hmap : S.val.map g = (List.replicate S.card z : Multiset ℝ) := by
    rw [Multiset.coe_replicate]
    change S.val.map g = Multiset.replicate S.val.card z
    rw [← Multiset.map_const' S.val z]
    exact Multiset.map_congr rfl fun c hc ↦ hz c (Finset.mem_def.mpr hc)
  have hperm : List.Perm ((S.val.map g).sort (· ≤ ·)) (List.replicate S.card z) := by
    rw [← Multiset.coe_eq_coe, Multiset.sort_eq, hmap]
  exact hperm.eq_of_pairwise' (Multiset.pairwise_sort _ _) hp

/-- For every prime `p`, `badPadicDist p` satisfies literal Property `(S)`. -/
theorem isPropertyS_badPadicDist (p : ℕ) [Fact p.Prime] :
    IsPropertyS (padicNegDist p) (badPadicDist p) where
  swap_eq C x y hx hy := by
    have hUT : IsUltraTriple ℤ (padicNegDist p) := isUltraTriple_padicNegDist p
    rw [badPadicDist_def, badPadicDist_def, badPadicDist_def, badPadicDist_def]
    exact sortedSumDist_swap_eq badWeights hx hy
  mono_single C x y hx hy hle := by
    have hUT : IsUltraTriple ℤ (padicNegDist p) := isUltraTriple_padicNegDist p
    by_cases hxy : x = y
    · subst hxy; exact le_rfl
    let d := padicNegDist p
    let z := d x y
    have hz_yx : d y x = z := padicNegDist_symm p y x
    let R := C.filter fun c ↦ z < d c x
    have hRC : R ⊆ C := Finset.filter_subset _ C
    have hS_le : ∀ c ∈ C \ R, d c x ≤ z := by
      intro c hc
      obtain ⟨hcC, hcR⟩ := Finset.mem_sdiff.mp hc
      exact not_lt.mp fun hlt ↦ hcR (Finset.mem_filter.mpr ⟨hcC, hlt⟩)
    have hR_ge : ∀ c ∈ R, z ≤ d c x := fun c hc ↦ (Finset.mem_filter.mp hc).2.le
    have hne_c : ∀ c ∈ C, c ≠ x ∧ c ≠ y :=
      fun c hc ↦ ⟨fun h ↦ hx (h ▸ hc), fun h ↦ hy (h ▸ hc)⟩
    have hz_le_cy : ∀ c ∈ C, z ≤ d c y := fun c hc ↦ by
      have htri := IsUltraTriple.ultrametric (d := d) hxy (hne_c c hc).2.symm (hne_c c hc).1.symm
      rw [show d x c = d c x from padicNegDist_symm p x c,
        show d y c = d c y from padicNegDist_symm p y c] at htri
      exact (le_max_iff.mp htri).elim (fun h ↦ h.trans (hle c hc)) id
    have hS_eq : ∀ c ∈ C \ R, d c y = z := fun c hc ↦ by
      have hcC : c ∈ C := (Finset.mem_sdiff.mp hc).1
      have htri := IsUltraTriple.ultrametric (d := d)
        (hne_c c hcC).2 (Ne.symm hxy) (hne_c c hcC).1
      rw [show d y x = z from hz_yx] at htri
      exact le_antisymm (htri.trans (max_le (hS_le c hc) le_rfl)) (hz_le_cy c hcC)
    have hR_eq : ∀ c ∈ R, d c y = d c x := fun c hc ↦ by
      obtain ⟨hcC, hzx⟩ := Finset.mem_filter.mp hc
      have htri := IsUltraTriple.ultrametric (d := d)
        (hne_c c hcC).2 (Ne.symm hxy) (hne_c c hcC).1
      rw [show d y x = z from hz_yx, max_eq_left hzx.le] at htri
      exact le_antisymm htri (hle c hcC)
    let lSx := ((C \ R).val.map fun c ↦ d c x).sort (· ≤ ·)
    let lR := (R.val.map fun c ↦ d c x).sort (· ≤ ·)
    have hlx : (C.val.map fun c ↦ d c x).sort (· ≤ ·) = lSx ++ lR :=
      sort_eq_append_of_filter_le hRC (fun c ↦ d c x) z hS_le hR_ge
    have hly : (C.val.map fun c ↦ d c y).sort (· ≤ ·) = List.replicate (C \ R).card z ++ lR := by
      have h1 := sort_eq_append_of_filter_le hRC (fun c ↦ d c y) z
        (fun c hc ↦ (hS_eq c hc).le) (fun c hc ↦ hz_le_cy c (hRC hc))
      have h2 : ((C \ R).val.map fun c ↦ d c y).sort (· ≤ ·) = List.replicate (C \ R).card z :=
        sort_const_eq_replicate (C \ R) (fun c ↦ d c y) z hS_eq
      have hm : R.val.map (fun c ↦ d c y) = R.val.map (fun c ↦ d c x) :=
        Multiset.map_congr rfl fun c hc ↦ hR_eq c (Finset.mem_def.mpr hc)
      rw [h1, h2, show (R.val.map fun c ↦ d c y).sort (· ≤ ·) = lR by simp [lR, hm]]
    have hlSx_len : lSx.length = (C \ R).card := by
      rw [Multiset.length_sort, Multiset.card_map, ← Finset.card_def]
    have hlSx_mem : ∀ u ∈ lSx, u ≤ z := fun u hu ↦ by
      rw [Multiset.mem_sort, Multiset.mem_map] at hu
      obtain ⟨c, hc, rfl⟩ := hu; exact hS_le c hc
    have hlSx_pair : lSx.Pairwise (· ≤ ·) := Multiset.pairwise_sort _ _
    rw [badPadicDist_def, badPadicDist_def, sortedSumDist_eq_sum_of_sort hlx,
      sortedSumDist_eq_sum_of_sort hly, sum_badWeights, sum_badWeights]
    cases hS : lSx with
    | nil =>
      have hcard : (C \ R).card = 0 := by rw [← hlSx_len, hS, List.length_nil]
      simp [hcard]
    | cons d₀ lS' =>
      cases lS' with
      | nil =>
        have hcard : (C \ R).card = 1 := by rw [← hlSx_len, hS, List.length_singleton]
        have hd₀ : d₀ ≤ z := hlSx_mem d₀ (by rw [hS]; exact List.mem_cons_self)
        rw [hcard]
        cases lR with | nil => simp; linarith | cons d₁ _ => simp; linarith
      | cons d₁ lS'' =>
        have hcard : 2 ≤ (C \ R).card := by rw [← hlSx_len, hS]; simp [List.length_cons]
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hcard
        rw [hk, List.replicate_succ, List.replicate_succ]
        have hd₀ : d₀ ≤ z := hlSx_mem d₀ (by rw [hS]; exact List.mem_cons_self)
        have hd₁ : d₁ ≤ z :=
          hlSx_mem d₁ (by rw [hS]; exact List.mem_cons_of_mem _ List.mem_cons_self)
        have hd₀₁ : d₀ ≤ d₁ := by
          rw [hS, List.pairwise_cons] at hlSx_pair; exact hlSx_pair.1 d₁ List.mem_cons_self
        simp only [List.cons_append]; linarith

private lemma sortedSumDist_singleton (d : ℤ → ℤ → ℝ) (f : ℕ → ℝ → ℝ) (a x : ℤ) :
    sortedSumDist d f ({a} : Finset ℤ) x = f 1 (d a x) := by
  have hs : (({a} : Finset ℤ).val.map fun c ↦ d c x).sort (· ≤ ·) = [d a x] := by
    have hperm : List.Perm ((({a} : Finset ℤ).val.map fun c ↦ d c x).sort (· ≤ ·)) [d a x] := by
      rw [← Multiset.coe_eq_coe, Multiset.sort_eq]; simp
    exact hperm.eq_of_pairwise' (Multiset.pairwise_sort _ _) (List.pairwise_singleton _ _)
  rw [sortedSumDist_eq_sum_of_sort hs]; simp

private lemma sortedSumDist_pair_eq (d : ℤ → ℤ → ℝ) (f : ℕ → ℝ → ℝ) {a b x : ℤ}
    (hab : a ≠ b) {v : ℝ} (ha : d a x = v) (hb : d b x = v) :
    sortedSumDist d f ({a, b} : Finset ℤ) x = f 1 v + f 2 v := by
  have hs : (({a, b} : Finset ℤ).val.map fun c ↦ d c x).sort (· ≤ ·) = [v, v] := by
    have ha_not : a ∉ ({b} : Finset ℤ) := Finset.notMem_singleton.mpr hab
    have hval : ({a, b} : Finset ℤ).val = a ::ₘ b ::ₘ 0 := by
      rw [Finset.insert_val_of_notMem ha_not, Finset.singleton_val]; rfl
    have hperm : List.Perm ((({a, b} : Finset ℤ).val.map fun c ↦ d c x).sort (· ≤ ·)) [v, v] := by
      rw [← Multiset.coe_eq_coe, Multiset.sort_eq, hval, Multiset.map_cons, Multiset.map_cons,
        Multiset.map_zero, ha, hb]; rfl
    exact hperm.eq_of_pairwise' (Multiset.pairwise_sort _ _) (by simp)
  rw [sortedSumDist_eq_sum_of_sort hs]
  dsimp only [List.length_cons, List.length_nil]
  rw [Fin.sum_univ_two]; simp

/-- For any prime `p`, no sequence of monotone functions `f` matches `badPadicDist p` even on
nonempty sets `C` with `x ∉ C`. -/
theorem not_exists_monotone_sortedSumDist_eq_badPadicDist {p : ℕ} (hp : p.Prime) :
    ¬ ∃ f : ℕ → ℝ → ℝ, (∀ n, 1 ≤ n → Monotone (f n)) ∧
      ∀ ⦃C : Finset ℤ⦄ ⦃x : ℤ⦄, C.Nonempty → x ∉ C →
        badPadicDist p C x = sortedSumDist (padicNegDist p) f C x := by
  rintro ⟨f, hfmono, hmatch⟩
  have hm1 : ¬ (p : ℤ) ∣ (1 : ℤ) := by
    simpa using not_dvd_const_add_mul_prime Nat.zero_lt_one hp.one_lt 0
  have hmp : ¬ (p : ℤ) ∣ (1 + (p : ℤ)) := by
    simpa using not_dvd_const_add_mul_prime Nat.zero_lt_one hp.one_lt 1
  have hp_gt1 : 1 < (p : ℤ) := Int.ofNat_lt.mpr hp.one_lt
  have hdp : padicNegDist p (p : ℤ) 0 = -1 := by
    rw [padicNegDist_def, sub_zero, show (p : ℤ) = 1 * (p : ℤ) ^ 1 by ring,
      padicValInt_mul_pow_eq hp hm1 1]; norm_num
  have hd1 : padicNegDist p 1 0 = 0 := by
    rw [padicNegDist_def, sub_zero, show (1 : ℤ) = 1 * (p : ℤ) ^ 0 by ring,
      padicValInt_mul_pow_eq hp hm1 0]; norm_num
  have hdpp : padicNegDist p ((1 + (p : ℤ)) * p) 0 = -1 := by
    rw [padicNegDist_def, sub_zero, show (1 + (p : ℤ)) * p = (1 + (p : ℤ)) * (p : ℤ) ^ 1 by ring,
      padicValInt_mul_pow_eq hp hmp 1]; norm_num
  have hd1p : padicNegDist p (1 + (p : ℤ)) 0 = 0 := by
    rw [padicNegDist_def, sub_zero, show 1 + (p : ℤ) = (1 + (p : ℤ)) * (p : ℤ) ^ 0 by ring,
      padicValInt_mul_pow_eq hp hmp 0]; norm_num
  have h_s1 := hmatch (C := {(p : ℤ)}) (x := 0) ⟨p, Finset.mem_singleton_self _⟩
    (by simp only [Finset.mem_singleton]; omega)
  have h_s0 := hmatch (C := {1}) (x := 0) ⟨1, Finset.mem_singleton_self _⟩ (by simp)
  have hne_p : (p : ℤ) ≠ (1 + (p : ℤ)) * p := by nlinarith
  have h_p2 := hmatch (C := {(p : ℤ), (1 + (p : ℤ)) * p}) (x := 0)
    ⟨p, Finset.mem_insert_self _ _⟩
    (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨by omega, by nlinarith⟩)
  have hne_1 : (1 : ℤ) ≠ 1 + (p : ℤ) := by omega
  have h_p0 := hmatch (C := {1, 1 + (p : ℤ)}) (x := 0) ⟨1, Finset.mem_insert_self _ _⟩
    (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨by omega, by omega⟩)
  rw [badPadicDist_def, sortedSumDist_singleton, sortedSumDist_singleton, hdp] at h_s1
  rw [badPadicDist_def, sortedSumDist_singleton, sortedSumDist_singleton, hd1] at h_s0
  rw [badPadicDist_def, sortedSumDist_pair_eq _ _ hne_p hdp hdpp,
    sortedSumDist_pair_eq _ _ hne_p hdp hdpp] at h_p2
  rw [badPadicDist_def, sortedSumDist_pair_eq _ _ hne_1 hd1 hd1p,
    sortedSumDist_pair_eq _ _ hne_1 hd1 hd1p] at h_p0
  have hf1m : f 1 (-1) = -2 := by simp [badWeights_def] at h_s1; linarith
  have hf10 : f 1 0 = 0 := by simp [badWeights_def] at h_s0; linarith
  have hf2m : f 2 (-1) = 1 := by simp [badWeights_def] at h_p2; linarith
  have hf20 : f 2 0 = 0 := by simp [badWeights_def] at h_p0; linarith
  linarith [hfmono 2 (by decide) (by norm_num : (-1 : ℝ) ≤ 0)]

/-- Counterexample at `p = 3` (`2 < 3`): `badPadicDist 3` satisfies literal Property `(S)`,
empty-vanishing, and multiset-dependence, yet admits no monotone `sortedSumDist` representation
even on nonempty sets. -/
theorem not_lemma4_literal_p3 :
    Nat.Prime 3 ∧ 2 < 3 ∧
      IsPropertyS (padicNegDist 3) (badPadicDist 3) ∧
      (∀ x : ℤ, badPadicDist 3 ∅ x = 0) ∧
      (∀ ⦃C₁ C₂ : Finset ℤ⦄ ⦃x₁ x₂ : ℤ⦄, C₁.Nonempty → C₂.Nonempty →
        x₁ ∉ C₁ → x₂ ∉ C₂ →
        C₁.val.map (fun c ↦ padicNegDist 3 c x₁) =
          C₂.val.map (fun c ↦ padicNegDist 3 c x₂) →
        badPadicDist 3 C₁ x₁ = badPadicDist 3 C₂ x₂) ∧
      ¬ ∃ f : ℕ → ℝ → ℝ, (∀ n, 1 ≤ n → Monotone (f n)) ∧
        ∀ ⦃C : Finset ℤ⦄ ⦃x : ℤ⦄, C.Nonempty → x ∉ C →
          badPadicDist 3 C x = sortedSumDist (padicNegDist 3) f C x := by
  have hp3 : Nat.Prime 3 := by decide
  have hfact : Fact (Nat.Prime 3) := ⟨hp3⟩
  exact ⟨hp3, by decide, isPropertyS_badPadicDist 3, badPadicDist_empty 3,
    fun _ _ _ _ _ _ _ _ h ↦ badPadicDist_depends_on_multiset 3 h,
    not_exists_monotone_sortedSumDist_eq_badPadicDist hp3⟩

/-- Constant distance `1`, witnessing that `hempty : ∀ x, dist ∅ x = 0` is essential for
extending `sortedSumDist` representation to `C = ∅`. -/
def constOneDist : Finset ℤ → ℤ → ℝ := fun _ _ ↦ 1

/-- Definitional unfolding of `UltraTriple.constOneDist`. -/
theorem constOneDist_def (C : Finset ℤ) (x : ℤ) : constOneDist C x = 1 := rfl

/-- `constOneDist` satisfies Strong Property `(S)` for every `p : ℕ`. -/
theorem isStrongPropertyS_constOneDist (p : ℕ) :
    IsStrongPropertyS (padicNegDist p) constOneDist where
  swap_eq _ _ _ _ _ := by simp [constOneDist_def]
  mono_pair _ _ _ _ _ := by simp [constOneDist_def]

/-- `constOneDist` depends trivially on the distance multiset. -/
theorem constOneDist_depends_on_multiset (p : ℕ) :
    ∀ ⦃C₁ C₂ : Finset ℤ⦄ ⦃x₁ x₂ : ℤ⦄,
      C₁.val.map (fun c ↦ padicNegDist p c x₁) =
        C₂.val.map (fun c ↦ padicNegDist p c x₂) →
      constOneDist C₁ x₁ = constOneDist C₂ x₂ :=
  fun _ _ _ _ _ ↦ rfl

/-- `constOneDist` cannot match `sortedSumDist (padicNegDist p) f` at `C = ∅` for any `f`. -/
theorem not_exists_sortedSumDist_eq_constOneDist (p : ℕ) :
    ¬ ∃ f : ℕ → ℝ → ℝ,
      ∀ ⦃C : Finset ℤ⦄ ⦃x : ℤ⦄, x ∉ C →
        constOneDist C x = sortedSumDist (padicNegDist p) f C x := by
  rintro ⟨f, hf⟩
  have h0 := hf (C := ∅) (x := 0) (Finset.notMem_empty 0)
  rw [constOneDist_def, sortedSumDist_empty] at h0
  norm_num at h0

/-- Counterexample on `finThreeUltraDist` refuting the reversed inequality
`removedDist d 0 B u ≤ removedDist d 0 (A.erase u) u` when `A.card = B.card + 1`. -/
theorem not_printed_lemma_greedoid_ineq_fin3 :
    let A : Finset (Fin 3) := {0, 1}
    let B : Finset (Fin 3) := {2}
    A.card = B.card + 1 ∧
      ¬ ∃ u ∈ A \ B,
        removedDist finThreeUltraDist 0 B u ≤
          removedDist finThreeUltraDist 0 (A.erase u) u := by
  refine ⟨by decide, ?_⟩
  rintro ⟨u, hu, hle⟩
  have h01 : finThreeUltraDist 0 1 = -1 := finThreeUltraDist_zero_one
  have h10 : finThreeUltraDist 1 0 = -1 := rfl
  have h20 : finThreeUltraDist 2 0 = 0 := rfl
  have h21 : finThreeUltraDist 2 1 = 0 := rfl
  rcases (by fin_cases u <;> simp : u = 0 ∨ u = 1 ∨ u = 2) with rfl | rfl | rfl
  · rw [show ({0, 1} : Finset (Fin 3)).erase 0 = {1} by decide, removedDist_zero,
      removedDist_zero, Finset.sum_singleton, Finset.sum_singleton, h20, h10] at hle
    norm_num at hle
  · rw [show ({0, 1} : Finset (Fin 3)).erase 1 = {0} by decide, removedDist_zero,
      removedDist_zero, Finset.sum_singleton, Finset.sum_singleton, h21, h01] at hle
    norm_num at hle
  · exact absurd hu (by decide)

private lemma list_drop_one_sum_eq (l : List ℝ) :
    (l.drop 1).sum = ∑ i : Fin l.length, if i.1 + 1 ≤ 1 then 0 else l[i] := by
  cases l with
  | nil => simp
  | cons a l' =>
    dsimp only [List.length_cons]
    rw [List.drop_succ_cons, List.drop_zero, Fin.sum_univ_succ]
    have hsum :
        (∑ i : Fin l'.length,
          if (i.succ : Fin (l'.length + 1)).1 + 1 ≤ 1 then 0 else (a :: l')[i.succ]) =
          l'.sum := by
      rw [← Fin.sum_univ_getElem l']
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hgt : ¬ (i.1 + 2 ≤ 1) := by omega
      simp [hgt]
    rw [hsum]
    simp

/-- Joint non-vacuity witness at `p = 3` (`2 < 3`) and `r = 1`: `removedDist (padicNegDist 3) 1`
satisfies all hypotheses of `exists_monotone_sortedSumDist_eq`, and
`f n t := if n ≤ 1 then 0 else t` explicitly witnesses its conclusion across all `C` and `x`. -/
theorem witness_padicConverse_removedDist_three :
    let f : ℕ → ℝ → ℝ := fun n t ↦ if n ≤ 1 then 0 else t
    Nat.Prime 3 ∧ 2 < 3 ∧
      IsStrongPropertyS (padicNegDist 3) (removedDist (padicNegDist 3) 1) ∧
      (∀ x : ℤ, removedDist (padicNegDist 3) 1 ∅ x = 0) ∧
      (∀ ⦃C₁ C₂ : Finset ℤ⦄ ⦃x₁ x₂ : ℤ⦄, C₁.Nonempty → C₂.Nonempty →
        x₁ ∉ C₁ → x₂ ∉ C₂ →
        C₁.val.map (fun c ↦ padicNegDist 3 c x₁) =
          C₂.val.map (fun c ↦ padicNegDist 3 c x₂) →
        removedDist (padicNegDist 3) 1 C₁ x₁ = removedDist (padicNegDist 3) 1 C₂ x₂) ∧
      (∀ n, 1 ≤ n → Monotone (f n)) ∧
      (∀ (C : Finset ℤ) (x : ℤ),
        removedDist (padicNegDist 3) 1 C x = sortedSumDist (padicNegDist 3) f C x) := by
  let f : ℕ → ℝ → ℝ := fun n t ↦ if n ≤ 1 then 0 else t
  have hp3 : Nat.Prime 3 := by decide
  have hfact : Fact (Nat.Prime 3) := ⟨hp3⟩
  have hUT : IsUltraTriple ℤ (padicNegDist 3) := isUltraTriple_padicNegDist 3
  refine ⟨hp3, by decide, IsStrongPropertyS.removedDist 1, fun x ↦ removedDist_empty _ 1 x,
    fun _ _ _ _ _ _ _ _ h ↦ ?_, fun n _ s t hst ↦ ?_, fun C x ↦ ?_⟩
  · rw [removedDist_eq_sum_drop_sort, removedDist_eq_sum_drop_sort, h]
  · dsimp only [f]
    split_ifs with h1
    · exact le_rfl
    · exact hst
  · let l := (C.val.map fun c ↦ padicNegDist 3 c x).sort (· ≤ ·)
    rw [removedDist_eq_sum_drop_sort, sortedSumDist_eq_sum_of_sort (rfl : _ = l)]
    exact list_drop_one_sum_eq l

end CounterexamplesAndWitness

end Papers.arxiv_2309_10104.UltraTriple
