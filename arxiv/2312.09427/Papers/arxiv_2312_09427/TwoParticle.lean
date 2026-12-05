module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuhan Jiang, "The doubly asymmetric simple
   exclusion process, the colored Boolean process, and the restricted random growth model",
   arXiv:2312.09427 (arXiv:2312.09427v1), https://arxiv.org/abs/2312.09427v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2312_09427.Lumping
public import Papers.arxiv_2312_09427.Matchings

import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Prime.Lemmas

/-!
# Boundary Cases and Exact Stationary Distribution of $\mathrm{DASEP}(n, 2, 2)$

This module formalizes the boundary specializations $p = 1$ and $q = 1$ and the complete
explicit stationary polynomial vector for the two-particle two-species process
$\mathrm{DASEP}(n, 2, 2)$ for all $n \ge 3$ from `dasep.tex`
(`arXiv:2312.09427v1`), proved under standard Lean axioms.

## Main declarations (in `Papers.arxiv_2312_09427`)

* Boundary cases: `dasepStationaryPoly_p_one`, `card_dasepState_p_one`,
  `isStationaryMeasure_uniform_p_one`, `isProbDist_uniform_p_one`, `stationary_eq_uniform_p_one`,
  `dasepStationaryPoly_q_one`.
* Cyclic gaps, diagrams, and pattern states: `cycGap`, `rectDiagram11`, `rectDiagram22`,
  `patternOneZeroTwo`, `patternTwoZeroOne`, `twoParticleOddPoly`, `twoParticleEvenPoly`.
* Main two-particle theorem: `dasepStationaryPoly_twoParticle_odd`,
  `dasepStationaryPoly_twoParticle_even`, plus explicit row and pattern specializations.

## Source correspondence

`dasep.tex` (`arXiv:2312.09427v1`):
* Section 1 (`dasep.tex:114`) & Section 4 (`dasep.tex:530–531`): `dasepStationaryPoly_p_one`,
  `isStationaryMeasure_uniform_p_one`, `stationary_eq_uniform_p_one`, `dasepStationaryPoly_q_one`.
* Section 4, Theorem 4.1 (, `dasep.tex:535–599`):
  `twoParticleOddPoly`, `twoParticleEvenPoly`, `dasepStationaryPoly_twoParticle_odd`,
  `dasepStationaryPoly_twoParticle_even`, and all row/pattern specializations.

## Formalization Notes

In the proof of Theorem 4.1 (`dasep.tex:570`), equation `(4.3)` writes $q_1^+ + q_1^-$ instead of
$q_0^+ + q_0^-$ for downgrades into adjacent $(1, 1)$ configurations (both sums equal $2 u x$,
and at $n = 3$ only $q_0^\pm$ exist); the theorem statement and all remaining balance equations
are exact.
-/

public section

open scoped BigOperators Matrix
open Finset ProbabilityTheory

namespace Papers.arxiv_2312_09427

/-! ### 1. Boundary cases `p = 1` and `q = 1` -/

section BoundaryCases

private lemma dasepOffDiag_eq (R : Type*) [CommRing R] [Algebra ℚ R] (u t : R) (n p q : ℕ)
    (μ ν : DASEPState n p q) :
    dasepOffDiag R u t n p q μ ν = stepScale R n *
      ((∑ r : Fin n, if ν = swapBondDASEP r μ ∧ μ.1 r ≠ μ.1 (cycNext r) then
          if μ.1 (cycNext r) < μ.1 r then t else 1 else 0) +
        (∑ r : Fin n, if ∃ (hpos : 0 < μ.1 r) (hle : μ.1 r ≤ p - 1),
            ν = upgradeSiteDASEP r μ hpos hle then u else 0) +
        (∑ r : Fin n,
          if ∃ (hge : 2 ≤ μ.1 r), ν = downgradeSiteDASEP r μ hge then 1 else 0)) := rfl

private lemma swapAdj_eq {n : ℕ} (r : Fin n) : swapAdj r = Equiv.swap r (cycNext r) := rfl

private lemma eq_one_of_isUnit_of_eval_pos {c : MvPolynomial (Fin 2) ℤ} (hu : IsUnit c)
    (hpos : 0 < MvPolynomial.eval dasepBasePt (c.map (algebraMap ℤ ℝ))) : c = 1 := by
  obtain ⟨u, hu', rfl⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp hu
  rcases Int.isUnit_iff.mp hu' with rfl | rfl
  · rfl
  · simp only [map_neg, map_one] at hpos; linarith

/-- For $p = 1$ (single-species PASEP on a ring), every component of the primitive stationary
polynomial vector of $\mathrm{DASEP}(n, 1, q)$ equals $1$. -/
theorem dasepStationaryPoly_p_one {n q : ℕ} (hqn : q < n) (μ : DASEPState n 1 q) :
    dasepStationaryPoly (le_refl 1) hqn μ = 1 := by
  let μ₀ := (trivialBinaryWord n q hqn.le).toDASEPState (le_refl 1)
  have hconst (ν : DASEPState n 1 q) :
      dasepStationaryPoly (le_refl 1) hqn ν = dasepStationaryPoly (le_refl 1) hqn μ₀ := by
    have hν : ν = (dasepToWord ν).toDASEPState (le_refl 1) := by
      ext i; have := ν.2.1 i; simp only [BinaryWord.toDASEPState_val, dasepToWord_val]
      split_ifs <;> omega
    exact hν ▸ dasepStationaryPoly_toDASEPState_eq (le_refl 1) hqn (dasepToWord ν) _
  exact (hconst μ).trans <| eq_one_of_isUnit_of_eval_pos
    ((dasepStationaryPoly_spec (le_refl 1) hqn).2.1 _ fun ν ↦ hconst ν ▸ dvd_refl _)
    ((dasepStationaryPoly_spec (le_refl 1) hqn).2.2 μ₀)

/-- Number of states of $\mathrm{DASEP}(n, 1, q)$ equals $\binom{n}{q}$. -/
theorem card_dasepState_p_one (n q : ℕ) : Fintype.card (DASEPState n 1 q) = Nat.choose n q := by
  rw [Fintype.card_congr (Equiv.refl _ : DASEPState n 1 q ≃ BinaryWord n q), card_binaryWord]

private lemma dasepMatrix_p_one_eq (R : Type*) [CommRing R] [Algebra ℚ R] (u₁ u₂ t : R)
    (n q : ℕ) : dasepMatrix R u₁ t n 1 q = dasepMatrix R u₂ t n 1 q := by
  have hoff (μ ν : DASEPState n 1 q) :
      dasepOffDiag R u₁ t n 1 q μ ν = dasepOffDiag R u₂ t n 1 q μ ν := by
    have hz (u : R) : (∑ r : Fin n, if ∃ (hp : 0 < μ.1 r) (hl : μ.1 r ≤ 1 - 1),
        ν = upgradeSiteDASEP r μ hp hl then u else 0) = 0 :=
      sum_eq_zero fun r _ ↦ ite_eq_right_iff.mpr fun ⟨hp, hl, _⟩ ↦ False.elim (by omega)
    rw [dasepOffDiag_eq, dasepOffDiag_eq, hz u₁, hz u₂]
  ext μ ν; by_cases h : μ = ν
  · subst h; simp only [dasepMatrix_apply_self, sum_congr rfl fun ν' _ ↦ hoff μ ν']
  · rw [dasepMatrix_apply_ne R h, dasepMatrix_apply_ne R h, hoff]

/-- The uniform probability distribution on `DASEPState n 1 q` is stationary for
`dasepMatrix ℝ u t n 1 q` for all $q < n$ and $u, t \in \mathbb{R}$. -/
theorem isStationaryMeasure_uniform_p_one (u t : ℝ) {n q : ℕ} (hqn : q < n) :
    IsStationaryMeasure (dasepMatrix ℝ u t n 1 q)
      (fun _ : DASEPState n 1 q ↦ (Fintype.card (DASEPState n 1 q) : ℝ)⁻¹) := by
  have h1 := dasepStationaryPoly_isStationaryMeasure_eval (le_refl 1) hqn u t
  simp_rw [dasepStationaryPoly_p_one hqn, map_one] at h1
  rw [isStationaryMeasure_iff] at h1 ⊢; funext ν
  have hν := congrFun h1 ν; simp only [Matrix.vecMul, dotProduct, one_mul] at hν ⊢
  simp_rw [← mul_sum, hν, mul_one]

/-- The uniform measure on `DASEPState n 1 q` is a probability distribution when $q < n$. -/
theorem isProbDist_uniform_p_one {n q : ℕ} (hqn : q < n) :
    IsProbDist (fun _ : DASEPState n 1 q ↦ (Fintype.card (DASEPState n 1 q) : ℝ)⁻¹) := by
  rw [isProbDist_def]; have := nonempty_dasepState (le_refl 1) hqn.le
  exact ⟨fun _ ↦ by positivity, by
    rw [sum_const, card_univ, nsmul_eq_mul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]⟩

/-- Uniqueness of the uniform stationary distribution for $\mathrm{DASEP}(n, 1, q)$ when
$q < n$ and $0 < t \le 1$. -/
theorem stationary_eq_uniform_p_one (u : ℝ) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) {n q : ℕ}
    (hqn : q < n) {π : DASEPState n 1 q → ℝ}
    (hstat : IsStationaryMeasure (dasepMatrix ℝ u t n 1 q) π) (hprob : IsProbDist π)
    (μ : DASEPState n 1 q) : π μ = (Nat.choose n q : ℝ)⁻¹ := by
  have := nonempty_dasepState (le_refl 1) hqn.le
  let unif : DASEPState n 1 q → ℝ := fun _ ↦ (Fintype.card (DASEPState n 1 q) : ℝ)⁻¹
  have hIrr := isIrreducible_dasepMatrix zero_lt_one le_rfl ht0 ht1 (le_refl 1) hqn
  have hstat1 : IsStationaryMeasure (dasepMatrix ℝ 1 t n 1 q) π :=
    dasepMatrix_p_one_eq ℝ u 1 t n q ▸ hstat
  have hne : unif ≠ 0 := fun h ↦
    inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (congrFun h (Classical.arbitrary _))
  obtain ⟨_, c, hc⟩ := hIrr.exists_smul_eq_of_isStationaryMeasure
    (isStationaryMeasure_uniform_p_one 1 t hqn) (fun _ ↦ by positivity) hne hstat1
  have hc_eq : c = 1 := by
    have hs := congrArg (fun f : DASEPState n 1 q → ℝ ↦ ∑ x, f x) hc
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum,
      (isProbDist_def _).mp (isProbDist_uniform_p_one hqn) |>.2, mul_one,
      (isProbDist_def _).mp hprob |>.2] at hs; exact hs.symm
  simpa only [Pi.smul_apply, smul_eq_mul, hc_eq, one_mul, unif, card_dasepState_p_one] using
    congrFun hc μ

private lemma alignedPermSet_q_one {n p : ℕ} (μ : DASEPState n p 1) :
    alignedPermSet n p 1 (dasepToWord μ) (dasepToPartition μ) = {μ} := by
  ext ν; rw [mem_alignedPermSet_iff, mem_singleton]
  refine ⟨fun ⟨hwν, hlamν⟩ ↦ ?_, fun h ↦ by subst h; exact ⟨rfl, rfl⟩⟩
  obtain ⟨r₀, hr₀⟩ := Finset.card_eq_one.mp μ.2.2
  have hzero (x : DASEPState n p 1) (hx : dasepToWord x = dasepToWord μ) (k : Fin n)
      (hk : k ≠ r₀) : x.1 k = 0 := (dasepToWord_eq_zero_iff x k).mp <| by
    have h0 : ¬ 0 < μ.1 k := fun hp ↦ hk <| by
      have hm : k ∈ univ.filter fun j : Fin n ↦ 0 < μ.1 j := mem_filter.mpr ⟨mem_univ k, hp⟩
      rwa [hr₀, mem_singleton] at hm
    rw [hx, dasepToWord_val, ite_eq_right_iff.mpr fun h ↦ absurd h h0]
  have hsum_eq (x : DASEPState n p 1) (hx : dasepToWord x = dasepToWord μ) :
      ∑ k : Fin n, x.1 k = x.1 r₀ := by
    rw [← add_sum_erase univ x.1 (mem_univ r₀),
      sum_eq_zero fun k hk ↦ hzero x hx k (ne_of_mem_erase hk), add_zero]
  have hcard := congrArg (fun d : RectDiagram p 1 ↦ d.1.card) hlamν
  rw [card_dasepToPartition, card_dasepToPartition, hsum_eq ν hwν, hsum_eq μ rfl] at hcard
  ext k; by_cases hk : k = r₀; exacts [hk ▸ hcard, by rw [hzero ν hwν k hk, hzero μ rfl k hk]]

/-- For $q = 1$ (single-particle DASEP), the primitive stationary polynomial of
$\mu \in \Gamma_n^{p, 1}$ is the pure monomial $u^{|\mu| - 1}$, independent of $t$. -/
theorem dasepStationaryPoly_q_one {n p : ℕ} (hp : 1 ≤ p) (hn : 1 < n) (μ : DASEPState n p 1) :
    dasepStationaryPoly hp hn μ = dasepUℤ ^ ((∑ k : Fin n, μ.1 k) - 1) := by
  have hsum := sum_alignedPermSet_dasepStationaryPoly hp hn (dasepToWord μ) (dasepToPartition μ)
  rw [alignedPermSet_q_one μ, sum_singleton, card_singleton, Nat.cast_one, mul_one,
    card_dasepToPartition μ] at hsum
  have hdvd (ν : DASEPState n p 1) :
      dasepStationaryPoly hp hn ((trivialBinaryWord n 1 hn.le).toDASEPState hp) ∣
        dasepStationaryPoly hp hn ν := by
    have hν := sum_alignedPermSet_dasepStationaryPoly hp hn (dasepToWord ν) (dasepToPartition ν)
    rw [alignedPermSet_q_one ν, sum_singleton, card_singleton, Nat.cast_one, mul_one,
      dasepStationaryPoly_toDASEPState_eq hp hn _ (trivialBinaryWord n 1 hn.le)] at hν
    exact ⟨dasepUℤ ^ ((dasepToPartition ν).1.card - 1), by rw [hν, mul_comm]⟩
  rw [hsum, dasepStationaryPoly_toDASEPState_eq hp hn _ (trivialBinaryWord n 1 hn.le),
    eq_one_of_isUnit_of_eval_pos ((dasepStationaryPoly_spec hp hn).2.1 _ hdvd)
      ((dasepStationaryPoly_spec hp hn).2.2 _), mul_one]

end BoundaryCases

/-! ### 2. Cyclic gaps, two-particle diagrams, patterns, and candidate polynomials -/

section TwoParticleDefs

/-- Number of empty sites clockwise from `r` to `s` on the $n$-site cycle `Fin n`:
`((s - r : Fin n) : ℕ) - 1`. -/
def cycGap {n : ℕ} (r s : Fin n) : ℕ := ((s - r : Fin n) : ℕ) - 1

lemma cycGap_def {n : ℕ} (r s : Fin n) : cycGap r s = ((s - r : Fin n) : ℕ) - 1 := by rw [cycGap]

private lemma val_fin_sub {n : ℕ} (a b : Fin n) :
    (a - b : Fin n).val = if b.val ≤ a.val then a.val - b.val else n + a.val - b.val := by
  split_ifs with h <;> [exact Fin.sub_val_of_le (Fin.le_def.mpr h);
    exact Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr (by omega))]

private lemma val_cycNext_if {n : ℕ} (r : Fin n) :
    (cycNext r : ℕ) = if r.1 + 1 < n then r.1 + 1 else 0 := by
  rw [val_cycNext]; have := r.isLt; split_ifs with h <;>
    [exact Nat.mod_eq_of_lt h; rw [show r.1 + 1 = n by omega, Nat.mod_self]]

private lemma val_cycPrev_if {n : ℕ} (hn : 2 ≤ n) (r : Fin n) :
    (cycPrev r : ℕ) = if r.1 = 0 then n - 1 else r.1 - 1 := by
  change (r.1 + (n - 1)) % n = _; have := r.isLt; split_ifs with h <;>
    [rw [h, zero_add, Nat.mod_eq_of_lt (by omega)];
      rw [show r.1 + (n - 1) = (r.1 - 1) + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]]

/-- For distinct sites `r ≠ s` on `Fin n` ($n \ge 2$), `cycGap r s + cycGap s r = n - 2`. -/
theorem cycGap_add_cycGap {n : ℕ} {r s : Fin n} (hne : r ≠ s) :
    cycGap r s + cycGap s r = n - 2 := by
  have := Fin.val_ne_of_ne hne; have := r.isLt; have := s.isLt
  rw [cycGap_def, cycGap_def, val_fin_sub, val_fin_sub]; split_ifs <;> omega

@[simp, grind =]
theorem cycGap_cycNext_self {n : ℕ} (_hn : 2 ≤ n) (r : Fin n) : cycGap r (cycNext r) = 0 := by
  have := r.isLt; rw [cycGap_def, val_fin_sub, val_cycNext_if]; split_ifs <;> omega

theorem cycGap_cycNext_left {n : ℕ} (_hn : 2 ≤ n) {r s : Fin n} (hrs : r ≠ s)
    (hnext : cycNext r ≠ s) :
    cycGap (cycNext r) s = cycGap r s - 1 ∧ cycGap s (cycNext r) = cycGap s r + 1 := by
  have h1 := Fin.val_ne_of_ne hrs; have h2 := Fin.val_ne_of_ne hnext
  have := r.isLt; have := s.isLt; simp only [cycGap_def, val_fin_sub]
  rw [val_cycNext_if] at h2 ⊢; split_ifs at h2 ⊢ <;> omega

theorem cycGap_cycPrev_left {n : ℕ} (hn : 2 ≤ n) {r s : Fin n} (hrs : r ≠ s)
    (hprev : cycPrev r ≠ s) :
    cycGap (cycPrev r) s = cycGap r s + 1 ∧ cycGap s (cycPrev r) = cycGap s r - 1 := by
  have h1 := Fin.val_ne_of_ne hrs; have h2 := Fin.val_ne_of_ne hprev
  have := r.isLt; have := s.isLt; simp only [cycGap_def, val_fin_sub]
  rw [val_cycPrev_if hn] at h2 ⊢; split_ifs at h2 ⊢ <;> omega

theorem cycGap_cycNext_right {n : ℕ} (hn : 2 ≤ n) {r s : Fin n} (hrs : r ≠ s)
    (hnext : cycNext s ≠ r) :
    cycGap r (cycNext s) = cycGap r s + 1 ∧ cycGap (cycNext s) r = cycGap s r - 1 :=
  (cycGap_cycNext_left hn hrs.symm hnext).symm

theorem cycGap_cycPrev_right {n : ℕ} (hn : 2 ≤ n) {r s : Fin n} (hrs : r ≠ s)
    (hprev : cycPrev s ≠ r) :
    cycGap r (cycPrev s) = cycGap r s - 1 ∧ cycGap (cycPrev s) r = cycGap s r + 1 :=
  (cycGap_cycPrev_left hn hrs.symm hprev).symm

private lemma one_le_cycGap_of_cycNext_ne {n : ℕ} {r s : Fin n} (hrs : r ≠ s)
    (hnext : cycNext r ≠ s) : 1 ≤ cycGap r s := by
  have h1 := Fin.val_ne_of_ne hrs; have h2 := Fin.val_ne_of_ne hnext; have := r.isLt
  have := s.isLt; rw [cycGap_def, val_fin_sub]; rw [val_cycNext_if] at h2
  split_ifs at h2 ⊢ <;> omega

/-- The trivial $2$-row Young diagram $(1, 1) \in \chi^{2, 2}$. -/
def rectDiagram11 : RectDiagram 2 2 := trivialRectDiagram 2 2 (by decide)

/-- The full $2 \times 2$ rectangular Young diagram $(2, 2) \in \chi^{2, 2}$. -/
def rectDiagram22 : RectDiagram 2 2 :=
  (RectDiagram.equivAntitoneTuple 2 2).symm
    ⟨![2, 2], Fin.antitone_iff_succ_le.mpr (by decide), by decide⟩

lemma rectDiagram11_def :
    rectDiagram11 = trivialRectDiagram 2 2 (by decide) := by rw [rectDiagram11]

lemma rectDiagram22_def :
    rectDiagram22 = (RectDiagram.equivAntitoneTuple 2 2).symm
      ⟨![2, 2], Fin.antitone_iff_succ_le.mpr (by decide), by decide⟩ := by rw [rectDiagram22]

private def twoParticlePattern (n a m v₁ v₂ : ℕ) (hv₁ : 0 < v₁ ∧ v₁ ≤ 2)
    (hv₂ : 0 < v₂ ∧ v₂ ≤ 2) (ham : a + m + 2 ≤ n) : DASEPState n 2 2 :=
  ⟨fun i ↦ if (i : ℕ) = a then v₁ else if (i : ℕ) = a + m + 1 then v₂ else 0,
    ⟨fun i ↦ by dsimp only; split_ifs <;> omega, by
      let r₁ : Fin n := ⟨a, by omega⟩; let r₂ : Fin n := ⟨a + m + 1, by omega⟩
      have hflt : (univ.filter fun i : Fin n ↦
          0 < if (i : ℕ) = a then v₁ else if (i : ℕ) = a + m + 1 then v₂ else 0) = {r₁, r₂} := by
        ext i; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Fin.ext_iff]
        dsimp [r₁, r₂]; split_ifs <;> omega
      rw [hflt, card_pair (Fin.val_ne_iff.mp (by dsimp [r₁, r₂]; omega))]⟩⟩

private lemma twoParticlePattern_spec (n a m v₁ v₂ : ℕ) (hv₁ : 0 < v₁ ∧ v₁ ≤ 2)
    (hv₂ : 0 < v₂ ∧ v₂ ≤ 2) (ham : a + m + 2 ≤ n) :
    let r₁ : Fin n := ⟨a, by omega⟩; let r₂ : Fin n := ⟨a + m + 1, by omega⟩
    r₁ ≠ r₂ ∧ (twoParticlePattern n a m v₁ v₂ hv₁ hv₂ ham).1 r₁ = v₁ ∧
      (twoParticlePattern n a m v₁ v₂ hv₁ hv₂ ham).1 r₂ = v₂ ∧ cycGap r₁ r₂ = m := by
  dsimp only; refine ⟨Fin.val_ne_iff.mp (by dsimp; omega), by simp [twoParticlePattern],
    by simp only [twoParticlePattern]; split_ifs <;> omega, ?_⟩
  rw [cycGap_def, val_fin_sub, ite_eq_left_iff.mpr fun h ↦ absurd (by dsimp; omega) h]
  dsimp; omega

/-- Canonical pattern state $0^a 1 0^m 2 0^{n - a - m - 2} \in \Gamma_n^{2, 2}$ with species
$1$ at index $a$ and species $2$ at index $a + m + 1$. -/
def patternOneZeroTwo (n a m : ℕ) (ham : a + m + 2 ≤ n) : DASEPState n 2 2 :=
  twoParticlePattern n a m 1 2 (by decide) (by decide) ham

/-- Canonical pattern state $0^a 2 0^m 1 0^{n - a - m - 2} \in \Gamma_n^{2, 2}$ with species
$2$ at index $a$ and species $1$ at index $a + m + 1$. -/
def patternTwoZeroOne (n a m : ℕ) (ham : a + m + 2 ≤ n) : DASEPState n 2 2 :=
  twoParticlePattern n a m 2 1 (by decide) (by decide) ham

lemma patternOneZeroTwo_val (n a m : ℕ) (ham : a + m + 2 ≤ n) (i : Fin n) :
    (patternOneZeroTwo n a m ham).1 i =
      if (i : ℕ) = a then 1 else if (i : ℕ) = a + m + 1 then 2 else 0 := by
  rw [patternOneZeroTwo, twoParticlePattern]

lemma patternTwoZeroOne_val (n a m : ℕ) (ham : a + m + 2 ≤ n) (i : Fin n) :
    (patternTwoZeroOne n a m ham).1 i =
      if (i : ℕ) = a then 2 else if (i : ℕ) = a + m + 1 then 1 else 0 := by
  rw [patternTwoZeroOne, twoParticlePattern]

lemma patternOneZeroTwo_spec (n a m : ℕ) (ham : a + m + 2 ≤ n) :
    let r₁ : Fin n := ⟨a, by omega⟩; let r₂ : Fin n := ⟨a + m + 1, by omega⟩
    r₁ ≠ r₂ ∧ (patternOneZeroTwo n a m ham).1 r₁ = 1 ∧
      (patternOneZeroTwo n a m ham).1 r₂ = 2 ∧ cycGap r₁ r₂ = m :=
  twoParticlePattern_spec n a m 1 2 (by decide) (by decide) ham

lemma patternTwoZeroOne_spec (n a m : ℕ) (ham : a + m + 2 ≤ n) :
    let r₂ : Fin n := ⟨a, by omega⟩; let r₁ : Fin n := ⟨a + m + 1, by omega⟩
    r₁ ≠ r₂ ∧ (patternTwoZeroOne n a m ham).1 r₁ = 1 ∧
      (patternTwoZeroOne n a m ham).1 r₂ = 2 ∧ cycGap r₂ r₁ = m :=
  let ⟨h0, h1, h2, h3⟩ := twoParticlePattern_spec n a m 2 1 (by decide) (by decide) ham
  ⟨h0.symm, h2, h1, h3⟩

/-- Candidate primitive stationary polynomial formula on $\mathrm{DASEP}(2k + 1, 2, 2)$. -/
noncomputable def twoParticleOddPoly (k : ℕ) (μ : DASEPState (2 * k + 1) 2 2) :
    MvPolynomial (Fin 2) ℤ :=
  if ∀ i, μ.1 i ≤ 1 then dasepSeqA k
  else if h : ∃ r₁ r₂ : Fin (2 * k + 1), r₁ ≠ r₂ ∧ μ.1 r₁ = 1 ∧ μ.1 r₂ = 2 then
    if cycGap h.choose h.choose_spec.choose < k then
      dasepUℤ * dasepSeqA k +
        dasepUℤ * (dasepTℤ - 1) * (dasepTℤ + 1) ^ cycGap h.choose h.choose_spec.choose *
          dasepSeqA (k - cycGap h.choose h.choose_spec.choose - 1)
    else
      dasepUℤ * dasepSeqA k -
        dasepUℤ * (dasepTℤ - 1) * (dasepTℤ + 1) ^ cycGap h.choose_spec.choose h.choose *
          dasepSeqA (k - cycGap h.choose_spec.choose h.choose - 1)
  else dasepUℤ ^ 2 * dasepSeqA k

/-- Candidate primitive stationary polynomial formula on $\mathrm{DASEP}(2k + 2, 2, 2)$. -/
noncomputable def twoParticleEvenPoly (k : ℕ) (μ : DASEPState (2 * k + 2) 2 2) :
    MvPolynomial (Fin 2) ℤ :=
  if ∀ i, μ.1 i ≤ 1 then dasepSeqB k
  else if h : ∃ r₁ r₂ : Fin (2 * k + 2), r₁ ≠ r₂ ∧ μ.1 r₁ = 1 ∧ μ.1 r₂ = 2 then
    if cycGap h.choose h.choose_spec.choose ≤ k then
      dasepUℤ * dasepSeqB k +
        dasepUℤ * (dasepTℤ - 1) * (dasepTℤ + 1) ^ cycGap h.choose h.choose_spec.choose *
          dasepSeqBInt ((k : ℤ) - (cycGap h.choose h.choose_spec.choose : ℤ) - 1)
    else
      dasepUℤ * dasepSeqB k -
        dasepUℤ * (dasepTℤ - 1) * (dasepTℤ + 1) ^ cycGap h.choose_spec.choose h.choose *
          dasepSeqBInt ((k : ℤ) - (cycGap h.choose_spec.choose h.choose : ℤ) - 1)
  else dasepUℤ ^ 2 * dasepSeqB k

end TwoParticleDefs

/-! ### 3. Exact stationary polynomial for $\mathrm{DASEP}(n, 2, 2)$ ($n \ge 3$) -/

section TwoParticleMain

private lemma dasepState_22_support {n : ℕ} (μ : DASEPState n 2 2) :
    ∃ a b : Fin n, a ≠ b ∧ (∀ i, 0 < μ.1 i ↔ i = a ∨ i = b) :=
  let ⟨a, b, hab, hset⟩ := Finset.card_eq_two.mp μ.2.2
  ⟨a, b, hab, fun i ↦ by
    simpa only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton] using
      Finset.ext_iff.mp hset i⟩

private lemma dasepState_22_one_two_unique {n : ℕ} {μ : DASEPState n 2 2} {r₁ r₂ r₁' r₂' : Fin n}
    (h12 : r₁ ≠ r₂ ∧ μ.1 r₁ = 1 ∧ μ.1 r₂ = 2)
    (h12' : r₁' ≠ r₂' ∧ μ.1 r₁' = 1 ∧ μ.1 r₂' = 2) : r₁' = r₁ ∧ r₂' = r₂ := by
  have hsub : ({r₁, r₂} : Finset (Fin n)) ⊆ univ.filter fun i : Fin n ↦ 0 < μ.1 i := by
    intro i hi; simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl <;> exact mem_filter.mpr ⟨mem_univ _, by omega⟩
  have heq := eq_of_subset_of_card_le hsub (by rw [card_pair h12.1, μ.2.2])
  have hr1' : r₁' ∈ ({r₁, r₂} : Finset (Fin n)) := heq ▸ mem_filter.mpr ⟨mem_univ _, by omega⟩
  have hr2' : r₂' ∈ ({r₁, r₂} : Finset (Fin n)) := heq ▸ mem_filter.mpr ⟨mem_univ _, by omega⟩
  simp only [mem_insert, mem_singleton] at hr1' hr2'
  rcases hr1' with rfl | rfl <;> rcases hr2' with rfl | rfl <;> omega

lemma mem_partPermSet_11_iff {n : ℕ} {μ : DASEPState n 2 2} :
    μ ∈ partPermSet n 2 2 rectDiagram11 ↔ ∀ i, μ.1 i ≤ 1 := by
  rw [mem_partPermSet_iff_card_filter]; refine ⟨fun h i ↦ ?_, fun h i _ ↦ ?_⟩
  · by_contra! hgt; have h2 := h 2 (by decide)
    rw [rectDiagram11_def, partMult_trivialRectDiagram] at h2
    simp only [OfNat.ofNat_ne_one, ↓reduceIte, card_eq_zero, filter_eq_empty_iff] at h2
    have := μ.2.1 i; exact h2 (mem_univ i) (by omega)
  · rw [rectDiagram11_def, partMult_trivialRectDiagram]; split_ifs with hi1
    · subst hi1; rw [show (univ.filter fun k : Fin n ↦ μ.1 k = 1) =
        univ.filter fun k ↦ 0 < μ.1 k from by ext k; have := h k; simp; omega, μ.2.2]
    · rw [card_eq_zero, filter_eq_empty_iff]; intro k _ hk; have := h k; omega

lemma mem_partPermSet_22_iff {n : ℕ} {μ : DASEPState n 2 2} :
    μ ∈ partPermSet n 2 2 rectDiagram22 ↔ ∀ i, μ.1 i = 0 ∨ μ.1 i = 2 := by
  have hrow (r : Fin 2) : rectDiagram22.1.rowLen r = 2 := by
    rw [rectDiagram22_def, ← RectDiagram.equivAntitoneTuple_apply 2 2]
    simp only [Equiv.apply_symm_apply]; fin_cases r <;> rfl
  have hpm (i : ℕ) : partMult rectDiagram22.1 i = if i = 2 then 2 else 0 := by
    rw [partMult_eq_card_filter]; split_ifs with hi2
    · subst hi2; simp [hrow]
    · rw [card_eq_zero, filter_eq_empty_iff]; exact fun r _ ↦ by rw [hrow r]; exact Ne.symm hi2
  rw [mem_partPermSet_iff_card_filter]; refine ⟨fun h i ↦ ?_, fun h i _ ↦ ?_⟩
  · by_cases h0 : μ.1 i = 0; · exact Or.inl h0
    right; by_contra hne2; have h1 := h 1 (by decide); rw [hpm 1] at h1
    simp only [OfNat.one_ne_ofNat, ↓reduceIte, card_eq_zero, filter_eq_empty_iff] at h1
    have := μ.2.1 i; exact h1 (mem_univ i) (by omega)
  · rw [hpm i]; split_ifs with hi2
    · subst hi2; rw [show (univ.filter fun k : Fin n ↦ μ.1 k = 2) =
        univ.filter fun k ↦ 0 < μ.1 k from by ext k; rcases h k with hk | hk <;> simp [hk], μ.2.2]
    · rw [card_eq_zero, filter_eq_empty_iff]; intro k _ hk; rcases h k with h0 | h2 <;> omega

lemma twoParticleOddPoly_of_one_one {k : ℕ} {μ : DASEPState (2 * k + 1) 2 2}
    (h : ∀ i, μ.1 i ≤ 1) : twoParticleOddPoly k μ = dasepSeqA k := by
  rw [twoParticleOddPoly, ite_eq_left_iff.mpr fun hn ↦ absurd h hn]

lemma twoParticleOddPoly_of_one_two {k : ℕ} {μ : DASEPState (2 * k + 1) 2 2}
    {r₁ r₂ : Fin (2 * k + 1)} (hne : r₁ ≠ r₂) (h1 : μ.1 r₁ = 1) (h2 : μ.1 r₂ = 2) :
    twoParticleOddPoly k μ =
      if cycGap r₁ r₂ < k then
        dasepUℤ * dasepSeqA k +
          dasepUℤ * (dasepTℤ - 1) * (dasepTℤ + 1) ^ cycGap r₁ r₂ *
            dasepSeqA (k - cycGap r₁ r₂ - 1)
      else
        dasepUℤ * dasepSeqA k -
          dasepUℤ * (dasepTℤ - 1) * (dasepTℤ + 1) ^ cycGap r₂ r₁ *
            dasepSeqA (k - cycGap r₂ r₁ - 1) := by
  have hex : ∃ a b : Fin (2 * k + 1), a ≠ b ∧ μ.1 a = 1 ∧ μ.1 b = 2 := ⟨r₁, r₂, hne, h1, h2⟩
  rw [twoParticleOddPoly, ite_eq_right_iff.mpr fun h ↦ by have := h r₂; omega]
  simp only [hex, ↓reduceDIte]
  obtain ⟨hc1, hc2⟩ := dasepState_22_one_two_unique hex.choose_spec.choose_spec ⟨hne, h1, h2⟩
  rw [hc1, hc2]

lemma twoParticleOddPoly_of_one_two_lt {k : ℕ} {μ : DASEPState (2 * k + 1) 2 2}
    {r₁ r₂ : Fin (2 * k + 1)} (hne : r₁ ≠ r₂) (h1 : μ.1 r₁ = 1) (h2 : μ.1 r₂ = 2)
    (hlt : cycGap r₁ r₂ < k) :
    twoParticleOddPoly k μ =
      dasepUℤ * dasepSeqA k +
        dasepUℤ * (dasepTℤ - 1) * (dasepTℤ + 1) ^ cycGap r₁ r₂ *
          dasepSeqA (k - cycGap r₁ r₂ - 1) := by
  rw [twoParticleOddPoly_of_one_two hne h1 h2, ite_eq_left_iff.mpr fun hn ↦ absurd hlt hn]

lemma twoParticleOddPoly_of_two_one_lt {k : ℕ} {μ : DASEPState (2 * k + 1) 2 2}
    {r₁ r₂ : Fin (2 * k + 1)} (hne : r₁ ≠ r₂) (h1 : μ.1 r₁ = 1) (h2 : μ.1 r₂ = 2)
    (hlt : cycGap r₂ r₁ < k) :
    twoParticleOddPoly k μ =
      dasepUℤ * dasepSeqA k -
        dasepUℤ * (dasepTℤ - 1) * (dasepTℤ + 1) ^ cycGap r₂ r₁ *
          dasepSeqA (k - cycGap r₂ r₁ - 1) := by
  have := cycGap_add_cycGap hne
  rw [twoParticleOddPoly_of_one_two hne h1 h2, ite_eq_right_iff.mpr (by omega)]

lemma twoParticleOddPoly_of_two_two {k : ℕ} {μ : DASEPState (2 * k + 1) 2 2}
    (h : ∀ i, μ.1 i = 0 ∨ μ.1 i = 2) : twoParticleOddPoly k μ = dasepUℤ ^ 2 * dasepSeqA k := by
  obtain ⟨a, _, _, ha⟩ := dasepState_22_support μ
  have ha2 : μ.1 a = 2 := by have := (ha a).mpr (Or.inl rfl); rcases h a with h0 | h2 <;> omega
  rw [twoParticleOddPoly, ite_eq_right_iff.mpr fun hl ↦ by have := hl a; omega,
    dite_eq_right_iff.mpr fun ⟨r₁, _, _, hr1, _⟩ ↦ by rcases h r₁ with h0 | h2 <;> omega]

lemma twoParticleEvenPoly_of_one_one {k : ℕ} {μ : DASEPState (2 * k + 2) 2 2}
    (h : ∀ i, μ.1 i ≤ 1) : twoParticleEvenPoly k μ = dasepSeqB k := by
  rw [twoParticleEvenPoly, ite_eq_left_iff.mpr fun hn ↦ absurd h hn]

lemma twoParticleEvenPoly_of_one_two {k : ℕ} {μ : DASEPState (2 * k + 2) 2 2}
    {r₁ r₂ : Fin (2 * k + 2)} (hne : r₁ ≠ r₂) (h1 : μ.1 r₁ = 1) (h2 : μ.1 r₂ = 2) :
    twoParticleEvenPoly k μ =
      if cycGap r₁ r₂ ≤ k then
        dasepUℤ * dasepSeqB k +
          dasepUℤ * (dasepTℤ - 1) * (dasepTℤ + 1) ^ cycGap r₁ r₂ *
            dasepSeqBInt ((k : ℤ) - (cycGap r₁ r₂ : ℤ) - 1)
      else
        dasepUℤ * dasepSeqB k -
          dasepUℤ * (dasepTℤ - 1) * (dasepTℤ + 1) ^ cycGap r₂ r₁ *
            dasepSeqBInt ((k : ℤ) - (cycGap r₂ r₁ : ℤ) - 1) := by
  have hex : ∃ a b : Fin (2 * k + 2), a ≠ b ∧ μ.1 a = 1 ∧ μ.1 b = 2 := ⟨r₁, r₂, hne, h1, h2⟩
  rw [twoParticleEvenPoly, ite_eq_right_iff.mpr fun h ↦ by have := h r₂; omega]
  simp only [hex, ↓reduceDIte]
  obtain ⟨hc1, hc2⟩ := dasepState_22_one_two_unique hex.choose_spec.choose_spec ⟨hne, h1, h2⟩
  rw [hc1, hc2]

lemma twoParticleEvenPoly_of_one_two_le {k : ℕ} {μ : DASEPState (2 * k + 2) 2 2}
    {r₁ r₂ : Fin (2 * k + 2)} (hne : r₁ ≠ r₂) (h1 : μ.1 r₁ = 1) (h2 : μ.1 r₂ = 2)
    (hle : cycGap r₁ r₂ ≤ k) :
    twoParticleEvenPoly k μ =
      dasepUℤ * dasepSeqB k +
        dasepUℤ * (dasepTℤ - 1) * (dasepTℤ + 1) ^ cycGap r₁ r₂ *
          dasepSeqBInt ((k : ℤ) - (cycGap r₁ r₂ : ℤ) - 1) := by
  rw [twoParticleEvenPoly_of_one_two hne h1 h2, ite_eq_left_iff.mpr fun hn ↦ absurd hle hn]

lemma twoParticleEvenPoly_of_two_one_le {k : ℕ} {μ : DASEPState (2 * k + 2) 2 2}
    {r₁ r₂ : Fin (2 * k + 2)} (hne : r₁ ≠ r₂) (h1 : μ.1 r₁ = 1) (h2 : μ.1 r₂ = 2)
    (hle : cycGap r₂ r₁ ≤ k) :
    twoParticleEvenPoly k μ =
      dasepUℤ * dasepSeqB k -
        dasepUℤ * (dasepTℤ - 1) * (dasepTℤ + 1) ^ cycGap r₂ r₁ *
          dasepSeqBInt ((k : ℤ) - (cycGap r₂ r₁ : ℤ) - 1) := by
  have := cycGap_add_cycGap hne; rw [twoParticleEvenPoly_of_one_two hne h1 h2]
  rcases lt_or_eq_of_le hle with hlt | heq
  · rw [ite_eq_right_iff.mpr (by omega)]
  · have h12 : cycGap r₁ r₂ = k := by omega
    rw [ite_eq_left_iff.mpr (by omega), h12, heq]; simp

lemma twoParticleEvenPoly_of_two_two {k : ℕ} {μ : DASEPState (2 * k + 2) 2 2}
    (h : ∀ i, μ.1 i = 0 ∨ μ.1 i = 2) : twoParticleEvenPoly k μ = dasepUℤ ^ 2 * dasepSeqB k := by
  obtain ⟨a, _, _, ha⟩ := dasepState_22_support μ
  have ha2 : μ.1 a = 2 := by have := (ha a).mpr (Or.inl rfl); rcases h a with h0 | h2 <;> omega
  rw [twoParticleEvenPoly, ite_eq_right_iff.mpr fun hl ↦ by have := hl a; omega,
    dite_eq_right_iff.mpr fun ⟨r₁, _, _, hr1, _⟩ ↦ by rcases h r₁ with h0 | h2 <;> omega]

/-! #### 3a. Shared Markov balance engine for `DASEP(n, 2, 2)` -/

private lemma swapBondDASEP_involutive {n p q : ℕ} (r : Fin n) (μ : DASEPState n p q) :
    swapBondDASEP r (swapBondDASEP r μ) = μ := by
  ext i; simp [swapBondDASEP_val, swapAdj_eq]

private lemma upgradeSiteDASEP_eq_iff {n : ℕ} {μ ν : DASEPState n 2 2} {r : Fin n} :
    (∃ (hp : 0 < μ.1 r) (hl : μ.1 r ≤ 2 - 1), ν = upgradeSiteDASEP r μ hp hl) ↔
      (∃ h2 : ν.1 r = 2, μ = downgradeSiteDASEP r ν (by omega)) := by
  refine ⟨fun ⟨hp, hl, hEq⟩ ↦ ?_, fun ⟨h2, hEq⟩ ↦ ?_⟩
  · have hval := congrArg (fun x : DASEPState n 2 2 ↦ x.1) hEq
    have hr2 : ν.1 r = 2 := by
      have := congrFun hval r; simp only [upgradeSiteDASEP_val, ↓reduceIte] at this; omega
    refine ⟨hr2, by ext i; have := congrFun hval i; by_cases hi : i = r <;> (
      simp only [upgradeSiteDASEP_val, downgradeSiteDASEP_val, hi, ↓reduceIte] at this ⊢; omega)⟩
  · rw [hEq]; refine ⟨by simp [h2], by simp [h2], by ext i; by_cases hi : i = r <;> simp [hi, h2]⟩

private lemma downgradeSiteDASEP_eq_iff {n : ℕ} {μ ν : DASEPState n 2 2} {r : Fin n} :
    (∃ hge : 2 ≤ μ.1 r, ν = downgradeSiteDASEP r μ hge) ↔
      (∃ h1 : ν.1 r = 1, μ = upgradeSiteDASEP r ν (by omega) (by omega)) := by
  refine ⟨fun ⟨hge, hEq⟩ ↦ ?_, fun ⟨h1, hEq⟩ ↦ ?_⟩
  · have hm2 := μ.2.1 r; have hval := congrArg (fun x : DASEPState n 2 2 ↦ x.1) hEq
    have hr1 : ν.1 r = 1 := by
      have := congrFun hval r; simp only [downgradeSiteDASEP_val, ↓reduceIte] at this; omega
    refine ⟨hr1, by ext i; have := congrFun hval i; by_cases hi : i = r <;> (
      simp only [downgradeSiteDASEP_val, upgradeSiteDASEP_val, hi, ↓reduceIte] at this ⊢; omega)⟩
  · rw [hEq]; refine ⟨by simp [h1], by ext i; by_cases hi : i = r <;> simp [hi, h1]⟩

private lemma sum_mul_ite_exists_eq {α R : Type*} [Fintype α] [DecidableEq α] [CommRing R]
    (P : Prop) [Decidable P] (x : P → α) (f : α → R) (c : R) :
    (∑ μ : α, f μ * (if ∃ h : P, μ = x h then c else 0)) =
      if h : P then f (x h) * c else 0 := by
  by_cases h : P
  · simp [h]
  · rw [dite_eq_right_iff.mpr fun hp ↦ absurd hp h]
    exact sum_eq_zero fun _ _ ↦ by rw [ite_eq_right_iff.mpr fun ⟨hp, _⟩ ↦ absurd hp h, mul_zero]

private lemma sum_ite_exists_eq_ite {α R : Type*} [Fintype α] [DecidableEq α] [CommRing R]
    (P : Prop) [Decidable P] (x : P → α) (a c : R) :
    (∑ μ : α, a * (if ∃ h : P, μ = x h then c else 0)) = if P then a * c else 0 := by
  simpa only [dite_eq_ite] using sum_mul_ite_exists_eq P x (fun _ ↦ a) c

private lemma sum_site_balance_of_isStationary {n : ℕ}
    (π : DASEPState n 2 2 → MvPolynomial (Fin 2) ℤ)
    (hbal : ∀ ν : DASEPState n 2 2,
      (∑ r : Fin n,
        (if ν.1 r ≠ ν.1 (cycNext r) then
          (π (swapBondDASEP r ν) * (if ν.1 r < ν.1 (cycNext r) then dasepTℤ else 1) -
            π ν * (if ν.1 (cycNext r) < ν.1 r then dasepTℤ else 1)) else 0)) +
      (∑ r : Fin n,
        ((if h2 : ν.1 r = 2 then π (downgradeSiteDASEP r ν (by omega)) * dasepUℤ else 0) -
        (if ν.1 r = 1 then π ν * dasepUℤ else 0))) +
      (∑ r : Fin n,
        ((if h1 : ν.1 r = 1 then π (upgradeSiteDASEP r ν (by omega) (by omega)) else 0) -
        (if ν.1 r = 2 then π ν else 0))) = 0) :
    IsStationaryMeasure (dasepMatrixPoly n 2 2) (fun μ ↦ (π μ).map (algebraMap ℤ ℚ)) := by
  rw [dasepMatrixPoly_def, isStationaryMeasure_iff]; funext ν
  simp only [Matrix.vecMul, dotProduct]
  let πℚ : DASEPState n 2 2 → MvPolynomial (Fin 2) ℚ := fun μ ↦ (π μ).map (algebraMap ℤ ℚ)
  let P := dasepMatrix (MvPolynomial (Fin 2) ℚ) dasepUℚ dasepTℚ n 2 2
  suffices hzero : ∑ μ : DASEPState n 2 2, (πℚ μ * P μ ν - πℚ ν * P ν μ) = 0 by
    have hs : ∑ μ, πℚ μ * P μ ν - πℚ ν * ∑ μ, P ν μ = 0 := by
      simpa only [mul_sum, sum_sub_distrib] using hzero
    rwa [sum_dasepMatrix_row (MvPolynomial (Fin 2) ℚ) dasepUℚ dasepTℚ n 2 2 ν,
      mul_one, sub_eq_zero] at hs
  have hoff : ∑ μ : DASEPState n 2 2, (πℚ μ * P μ ν - πℚ ν * P ν μ) =
      ∑ μ : DASEPState n 2 2,
        (πℚ μ * dasepOffDiag (MvPolynomial (Fin 2) ℚ) dasepUℚ dasepTℚ n 2 2 μ ν -
          πℚ ν * dasepOffDiag (MvPolynomial (Fin 2) ℚ) dasepUℚ dasepTℚ n 2 2 ν μ) :=
    sum_congr rfl fun μ _ ↦ by
      by_cases hμν : μ = ν; · subst hμν; simp
      · simp only [P, dasepMatrix_apply_ne _ hμν, dasepMatrix_apply_ne _ (Ne.symm hμν)]
  rw [hoff]; simp_rw [dasepOffDiag_eq, mul_left_comm (πℚ _), ← mul_sub, ← mul_sum]
  refine mul_eq_zero_of_right _ ?_
  have hswap (r : Fin n) :
      (∑ μ : DASEPState n 2 2,
        (πℚ μ * (if ν = swapBondDASEP r μ ∧ μ.1 r ≠ μ.1 (cycNext r) then
            if μ.1 (cycNext r) < μ.1 r then dasepTℚ else 1 else 0) -
          πℚ ν * (if μ = swapBondDASEP r ν ∧ ν.1 r ≠ ν.1 (cycNext r) then
            if ν.1 (cycNext r) < ν.1 r then dasepTℚ else 1 else 0))) =
      if ν.1 r ≠ ν.1 (cycNext r) then
        (πℚ (swapBondDASEP r ν) * (if ν.1 r < ν.1 (cycNext r) then dasepTℚ else 1) -
          πℚ ν * (if ν.1 (cycNext r) < ν.1 r then dasepTℚ else 1)) else 0 := by
    rw [sum_sub_distrib, sum_eq_single (swapBondDASEP r ν), sum_eq_single (swapBondDASEP r ν)]
    · rw [swapBondDASEP_involutive,
        show (swapBondDASEP r ν).1 r = ν.1 (cycNext r) by simp [swapBondDASEP_val, swapAdj_eq],
        show (swapBondDASEP r ν).1 (cycNext r) = ν.1 r by simp [swapBondDASEP_val, swapAdj_eq]]
      by_cases hne : ν.1 r = ν.1 (cycNext r) <;> simp [hne, Ne.symm]
    · exact fun _ _ hμ ↦ by rw [ite_eq_right_iff.mpr fun ⟨hEq, _⟩ ↦ absurd hEq hμ, mul_zero]
    · simp
    · exact fun _ _ hμ ↦ by
        rw [ite_eq_right_iff.mpr fun ⟨hEq, _⟩ ↦ absurd (by rw [hEq, swapBondDASEP_involutive]) hμ,
          mul_zero]
    · simp
  have hup_dn (r : Fin n) :
      (∑ μ : DASEPState n 2 2,
        (πℚ μ * (if ∃ (hp : 0 < μ.1 r) (hl : μ.1 r ≤ 2 - 1),
            ν = upgradeSiteDASEP r μ hp hl then dasepUℚ else 0) -
          πℚ ν * (if ∃ (hp : 0 < ν.1 r) (hl : ν.1 r ≤ 2 - 1),
            μ = upgradeSiteDASEP r ν hp hl then dasepUℚ else 0))) =
      ((if h2 : ν.1 r = 2 then πℚ (downgradeSiteDASEP r ν (by omega)) * dasepUℚ else 0) -
        (if ν.1 r = 1 then πℚ ν * dasepUℚ else 0)) := by
    rw [sum_sub_distrib]; refine congrArg₂ (· - ·) ?_ ?_
    · simp_rw [upgradeSiteDASEP_eq_iff]; exact sum_mul_ite_exists_eq (ν.1 r = 2)
        (fun _ ↦ downgradeSiteDASEP r ν (by omega)) πℚ dasepUℚ
    · simp_rw [show ∀ μ : DASEPState n 2 2,
        (∃ (hp : 0 < ν.1 r) (hl : ν.1 r ≤ 2 - 1), μ = upgradeSiteDASEP r ν hp hl) ↔
          ∃ (_ : ν.1 r = 1), μ = upgradeSiteDASEP r ν (by omega) (by omega) from
        fun _ ↦ ⟨fun ⟨hp, hl, h⟩ ↦ ⟨by omega, h⟩, fun ⟨h1, h⟩ ↦ ⟨by omega, by omega, h⟩⟩]
      exact sum_ite_exists_eq_ite (ν.1 r = 1)
        (fun _ ↦ upgradeSiteDASEP r ν (by omega) (by omega)) (πℚ ν) dasepUℚ
  have hdn_up (r : Fin n) :
      (∑ μ : DASEPState n 2 2,
        (πℚ μ * (if ∃ (hge : 2 ≤ μ.1 r), ν = downgradeSiteDASEP r μ hge then 1 else 0) -
          πℚ ν * (if ∃ (hge : 2 ≤ ν.1 r),
              μ = downgradeSiteDASEP r ν hge then (1 : MvPolynomial (Fin 2) ℚ) else 0))) =
      ((if h1 : ν.1 r = 1 then πℚ (upgradeSiteDASEP r ν (by omega) (by omega)) else 0) -
        (if ν.1 r = 2 then πℚ ν else 0)) := by
    rw [sum_sub_distrib]; refine congrArg₂ (· - ·) ?_ ?_
    · simp_rw [downgradeSiteDASEP_eq_iff]; simpa only [mul_one] using sum_mul_ite_exists_eq
        (ν.1 r = 1) (fun _ ↦ upgradeSiteDASEP r ν (by omega) (by omega)) πℚ 1
    · simp_rw [show ∀ μ : DASEPState n 2 2,
        (∃ (hge : 2 ≤ ν.1 r), μ = downgradeSiteDASEP r ν hge) ↔
          ∃ (_ : ν.1 r = 2), μ = downgradeSiteDASEP r ν (by omega) from
        fun _ ↦ ⟨fun ⟨hge, h⟩ ↦ ⟨by have := ν.2.1 r; omega, h⟩, fun ⟨h2, h⟩ ↦ ⟨by omega, h⟩⟩]
      simpa only [mul_one] using sum_ite_exists_eq_ite (ν.1 r = 2)
        (fun _ ↦ downgradeSiteDASEP r ν (by omega)) (πℚ ν) 1
  simp_rw [show ∀ (μ : DASEPState n 2 2) (a₁ a₂ a₃ b₁ b₂ b₃ : MvPolynomial (Fin 2) ℚ),
    πℚ μ * (a₁ + a₂ + a₃) - πℚ ν * (b₁ + b₂ + b₃) =
      (πℚ μ * a₁ - πℚ ν * b₁) + (πℚ μ * a₂ - πℚ ν * b₂) + (πℚ μ * a₃ - πℚ ν * b₃) from
    fun _ _ _ _ _ _ _ ↦ by ring, sum_add_distrib, mul_sum, ← sum_sub_distrib]
  rw [sum_comm]; conv_lhs => lhs; rhs; rw [sum_comm]
  conv_lhs => rhs; rw [sum_comm]
  simp_rw [hswap, hup_dn, hdn_up]
  simpa only [map_add, map_sub, map_mul, map_sum, apply_ite (MvPolynomial.map (algebraMap ℤ ℚ)),
    apply_dite (MvPolynomial.map (algebraMap ℤ ℚ)), map_one, map_zero, map_dasepUℤ,
    map_dasepTℤ] using congrArg (MvPolynomial.map (algebraMap ℤ ℚ)) (hbal ν)

private lemma cycPrev_ne_self_of_three_le {n : ℕ} (hn : 3 ≤ n) (r : Fin n) : cycPrev r ≠ r := by
  intro h; have h1 := congrArg cycNext h; rw [cycNext_cycPrev] at h1
  exact cycNext_ne_self (by omega) r h1.symm

private lemma cycNext_cycNext_ne_self_of_three_le {n : ℕ} (_hn : 3 ≤ n) (r : Fin n) :
    cycNext (cycNext r) ≠ r := by
  intro h; have h1 := congrArg Fin.val h; rw [val_cycNext_if, val_cycNext_if] at h1
  have := r.isLt; split_ifs at h1 <;> omega

private lemma sum_two_sites_eq {n : ℕ} {a b : Fin n} (hab : a ≠ b)
    (f : Fin n → MvPolynomial (Fin 2) ℤ) (hf : ∀ r, r ≠ a → r ≠ b → f r = 0) :
    ∑ r : Fin n, f r = f a + f b := by
  rw [← sum_subset (subset_univ {a, b}) fun r _ hr ↦ by simp_all, sum_pair hab]

private lemma sum_three_sites_eq {n : ℕ} {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (f : Fin n → MvPolynomial (Fin 2) ℤ) (hf : ∀ r, r ≠ a → r ≠ b → r ≠ c → f r = 0) :
    ∑ r : Fin n, f r = f a + f b + f c := by
  rw [← sum_subset (subset_univ {a, b, c}) fun r _ hr ↦ by simp_all,
    sum_insert (by simp [hab, hac]), sum_pair hbc]; ring

private lemma sum_four_sites_eq {n : ℕ} {a b c d : Fin n}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (f : Fin n → MvPolynomial (Fin 2) ℤ) (hf : ∀ r, r ≠ a → r ≠ b → r ≠ c → r ≠ d → f r = 0) :
    ∑ r : Fin n, f r = f a + f b + f c + f d := by
  rw [← sum_subset (subset_univ {a, b, c, d}) fun r _ hr ↦ by simp_all,
    sum_insert (by simp [hab, hac, had]), sum_insert (by simp [hbc, hbd]), sum_pair hcd]; ring

private lemma swapBondDASEP_vals_of_two {n : ℕ} (μ : DASEPState n 2 2)
    {a b : Fin n} (hab : a ≠ b) (h0 : ∀ i, i ≠ a → i ≠ b → μ.1 i = 0) (r : Fin n) :
    let σ := Equiv.swap r (cycNext r)
    σ a ≠ σ b ∧ (swapBondDASEP r μ).1 (σ a) = μ.1 a ∧ (swapBondDASEP r μ).1 (σ b) = μ.1 b ∧
      ∀ i, i ≠ σ a → i ≠ σ b → (swapBondDASEP r μ).1 i = 0 :=
  ⟨(Equiv.swap r (cycNext r)).injective.ne hab,
    by rw [swapBondDASEP_val, swapAdj_eq]; exact congrArg μ.1 (Equiv.swap_apply_self _ _ a),
    by rw [swapBondDASEP_val, swapAdj_eq]; exact congrArg μ.1 (Equiv.swap_apply_self _ _ b),
    fun i hia hib ↦ by
      rw [swapBondDASEP_val, swapAdj_eq]
      exact h0 _ (fun h ↦ hia (by rw [← h, Equiv.swap_apply_self]))
        (fun h ↦ hib (by rw [← h, Equiv.swap_apply_self]))⟩

private lemma isStationaryMeasure_twoParticle_of_gapDelta {n : ℕ} (hn : 3 ≤ n)
    (x : MvPolynomial (Fin 2) ℤ) (δ : ℕ → ℕ → MvPolynomial (Fin 2) ℤ)
    (π : DASEPState n 2 2 → MvPolynomial (Fin 2) ℤ)
    (h11 : ∀ μ : DASEPState n 2 2, (∀ i, μ.1 i ≤ 1) → π μ = x)
    (h22 : ∀ μ : DASEPState n 2 2, (∀ i, μ.1 i = 0 ∨ μ.1 i = 2) → π μ = dasepUℤ ^ 2 * x)
    (h21 : ∀ (μ : DASEPState n 2 2) {r₁ r₂ : Fin n}, r₁ ≠ r₂ → μ.1 r₁ = 1 → μ.1 r₂ = 2 →
      π μ = dasepUℤ * x + δ (cycGap r₁ r₂) (cycGap r₂ r₁))
    (hanti : ∀ d₁ d₂, d₁ + d₂ = n - 2 → δ d₂ d₁ = -δ d₁ d₂)
    (hmid : ∀ d₁ d₂, 1 ≤ d₁ → 1 ≤ d₂ → d₁ + d₂ = n - 2 →
      (dasepUℤ + 2 * dasepTℤ + 3) * δ d₁ d₂ =
        (dasepTℤ + 1) * (δ (d₁ - 1) (d₂ + 1) + δ (d₁ + 1) (d₂ - 1)))
    (hbnd : (dasepUℤ + 2 * dasepTℤ + 3) * δ 0 (n - 2) =
      (dasepTℤ + 1) * δ 1 (n - 3) + dasepUℤ * (dasepTℤ - 1) * x) :
    IsStationaryMeasure (dasepMatrixPoly n 2 2) (fun μ ↦ (π μ).map (algebraMap ℤ ℚ)) := by
  refine sum_site_balance_of_isStationary π fun ν ↦ ?_
  obtain ⟨a, b, hab, hsupp⟩ := dasepState_22_support ν
  have h0 : ∀ i, i ≠ a → i ≠ b → ν.1 i = 0 := fun i hia hib ↦
    Nat.eq_zero_of_not_pos fun hp ↦ ((hsupp i).mp hp).elim hia hib
  have hpa := (hsupp a).mpr (Or.inl rfl); have hpb := (hsupp b).mpr (Or.inr rfl)
  have hba := ν.2.1 a; have hbb := ν.2.1 b
  have hconst_swap_sum (c : MvPolynomial (Fin 2) ℤ) (heqab : ν.1 a = ν.1 b)
      (hsw : ∀ r : Fin n, π (swapBondDASEP r ν) = c) (hνc : π ν = c) :
      (∑ r : Fin n, if ν.1 r ≠ ν.1 (cycNext r) then
        (π (swapBondDASEP r ν) * (if ν.1 r < ν.1 (cycNext r) then dasepTℤ else 1) -
          π ν * (if ν.1 (cycNext r) < ν.1 r then dasepTℤ else 1)) else 0) = 0 := by
    have ht (r : Fin n) :
        (if ν.1 r ≠ ν.1 (cycNext r) then
          (π (swapBondDASEP r ν) * (if ν.1 r < ν.1 (cycNext r) then dasepTℤ else 1) -
            π ν * (if ν.1 (cycNext r) < ν.1 r then dasepTℤ else 1)) else 0) =
        c * (dasepTℤ - 1) *
          ((if 0 < ν.1 (cycNext r) then 1 else 0) - (if 0 < ν.1 r then 1 else 0)) := by
      have hv (k : Fin n) : ν.1 k = 0 ∨ ν.1 k = ν.1 a :=
        if hka : k = a then Or.inr (hka ▸ rfl)
        else if hkb : k = b then Or.inr (hkb ▸ heqab.symm) else Or.inl (h0 k hka hkb)
      rw [hsw r, hνc]; rcases hv r with h1 | h1 <;> rcases hv (cycNext r) with h2 | h2 <;>
        simp [h1, h2, hpa, hpa.ne, hpa.ne'] <;> ring
    simp_rw [ht, ← mul_sum, sum_sub_distrib, Fintype.sum_equiv (cycPerm n) (fun r ↦
      if 0 < ν.1 (cycNext r) then (1 : MvPolynomial (Fin 2) ℤ) else 0)
      (fun r ↦ if 0 < ν.1 r then 1 else 0) fun _ ↦ rfl, sub_self, mul_zero]
  have h12_case (r₁ r₂ : Fin n) (hne : r₁ ≠ r₂) (hr1 : ν.1 r₁ = 1) (hr2 : ν.1 r₂ = 2)
      (hr0 : ∀ i, i ≠ r₁ → i ≠ r₂ → ν.1 i = 0) :
      (∑ r : Fin n, if ν.1 r ≠ ν.1 (cycNext r) then
        (π (swapBondDASEP r ν) * (if ν.1 r < ν.1 (cycNext r) then dasepTℤ else 1) -
          π ν * (if ν.1 (cycNext r) < ν.1 r then dasepTℤ else 1)) else 0) +
      (∑ r : Fin n,
        ((if h2 : ν.1 r = 2 then π (downgradeSiteDASEP r ν (by omega)) * dasepUℤ else 0) -
        (if ν.1 r = 1 then π ν * dasepUℤ else 0))) +
      (∑ r : Fin n,
        ((if h1 : ν.1 r = 1 then π (upgradeSiteDASEP r ν (by omega) (by omega)) else 0) -
        (if ν.1 r = 2 then π ν else 0))) = 0 := by
    let d₁ := cycGap r₁ r₂; let d₂ := cycGap r₂ r₁
    have hd_sum : d₁ + d₂ = n - 2 := cycGap_add_cycGap hne
    have hπν : π ν = dasepUℤ * x + δ d₁ d₂ := h21 ν hne hr1 hr2
    have hsp1 :
        (∑ r : Fin n,
          ((if h2 : ν.1 r = 2 then π (downgradeSiteDASEP r ν (by omega)) * dasepUℤ else 0) -
          (if ν.1 r = 1 then π ν * dasepUℤ else 0))) =
        x * dasepUℤ - (dasepUℤ * x + δ d₁ d₂) * dasepUℤ := by
      have hdn2 := h11 (downgradeSiteDASEP r₂ ν (by omega)) fun i ↦ if hi : i = r₂ then
        (by subst hi; simp [hr2]) else if hi1 : i = r₁ then (by subst hi1; simp [hi, hr1])
        else (by simp [hi, hr0 i hi1 hi])
      rw [sum_two_sites_eq hne _ fun r h1 h2 ↦ by simp [hr0 r h1 h2]]
      simp [hr1, hr2, hdn2, hπν]; ring
    have hsp2 :
        (∑ r : Fin n,
          ((if h1 : ν.1 r = 1 then π (upgradeSiteDASEP r ν (by omega) (by omega)) else 0) -
          (if ν.1 r = 2 then π ν else 0))) =
        dasepUℤ ^ 2 * x - (dasepUℤ * x + δ d₁ d₂) := by
      have hup1 := h22 (upgradeSiteDASEP r₁ ν (by omega) (by omega)) fun i ↦ if hi : i = r₁ then
        Or.inr (by subst hi; simp [hr1]) else if hi2 : i = r₂ then
        Or.inr (by subst hi2; simp [hi, hr2]) else Or.inl (by simp [hi, hr0 i hi hi2])
      rw [sum_two_sites_eq hne _ fun r h1 h2 ↦ by simp [hr0 r h1 h2]]
      simp [hr1, hr2, hup1, hπν]; ring
    let T (r : Fin n) : MvPolynomial (Fin 2) ℤ :=
      if ν.1 r ≠ ν.1 (cycNext r) then
        π (swapBondDASEP r ν) * (if ν.1 r < ν.1 (cycNext r) then dasepTℤ else 1) -
          π ν * (if ν.1 (cycNext r) < ν.1 r then dasepTℤ else 1) else 0
    have hsw_vanish : ∀ r : Fin n, r ≠ r₁ → r ≠ cycPrev r₁ → r ≠ r₂ → r ≠ cycPrev r₂ →
        T r = 0 := fun r h_1 h_p1 h_2 h_p2 ↦ by
      dsimp [T]; rw [hr0 r h_1 h_2, hr0 (cycNext r) (fun h ↦ h_p1 (by rw [← h, cycPrev_cycNext]))
        (fun h ↦ h_p2 (by rw [← h, cycPrev_cycNext]))]; simp
    have hsw_at (r : Fin n) : π (swapBondDASEP r ν) = dasepUℤ * x +
        δ (cycGap (Equiv.swap r (cycNext r) r₁) (Equiv.swap r (cycNext r) r₂))
          (cycGap (Equiv.swap r (cycNext r) r₂) (Equiv.swap r (cycNext r) r₁)) :=
      let ⟨hne', ha', hb', _⟩ := swapBondDASEP_vals_of_two ν hne hr0 r
      h21 _ hne' (ha'.trans hr1) (hb'.trans hr2)
    have hT_lt (r : Fin n) (hlt : ν.1 r < ν.1 (cycNext r)) {e1 e2 : ℕ}
        (he : π (swapBondDASEP r ν) = dasepUℤ * x + δ e1 e2) :
        T r = (dasepUℤ * x + δ e1 e2) * dasepTℤ - (dasepUℤ * x + δ d₁ d₂) := by
      dsimp [T]; rw [ite_eq_left_iff.mpr (by omega)]; simp [hlt, hlt.asymm, he, hπν]
    have hT_gt (r : Fin n) (hgt : ν.1 (cycNext r) < ν.1 r) {e1 e2 : ℕ}
        (he : π (swapBondDASEP r ν) = dasepUℤ * x + δ e1 e2) :
        T r = (dasepUℤ * x + δ e1 e2) - (dasepUℤ * x + δ d₁ d₂) * dasepTℤ := by
      dsimp [T]; rw [ite_eq_left_iff.mpr (by omega)]; simp [hgt, hgt.asymm, he, hπν]
    have hr1_ne_p1 := (cycPrev_ne_self_of_three_le hn r₁).symm
    have hr2_ne_p2 := (cycPrev_ne_self_of_three_le hn r₂).symm
    have hp1_ne_p2 : cycPrev r₁ ≠ cycPrev r₂ := fun h ↦ hne (cycNext_injective n (by
      rw [← cycNext_cycPrev r₁, h, cycNext_cycPrev r₂]))
    have hTr1_free (h : cycNext r₁ ≠ r₂) :
        T r₁ = (dasepUℤ * x + δ (d₁ - 1) (d₂ + 1)) - (dasepUℤ * x + δ d₁ d₂) * dasepTℤ :=
      hT_gt r₁ (by rw [hr1, hr0 _ (cycNext_ne_self (by omega) r₁) h]; decide) <| by
        have hs := hsw_at r₁; obtain ⟨g1, g2⟩ := cycGap_cycNext_left (by omega) hne h
        rwa [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hne.symm h.symm, g1, g2] at hs
    have hTp1_free (h : cycNext r₂ ≠ r₁) : T (cycPrev r₁) =
        (dasepUℤ * x + δ (d₁ + 1) (d₂ - 1)) * dasepTℤ - (dasepUℤ * x + δ d₁ d₂) := by
      have hp12 : r₂ ≠ cycPrev r₁ := fun h' ↦ h (by rw [h', cycNext_cycPrev])
      refine hT_lt _ (by rw [hr0 _ hr1_ne_p1.symm hp12.symm, cycNext_cycPrev, hr1]; decide) ?_
      have hs := hsw_at (cycPrev r₁)
      obtain ⟨g1, g2⟩ := cycGap_cycPrev_left (by omega) hne hp12.symm
      rwa [cycNext_cycPrev, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne hp12 hne.symm, g1, g2] at hs
    have hTr2_free (h : cycNext r₂ ≠ r₁) :
        T r₂ = (dasepUℤ * x + δ (d₁ + 1) (d₂ - 1)) - (dasepUℤ * x + δ d₁ d₂) * dasepTℤ :=
      hT_gt r₂ (by rw [hr2, hr0 _ h (cycNext_ne_self (by omega) r₂)]; decide) <| by
        have hs := hsw_at r₂; obtain ⟨g1, g2⟩ := cycGap_cycNext_right (by omega) hne h
        rwa [Equiv.swap_apply_of_ne_of_ne hne h.symm, Equiv.swap_apply_left, g1, g2] at hs
    have hTp2_free (h : cycNext r₁ ≠ r₂) : T (cycPrev r₂) =
        (dasepUℤ * x + δ (d₁ - 1) (d₂ + 1)) * dasepTℤ - (dasepUℤ * x + δ d₁ d₂) := by
      have hp21 : r₁ ≠ cycPrev r₂ := fun h' ↦ h (by rw [h', cycNext_cycPrev])
      refine hT_lt _ (by rw [hr0 _ hp21.symm hr2_ne_p2.symm, cycNext_cycPrev, hr2]; decide) ?_
      have hs := hsw_at (cycPrev r₂)
      obtain ⟨g1, g2⟩ := cycGap_cycPrev_right (by omega) hne hp21.symm
      rwa [cycNext_cycPrev, Equiv.swap_apply_of_ne_of_ne hp21 hne,
        Equiv.swap_apply_right, g1, g2] at hs
    change (∑ r : Fin n, T r) + _ + _ = 0
    by_cases h12_adj : cycNext r₁ = r₂
    · have hp2 : cycPrev r₂ = r₁ := by rw [← h12_adj, cycPrev_cycNext]
      have h21_ne : cycNext r₂ ≠ r₁ := h12_adj ▸ cycNext_cycNext_ne_self_of_three_le hn r₁
      have hr2_ne_p1 : r₂ ≠ cycPrev r₁ := fun h ↦ h21_ne (by rw [h, cycNext_cycPrev])
      have hd1_0 : d₁ = 0 := by dsimp [d₁]; rw [← h12_adj, cycGap_cycNext_self (by omega)]
      have hd2_eq : d₂ = n - 2 := by omega
      have hTr1 : T r₁ =
          (dasepUℤ * x + δ (n - 2) 0) * dasepTℤ - (dasepUℤ * x + δ 0 (n - 2)) := by
        have hs := hsw_at r₁; rw [Equiv.swap_apply_left, h12_adj, Equiv.swap_apply_right] at hs
        change π (swapBondDASEP r₁ ν) = dasepUℤ * x + δ d₂ d₁ at hs; rw [hd1_0, hd2_eq] at hs
        simpa only [hd1_0, hd2_eq] using hT_lt r₁ (by rw [h12_adj, hr1, hr2]; decide) hs
      rw [sum_three_sites_eq hr1_ne_p1 hne hr2_ne_p1.symm T fun r hA hB hC ↦
          hsw_vanish r hA hB hC (hp2 ▸ hA), hTr1, hTp1_free h21_ne, hTr2_free h21_ne, hsp1, hsp2,
        hd1_0, hd2_eq, zero_add, show n - 2 - 1 = n - 3 by omega, hanti 0 (n - 2) (by omega)]
      linear_combination -hbnd
    · by_cases h21_adj : cycNext r₂ = r₁
      · have hp1 : cycPrev r₁ = r₂ := by rw [← h21_adj, cycPrev_cycNext]
        have hr1_ne_p2 : r₁ ≠ cycPrev r₂ := fun h ↦ h12_adj (by rw [h, cycNext_cycPrev])
        have hd2_0 : d₂ = 0 := by dsimp [d₂]; rw [← h21_adj, cycGap_cycNext_self (by omega)]
        have hd1_eq : d₁ = n - 2 := by omega
        have hTr2 : T r₂ =
            (dasepUℤ * x + δ 0 (n - 2)) - (dasepUℤ * x + δ (n - 2) 0) * dasepTℤ := by
          have hs := hsw_at r₂; rw [h21_adj, Equiv.swap_apply_right, Equiv.swap_apply_left] at hs
          change π (swapBondDASEP r₂ ν) = dasepUℤ * x + δ d₂ d₁ at hs; rw [hd2_0, hd1_eq] at hs
          simpa only [hd2_0, hd1_eq] using hT_gt r₂ (by rw [h21_adj, hr1, hr2]; decide) hs
        rw [sum_three_sites_eq hr2_ne_p2 hne.symm hr1_ne_p2.symm T fun r hA hB hC ↦
            hsw_vanish r hC (hp1 ▸ hA) hA hB, hTr2, hTp2_free h12_adj, hTr1_free h12_adj, hsp1,
          hsp2, hd1_eq, hd2_0, zero_add, show n - 2 - 1 = n - 3 by omega,
          hanti 0 (n - 2) (by omega), hanti 1 (n - 3) (by omega)]; linear_combination hbnd
      · have hr1_ne_p2 : r₁ ≠ cycPrev r₂ := fun h ↦ h12_adj (by rw [h, cycNext_cycPrev])
        have hr2_ne_p1 : r₂ ≠ cycPrev r₁ := fun h ↦ h21_adj (by rw [h, cycNext_cycPrev])
        rw [sum_four_sites_eq hr1_ne_p1 hne hr1_ne_p2 hr2_ne_p1.symm hp1_ne_p2 hr2_ne_p2 T
            hsw_vanish, hTr1_free h12_adj, hTp1_free h21_adj, hTr2_free h21_adj,
          hTp2_free h12_adj, hsp1, hsp2]
        linear_combination -hmid d₁ d₂ (one_le_cycGap_of_cycNext_ne hne h12_adj)
          (one_le_cycGap_of_cycNext_ne hne.symm h21_adj) hd_sum
  rcases (by omega : ν.1 a = 1 ∨ ν.1 a = 2) with ha1 | ha2 <;>
    rcases (by omega : ν.1 b = 1 ∨ ν.1 b = 2) with hb1 | hb2
  · have hle1 : ∀ i, ν.1 i ≤ 1 := fun i ↦ if hia : i = a then (hia ▸ ha1).le
      else if hib : i = b then (hib ▸ hb1).le else (h0 i hia hib).le.trans (by decide)
    rw [hconst_swap_sum x (ha1.trans hb1.symm)
      (fun r ↦ h11 _ fun i ↦ by rw [swapBondDASEP_val]; exact hle1 _) (h11 ν hle1),
      zero_add, sum_two_sites_eq hab _ fun r h1 h2 ↦ by simp [h0 r h1 h2],
      sum_two_sites_eq hab _ fun r h1 h2 ↦ by simp [h0 r h1 h2]]
    simp [ha1, hb1, h11 ν hle1, h21 (upgradeSiteDASEP a ν (by omega) (by omega)) hab.symm
      (by simp [hab.symm, hb1]) (by simp [ha1]), h21 (upgradeSiteDASEP b ν (by omega) (by omega))
      hab (by simp [hab, ha1]) (by simp [hb1]), hanti _ _ (cycGap_add_cycGap hab)]; ring
  · exact h12_case a b hab ha1 hb2 h0
  · exact h12_case b a hab.symm hb1 ha2 fun i h1 h2 ↦ h0 i h2 h1
  · have h02 : ∀ i, ν.1 i = 0 ∨ ν.1 i = 2 := fun i ↦ if hia : i = a then Or.inr (hia ▸ ha2)
      else if hib : i = b then Or.inr (hib ▸ hb2) else Or.inl (h0 i hia hib)
    rw [hconst_swap_sum (dasepUℤ ^ 2 * x) (ha2.trans hb2.symm)
      (fun r ↦ h22 _ fun i ↦ by rw [swapBondDASEP_val]; exact h02 _) (h22 ν h02),
      zero_add, sum_two_sites_eq hab _ fun r h1 h2 ↦ by simp [h0 r h1 h2],
      sum_two_sites_eq hab _ fun r h1 h2 ↦ by simp [h0 r h1 h2]]
    simp [ha2, hb2, h22 ν h02, h21 (downgradeSiteDASEP a ν (by omega)) hab (by simp [ha2])
      (by simp [hab.symm, hb2]), h21 (downgradeSiteDASEP b ν (by omega)) hab.symm (by simp [hb2])
      (by simp [hab, ha2]), hanti _ _ (cycGap_add_cycGap hab)]; ring

/-! #### 3b. Stationarity of `twoParticleOddPoly` and `twoParticleEvenPoly` -/

private noncomputable def δOdd (k d₁ d₂ : ℕ) : MvPolynomial (Fin 2) ℤ :=
  if d₁ < k then dasepUℤ * (dasepTℤ - 1) * (dasepTℤ + 1) ^ d₁ * dasepSeqA (k - d₁ - 1)
  else -(dasepUℤ * (dasepTℤ - 1) * (dasepTℤ + 1) ^ d₂ * dasepSeqA (k - d₂ - 1))

private lemma δOdd_anti {k d₁ d₂ : ℕ} (_hk : 1 ≤ k) (h : d₁ + d₂ = 2 * k + 1 - 2) :
    δOdd k d₂ d₁ = -δOdd k d₁ d₂ := by
  dsimp [δOdd]; by_cases h1 : d₁ < k
  · rw [ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega)]
  · rw [ite_eq_left_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega), neg_neg]

private lemma twoParticleOddPoly_isStationary {k : ℕ} (hk : 1 ≤ k) :
    IsStationaryMeasure (dasepMatrixPoly (2 * k + 1) 2 2)
      (fun μ ↦ (twoParticleOddPoly k μ).map (algebraMap ℤ ℚ)) := by
  refine isStationaryMeasure_twoParticle_of_gapDelta (by omega) (dasepSeqA k) (δOdd k)
    (twoParticleOddPoly k) (fun _ ↦ twoParticleOddPoly_of_one_one)
    (fun _ ↦ twoParticleOddPoly_of_two_two)
    (fun μ r₁ r₂ hne h1 h2 ↦ by
      rw [twoParticleOddPoly_of_one_two hne h1 h2]; dsimp [δOdd]; split_ifs <;> ring)
    (fun _ _ ↦ δOdd_anti hk) (fun d₁ d₂ hd1 hd2 hsum ↦ ?_) ?_
  · have hlt_case (a b : ℕ) (ha : 1 ≤ a) (hab : a + b = 2 * k + 1 - 2) (hlt : a < k) :
        (dasepUℤ + 2 * dasepTℤ + 3) * δOdd k a b =
          (dasepTℤ + 1) * (δOdd k (a - 1) (b + 1) + δOdd k (a + 1) (b - 1)) := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ha
      dsimp [δOdd]; rw [ite_eq_left_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega)]
      by_cases hlt1 : m + 1 + 1 < k
      · rw [ite_eq_left_iff.mpr (by omega)]; let j := k - (m + 2) - 1
        rw [show k - m - 1 = j + 2 by omega, show k - (m + 1) - 1 = j + 1 by omega,
          show k - (m + 1 + 1) - 1 = j by omega, dasepSeqA_add_two j]; ring
      · rw [ite_eq_right_iff.mpr (by omega), show b = k by omega,
          show k - (m + 1) - 1 = 0 by omega, show k - m - 1 = 1 by omega,
          show k - (k - 1) - 1 = 0 by omega, dasepSeqA_one, dasepSeqA_zero,
          show m = k - 2 by omega, show k - 1 = k - 2 + 1 by omega]; ring
    by_cases hlt : d₁ < k; · exact hlt_case d₁ d₂ hd1 hsum hlt
    · have h1 := hlt_case d₂ d₁ hd2 (by omega) (by omega)
      have ha (x y) (hxy : x + y = 2 * k + 1 - 2) : δOdd k x y = -δOdd k y x := by
        rw [δOdd_anti hk hxy, neg_neg]
      rw [ha d₁ d₂ hsum, ha (d₁ - 1) (d₂ + 1) (by omega), ha (d₁ + 1) (d₂ - 1) (by omega)]
      linear_combination -h1
  · dsimp [δOdd]; rw [ite_eq_left_iff.mpr (by omega)]
    rcases eq_or_lt_of_le hk with rfl | hk2
    · simp [dasepSeqA_zero, dasepSeqA_one]; ring
    · rw [ite_eq_left_iff.mpr (by omega)]; have hrec := dasepSeqA_rec hk2
      simp only [pow_zero, pow_one, mul_one, show k - 1 - 1 = k - 2 by omega]
      linear_combination (dasepUℤ * (dasepTℤ - 1)) * hrec.symm

private noncomputable def δEven (k d₁ d₂ : ℕ) : MvPolynomial (Fin 2) ℤ :=
  if d₁ ≤ k then
    dasepUℤ * (dasepTℤ - 1) * (dasepTℤ + 1) ^ d₁ * dasepSeqBInt ((k : ℤ) - (d₁ : ℤ) - 1)
  else
    -(dasepUℤ * (dasepTℤ - 1) * (dasepTℤ + 1) ^ d₂ * dasepSeqBInt ((k : ℤ) - (d₂ : ℤ) - 1))

private lemma δEven_anti {k d₁ d₂ : ℕ} (h : d₁ + d₂ = 2 * k + 2 - 2) :
    δEven k d₂ d₁ = -δEven k d₁ d₂ := by
  dsimp [δEven]; rcases lt_trichotomy d₁ k with h1 | h1 | h1
  · rw [ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega)]
  · subst h1; rw [show d₂ = d₁ by omega, ite_eq_left_iff.mpr (by omega),
      show (d₁ : ℤ) - (d₁ : ℤ) - 1 = -1 by omega, dasepSeqBInt_neg_one]; ring
  · rw [ite_eq_left_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega), neg_neg]

private lemma twoParticleEvenPoly_isStationary {k : ℕ} (hk : 1 ≤ k) :
    IsStationaryMeasure (dasepMatrixPoly (2 * k + 2) 2 2)
      (fun μ ↦ (twoParticleEvenPoly k μ).map (algebraMap ℤ ℚ)) := by
  refine isStationaryMeasure_twoParticle_of_gapDelta (by omega) (dasepSeqB k) (δEven k)
    (twoParticleEvenPoly k) (fun _ ↦ twoParticleEvenPoly_of_one_one)
    (fun _ ↦ twoParticleEvenPoly_of_two_two)
    (fun μ r₁ r₂ hne h1 h2 ↦ by
      rw [twoParticleEvenPoly_of_one_two hne h1 h2]; dsimp [δEven]; split_ifs <;> ring)
    (fun _ _ ↦ δEven_anti) (fun d₁ d₂ hd1 hd2 hsum ↦ ?_) ?_
  · have hle_case (a b : ℕ) (ha : 1 ≤ a) (hab : a + b = 2 * k + 2 - 2) (hle : a ≤ k) :
        (dasepUℤ + 2 * dasepTℤ + 3) * δEven k a b =
          (dasepTℤ + 1) * (δEven k (a - 1) (b + 1) + δEven k (a + 1) (b - 1)) := by
      dsimp [δEven]; rcases eq_or_lt_of_le hle with rfl | hlt
      · rw [ite_eq_left_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega),
          ite_eq_right_iff.mpr (by omega), show (a : ℤ) - (a : ℤ) - 1 = -1 by omega,
          dasepSeqBInt_neg_one, show b = a by omega,
          show (a : ℤ) - ((a - 1 : ℕ) : ℤ) - 1 = 0 by omega, dasepSeqBInt_zero]; ring
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ha
        rw [ite_eq_left_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega),
          ite_eq_left_iff.mpr (by omega)]; simp only [Nat.add_sub_cancel]
        let j : ℤ := (k : ℤ) - (m : ℤ) - 3
        have hrec := dasepSeqBInt_rec (by dsimp only [j]; omega : 1 ≤ j + 2)
        rw [show (k : ℤ) - (m : ℤ) - 1 = j + 2 by omega,
          show (k : ℤ) - ((m + 1 : ℕ) : ℤ) - 1 = j + 1 by omega,
          show (k : ℤ) - (((m + 1 : ℕ) : ℤ) + 1) - 1 = j by omega, hrec,
          show j + 2 - 1 = j + 1 by omega, show j + 2 - 2 = j by omega]; ring
    by_cases hle : d₁ ≤ k; · exact hle_case d₁ d₂ hd1 hsum hle
    · have h1 := hle_case d₂ d₁ hd2 (by omega) (by omega)
      have ha (x y) (hxy : x + y = 2 * k + 2 - 2) : δEven k x y = -δEven k y x := by
        rw [δEven_anti hxy, neg_neg]
      rw [ha d₁ d₂ hsum, ha (d₁ - 1) (d₂ + 1) (by omega), ha (d₁ + 1) (d₂ - 1) (by omega)]
      linear_combination -h1
  · dsimp [δEven]; rw [ite_eq_left_iff.mpr (by omega)]
    have hrec := dasepSeqBInt_rec (by omega : 1 ≤ (k : ℤ)); rw [dasepSeqBInt_natCast] at hrec
    simp only [sub_zero, pow_zero, pow_one, mul_one, show (k : ℤ) - 1 - 1 = (k : ℤ) - 2 by omega]
    linear_combination (dasepUℤ * (dasepTℤ - 1)) * hrec.symm

/-! #### 3c. Primitivity and base-point positivity -/

private lemma prime_dasepUℤ : Prime dasepUℤ := by rw [dasepUℤ_def]; exact MvPolynomial.prime_X

private noncomputable def swapFin2AlgEquiv :
    MvPolynomial (Fin 2) ℤ ≃ₐ[ℤ] Polynomial (MvPolynomial (Fin 1) ℤ) :=
  (MvPolynomial.renameEquiv ℤ (Equiv.swap (0 : Fin 2) 1)).trans (MvPolynomial.finSuccEquiv ℤ 1)

private lemma prime_dasepTℤ_sub_C (c : ℤ) : Prime (dasepTℤ - MvPolynomial.C c) := by
  rw [← MulEquiv.prime_iff swapFin2AlgEquiv.toRingEquiv.toMulEquiv]
  have ht : swapFin2AlgEquiv dasepTℤ = Polynomial.X := by
    rw [dasepTℤ_def, swapFin2AlgEquiv]; simp [MvPolynomial.finSuccEquiv_X_zero]
  change Prime (swapFin2AlgEquiv (dasepTℤ - MvPolynomial.C c))
  rw [map_sub, show MvPolynomial.C c = (c : MvPolynomial (Fin 2) ℤ) by simp, map_intCast, ht]
  simpa using Polynomial.prime_X_sub_C ((c : ℤ) : MvPolynomial (Fin 1) ℤ)

private lemma rec_seq_step_pos {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {u t : R} (hu : 0 ≤ u + 1) (ht : 0 < t + 1) {seq : ℕ → R}
    (h0 : seq 0 = 1) (h1 : 0 ≤ seq 1 - (t + 1) * seq 0)
    (hrec : ∀ k, seq (k + 2) = (u + 2 * t + 3) * seq (k + 1) - (t + 1) ^ 2 * seq k) :
    ∀ k : ℕ, 0 < seq k ∧ (t + 1) * seq k ≤ seq (k + 1)
  | 0 => ⟨h0 ▸ zero_lt_one, sub_nonneg.mp h1⟩
  | k + 1 => by
    obtain ⟨hk_pos, hk_le⟩ := rec_seq_step_pos hu ht h0 h1 hrec k
    have hk1_pos : 0 < seq (k + 1) := lt_of_lt_of_le (mul_pos ht hk_pos) hk_le
    refine ⟨hk1_pos, sub_nonneg.mp (show seq (k + 2) - (t + 1) * seq (k + 1) =
        (u + 1) * seq (k + 1) + (t + 1) * (seq (k + 1) - (t + 1) * seq k) by rw [hrec k]; ring
      ▸ add_nonneg (mul_nonneg hu hk1_pos.le) (mul_nonneg ht.le (sub_nonneg.mpr hk_le)))⟩

private lemma eval_dasepSeqB_zero_one_pos (k : ℕ) : 0 < MvPolynomial.eval ![0, 1] (dasepSeqB k) :=
  (rec_seq_step_pos (u := 0) (t := 1) (seq := fun j ↦ MvPolynomial.eval ![0, 1] (dasepSeqB j))
    (by norm_num) (by norm_num) (by simp) (by simp [eval_dasepUℤ, eval_dasepTℤ]) (fun j ↦ by
      simp only [dasepSeqB_add_two, map_sub, map_mul, map_pow, map_add, map_ofNat, map_one,
        eval_dasepUℤ, eval_dasepTℤ, Matrix.cons_val_zero, Matrix.cons_val_one]) k).1

private lemma eval_dasepSeqA_zero_one_pos : ∀ k : ℕ, 0 < MvPolynomial.eval ![0, 1] (dasepSeqA k)
  | 0 => by simp
  | m + 1 => by
    rw [dasepSeqA_succ_eq_dasepSeqB, map_add, map_mul, map_add, map_one, eval_dasepTℤ,
      Matrix.cons_val_one]
    exact add_pos (eval_dasepSeqB_zero_one_pos (m + 1))
      (mul_pos (by norm_num) (eval_dasepSeqB_zero_one_pos m))

private lemma not_prime_dvd_of_eval {p q a : MvPolynomial (Fin 2) ℤ} (hp : Prime p) (hq : Prime q)
    (x : Fin 2 → ℤ) (hxq : MvPolynomial.eval x q = 0) (hxa : MvPolynomial.eval x a ≠ 0)
    (hpa : p ∣ a) : ¬ p ∣ q := fun ⟨r, hr⟩ ↦ by
  obtain ⟨_, hc⟩ : q ∣ a := (hq.irreducible.isUnit_or_isUnit hr).elim
    (fun hu ↦ absurd hu hp.not_isUnit) fun ⟨u, hu⟩ ↦
      dvd_trans ⟨(u⁻¹ : _), by rw [hr, ← hu, mul_assoc, Units.mul_inv, mul_one]⟩ hpa
  have := congrArg (MvPolynomial.eval x) hc; rw [map_mul, hxq, zero_mul] at this; exact hxa this

private lemma prime_dvd_of_rec {p : MvPolynomial (Fin 2) ℤ} (hp : Prime p)
    (hn : ¬ p ∣ (dasepTℤ + 1)) (seq : ℕ → MvPolynomial (Fin 2) ℤ)
    (hrec : ∀ j, seq (j + 2) =
      (dasepUℤ + 2 * dasepTℤ + 3) * seq (j + 1) - (dasepTℤ + 1) ^ 2 * seq j) :
    ∀ m, p ∣ seq (m + 1) → p ∣ seq m → p ∣ seq 0
  | 0, _, hm => hm
  | m + 1, hm2, hm1 =>
    (hp.dvd_or_dvd (show p ∣ (dasepTℤ + 1) ^ 2 * seq m by
      rw [show (dasepTℤ + 1) ^ 2 * seq m =
        (dasepUℤ + 2 * dasepTℤ + 3) * seq (m + 1) - seq (m + 2) by rw [hrec m]; ring]
      exact dvd_sub (dvd_mul_of_dvd_right hm1 _) hm2)).elim
      (fun h ↦ absurd (hp.dvd_of_dvd_pow h) hn) (prime_dvd_of_rec hp hn seq hrec m hm1)

private lemma common_dvd_seq_isUnit (seq : ℕ → MvPolynomial (Fin 2) ℤ) (h0 : seq 0 = 1)
    (hrec : ∀ j, seq (j + 2) =
      (dasepUℤ + 2 * dasepTℤ + 3) * seq (j + 1) - (dasepTℤ + 1) ^ 2 * seq j)
    {k : ℕ} (hk : 1 ≤ k) (h0n1 : MvPolynomial.eval ![0, -1] (seq k) = 1)
    (h01 : 0 < MvPolynomial.eval ![0, 1] (seq k)) (d : MvPolynomial (Fin 2) ℤ) (hdk : d ∣ seq k)
    (hdq : d ∣ dasepUℤ * seq k + dasepUℤ * (dasepTℤ - 1) * seq (k - 1)) : IsUnit d := by
  by_contra hnu
  have hne0 : d ≠ 0 := fun h ↦ by
    subst h; obtain ⟨_, hr⟩ := hdk; have := congrArg (MvPolynomial.eval ![0, -1]) hr
    rw [h0n1, zero_mul] at this; norm_num at this
  obtain ⟨p, hp_irr, hpd⟩ := WfDvdMonoid.exists_irreducible_factor hnu hne0
  have hp := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp_irr
  have hpa : p ∣ seq k := dvd_trans hpd hdk
  have hp_prod : p ∣ dasepUℤ * (dasepTℤ - 1) * seq (k - 1) := by
    rw [show dasepUℤ * (dasepTℤ - 1) * seq (k - 1) =
      (dasepUℤ * seq k + dasepUℤ * (dasepTℤ - 1) * seq (k - 1)) - dasepUℤ * seq k by ring]
    exact dvd_sub (dvd_trans hpd hdq) (dvd_mul_of_dvd_right hpa _)
  have hpa1 : p ∣ seq (k - 1) := (hp.dvd_or_dvd hp_prod).elim (fun h1 ↦ (hp.dvd_or_dvd h1).elim
    (absurd · <| not_prime_dvd_of_eval hp prime_dasepUℤ ![0, -1]
      (by simp [eval_dasepUℤ]) (by rw [h0n1]; norm_num) hpa)
    (absurd · <| not_prime_dvd_of_eval hp (by simpa only [map_one] using prime_dasepTℤ_sub_C 1)
      ![0, 1] (by simp [eval_dasepTℤ]) h01.ne' hpa)) id
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; rw [show m + 1 - 1 = m by omega] at hpa1
  exact hp.not_isUnit (isUnit_of_dvd_one (h0 ▸ prime_dvd_of_rec hp
    (not_prime_dvd_of_eval hp
      (by simpa only [map_neg, map_one, sub_neg_eq_add] using prime_dasepTℤ_sub_C (-1))
      ![0, -1] (by simp [eval_dasepTℤ]) (by rw [h0n1]; norm_num) hpa)
    seq hrec m hpa hpa1))

private lemma twoParticle_delta_eval_pos (seq : ℕ → MvPolynomial (Fin 2) ℤ) (h0 : seq 0 = 1)
    (h1 : (3 / 2 : ℝ) ≤ MvPolynomial.eval dasepBasePt ((seq 1).map (algebraMap ℤ ℝ)))
    (hrec : ∀ j, seq (j + 2) =
      (dasepUℤ + 2 * dasepTℤ + 3) * seq (j + 1) - (dasepTℤ + 1) ^ 2 * seq j)
    (hpos : ∀ j, 0 < MvPolynomial.eval dasepBasePt ((seq j).map (algebraMap ℤ ℝ)))
    {k m : ℕ} (hm : m < k) :
    0 < MvPolynomial.eval dasepBasePt
      ((dasepUℤ * seq k + dasepUℤ * (dasepTℤ - 1) * (dasepTℤ + 1) ^ m * seq (k - m - 1)).map
        (algebraMap ℤ ℝ)) := by
  let ev : ℕ → ℝ := fun j ↦ MvPolynomial.eval dasepBasePt ((seq j).map (algebraMap ℤ ℝ))
  have h32 : dasepBasePt 1 + 1 = (3 / 2 : ℝ) := by simp [dasepBasePt_apply]; norm_num
  have hev := rec_seq_step_pos (u := dasepBasePt 0) (t := dasepBasePt 1) (seq := ev)
    (by simp [dasepBasePt_apply]; norm_num) (by simp [dasepBasePt_apply]; norm_num)
    (by simp [ev, h0]) (by simpa only [ev, h0, map_one, dasepBasePt_apply, mul_one, sub_nonneg,
      show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num] using h1) fun j ↦ by
    simp only [ev, hrec j, map_sub, map_mul, map_pow, map_add, map_ofNat, map_one, dasepUℤ_def,
      dasepTℤ_def, MvPolynomial.map_X, MvPolynomial.eval_X]
  have hstep : ∀ d j, (3 / 2 : ℝ) ^ d * ev j ≤ ev (j + d) := fun d ↦ by
    induction d with
    | zero => intro j; simp
    | succ d ih => intro j; calc
        (3 / 2 : ℝ) ^ (d + 1) * ev j = (3 / 2 : ℝ) * ((3 / 2 : ℝ) ^ d * ev j) := by ring
        _ ≤ (3 / 2 : ℝ) * ev (j + d) := mul_le_mul_of_nonneg_left (ih j) (by norm_num)
        _ ≤ ev (j + d + 1) := by simpa only [h32] using (hev (j + d)).2
  have hs := hstep (m + 1) (k - m - 1); rw [show k - m - 1 + (m + 1) = k by omega] at hs
  have hlow := hpos (k - m - 1); change 0 < ev (k - m - 1) at hlow
  simp only [map_add, map_sub, map_mul, map_pow, map_one, dasepUℤ_def, dasepTℤ_def,
    MvPolynomial.map_X, MvPolynomial.eval_X, dasepBasePt_apply]
  have hstrict : (1 / 2 : ℝ) * (1 / 2 + 1) ^ m * ev (k - m - 1) <
      (3 / 2 : ℝ) ^ (m + 1) * ev (k - m - 1) := by
    rw [show (1 / 2 + 1 : ℝ) = 3 / 2 by norm_num, pow_succ', mul_assoc]
    nlinarith [mul_pos (show (0 : ℝ) < (3 / 2 : ℝ) ^ m by positivity) hlow]
  change _ ≤ ev k at hs; nlinarith

private lemma twoParticle_neg_delta_eval_pos (p₁ p₂ : MvPolynomial (Fin 2) ℤ) (m : ℕ)
    (h1 : 0 < MvPolynomial.eval dasepBasePt (p₁.map (algebraMap ℤ ℝ)))
    (h2 : 0 < MvPolynomial.eval dasepBasePt (p₂.map (algebraMap ℤ ℝ))) :
    0 < MvPolynomial.eval dasepBasePt
      ((dasepUℤ * p₁ - dasepUℤ * (dasepTℤ - 1) * (dasepTℤ + 1) ^ m * p₂).map
        (algebraMap ℤ ℝ)) := by
  simp only [map_sub, map_mul, map_pow, map_add, map_one, dasepUℤ_def, dasepTℤ_def,
    MvPolynomial.map_X, MvPolynomial.eval_X, dasepBasePt_apply]
  have := mul_pos (show (0 : ℝ) < (1 / 2 + 1) ^ m by positivity) h2; nlinarith

private lemma twoParticle_eval_pos_of {n : ℕ} (π : DASEPState n 2 2 → MvPolynomial (Fin 2) ℤ)
    (x : MvPolynomial (Fin 2) ℤ) (hx : 0 < MvPolynomial.eval dasepBasePt (x.map (algebraMap ℤ ℝ)))
    (h11 : ∀ μ : DASEPState n 2 2, (∀ i, μ.1 i ≤ 1) → π μ = x)
    (h22 : ∀ μ : DASEPState n 2 2, (∀ i, μ.1 i = 0 ∨ μ.1 i = 2) → π μ = dasepUℤ ^ 2 * x)
    (h21 : ∀ (μ : DASEPState n 2 2) {r₁ r₂ : Fin n}, r₁ ≠ r₂ → μ.1 r₁ = 1 → μ.1 r₂ = 2 →
      0 < MvPolynomial.eval dasepBasePt ((π μ).map (algebraMap ℤ ℝ)))
    (ν : DASEPState n 2 2) : 0 < MvPolynomial.eval dasepBasePt ((π ν).map (algebraMap ℤ ℝ)) := by
  obtain ⟨a, b, hab, hsupp⟩ := dasepState_22_support ν
  have h0 : ∀ i, i ≠ a → i ≠ b → ν.1 i = 0 := fun i hia hib ↦
    Nat.eq_zero_of_not_pos fun hp' ↦ ((hsupp i).mp hp').elim hia hib
  have hpa := (hsupp a).mpr (Or.inl rfl); have hpb := (hsupp b).mpr (Or.inr rfl)
  have hba := ν.2.1 a; have hbb := ν.2.1 b
  rcases (by omega : ν.1 a = 1 ∨ ν.1 a = 2) with ha1 | ha2 <;>
    rcases (by omega : ν.1 b = 1 ∨ ν.1 b = 2) with hb1 | hb2
  · rw [h11 ν fun i ↦ if hia : i = a then (hia ▸ ha1).le
      else if hib : i = b then (hib ▸ hb1).le else (h0 i hia hib).le.trans (by decide)]; exact hx
  · exact h21 ν hab ha1 hb2
  · exact h21 ν hab.symm hb1 ha2
  · rw [h22 ν fun i ↦ if hia : i = a then Or.inr (hia ▸ ha2)
      else if hib : i = b then Or.inr (hib ▸ hb2) else Or.inl (h0 i hia hib)]
    simp only [map_mul, map_pow, dasepUℤ_def, MvPolynomial.map_X, MvPolynomial.eval_X,
      dasepBasePt_apply]; exact mul_pos (by norm_num) hx

private lemma twoParticle_primitivity {n k : ℕ} (hk : 1 ≤ k) (hqn : 2 < n)
    (seq : ℕ → MvPolynomial (Fin 2) ℤ) (h0 : seq 0 = 1)
    (hrec : ∀ j, seq (j + 2) =
      (dasepUℤ + 2 * dasepTℤ + 3) * seq (j + 1) - (dasepTℤ + 1) ^ 2 * seq j)
    (h0n1 : MvPolynomial.eval ![0, -1] (seq k) = 1)
    (h01 : 0 < MvPolynomial.eval ![0, 1] (seq k))
    (π : DASEPState n 2 2 → MvPolynomial (Fin 2) ℤ)
    (h11 : ∀ μ : DASEPState n 2 2, (∀ i, μ.1 i ≤ 1) → π μ = seq k)
    (h12 : ∀ (μ : DASEPState n 2 2) (r₁ r₂ : Fin n), r₁ ≠ r₂ → μ.1 r₁ = 1 → μ.1 r₂ = 2 →
      cycGap r₁ r₂ = 0 → π μ = dasepUℤ * seq k + dasepUℤ * (dasepTℤ - 1) * seq (k - 1))
    (d : MvPolynomial (Fin 2) ℤ) (hd : ∀ μ, d ∣ π μ) : IsUnit d := by
  let s11 : DASEPState n 2 2 := (trivialBinaryWord n 2 hqn.le).toDASEPState (by decide)
  obtain ⟨hne, h1, h2, hgap⟩ := patternOneZeroTwo_spec n 0 0 (by omega)
  exact common_dvd_seq_isUnit seq h0 hrec hk h0n1 h01 d
    ((h11 s11 fun i ↦ by simpa [s11] using (trivialBinaryWord n 2 hqn.le).2.1 i) ▸ hd s11)
    ((h12 (patternOneZeroTwo n 0 0 (by omega)) _ _ hne h1 h2 hgap) ▸ hd _)

/-! #### 3d. Theorem 4.1: full characterization and explicit rows/patterns -/

/-- Exact primitive stationary polynomial vector of $\mathrm{DASEP}(2k + 1, 2, 2)$ for all
$k \ge 1$. -/
theorem dasepStationaryPoly_twoParticle_odd {k : ℕ} (hk : 1 ≤ k) (hp : 1 ≤ 2)
    (hqn : 2 < 2 * k + 1) (μ : DASEPState (2 * k + 1) 2 2) :
    dasepStationaryPoly hp hqn μ = twoParticleOddPoly k μ := by
  have hprim : MvPolynomial.IsPrimitiveStationaryPoly (dasepMatrixPoly (2 * k + 1) 2 2)
      dasepBasePt (twoParticleOddPoly k) := by
    rw [MvPolynomial.isPrimitiveStationaryPoly_iff]
    refine ⟨twoParticleOddPoly_isStationary hk,
      twoParticle_primitivity hk hqn dasepSeqA dasepSeqA_zero dasepSeqA_add_two
        (eval_dasepSeqA_zero_neg_one k) (eval_dasepSeqA_zero_one_pos k) (twoParticleOddPoly k)
        (fun _ ↦ twoParticleOddPoly_of_one_one) (fun _ _ _ hne h1 h2 hg ↦ by
          rw [twoParticleOddPoly_of_one_two_lt hne h1 h2 (by omega), hg]; simp),
      twoParticle_eval_pos_of (twoParticleOddPoly k) (dasepSeqA k)
        (eval_dasepSeqA_basePt_pos k) (fun _ ↦ twoParticleOddPoly_of_one_one)
        (fun _ ↦ twoParticleOddPoly_of_two_two) fun ν r₁ r₂ hne hr1 hr2 ↦ ?_⟩
    rw [twoParticleOddPoly_of_one_two hne hr1 hr2]; have := cycGap_add_cycGap hne
    split_ifs with hlt
    · exact twoParticle_delta_eval_pos dasepSeqA dasepSeqA_zero (by
        simp [dasepSeqA_one, dasepUℤ_def, dasepTℤ_def, dasepBasePt_apply]; norm_num)
        dasepSeqA_add_two eval_dasepSeqA_basePt_pos hlt
    · exact twoParticle_neg_delta_eval_pos _ _ _ (eval_dasepSeqA_basePt_pos k)
        (eval_dasepSeqA_basePt_pos (k - cycGap r₂ r₁ - 1))
  exact congrFun (dasepStationaryPoly_eq_of hp hqn hprim).symm μ

/-- Exact primitive stationary polynomial vector of $\mathrm{DASEP}(2k + 2, 2, 2)$ for all
$k \ge 1$. -/
theorem dasepStationaryPoly_twoParticle_even {k : ℕ} (hk : 1 ≤ k) (hp : 1 ≤ 2)
    (hqn : 2 < 2 * k + 2) (μ : DASEPState (2 * k + 2) 2 2) :
    dasepStationaryPoly hp hqn μ = twoParticleEvenPoly k μ := by
  have hprim : MvPolynomial.IsPrimitiveStationaryPoly (dasepMatrixPoly (2 * k + 2) 2 2)
      dasepBasePt (twoParticleEvenPoly k) := by
    rw [MvPolynomial.isPrimitiveStationaryPoly_iff]
    refine ⟨twoParticleEvenPoly_isStationary hk,
      twoParticle_primitivity hk hqn dasepSeqB dasepSeqB_zero dasepSeqB_add_two
        (eval_dasepSeqB_zero_neg_one k) (eval_dasepSeqB_zero_one_pos k) (twoParticleEvenPoly k)
        (fun _ ↦ twoParticleEvenPoly_of_one_one) (fun _ _ _ hne h1 h2 hg ↦ by
          rw [twoParticleEvenPoly_of_one_two_le hne h1 h2 (by omega), hg,
            show (k : ℤ) - (0 : ℕ) - 1 = ((k - 1 : ℕ) : ℤ) by omega, dasepSeqBInt_natCast]
          simp),
      twoParticle_eval_pos_of (twoParticleEvenPoly k) (dasepSeqB k)
        (eval_dasepSeqB_basePt_pos k) (fun _ ↦ twoParticleEvenPoly_of_one_one)
        (fun _ ↦ twoParticleEvenPoly_of_two_two) fun ν r₁ r₂ hne hr1 hr2 ↦ ?_⟩
    rw [twoParticleEvenPoly_of_one_two hne hr1 hr2]; have := cycGap_add_cycGap hne
    have hB1 : (3 / 2 : ℝ) ≤
        MvPolynomial.eval dasepBasePt ((dasepSeqB 1).map (algebraMap ℤ ℝ)) := by
      simp [dasepSeqB_one, dasepUℤ_def, dasepTℤ_def, dasepBasePt_apply]; norm_num
    split_ifs with hle
    · rcases eq_or_lt_of_le hle with heq | hlt
      · rw [heq, show (k : ℤ) - (k : ℤ) - 1 = -1 by omega, dasepSeqBInt_neg_one, mul_zero,
          add_zero, map_mul, dasepUℤ_def, MvPolynomial.map_X, MvPolynomial.eval_mul,
          MvPolynomial.eval_X, dasepBasePt_apply]
        exact mul_pos (by norm_num) (eval_dasepSeqB_basePt_pos k)
      · obtain ⟨m, hm⟩ :=
          Int.eq_ofNat_of_zero_le (by omega : 0 ≤ (k : ℤ) - (cycGap r₁ r₂ : ℤ) - 1)
        rw [hm, dasepSeqBInt_natCast, show m = k - cycGap r₁ r₂ - 1 by omega]
        exact twoParticle_delta_eval_pos dasepSeqB dasepSeqB_zero hB1 dasepSeqB_add_two
          eval_dasepSeqB_basePt_pos hlt
    · obtain ⟨m, hm⟩ :=
        Int.eq_ofNat_of_zero_le (by omega : 0 ≤ (k : ℤ) - (cycGap r₂ r₁ : ℤ) - 1)
      rw [hm, dasepSeqBInt_natCast]
      exact twoParticle_neg_delta_eval_pos _ _ _ (eval_dasepSeqB_basePt_pos k)
        (eval_dasepSeqB_basePt_pos m)
  exact congrFun (dasepStationaryPoly_eq_of hp hqn hprim).symm μ

/-- Odd $n = 2k + 1$, row 1: $\pi_{\mathrm{DASEP}}(\mu) = a_k$ for all
$\mu \in S_n((1, 1, 0, \dots))$. -/
theorem dasepStationaryPoly_odd_one_one {k : ℕ} (hk : 1 ≤ k) (hp : 1 ≤ 2)
    (hqn : 2 < 2 * k + 1) {μ : DASEPState (2 * k + 1) 2 2}
    (hμ : μ ∈ partPermSet (2 * k + 1) 2 2 rectDiagram11) :
    dasepStationaryPoly hp hqn μ = dasepSeqA k := by
  rw [dasepStationaryPoly_twoParticle_odd hk,
    twoParticleOddPoly_of_one_one (mem_partPermSet_11_iff.mp hμ)]

/-- Odd $n = 2k + 1$, row 2: $\pi_{\mathrm{DASEP}}(\mu) = u a_k + u(t - 1)(t + 1)^m a_{k - m - 1}$
whenever species $1$ precedes species $2$ clockwise with $m < k$ empty sites between them. -/
theorem dasepStationaryPoly_odd_one_two {k m : ℕ} (hk : 1 ≤ k) (hm : m < k) (hp : 1 ≤ 2)
    (hqn : 2 < 2 * k + 1) {μ : DASEPState (2 * k + 1) 2 2} {r₁ r₂ : Fin (2 * k + 1)}
    (hne : r₁ ≠ r₂) (h1 : μ.1 r₁ = 1) (h2 : μ.1 r₂ = 2) (hgap : cycGap r₁ r₂ = m) :
    dasepStationaryPoly hp hqn μ =
      dasepUℤ * dasepSeqA k +
        dasepUℤ * (dasepTℤ - 1) * (dasepTℤ + 1) ^ m * dasepSeqA (k - m - 1) := by
  rw [dasepStationaryPoly_twoParticle_odd hk,
    twoParticleOddPoly_of_one_two_lt hne h1 h2 (hgap ▸ hm), hgap]

/-- Odd $n = 2k + 1$, canonical pattern $0^a 1 0^m 2 0^b$ ($0 \le m < k$). -/
theorem dasepStationaryPoly_odd_patternOneZeroTwo {k a m : ℕ} (hk : 1 ≤ k) (hm : m < k)
    (ham : a + m + 2 ≤ 2 * k + 1) (hp : 1 ≤ 2) (hqn : 2 < 2 * k + 1) :
    dasepStationaryPoly hp hqn (patternOneZeroTwo (2 * k + 1) a m ham) =
      dasepUℤ * dasepSeqA k +
        dasepUℤ * (dasepTℤ - 1) * (dasepTℤ + 1) ^ m * dasepSeqA (k - m - 1) :=
  let ⟨hne, h1, h2, hgap⟩ := patternOneZeroTwo_spec (2 * k + 1) a m ham
  dasepStationaryPoly_odd_one_two hk hm hp hqn hne h1 h2 hgap

/-- Odd $n = 2k + 1$, row 3: $\pi_{\mathrm{DASEP}}(\mu) = u a_k - u(t - 1)(t + 1)^m a_{k - m - 1}$
whenever species $2$ precedes species $1$ clockwise with $m < k$ empty sites between them. -/
theorem dasepStationaryPoly_odd_two_one {k m : ℕ} (hk : 1 ≤ k) (hm : m < k) (hp : 1 ≤ 2)
    (hqn : 2 < 2 * k + 1) {μ : DASEPState (2 * k + 1) 2 2} {r₁ r₂ : Fin (2 * k + 1)}
    (hne : r₁ ≠ r₂) (h1 : μ.1 r₁ = 1) (h2 : μ.1 r₂ = 2) (hgap : cycGap r₂ r₁ = m) :
    dasepStationaryPoly hp hqn μ =
      dasepUℤ * dasepSeqA k -
        dasepUℤ * (dasepTℤ - 1) * (dasepTℤ + 1) ^ m * dasepSeqA (k - m - 1) := by
  rw [dasepStationaryPoly_twoParticle_odd hk,
    twoParticleOddPoly_of_two_one_lt hne h1 h2 (hgap ▸ hm), hgap]

/-- Odd $n = 2k + 1$, canonical pattern $0^a 2 0^m 1 0^b$ ($0 \le m < k$). -/
theorem dasepStationaryPoly_odd_patternTwoZeroOne {k a m : ℕ} (hk : 1 ≤ k) (hm : m < k)
    (ham : a + m + 2 ≤ 2 * k + 1) (hp : 1 ≤ 2) (hqn : 2 < 2 * k + 1) :
    dasepStationaryPoly hp hqn (patternTwoZeroOne (2 * k + 1) a m ham) =
      dasepUℤ * dasepSeqA k -
        dasepUℤ * (dasepTℤ - 1) * (dasepTℤ + 1) ^ m * dasepSeqA (k - m - 1) :=
  let ⟨hne, h1, h2, hgap⟩ := patternTwoZeroOne_spec (2 * k + 1) a m ham
  dasepStationaryPoly_odd_two_one hk hm hp hqn hne h1 h2 hgap

/-- Odd $n = 2k + 1$, row 4: $\pi_{\mathrm{DASEP}}(\mu) = u^2 a_k$ for all
$\mu \in S_n((2, 2, 0, \dots))$. -/
theorem dasepStationaryPoly_odd_two_two {k : ℕ} (hk : 1 ≤ k) (hp : 1 ≤ 2)
    (hqn : 2 < 2 * k + 1) {μ : DASEPState (2 * k + 1) 2 2}
    (hμ : μ ∈ partPermSet (2 * k + 1) 2 2 rectDiagram22) :
    dasepStationaryPoly hp hqn μ = dasepUℤ ^ 2 * dasepSeqA k := by
  rw [dasepStationaryPoly_twoParticle_odd hk,
    twoParticleOddPoly_of_two_two (mem_partPermSet_22_iff.mp hμ)]

/-- Even $n = 2k + 2$, row 1: $\pi_{\mathrm{DASEP}}(\mu) = b_k$ for all
$\mu \in S_n((1, 1, 0, \dots))$. -/
theorem dasepStationaryPoly_even_one_one {k : ℕ} (hk : 1 ≤ k) (hp : 1 ≤ 2)
    (hqn : 2 < 2 * k + 2) {μ : DASEPState (2 * k + 2) 2 2}
    (hμ : μ ∈ partPermSet (2 * k + 2) 2 2 rectDiagram11) :
    dasepStationaryPoly hp hqn μ = dasepSeqB k := by
  rw [dasepStationaryPoly_twoParticle_even hk,
    twoParticleEvenPoly_of_one_one (mem_partPermSet_11_iff.mp hμ)]

/-- Even $n = 2k + 2$, row 2: $\pi_{\mathrm{DASEP}}(\mu) = u b_k + u(t - 1)(t + 1)^m b_{k-m-1}$
whenever species $1$ precedes species $2$ clockwise with $m \le k$ empty sites between them. -/
theorem dasepStationaryPoly_even_one_two {k m : ℕ} (hk : 1 ≤ k) (hm : m ≤ k) (hp : 1 ≤ 2)
    (hqn : 2 < 2 * k + 2) {μ : DASEPState (2 * k + 2) 2 2} {r₁ r₂ : Fin (2 * k + 2)}
    (hne : r₁ ≠ r₂) (h1 : μ.1 r₁ = 1) (h2 : μ.1 r₂ = 2) (hgap : cycGap r₁ r₂ = m) :
    dasepStationaryPoly hp hqn μ =
      dasepUℤ * dasepSeqB k +
        dasepUℤ * (dasepTℤ - 1) * (dasepTℤ + 1) ^ m * dasepSeqBInt ((k : ℤ) - (m : ℤ) - 1) := by
  rw [dasepStationaryPoly_twoParticle_even hk,
    twoParticleEvenPoly_of_one_two_le hne h1 h2 (hgap ▸ hm), hgap]

/-- Even $n = 2k + 2$, canonical pattern $0^a 1 0^m 2 0^b$ ($0 \le m \le k$). -/
theorem dasepStationaryPoly_even_patternOneZeroTwo {k a m : ℕ} (hk : 1 ≤ k) (hm : m ≤ k)
    (ham : a + m + 2 ≤ 2 * k + 2) (hp : 1 ≤ 2) (hqn : 2 < 2 * k + 2) :
    dasepStationaryPoly hp hqn (patternOneZeroTwo (2 * k + 2) a m ham) =
      dasepUℤ * dasepSeqB k +
        dasepUℤ * (dasepTℤ - 1) * (dasepTℤ + 1) ^ m * dasepSeqBInt ((k : ℤ) - (m : ℤ) - 1) :=
  let ⟨hne, h1, h2, hgap⟩ := patternOneZeroTwo_spec (2 * k + 2) a m ham
  dasepStationaryPoly_even_one_two hk hm hp hqn hne h1 h2 hgap

/-- Even $n = 2k + 2$, row 3: $\pi_{\mathrm{DASEP}}(\mu) = u b_k - u(t - 1)(t + 1)^m b_{k-m-1}$
whenever species $2$ precedes species $1$ clockwise with $m \le k$ empty sites between them. -/
theorem dasepStationaryPoly_even_two_one {k m : ℕ} (hk : 1 ≤ k) (hm : m ≤ k) (hp : 1 ≤ 2)
    (hqn : 2 < 2 * k + 2) {μ : DASEPState (2 * k + 2) 2 2} {r₁ r₂ : Fin (2 * k + 2)}
    (hne : r₁ ≠ r₂) (h1 : μ.1 r₁ = 1) (h2 : μ.1 r₂ = 2) (hgap : cycGap r₂ r₁ = m) :
    dasepStationaryPoly hp hqn μ =
      dasepUℤ * dasepSeqB k -
        dasepUℤ * (dasepTℤ - 1) * (dasepTℤ + 1) ^ m * dasepSeqBInt ((k : ℤ) - (m : ℤ) - 1) := by
  rw [dasepStationaryPoly_twoParticle_even hk,
    twoParticleEvenPoly_of_two_one_le hne h1 h2 (hgap ▸ hm), hgap]

/-- Even $n = 2k + 2$, canonical pattern $0^a 2 0^m 1 0^b$ ($0 \le m \le k$). -/
theorem dasepStationaryPoly_even_patternTwoZeroOne {k a m : ℕ} (hk : 1 ≤ k) (hm : m ≤ k)
    (ham : a + m + 2 ≤ 2 * k + 2) (hp : 1 ≤ 2) (hqn : 2 < 2 * k + 2) :
    dasepStationaryPoly hp hqn (patternTwoZeroOne (2 * k + 2) a m ham) =
      dasepUℤ * dasepSeqB k -
        dasepUℤ * (dasepTℤ - 1) * (dasepTℤ + 1) ^ m * dasepSeqBInt ((k : ℤ) - (m : ℤ) - 1) :=
  let ⟨hne, h1, h2, hgap⟩ := patternTwoZeroOne_spec (2 * k + 2) a m ham
  dasepStationaryPoly_even_two_one hk hm hp hqn hne h1 h2 hgap

/-- Even $n = 2k + 2$, row 4: $\pi_{\mathrm{DASEP}}(\mu) = u^2 b_k$ for all
$\mu \in S_n((2, 2, 0, \dots))$. -/
theorem dasepStationaryPoly_even_two_two {k : ℕ} (hk : 1 ≤ k) (hp : 1 ≤ 2)
    (hqn : 2 < 2 * k + 2) {μ : DASEPState (2 * k + 2) 2 2}
    (hμ : μ ∈ partPermSet (2 * k + 2) 2 2 rectDiagram22) :
    dasepStationaryPoly hp hqn μ = dasepUℤ ^ 2 * dasepSeqB k := by
  rw [dasepStationaryPoly_twoParticle_even hk,
    twoParticleEvenPoly_of_two_two (mem_partPermSet_22_iff.mp hμ)]

end TwoParticleMain

end Papers.arxiv_2312_09427
