/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matilde Lalin, Anwesh Ray, "On the
   distribution of eigenvalues in families of Cayley graphs", arXiv:2303.11822v2,
   https://arxiv.org/abs/2303.11822, DOI: https://doi.org/10.1007/s40879-024-00763-z. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_11822.BadSliceBounds

/-!
# Slice Counting, Lattice Bijections, and Asymptotic Reduction

This module formalizes the slice-counting and lattice-comparison results from Section 4 of
`main.tex` (Lemma 4.5, Proposition 4.6, Lemma 4.7, and Corollary 4.8), together with formal
refutations of their literal source statements and sharp repaired versions.

## Main declarations

* `liftFiber`, `card_liftFiber`: fiber of `{1, ..., (n - 1) / 2}` with fixed `kappaInt n₁ b = a₀`,
  having exact cardinality `d = n / n₁` (rather than `(d + 1) / 2`).
* `card_slicePosGood_eq`, `card_slicePosGoodInterval_eq`, `card_sliceZeroGood_le`,
  `card_sliceZeroGoodInterval_le`: repaired Lemma 4.5 giving
  `#S'^+(n, k, m) = d^k * #S'^+(n₁, k, m₁)` and `#S'^0(n, k, m) ≤ d * n^(k - 1)`.
* `card_omegaPosDistinctSet_eq`, `card_omegaPosDistinctIntervalSet_eq`,
  `exists_surj_omegaPosDistinctSet_to_sliceGood`: repaired Proposition 4.6 on `Ω_{n₁}'^+` and
  `Ω_{n₁}'^+(I)` with exact `k!`-to-`1` fibers onto `S'^+(n₁, k, m₁) = S'(n₁, k, m₁)`.
* `card_slicePosGood_eq_mul_omegaPosDistinctSet`,
  `card_slicePosGoodInterval_eq_mul_omegaPosDistinctIntervalSet`: repaired Lemma 4.7 relating
  `#S'^+(n, k, m)` to `d^k * #Ω_{n₁}'^+ / k!`.
* `abs_card_sliceGood_sub_le`, `abs_card_sliceGoodInterval_sub_le`: repaired Corollary 4.8 with
  exact main term `d^k * #Ω_{n₁} / k!` and explicit error bound `k^2 * d * n^(k - 1)`.
* `erratum_lemma4_5_false`, `erratum_prop4_6_false`, `erratum_lemma3_7_false`,
  `erratum_corollary4_8_unbounded`: compiling counterexamples on genuine Cayley slices and
  lattice subsets satisfying all standing hypotheses of the paper.

## Source correspondence

Corresponds to `main.tex` Section 4:
* Lemma 4.5 (`main.tex:441-445`; repaired for `slicePosGood`, refuted literally).
* Proposition 4.6 (`main.tex:457-466`; repaired on `omegaPosDistinctSet`, refuted literally).
* Lemma 4.7 (`main.tex:476-480`; repaired via `slicePosGood` and `omegaPosDistinctSet`, refuted
  literally).
* Corollary 4.8 (`main.tex:494-498`; repaired with `d^k`, literal `((d + 1)/2)^k` error unbounded).

## Formalization Notes

1. Lemma 4.5 (`main.tex:441-456`) misses negative shifts `q * n₁ - a_i` (yielding `d` lifts per
   residue pair rather than `(d + 1) / 2`) and zero-residue coordinates `n₁ ∣ a_i`, failing at
   `n = 9, k = 1, m = 3`.
2. Proposition 4.6 (`main.tex:457-466`) omits positivity of coordinates on `Ω_{n₁}'`, failing at
   `n = 3, k = 1, m = 1`.
3. Lemma 4.7 (`main.tex:476-480`) combines both discrepancies, failing at `n = 3, k = 1, m = 1`
   (`d = 1`) and `n = 15, k = 1, m = 5` (`d = 5`).
4. Corollary 4.8 (`main.tex:494-498`) inherits the wrong prefactor `((d + 1) / 2)^k` in place of
   `d^k`, making the discrepancy unbounded at `k = 1, m = 3, n = 3 * q` as `q → ∞`.
-/

public section

open Finset Function
open scoped BigOperators

namespace Papers.arxiv_2303_11822

/-! ### 1. Lift Fibers and Repaired Lemma 4.5 -/

section RepairedLemma45

/-- The fiber of integers `b ∈ [1, (n - 1) / 2]` whose reduced symmetric residue modulo `n₁`
equals `a₀`. -/
@[expose, nolint defsWithUnderscore] def liftFiber (n n₁ a₀ : ℕ) : Finset ℕ :=
  (Finset.Icc 1 ((n - 1) / 2)).filter fun b ↦ kappaInt n₁ b = a₀

/-- Definitional unfolding of `liftFiber`. -/
lemma liftFiber_def (n n₁ a₀ : ℕ) :
    liftFiber n n₁ a₀ = (Finset.Icc 1 ((n - 1) / 2)).filter fun b ↦ kappaInt n₁ b = a₀ := rfl

/-- Membership characterization for `liftFiber`. -/
@[simp, grind =]
theorem mem_liftFiber_iff (n n₁ a₀ b : ℕ) :
    b ∈ liftFiber n n₁ a₀ ↔ 1 ≤ b ∧ b ≤ (n - 1) / 2 ∧ kappaInt n₁ b = a₀ := by
  simp [liftFiber_def, Finset.mem_Icc, and_assoc]

private lemma kappaInt_pos_shift_add {n₁ u a₀ : ℕ} (ha0_pos : 1 ≤ a₀)
    (ha0_le : a₀ ≤ (n₁ - 1) / 2) :
    kappaInt n₁ (u * n₁ + a₀) = a₀ := by
  have ha0_lt : a₀ < n₁ := by omega
  have hmod : (u * n₁ + a₀) % n₁ = a₀ := by
    rw [Nat.mul_add_mod_of_lt ha0_lt]
  rw [kappaInt_def, hmod]
  omega

private lemma kappaInt_pos_shift_sub {n₁ q a₀ : ℕ} (hq : 1 ≤ q) (ha0_pos : 1 ≤ a₀)
    (ha0_le : a₀ ≤ (n₁ - 1) / 2) :
    kappaInt n₁ (q * n₁ - a₀) = a₀ := by
  have ha0_lt : a₀ < n₁ := by omega
  have hrew : q * n₁ - a₀ = (q - 1) * n₁ + (n₁ - a₀) := by
    have hq1 : q = (q - 1) + 1 := (Nat.sub_add_cancel hq).symm
    conv_lhs => rw [hq1, Nat.add_mul, Nat.one_mul]
    omega
  have hsub_lt : n₁ - a₀ < n₁ := by omega
  have hmod : (q * n₁ - a₀) % n₁ = n₁ - a₀ := by
    rw [hrew, Nat.mul_add_mod_of_lt hsub_lt]
  rw [kappaInt_def, hmod]
  omega

/-- For odd `n`, divisor `d ∣ n` with `n₁ = n / d`, and `1 ≤ a₀ ≤ (n₁ - 1) / 2`, the lift fiber
`liftFiber n n₁ a₀` has exact cardinality `d`. -/
theorem card_liftFiber {n d a₀ : ℕ} (hodd : Odd n) (hd : d ∣ n) (ha0_pos : 1 ≤ a₀)
    (ha0_le : a₀ ≤ (n / d - 1) / 2) :
    (liftFiber n (n / d) a₀).card = d := by
  let n₁ := n / d
  have hdn : d * n₁ = n := Nat.mul_div_cancel' hd
  have hodd_d : Odd d := hodd.of_dvd_nat hd
  have hodd_n₁ : Odd n₁ := hodd.of_dvd_nat (Nat.div_dvd_of_dvd hd)
  have hn₁_pos : 0 < n₁ := hodd_n₁.pos
  obtain ⟨u, hu⟩ := hodd_d
  obtain ⟨v, hv⟩ := hodd_n₁
  have hv_eq : (n₁ - 1) / 2 = v := by omega
  have hn_eq : (n - 1) / 2 = u * n₁ + v := by
    have : n = 2 * (u * n₁ + v) + 1 := by
      calc n = d * n₁ := hdn.symm
        _ = (2 * u + 1) * n₁ := by rw [hu]
        _ = 2 * (u * n₁) + n₁ := by ring
        _ = 2 * (u * n₁) + (2 * v + 1) := by rw [hv]
        _ = 2 * (u * n₁ + v) + 1 := by ring
    omega
  let g : Fin d → ℕ := fun t ↦
    if t.1 ≤ u then t.1 * n₁ + a₀ else (t.1 - u) * n₁ - a₀
  have hcard_d : (Finset.univ : Finset (Fin d)).card = d := Finset.card_fin d
  conv_rhs => rw [← hcard_d]
  refine (Finset.card_bij (fun t _ ↦ g t) (fun t _ ↦ ?_) (fun t₁ _ t₂ _ heq ↦ ?_)
    (fun b hb ↦ ?_)).symm
  · rw [mem_liftFiber_iff]
    dsimp only [g]
    split_ifs with ht
    · refine ⟨by omega, ?_, kappaInt_pos_shift_add ha0_pos ha0_le⟩
      calc t.1 * n₁ + a₀ ≤ u * n₁ + a₀ := Nat.add_le_add_right (Nat.mul_le_mul_right n₁ ht) a₀
        _ ≤ u * n₁ + v := by omega
        _ = (n - 1) / 2 := hn_eq.symm
    · have htu_ge : 1 ≤ t.1 - u := by omega
      have htu_le : t.1 - u ≤ u := by have := t.isLt; omega
      have ha0_lt_n1 : a₀ < n₁ := by omega
      have hlo : 1 ≤ (t.1 - u) * n₁ - a₀ := by
        have h1 : n₁ ≤ (t.1 - u) * n₁ := Nat.le_mul_of_pos_left n₁ htu_ge
        omega
      have hhi : (t.1 - u) * n₁ - a₀ ≤ (n - 1) / 2 := by
        have h1 : (t.1 - u) * n₁ ≤ u * n₁ := Nat.mul_le_mul_right n₁ htu_le
        omega
      exact ⟨hlo, hhi, kappaInt_pos_shift_sub htu_ge ha0_pos ha0_le⟩
  · have hmod_g : ∀ t : Fin d, g t % n₁ = if t.1 ≤ u then a₀ else n₁ - a₀ := fun t ↦ by
      dsimp only [g]
      split_ifs with ht
      · exact Nat.mul_add_mod_of_lt (by omega : a₀ < n₁)
      · have htu_ge : 1 ≤ t.1 - u := by omega
        have hrew : (t.1 - u) * n₁ - a₀ = (t.1 - u - 1) * n₁ + (n₁ - a₀) := by
          have h1 : t.1 - u = (t.1 - u - 1) + 1 := (Nat.sub_add_cancel htu_ge).symm
          conv_lhs => rw [h1, Nat.add_mul, Nat.one_mul]
          omega
        rw [hrew, Nat.mul_add_mod_of_lt (by omega : n₁ - a₀ < n₁)]
    have hmod_eq : g t₁ % n₁ = g t₂ % n₁ := congrArg (· % n₁) heq
    rw [hmod_g t₁, hmod_g t₂] at hmod_eq
    dsimp only [g] at heq
    by_cases ht₁ : t₁.1 ≤ u <;> by_cases ht₂ : t₂.1 ≤ u
    · simp only [ht₁, ht₂, ↓reduceIte] at heq
      have hmul : t₁.1 * n₁ = t₂.1 * n₁ := by omega
      exact Fin.ext (Nat.mul_right_cancel hn₁_pos hmul)
    · simp only [ht₁, ht₂, ↓reduceIte] at hmod_eq
      omega
    · simp only [ht₁, ht₂, ↓reduceIte] at hmod_eq
      omega
    · simp only [ht₁, ht₂, ↓reduceIte] at heq
      have h1 : 1 ≤ t₁.1 - u := by omega
      have h2 : 1 ≤ t₂.1 - u := by omega
      have h1_ge : n₁ ≤ (t₁.1 - u) * n₁ := Nat.le_mul_of_pos_left n₁ h1
      have h2_ge : n₁ ≤ (t₂.1 - u) * n₁ := Nat.le_mul_of_pos_left n₁ h2
      have hmul : (t₁.1 - u) * n₁ = (t₂.1 - u) * n₁ := by omega
      have hsub := Nat.mul_right_cancel hn₁_pos hmul
      exact Fin.ext (by omega)
  · rw [mem_liftFiber_iff] at hb
    obtain ⟨hb1, hb_le, hkap⟩ := hb
    rw [hn_eq] at hb_le
    change kappaInt n₁ b = a₀ at hkap
    rw [kappaInt_def] at hkap
    have hmod_lt : b % n₁ < n₁ := Nat.mod_lt b hn₁_pos
    have hdiv_mod : (b / n₁) * n₁ + b % n₁ = b := by
      simpa [mul_comm] using Nat.div_add_mod b n₁
    rcases le_or_gt (b % n₁) (n₁ - b % n₁) with hle | hgt
    · rw [min_eq_left hle] at hkap
      have hq_le : b / n₁ ≤ u := by
        by_contra hq_gt
        have hq1 : u + 1 ≤ b / n₁ := by omega
        have hmul_le : (u + 1) * n₁ ≤ (b / n₁) * n₁ := Nat.mul_le_mul_right n₁ hq1
        have hlow : (u + 1) * n₁ = u * n₁ + n₁ := by ring
        omega
      refine ⟨⟨b / n₁, by omega⟩, Finset.mem_univ _, ?_⟩
      dsimp only [g]
      have hle_u : (⟨b / n₁, by omega⟩ : Fin d).1 ≤ u := hq_le
      simp only [hle_u, ↓reduceIte]
      omega
    · rw [min_eq_right hgt.le] at hkap
      have hmod_eq : b % n₁ = n₁ - a₀ := by omega
      have hq_lt : b / n₁ < u := by
        by_contra hq_ge
        have hq1 : u ≤ b / n₁ := by omega
        have hmul_le : u * n₁ ≤ (b / n₁) * n₁ := Nat.mul_le_mul_right n₁ hq1
        omega
      have ha0_lt : a₀ < n₁ := by
        dsimp only [n₁] at ha0_le ⊢
        omega
      let tv := u + 1 + b / n₁
      have htv_lt : tv < d := by dsimp only [tv]; omega
      let t : Fin d := ⟨tv, htv_lt⟩
      refine ⟨t, Finset.mem_univ _, ?_⟩
      dsimp only [g]
      have ht_val : t.1 = u + 1 + b / n₁ := rfl
      have hnot_u : ¬ t.1 ≤ u := by
        rw [ht_val, add_assoc]
        exact Nat.not_le_of_gt (Nat.lt_add_of_pos_right (Nat.add_pos_left Nat.zero_lt_one _))
      simp only [hnot_u, ↓reduceIte]
      have hsub_u : t.1 - u = b / n₁ + 1 := by
        rw [ht_val, add_assoc, Nat.add_sub_cancel_left, add_comm]
      rw [hsub_u, Nat.add_mul, Nat.one_mul, Nat.add_sub_assoc ha0_lt.le, ← hmod_eq, hdiv_mod]

private lemma cos_two_pi_lift_eq {n m b a₀ : ℕ} (hodd : Odd n)
    (hkap : kappaInt (n / Nat.gcd m n) b = a₀) (ha0_le : a₀ ≤ (n / Nat.gcd m n - 1) / 2) :
    Real.cos (2 * Real.pi * (m : ℝ) * (b : ℝ) / (n : ℝ)) =
      Real.cos (2 * Real.pi * ((m / Nat.gcd m n : ℕ) : ℝ) * (a₀ : ℝ) /
        ((n / Nat.gcd m n : ℕ) : ℝ)) := by
  let d := Nat.gcd m n
  let n₁ := n / d
  let m₁ := m / d
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right m hodd.pos
  have hodd_n₁ : Odd n₁ := odd_div_gcd hodd m
  have hdm : d ∣ m := Nat.gcd_dvd_left m n
  have hdn : d ∣ n := Nat.gcd_dvd_right m n
  have hm_eq : (m : ℝ) = (d : ℝ) * (m₁ : ℝ) := by exact_mod_cast (Nat.mul_div_cancel' hdm).symm
  have hn_eq : (n : ℝ) = (d : ℝ) * (n₁ : ℝ) := by exact_mod_cast (Nat.mul_div_cancel' hdn).symm
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  have hred : 2 * Real.pi * (m : ℝ) * (b : ℝ) / (n : ℝ) =
      2 * Real.pi * (((m₁ * b : ℕ) : ℝ) / (n₁ : ℝ)) := by
    rw [hm_eq, hn_eq, Nat.cast_mul]
    field_simp [hd_ne]
  have ha0_lt : a₀ < n₁ := by
    obtain ⟨t, ht⟩ := hodd_n₁
    dsimp only [n₁, d] at ht ha0_le ⊢
    omega
  have ha0_kap : kappaInt n₁ a₀ = a₀ := by
    rw [kappaInt_def, Nat.mod_eq_of_lt ha0_lt]
    obtain ⟨t, ht⟩ := hodd_n₁
    dsimp only [n₁, d] at ht ha0_le ⊢
    omega
  have hzb : (b : ZMod n₁) = (a₀ : ZMod n₁) ∨ (b : ZMod n₁) = -(a₀ : ZMod n₁) :=
    (kappaInt_eq_iff_zmod hodd_n₁.pos b a₀).mp (hkap.trans ha0_kap.symm)
  have hzm : ((m₁ * b : ℕ) : ZMod n₁) = ((m₁ * a₀ : ℕ) : ZMod n₁) ∨
      ((m₁ * b : ℕ) : ZMod n₁) = -((m₁ * a₀ : ℕ) : ZMod n₁) := by
    rcases hzb with h1 | h2
    · left; push_cast; rw [h1]
    · right; push_cast; rw [h2, mul_neg]
  have hkap_m : kappaInt n₁ (m₁ * b) = kappaInt n₁ (m₁ * a₀) :=
    (kappaInt_eq_iff_zmod hodd_n₁.pos (m₁ * b) (m₁ * a₀)).mpr hzm
  have hkappa : kappa (((m₁ * b : ℕ) : ℝ) / (n₁ : ℝ)) =
      kappa (((m₁ * a₀ : ℕ) : ℝ) / (n₁ : ℝ)) := by
    rw [kappa_div_eq_kappaInt_div hodd_n₁.pos, kappa_div_eq_kappaInt_div hodd_n₁.pos, hkap_m]
  calc Real.cos (2 * Real.pi * (m : ℝ) * (b : ℝ) / (n : ℝ))
      = Real.cos (2 * Real.pi * (((m₁ * b : ℕ) : ℝ) / (n₁ : ℝ))) := by rw [hred]
    _ = Real.cos (2 * Real.pi * kappa (((m₁ * b : ℕ) : ℝ) / (n₁ : ℝ))) :=
        (cos_two_pi_kappa _).symm
    _ = Real.cos (2 * Real.pi * kappa (((m₁ * a₀ : ℕ) : ℝ) / (n₁ : ℝ))) := by rw [hkappa]
    _ = Real.cos (2 * Real.pi * (((m₁ * a₀ : ℕ) : ℝ) / (n₁ : ℝ))) := cos_two_pi_kappa _
    _ = Real.cos (2 * Real.pi * (m₁ : ℝ) * (a₀ : ℝ) / (n₁ : ℝ)) := by
        rw [Nat.cast_mul]; ring_nf

/-- When `Nat.Coprime m₁ n₁`, `S'^+(n₁, k, m₁) = S'(n₁, k, m₁)`. -/
theorem slicePosGood_eq_sliceGood_of_coprime {n₁ k m₁ : ℕ} (hcop : Nat.Coprime m₁ n₁) :
    slicePosGood n₁ k m₁ = sliceGood n₁ k m₁ := by
  ext a
  rw [mem_slicePosGood_iff]
  refine ⟨fun h ↦ h.1, fun ha ↦ ⟨ha, fun i hdvd ↦ ?_⟩⟩
  rw [hcop.gcd_eq_one, Nat.div_one] at hdvd
  have ha_ord := (mem_orderedTuples_iff n₁ k a).mp ((mem_sliceGood_iff n₁ k m₁ a).mp ha).2.1
  have hai := ha_ord.2 i
  have hle := Nat.le_of_dvd hai.1 hdvd
  omega

private noncomputable def liftFiberMap (k : ℕ) (b : Fin k → ℕ) : Fin k → ℕ := by
  classical
  exact if h : (Finset.univ.image b).card = k then
    ⇑((Finset.univ.image b).orderEmbOfFin h)
  else 0

private lemma liftFiberMap_eq_orderEmb {k : ℕ} {b : Fin k → ℕ}
    (hcard : (Finset.univ.image b).card = k) :
    liftFiberMap k b = ⇑((Finset.univ.image b).orderEmbOfFin hcard) := by
  classical
  simp only [liftFiberMap, hcard, ↓reduceDIte]

private lemma orderEmbOfFin_range_eq {s : Finset ℕ} {k : ℕ} (hs : s.card = k) :
    Set.range (⇑(s.orderEmbOfFin hs)) = (s : Set ℕ) := by
  ext x
  simp only [Set.mem_range, Finset.mem_coe]
  exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ Finset.orderEmbOfFin_mem s hs i, fun hx ↦ by
    obtain ⟨i, hi⟩ := (s.orderIsoOfFin hs).surjective ⟨x, hx⟩
    exact ⟨i, congrArg Subtype.val hi⟩⟩

private lemma liftFiberMap_mem {n k m : ℕ} (hodd : Odd n) (hm : 1 ≤ m) (p : ℝ → Prop)
    [DecidablePred p] (q : Σ _a : Fin k → ℕ, Fin k → ℕ)
    (hq : q ∈ ((slicePosGood (n / Nat.gcd m n) k (m / Nat.gcd m n)).filter fun a ↦
        p (tauSum (n / Nat.gcd m n) k (m / Nat.gcd m n) a)).sigma fun a ↦
      Fintype.piFinset fun i : Fin k ↦ liftFiber n (n / Nat.gcd m n) (a i)) :
    liftFiberMap k q.2 ∈ (slicePosGood n k m).filter fun c ↦ p (tauSum n k m c) := by
  let d := Nat.gcd m n
  let n₁ := n / d
  let m₁ := m / d
  have hodd_n₁ : Odd n₁ := odd_div_gcd hodd m
  have ha_S₁ := (Finset.mem_sigma.mp hq).1
  have ha_ord := (mem_orderedTuples_iff n₁ k q.1).mp ((mem_sliceGood_iff n₁ k m₁ q.1).mp
    ((mem_slicePosGood_iff n₁ k m₁ q.1).mp (Finset.mem_filter.mp ha_S₁).1).1).2.1
  have hp_a : p (tauSum n₁ k m₁ q.1) := (Finset.mem_filter.mp ha_S₁).2
  have hb_mem : ∀ i, q.2 i ∈ liftFiber n n₁ (q.1 i) :=
    Fintype.mem_piFinset.mp (Finset.mem_sigma.mp hq).2
  have hinj_b : Function.Injective q.2 := fun i j hij ↦ by
    have hi := (mem_liftFiber_iff n n₁ (q.1 i) (q.2 i)).mp (hb_mem i)
    have hj := (mem_liftFiber_iff n n₁ (q.1 j) (q.2 j)).mp (hb_mem j)
    exact ha_ord.1.injective (hi.2.2.symm.trans ((congrArg (kappaInt n₁) hij).trans hj.2.2))
  have hcard_b : (Finset.univ.image q.2).card = k := by
    rw [Finset.card_image_of_injective _ hinj_b, Finset.card_fin]
  rw [liftFiberMap_eq_orderEmb hcard_b]
  let c := ⇑((Finset.univ.image q.2).orderEmbOfFin hcard_b)
  have hc_img : Finset.univ.image c = Finset.univ.image q.2 := by
    have hr : (Finset.univ.image c : Set ℕ) = (Finset.univ.image q.2 : Set ℕ) := by
      simp [Finset.coe_image, c]
    exact Finset.coe_injective hr
  have hc_mem_b : ∀ u : Fin k, ∃ i : Fin k, c u = q.2 i := fun u ↦ by
    have hu : c u ∈ Finset.univ.image q.2 := by
      rw [← hc_img]; exact Finset.mem_image_of_mem c (Finset.mem_univ u)
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hu
    exact ⟨i, hi.symm⟩
  have hc_ord : c ∈ orderedTuples n k := by
    rw [mem_orderedTuples_iff]
    refine ⟨((Finset.univ.image q.2).orderEmbOfFin hcard_b).strictMono, fun u ↦ ?_⟩
    obtain ⟨i, hi⟩ := hc_mem_b u
    have hb := (mem_liftFiber_iff n n₁ (q.1 i) (q.2 i)).mp (hb_mem i)
    exact ⟨hi ▸ hb.1, hi ▸ hb.2.1⟩
  have hc_good : c ∈ sliceGood n k m := by
    rw [mem_sliceGood_iff]
    refine ⟨by omega, hc_ord, fun u v huv ↦ ?_⟩
    obtain ⟨i, hi⟩ := hc_mem_b u
    obtain ⟨j, hj⟩ := hc_mem_b v
    have hne_ij : i ≠ j := by
      rintro rfl
      have hlt : c u < c v := ((mem_orderedTuples_iff n k c).mp hc_ord).1 huv
      omega
    have hbi := (mem_liftFiber_iff n n₁ (q.1 i) (q.2 i)).mp (hb_mem i)
    have hbj := (mem_liftFiber_iff n n₁ (q.1 j) (q.2 j)).mp (hb_mem j)
    have hkap_ne : kappaInt n₁ (c u) ≠ kappaInt n₁ (c v) := by
      rw [hi, hj, hbi.2.2, hbj.2.2]
      exact ha_ord.1.injective.ne hne_ij
    change (c u : ZMod n₁) ≠ (c v : ZMod n₁) ∧ (c u : ZMod n₁) ≠ -(c v : ZMod n₁)
    have hnot := mt (kappaInt_eq_iff_zmod hodd_n₁.pos (c u) (c v)).mpr hkap_ne
    push Not at hnot
    exact hnot
  have hc_pos : c ∈ slicePosGood n k m := by
    rw [mem_slicePosGood_iff]
    refine ⟨hc_good, fun u hdvd ↦ ?_⟩
    obtain ⟨i, hi⟩ := hc_mem_b u
    have hbi := (mem_liftFiber_iff n n₁ (q.1 i) (q.2 i)).mp (hb_mem i)
    have hmod0 : (q.2 i) % n₁ = 0 := Nat.dvd_iff_mod_eq_zero.mp (hi ▸ hdvd)
    have hkap0 : kappaInt n₁ (q.2 i) = 0 := by rw [kappaInt_def, hmod0]; simp
    have ha1 := (ha_ord.2 i).1
    omega
  have hc_tau : tauSum n k m c = tauSum n₁ k m₁ q.1 := by
    let gcos : ℕ → ℝ := fun x ↦ Real.cos (2 * Real.pi * (m : ℝ) * (x : ℝ) / (n : ℝ))
    have hinj_c : Function.Injective c := ((mem_orderedTuples_iff n k c).mp hc_ord).1.injective
    calc tauSum n k m c
        = ∑ u : Fin k, gcos (c u) := tauSum_def n k m c
      _ = ∑ x ∈ Finset.univ.image c, gcos x := by rw [Finset.sum_image (fun u _ v _ h ↦ hinj_c h)]
      _ = ∑ x ∈ Finset.univ.image q.2, gcos x := by rw [hc_img]
      _ = ∑ i : Fin k, gcos (q.2 i) := by rw [Finset.sum_image (fun i _ j _ h ↦ hinj_b h)]
      _ = ∑ i : Fin k, Real.cos (2 * Real.pi * (m₁ : ℝ) * (q.1 i : ℝ) / (n₁ : ℝ)) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hbi := (mem_liftFiber_iff n n₁ (q.1 i) (q.2 i)).mp (hb_mem i)
          exact cos_two_pi_lift_eq hodd hbi.2.2 (ha_ord.2 i).2
      _ = tauSum n₁ k m₁ q.1 := (tauSum_def n₁ k m₁ q.1).symm
  exact Finset.mem_filter.mpr ⟨hc_pos, hc_tau ▸ hp_a⟩

private lemma liftFiberMap_inj {n k m : ℕ} (p : ℝ → Prop) [DecidablePred p]
    (q₁ q₂ : Σ _a : Fin k → ℕ, Fin k → ℕ)
    (hq₁ : q₁ ∈ ((slicePosGood (n / Nat.gcd m n) k (m / Nat.gcd m n)).filter fun a ↦
        p (tauSum (n / Nat.gcd m n) k (m / Nat.gcd m n) a)).sigma fun a ↦
      Fintype.piFinset fun i : Fin k ↦ liftFiber n (n / Nat.gcd m n) (a i))
    (hq₂ : q₂ ∈ ((slicePosGood (n / Nat.gcd m n) k (m / Nat.gcd m n)).filter fun a ↦
        p (tauSum (n / Nat.gcd m n) k (m / Nat.gcd m n) a)).sigma fun a ↦
      Fintype.piFinset fun i : Fin k ↦ liftFiber n (n / Nat.gcd m n) (a i))
    (heq : liftFiberMap k q₁.2 = liftFiberMap k q₂.2) :
    q₁ = q₂ := by
  let n₁ := n / Nat.gcd m n
  let m₁ := m / Nat.gcd m n
  have ha₁_ord := (mem_orderedTuples_iff n₁ k q₁.1).mp ((mem_sliceGood_iff n₁ k m₁ q₁.1).mp
    ((mem_slicePosGood_iff n₁ k m₁ q₁.1).mp
      (Finset.mem_filter.mp (Finset.mem_sigma.mp hq₁).1).1).1).2.1
  have ha₂_ord := (mem_orderedTuples_iff n₁ k q₂.1).mp ((mem_sliceGood_iff n₁ k m₁ q₂.1).mp
    ((mem_slicePosGood_iff n₁ k m₁ q₂.1).mp
      (Finset.mem_filter.mp (Finset.mem_sigma.mp hq₂).1).1).1).2.1
  have hb₁_mem : ∀ i, q₁.2 i ∈ liftFiber n n₁ (q₁.1 i) :=
    Fintype.mem_piFinset.mp (Finset.mem_sigma.mp hq₁).2
  have hb₂_mem : ∀ i, q₂.2 i ∈ liftFiber n n₁ (q₂.1 i) :=
    Fintype.mem_piFinset.mp (Finset.mem_sigma.mp hq₂).2
  have hinj₁ : Function.Injective q₁.2 := fun i j hij ↦ by
    have hi := (mem_liftFiber_iff n n₁ (q₁.1 i) (q₁.2 i)).mp (hb₁_mem i)
    have hj := (mem_liftFiber_iff n n₁ (q₁.1 j) (q₁.2 j)).mp (hb₁_mem j)
    exact ha₁_ord.1.injective (hi.2.2.symm.trans ((congrArg (kappaInt n₁) hij).trans hj.2.2))
  have hinj₂ : Function.Injective q₂.2 := fun i j hij ↦ by
    have hi := (mem_liftFiber_iff n n₁ (q₂.1 i) (q₂.2 i)).mp (hb₂_mem i)
    have hj := (mem_liftFiber_iff n n₁ (q₂.1 j) (q₂.2 j)).mp (hb₂_mem j)
    exact ha₂_ord.1.injective (hi.2.2.symm.trans ((congrArg (kappaInt n₁) hij).trans hj.2.2))
  have hc₁ : (Finset.univ.image q₁.2).card = k := by
    rw [Finset.card_image_of_injective _ hinj₁, Finset.card_fin]
  have hc₂ : (Finset.univ.image q₂.2).card = k := by
    rw [Finset.card_image_of_injective _ hinj₂, Finset.card_fin]
  rw [liftFiberMap_eq_orderEmb hc₁, liftFiberMap_eq_orderEmb hc₂] at heq
  have himg_eq : Finset.univ.image q₁.2 = Finset.univ.image q₂.2 := by
    have hset := congrArg Set.range heq
    rw [orderEmbOfFin_range_eq hc₁, orderEmbOfFin_range_eq hc₂] at hset
    exact Finset.coe_injective hset
  have himg_a : Finset.univ.image q₁.1 = Finset.univ.image q₂.1 := by
    ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    have hiff : ∀ (a b : Fin k → ℕ), (∀ i, b i ∈ liftFiber n n₁ (a i)) →
        ((∃ i, a i = y) ↔ y ∈ (Finset.univ.image b).image (kappaInt n₁)) := by
      intro a b hb
      simp only [Finset.mem_image, Finset.mem_univ, true_and, exists_exists_eq_and]
      exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, ((mem_liftFiber_iff n n₁ (a i) (b i)).mp (hb i)).2.2.trans hi⟩,
        fun ⟨i, hi⟩ ↦ ⟨i, ((mem_liftFiber_iff n n₁ (a i) (b i)).mp (hb i)).2.2.symm.trans hi⟩⟩
    rw [hiff q₁.1 q₁.2 hb₁_mem, hiff q₂.1 q₂.2 hb₂_mem, himg_eq]
  have ha_eq : q₁.1 = q₂.1 := by
    have hrange : Set.range q₁.1 = Set.range q₂.1 := by
      have hc := congrArg (fun s : Finset ℕ ↦ (s : Set ℕ)) himg_a
      simpa [Finset.coe_image] using hc
    exact (ha₁_ord.1.range_inj_of_wellFoundedLT ha₂_ord.1).mp hrange
  have hb_eq : q₁.2 = q₂.2 := by
    ext i
    have hi : q₁.2 i ∈ Finset.univ.image q₂.2 := by
      rw [← himg_eq]; exact Finset.mem_image_of_mem q₁.2 (Finset.mem_univ i)
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hi
    have hb₁ := (mem_liftFiber_iff n n₁ (q₁.1 i) (q₁.2 i)).mp (hb₁_mem i)
    have hb₂ := (mem_liftFiber_iff n n₁ (q₂.1 j) (q₂.2 j)).mp (hb₂_mem j)
    have haj : q₂.1 j = q₂.1 i := by
      calc q₂.1 j = kappaInt n₁ (q₂.2 j) := hb₂.2.2.symm
        _ = kappaInt n₁ (q₁.2 i) := by rw [hj]
        _ = q₁.1 i := hb₁.2.2
        _ = q₂.1 i := congrFun ha_eq i
    exact hj.symm.trans (congrArg q₂.2 (ha₂_ord.1.injective haj))
  exact Sigma.ext ha_eq (heq_of_eq hb_eq)

private lemma liftFiberMap_surj {n k m : ℕ} (hodd : Odd n) (hm : 1 ≤ m) (p : ℝ → Prop)
    [DecidablePred p] (c : Fin k → ℕ)
    (hc : c ∈ (slicePosGood n k m).filter fun c ↦ p (tauSum n k m c)) :
    ∃ q ∈ ((slicePosGood (n / Nat.gcd m n) k (m / Nat.gcd m n)).filter fun a ↦
        p (tauSum (n / Nat.gcd m n) k (m / Nat.gcd m n) a)).sigma fun a ↦
      Fintype.piFinset fun i : Fin k ↦ liftFiber n (n / Nat.gcd m n) (a i),
      liftFiberMap k q.2 = c := by
  let d := Nat.gcd m n
  let n₁ := n / d
  let m₁ := m / d
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right m hodd.pos
  have hm1_pos : 1 ≤ m₁ := Nat.div_pos (Nat.le_of_dvd hm (Nat.gcd_dvd_left m n)) hd_pos
  have hodd_n₁ : Odd n₁ := odd_div_gcd hodd m
  have hcop : Nat.Coprime m₁ n₁ := Nat.coprime_div_gcd_div_gcd hd_pos
  obtain ⟨hc_pos, hpc⟩ := Finset.mem_filter.mp hc
  obtain ⟨hc_good, hc_ndvd⟩ := (mem_slicePosGood_iff n k m c).mp hc_pos
  have hc_ord := (mem_orderedTuples_iff n k c).mp ((mem_sliceGood_iff n k m c).mp hc_good).2.1
  have hc_inj_kap : Function.Injective fun j : Fin k ↦ kappaInt n₁ (c j) := by
    intro j₁ j₂ heq
    rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
    · have hbad := ((mem_sliceGood_iff n k m c).mp hc_good).2.2 j₁ j₂ hlt
      rcases (kappaInt_eq_iff_zmod hodd_n₁.pos (c j₁) (c j₂)).mp heq with h1 | h2
      · exact absurd h1 hbad.1
      · exact absurd h2 hbad.2
    · rfl
    · have hbad := ((mem_sliceGood_iff n k m c).mp hc_good).2.2 j₂ j₁ hgt
      rcases (kappaInt_eq_iff_zmod hodd_n₁.pos (c j₁) (c j₂)).mp heq with h1 | h2
      · exact absurd h1.symm hbad.1
      · exact absurd (neg_eq_iff_eq_neg.mp h2.symm) hbad.2
  let Sa := Finset.univ.image fun j : Fin k ↦ kappaInt n₁ (c j)
  have hSa_card : Sa.card = k := by
    rw [Finset.card_image_of_injective _ hc_inj_kap, Finset.card_fin]
  let a : Fin k → ℕ := ⇑(Sa.orderEmbOfFin hSa_card)
  have ha_ord : a ∈ orderedTuples n₁ k := by
    rw [mem_orderedTuples_iff]
    refine ⟨(Sa.orderEmbOfFin hSa_card).strictMono, fun i ↦ ?_⟩
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (Finset.orderEmbOfFin_mem Sa hSa_card i)
    change 1 ≤ (Sa.orderEmbOfFin hSa_card) i ∧ (Sa.orderEmbOfFin hSa_card) i ≤ (n₁ - 1) / 2
    rw [← hj]
    refine ⟨Nat.pos_of_ne_zero fun h0 ↦ hc_ndvd j ?_, ?_⟩
    · have hmod : c j % n₁ = 0 := by
        have hlt := Nat.mod_lt (c j) hodd_n₁.pos
        rw [kappaInt_def] at h0
        omega
      exact Nat.dvd_of_mod_eq_zero hmod
    · have hlt := two_mul_kappaInt_lt_of_odd hodd_n₁ (c j)
      omega
  have ha_pos : a ∈ slicePosGood n₁ k m₁ := by
    rw [slicePosGood_eq_sliceGood_of_coprime hcop,
      sliceGood_eq_orderedTuples_of_coprime hodd_n₁ hm1_pos hcop]
    exact ha_ord
  have hex_b : ∀ i : Fin k, ∃ j : Fin k, kappaInt n₁ (c j) = a i := fun i ↦ by
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (Finset.orderEmbOfFin_mem Sa hSa_card i)
    exact ⟨j, hj⟩
  let b : Fin k → ℕ := fun i ↦ c (Classical.choose (hex_b i))
  have hb_mem : ∀ i : Fin k, b i ∈ liftFiber n n₁ (a i) := fun i ↦ by
    rw [mem_liftFiber_iff]
    exact ⟨(hc_ord.2 _).1, (hc_ord.2 _).2, Classical.choose_spec (hex_b i)⟩
  have hb_img : Finset.univ.image b = Finset.univ.image c := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨Classical.choose (hex_b i), rfl⟩
    · rintro ⟨j, rfl⟩
      have hmem : kappaInt n₁ (c j) ∈ Sa := Finset.mem_image_of_mem _ (Finset.mem_univ j)
      obtain ⟨i, hi⟩ := (Sa.orderIsoOfFin hSa_card).surjective ⟨kappaInt n₁ (c j), hmem⟩
      have hj_eq : Classical.choose (hex_b i) = j :=
        hc_inj_kap ((Classical.choose_spec (hex_b i)).trans (congrArg Subtype.val hi))
      exact ⟨i, by simp only [b, hj_eq]⟩
  have hinj_b : Function.Injective b := fun i₁ i₂ heq ↦ by
    have h1 := ((mem_liftFiber_iff n n₁ (a i₁) (b i₁)).mp (hb_mem i₁)).2.2
    have h2 := ((mem_liftFiber_iff n n₁ (a i₂) (b i₂)).mp (hb_mem i₂)).2.2
    exact (mem_orderedTuples_iff n₁ k a).mp ha_ord |>.1.injective
      (h1.symm.trans ((congrArg (kappaInt n₁) heq).trans h2))
  have ha_tau : tauSum n₁ k m₁ a = tauSum n k m c := by
    let gcos : ℕ → ℝ := fun x ↦ Real.cos (2 * Real.pi * (m : ℝ) * (x : ℝ) / (n : ℝ))
    symm
    calc tauSum n k m c
        = ∑ u : Fin k, gcos (c u) := tauSum_def n k m c
      _ = ∑ x ∈ Finset.univ.image c, gcos x := by
          rw [Finset.sum_image (fun u _ v _ h ↦ hc_ord.1.injective h)]
      _ = ∑ x ∈ Finset.univ.image b, gcos x := by rw [hb_img]
      _ = ∑ i : Fin k, gcos (b i) := by rw [Finset.sum_image (fun i _ j _ h ↦ hinj_b h)]
      _ = ∑ i : Fin k, Real.cos (2 * Real.pi * (m₁ : ℝ) * (a i : ℝ) / (n₁ : ℝ)) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hbi := (mem_liftFiber_iff n n₁ (a i) (b i)).mp (hb_mem i)
          exact cos_two_pi_lift_eq hodd hbi.2.2 (((mem_orderedTuples_iff n₁ k a).mp ha_ord).2 i).2
      _ = tauSum n₁ k m₁ a := (tauSum_def n₁ k m₁ a).symm
  refine ⟨⟨a, b⟩, Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨ha_pos, ha_tau.symm ▸ hpc⟩,
    Fintype.mem_piFinset.mpr hb_mem⟩, ?_⟩
  have hcard_b : (Finset.univ.image b).card = k := by
    rw [Finset.card_image_of_injective _ hinj_b, Finset.card_fin]
  rw [liftFiberMap_eq_orderEmb hcard_b]
  have hrange_eq :
      Set.range (⇑((Finset.univ.image b).orderEmbOfFin hcard_b)) = Set.range c := by
    rw [orderEmbOfFin_range_eq hcard_b, hb_img]
    simp [Finset.coe_image]
  exact ((Finset.univ.image b).orderEmbOfFin hcard_b).strictMono.range_inj_of_wellFoundedLT
    hc_ord.1 |>.mp hrange_eq

/-- For `p : ℝ → Prop`, odd `n`, and `1 ≤ m`,
`# {c ∈ S'^+(n, k, m) | p (τ_m(c))} = (gcd m n)^k * # {a ∈ S'^+(n₁, k, m₁) | p (τ_{m₁}(a))}`
where `n₁ = n / gcd m n` and `m₁ = m / gcd m n`. -/
theorem card_slicePosGood_filter_eq {n k m : ℕ} (hodd : Odd n) (hm : 1 ≤ m) (p : ℝ → Prop)
    [DecidablePred p] :
    ((slicePosGood n k m).filter fun c ↦ p (tauSum n k m c)).card =
      (Nat.gcd m n) ^ k *
        ((slicePosGood (n / Nat.gcd m n) k (m / Nat.gcd m n)).filter fun a ↦
          p (tauSum (n / Nat.gcd m n) k (m / Nat.gcd m n) a)).card := by
  let d := Nat.gcd m n
  let n₁ := n / d
  let m₁ := m / d
  have hdn : d ∣ n := Nat.gcd_dvd_right m n
  let S₁ := (slicePosGood n₁ k m₁).filter fun a ↦ p (tauSum n₁ k m₁ a)
  let dom := S₁.sigma fun a ↦ Fintype.piFinset fun i : Fin k ↦ liftFiber n n₁ (a i)
  have hdom_card : dom.card = d ^ k * S₁.card := by
    rw [Finset.card_sigma]
    have hfiber_card : ∀ a ∈ S₁,
        (Fintype.piFinset fun i : Fin k ↦ liftFiber n n₁ (a i)).card = d ^ k := by
      intro a ha
      have ha_pos := ((mem_slicePosGood_iff n₁ k m₁ a).mp (Finset.mem_filter.mp ha).1).1
      have ha_ord := (mem_orderedTuples_iff n₁ k a).mp
        ((mem_sliceGood_iff n₁ k m₁ a).mp ha_pos).2.1
      rw [Fintype.card_piFinset]
      calc ∏ i : Fin k, (liftFiber n n₁ (a i)).card
          = ∏ _i : Fin k, d :=
            Finset.prod_congr rfl fun i _ ↦ card_liftFiber hodd hdn (ha_ord.2 i).1 (ha_ord.2 i).2
        _ = d ^ k := by simp
    rw [Finset.sum_congr rfl hfiber_card, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [← hdom_card]
  exact (Finset.card_bij (fun (q : Σ _a : Fin k → ℕ, Fin k → ℕ) _ ↦ liftFiberMap k q.2)
    (fun q hq ↦ liftFiberMap_mem hodd hm p q hq)
    (fun q₁ hq₁ q₂ hq₂ heq ↦ liftFiberMap_inj p q₁ q₂ hq₁ hq₂ heq)
    (fun c hc ↦ by
      obtain ⟨q, hq, rfl⟩ := liftFiberMap_surj hodd hm p c hc
      exact ⟨q, hq, rfl⟩)).symm

/-- For odd `n` and `1 ≤ m`,
`#S'^+(n, k, m) = (gcd m n)^k * #S'^+(n / gcd m n, k, m / gcd m n)`. -/
theorem card_slicePosGood_eq {n k m : ℕ} (hodd : Odd n) (hm : 1 ≤ m) :
    (slicePosGood n k m).card =
      (Nat.gcd m n) ^ k * (slicePosGood (n / Nat.gcd m n) k (m / Nat.gcd m n)).card := by
  simpa using card_slicePosGood_filter_eq hodd hm (k := k) (fun _ ↦ True)

/-- For odd `n`, `1 ≤ m`, and `I : Set ℝ`,
`#S_I'^+(n, k, m) = (gcd m n)^k * #S_I'^+(n / gcd m n, k, m / gcd m n)`. -/
theorem card_slicePosGoodInterval_eq {n k m : ℕ} (hodd : Odd n) (hm : 1 ≤ m) (I : Set ℝ) :
    (slicePosGoodInterval n k m I).card =
      (Nat.gcd m n) ^ k *
        (slicePosGoodInterval (n / Nat.gcd m n) k (m / Nat.gcd m n) I).card := by
  rw [slicePosGoodInterval_def, slicePosGoodInterval_def]
  exact @card_slicePosGood_filter_eq n k m hodd hm (· ∈ I) (Classical.decPred _)

private lemma add_one_le_two_mul_factorial (r : ℕ) : r + 1 ≤ 2 * r.factorial := by
  induction r with
  | zero => decide
  | succ r ih =>
    rcases eq_or_ne r 0 with rfl | hr0
    · decide
    · have h2 : 2 ≤ r + 1 := by omega
      calc (r + 1) + 1 ≤ 2 * (r + 1) := by omega
        _ = (r + 1) * 2 := by ring
        _ ≤ (r + 1) * (2 * r.factorial) := Nat.mul_le_mul_left _ (by
            have := Nat.factorial_pos r; omega)
        _ = 2 * (r + 1).factorial := by rw [Nat.factorial_succ]; ring

/-- Zero-residue bound: for `1 ≤ k`, odd `n`, and any `m`,
`#S'^0(n, k, m) ≤ gcd m n * n ^ (k - 1)`. -/
theorem card_sliceZeroGood_le {n k m : ℕ} (hk : 1 ≤ k) (hodd : Odd n) :
    (sliceZeroGood n k m).card ≤ Nat.gcd m n * n ^ (k - 1) := by
  classical
  rcases k with _ | r
  · omega
  simp only [Nat.add_sub_cancel]
  let d := Nat.gcd m n
  let n₁ := n / d
  have hdn : d ∣ n := Nat.gcd_dvd_right m n
  have hodd_n₁ : Odd n₁ := odd_div_gcd hodd m
  have hodd_d : Odd d := hodd.of_dvd_nat hdn
  have hdn_eq : d * n₁ = n := Nat.mul_div_cancel' hdn
  have hn_pos : 0 < n := hodd.pos
  let idx : (Fin (r + 1) → ℕ) → Fin (r + 1) := fun a ↦
    if h : ∃ i : Fin (r + 1), n₁ ∣ a i then Classical.choose h else 0
  let dom := (Finset.univ : Finset (Fin (r + 1))) ×ˢ Finset.Icc 1 ((d - 1) / 2) ×ˢ
    orderedTuples n r
  have hinj_dom : (sliceZeroGood n (r + 1) m).card ≤ dom.card := by
    refine Finset.card_le_card_of_injOn
      (fun a ↦ (idx a, a (idx a) / n₁, fun t ↦ a ((idx a).succAbove t)))
      (fun a ha ↦ ?_) (fun a₁ ha₁ a₂ ha₂ heq ↦ ?_)
    · rw [Finset.mem_coe, mem_sliceZeroGood_iff] at ha
      obtain ⟨ha_good, hex⟩ := ha
      have ha_ord := (mem_orderedTuples_iff n (r + 1) a).mp
        ((mem_sliceGood_iff n (r + 1) m a).mp ha_good).2.1
      have hid : n₁ ∣ a (idx a) := by
        dsimp only [idx]
        split_ifs with h
        · exact Classical.choose_spec h
        · exact absurd hex h
      have hai := ha_ord.2 (idx a)
      have hq_pos : 1 ≤ a (idx a) / n₁ := Nat.div_pos (Nat.le_of_dvd hai.1 hid) hodd_n₁.pos
      have hq_le : a (idx a) / n₁ ≤ (d - 1) / 2 := by
        obtain ⟨u, hu⟩ := hodd_d
        obtain ⟨v, hv⟩ := hodd_n₁
        have hn_eq : (n - 1) / 2 = u * n₁ + v := by
          have : n = 2 * (u * n₁ + v) + 1 := by
            calc n = d * n₁ := hdn_eq.symm
              _ = (2 * u + 1) * n₁ := by rw [hu]
              _ = 2 * (u * n₁) + (2 * v + 1) := by rw [hv]; ring
              _ = 2 * (u * n₁ + v) + 1 := by ring
          omega
        have hmul : (a (idx a) / n₁) * n₁ = a (idx a) := Nat.div_mul_cancel hid
        have hbd : (a (idx a) / n₁) * n₁ ≤ u * n₁ + v := by omega
        by_contra hgt
        have hq1 : u + 1 ≤ a (idx a) / n₁ := by omega
        have hlow : (u + 1) * n₁ ≤ (a (idx a) / n₁) * n₁ := Nat.mul_le_mul_right n₁ hq1
        have hlow2 : (u + 1) * n₁ = u * n₁ + (2 * v + 1) := by rw [hv]; ring
        omega
      have hrest : (fun t : Fin r ↦ a ((idx a).succAbove t)) ∈ orderedTuples n r := by
        rw [mem_orderedTuples_iff]
        exact ⟨fun t₁ t₂ ht ↦ ha_ord.1 (Fin.succAbove_lt_succAbove_iff.mpr ht),
          fun t ↦ ha_ord.2 ((idx a).succAbove t)⟩
      exact Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_univ _,
        Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hq_pos, hq_le⟩, hrest⟩⟩)
    · rw [Finset.mem_coe, mem_sliceZeroGood_iff] at ha₁ ha₂
      have hi_eq : idx a₁ = idx a₂ := congrArg Prod.fst heq
      have hq_eq : a₁ (idx a₁) / n₁ = a₂ (idx a₂) / n₁ := congrArg (fun x ↦ x.2.1) heq
      have hrest : (fun t : Fin r ↦ a₁ ((idx a₁).succAbove t)) =
          fun t : Fin r ↦ a₂ ((idx a₂).succAbove t) := congrArg (fun x ↦ x.2.2) heq
      have hd₁ : n₁ ∣ a₁ (idx a₁) := by
        dsimp only [idx]
        split_ifs with h
        · exact Classical.choose_spec h
        · exact absurd ha₁.2 h
      have hd₂ : n₁ ∣ a₂ (idx a₂) := by
        dsimp only [idx]
        split_ifs with h
        · exact Classical.choose_spec h
        · exact absurd ha₂.2 h
      have hval_i : a₁ (idx a₁) = a₂ (idx a₁) := by
        calc a₁ (idx a₁) = (a₁ (idx a₁) / n₁) * n₁ := (Nat.div_mul_cancel hd₁).symm
          _ = (a₂ (idx a₂) / n₁) * n₁ := by rw [hq_eq]
          _ = a₂ (idx a₂) := Nat.div_mul_cancel hd₂
          _ = a₂ (idx a₁) := by rw [hi_eq]
      ext s
      rcases eq_or_ne s (idx a₁) with rfl | hs
      · exact hval_i
      · obtain ⟨t, ht⟩ := Fin.exists_succAbove_eq hs
        have hts := congrFun hrest t
        rw [← ht]
        simpa [hi_eq] using hts
  have hdom_card : dom.card = (r + 1) * ((d - 1) / 2) * ((n - 1) / 2).choose r := by
    simp [dom, Finset.card_product, card_orderedTuples, mul_assoc]
  have hmul_fact : (sliceZeroGood n (r + 1) m).card * r.factorial ≤ d * n ^ r * r.factorial := by
    have h1 : (sliceZeroGood n (r + 1) m).card ≤
        (r + 1) * ((d - 1) / 2) * ((n - 1) / 2).choose r := hinj_dom.trans_eq hdom_card
    have hch : ((n - 1) / 2).choose r * r.factorial ≤ n ^ r := by
      calc ((n - 1) / 2).choose r * r.factorial
          = ((n - 1) / 2).descFactorial r := by
            rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
        _ ≤ ((n - 1) / 2) ^ r := Nat.descFactorial_le_pow _ _
        _ ≤ n ^ r := Nat.pow_le_pow_left (by omega) r
    have hcoeff : (r + 1) * ((d - 1) / 2) ≤ d * r.factorial := by
      have hr_fac := add_one_le_two_mul_factorial r
      have hd2 : 2 * ((d - 1) / 2) ≤ d := by omega
      calc (r + 1) * ((d - 1) / 2)
          ≤ (2 * r.factorial) * ((d - 1) / 2) := Nat.mul_le_mul_right _ hr_fac
        _ = (2 * ((d - 1) / 2)) * r.factorial := by ring
        _ ≤ d * r.factorial := Nat.mul_le_mul_right _ hd2
    calc (sliceZeroGood n (r + 1) m).card * r.factorial
        ≤ ((r + 1) * ((d - 1) / 2) * ((n - 1) / 2).choose r) * r.factorial :=
          Nat.mul_le_mul_right _ h1
      _ = ((r + 1) * ((d - 1) / 2)) * (((n - 1) / 2).choose r * r.factorial) := by ring
      _ ≤ (d * r.factorial) * n ^ r := Nat.mul_le_mul hcoeff hch
      _ = d * n ^ r * r.factorial := by ring
  exact Nat.le_of_mul_le_mul_right hmul_fact (Nat.factorial_pos r)

/-- Interval-restricted zero-residue bound: for `1 ≤ k`, odd `n`, any `m`, and any `I : Set ℝ`,
`#S_I'^0(n, k, m) ≤ gcd m n * n ^ (k - 1)`. -/
theorem card_sliceZeroGoodInterval_le {n k m : ℕ} (hk : 1 ≤ k) (hodd : Odd n) (I : Set ℝ) :
    (sliceZeroGoodInterval n k m I).card ≤ Nat.gcd m n * n ^ (k - 1) :=
  (card_sliceZeroGoodInterval_le_card_sliceZeroGood n k m I).trans
    (card_sliceZeroGood_le hk hodd)

end RepairedLemma45

/-! ### 2. Repaired Proposition 4.6 and Repaired Lemma 3.7 -/

section RepairedProp46AndLemma37

private lemma geomPoint_coprime_inj {n₁ k m₁ : ℕ} (hodd : Odd n₁) (hcop : Nat.Coprime m₁ n₁)
    {a₁ a₂ : Fin k → ℕ} (ha₁ : a₁ ∈ orderedTuples n₁ k) (ha₂ : a₂ ∈ orderedTuples n₁ k)
    {σ₁ σ₂ : Equiv.Perm (Fin k)}
    (heq : geomPoint n₁ k m₁ a₁ σ₁ = geomPoint n₁ k m₁ a₂ σ₂) :
    a₁ = a₂ ∧ σ₁ = σ₂ := by
  have ha₁_mem := (mem_orderedTuples_iff n₁ k a₁).mp ha₁
  have ha₂_mem := (mem_orderedTuples_iff n₁ k a₂).mp ha₂
  have hn1_pos : (0 : ℝ) < (n₁ : ℝ) := Nat.cast_pos.mpr hodd.pos
  have hunit : IsUnit (m₁ : ZMod n₁) := (ZMod.isUnit_iff_coprime m₁ n₁).mpr hcop
  have hcoord : ∀ i : Fin k, a₁ (σ₁ i) = a₂ (σ₂ i) := fun i ↦ by
    have hi := congrFun heq i
    rw [geomPoint_def, geomPoint_def, ← Nat.cast_mul, ← Nat.cast_mul,
      kappa_div_eq_kappaInt_div hodd.pos, kappa_div_eq_kappaInt_div hodd.pos] at hi
    have hkap : kappaInt n₁ (m₁ * a₁ (σ₁ i)) = kappaInt n₁ (m₁ * a₂ (σ₂ i)) :=
      Nat.cast_injective ((div_left_inj₀ hn1_pos.ne').mp hi)
    have hz := (kappaInt_eq_iff_zmod hodd.pos _ _).mp hkap
    have hcong : (a₁ (σ₁ i) : ZMod n₁) = (a₂ (σ₂ i) : ZMod n₁) ∨
        (a₁ (σ₁ i) : ZMod n₁) = -(a₂ (σ₂ i) : ZMod n₁) := by
      rcases hz with h1 | h2
      · left; push_cast at h1; exact hunit.mul_left_cancel h1
      · right; push_cast at h2; rw [← mul_neg] at h2; exact hunit.mul_left_cancel h2
    have h1 := ha₁_mem.2 (σ₁ i)
    have h2 := ha₂_mem.2 (σ₂ i)
    rcases hcong with hpos | hneg
    · have hu : a₁ (σ₁ i) < n₁ := by obtain ⟨t, rfl⟩ := hodd; omega
      have hv : a₂ (σ₂ i) < n₁ := by obtain ⟨t, rfl⟩ := hodd; omega
      have hmod := (ZMod.natCast_eq_natCast_iff (a₁ (σ₁ i)) (a₂ (σ₂ i)) n₁).mp hpos
      change a₁ (σ₁ i) % n₁ = a₂ (σ₂ i) % n₁ at hmod
      rwa [Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hv] at hmod
    · have hsum : ((a₁ (σ₁ i) + a₂ (σ₂ i) : ℕ) : ZMod n₁) = 0 := by
        push_cast
        exact add_eq_zero_iff_eq_neg.mpr hneg
      rw [ZMod.natCast_eq_zero_iff] at hsum
      obtain ⟨t, ht⟩ := hodd
      have hsum_lt : a₁ (σ₁ i) + a₂ (σ₂ i) < n₁ := by omega
      have hsum_pos : 0 < a₁ (σ₁ i) + a₂ (σ₂ i) := by omega
      exact absurd (Nat.le_of_dvd hsum_pos hsum) (by omega)
  have hrange : Set.range a₁ = Set.range a₂ := by
    ext y
    simp only [Set.mem_range]
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨σ₂ (σ₁.symm j), by rw [← hcoord (σ₁.symm j), σ₁.apply_symm_apply]⟩
    · rintro ⟨j, rfl⟩
      exact ⟨σ₁ (σ₂.symm j), by rw [hcoord (σ₂.symm j), σ₂.apply_symm_apply]⟩
  have ha_eq : a₁ = a₂ := (ha₁_mem.1.range_inj_of_wellFoundedLT ha₂_mem.1).mp hrange
  refine ⟨ha_eq, ?_⟩
  exact Equiv.ext fun i ↦ ha₁_mem.1.injective (by simpa [ha_eq] using hcoord i)

private lemma geomPoint_coprime_surj {n₁ k m₁ : ℕ} (hodd : Odd n₁) (hm1 : 1 ≤ m₁)
    (hcop : Nat.Coprime m₁ n₁) {x : Fin k → ℝ} (hx : x ∈ omegaPosDistinctSet n₁ k) :
    ∃ a ∈ slicePosGood n₁ k m₁, ∃ σ : Equiv.Perm (Fin k), geomPoint n₁ k m₁ a σ = x := by
  rw [mem_omegaPosDistinctSet_iff, mem_omegaDistinctSet_iff, omegaSet_def,
    Finset.mem_image] at hx
  obtain ⟨⟨⟨b, hb_tup, rfl⟩, hx_inj⟩, hx_pos⟩ := hx
  rw [mem_latticeNatTuples_iff] at hb_tup
  have : NeZero n₁ := ⟨hodd.pos.ne'⟩
  have hn1_pos : (0 : ℝ) < (n₁ : ℝ) := Nat.cast_pos.mpr hodd.pos
  have hb_pos : ∀ i : Fin k, 1 ≤ b i := fun i ↦ by
    have hxi : 0 < (b i : ℝ) / (n₁ : ℝ) := hx_pos i
    have hbi_pos : (0 : ℝ) < (b i : ℝ) := by
      have := mul_pos hxi hn1_pos
      simpa [div_mul_cancel₀ _ hn1_pos.ne'] using this
    exact_mod_cast hbi_pos
  have hb_inj : Function.Injective b := fun i j hij ↦ hx_inj (by
    rw [latticeScale_def, latticeScale_def, hij])
  let invM : ZMod n₁ := (ZMod.unitOfCoprime m₁ hcop).inv
  let c : Fin k → ℕ := fun i ↦ ZMod.val (invM * (b i : ZMod n₁))
  let a' : Fin k → ℕ := fun i ↦ if c i ≤ (n₁ - 1) / 2 then c i else n₁ - c i
  have hc_pos : ∀ i : Fin k, 1 ≤ c i := fun i ↦ Nat.pos_of_ne_zero fun h0 ↦ by
    have hzm : invM * (b i : ZMod n₁) = 0 := (ZMod.val_eq_zero _).mp h0
    have hmul := congrArg (fun z : ZMod n₁ ↦ (m₁ : ZMod n₁) * z) hzm
    have hunit : (m₁ : ZMod n₁) * invM = 1 := by
      change (ZMod.unitOfCoprime m₁ hcop : ZMod n₁) * (ZMod.unitOfCoprime m₁ hcop).inv = 1
      simp
    rw [← mul_assoc, hunit, one_mul, mul_zero] at hmul
    have hb_lt : b i < n₁ := by obtain ⟨t, rfl⟩ := hodd; have := hb_tup i; omega
    have hval := congrArg ZMod.val hmul
    rw [ZMod.val_natCast_of_lt hb_lt, ZMod.val_zero] at hval
    have := hb_pos i
    omega
  have ha'_bounds : ∀ i : Fin k, 1 ≤ a' i ∧ a' i ≤ (n₁ - 1) / 2 := fun i ↦ by
    have hc_lt : c i < n₁ := ZMod.val_lt _
    have hci := hc_pos i
    obtain ⟨t, ht⟩ := hodd
    dsimp only [a']
    split_ifs <;> omega
  have hkap_a' : ∀ i : Fin k, kappa ((m₁ : ℝ) * (a' i : ℝ) / (n₁ : ℝ)) = latticeScale n₁ k b i :=
    fun i ↦ by
      have hzm : (a' i : ZMod n₁) = invM * (b i : ZMod n₁) ∨
          (a' i : ZMod n₁) = -(invM * (b i : ZMod n₁)) := by
        have hc_lt : c i < n₁ := ZMod.val_lt _
        have hcast_c : (c i : ZMod n₁) = invM * (b i : ZMod n₁) := ZMod.natCast_zmod_val _
        dsimp only [a']
        split_ifs
        · left; exact hcast_c
        · right
          rw [Nat.cast_sub hc_lt.le, ZMod.natCast_self, zero_sub, hcast_c]
      have hmul : ((m₁ * a' i : ℕ) : ZMod n₁) = (b i : ZMod n₁) ∨
          ((m₁ * a' i : ℕ) : ZMod n₁) = -(b i : ZMod n₁) := by
        have hunit : (m₁ : ZMod n₁) * invM = 1 := by
          change (ZMod.unitOfCoprime m₁ hcop : ZMod n₁) * (ZMod.unitOfCoprime m₁ hcop).inv = 1
          simp
        rcases hzm with h1 | h2
        · left; push_cast; rw [h1, ← mul_assoc, hunit, one_mul]
        · right; push_cast; rw [h2, mul_neg, ← mul_assoc, hunit, one_mul]
      have hkap : kappaInt n₁ (m₁ * a' i) = kappaInt n₁ (b i) :=
        (kappaInt_eq_iff_zmod hodd.pos _ _).mpr hmul
      have hbi_kap : kappaInt n₁ (b i) = b i := by
        have hb_lt : b i < n₁ := by have := hb_tup i; omega
        rw [kappaInt_def, Nat.mod_eq_of_lt hb_lt]
        have := hb_tup i
        omega
      rw [← Nat.cast_mul, kappa_div_eq_kappaInt_div hodd.pos, hkap, hbi_kap, latticeScale_def]
  have ha'_inj : Function.Injective a' := fun i j hij ↦ by
    apply hx_inj
    have := hkap_a' i
    have := hkap_a' j
    rw [← hkap_a' i, ← hkap_a' j, hij]
  let Sa := Finset.univ.image a'
  have hSa_card : Sa.card = k := by
    rw [Finset.card_image_of_injective _ ha'_inj, Finset.card_fin]
  let a : Fin k → ℕ := ⇑(Sa.orderEmbOfFin hSa_card)
  have ha_ord : a ∈ orderedTuples n₁ k := by
    rw [mem_orderedTuples_iff]
    refine ⟨(Sa.orderEmbOfFin hSa_card).strictMono, fun i ↦ ?_⟩
    have hai : a i ∈ Sa := Finset.orderEmbOfFin_mem Sa hSa_card i
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hai
    exact hj ▸ ha'_bounds j
  have ha_pos : a ∈ slicePosGood n₁ k m₁ := by
    rw [slicePosGood_eq_sliceGood_of_coprime hcop,
      sliceGood_eq_orderedTuples_of_coprime hodd hm1 hcop]
    exact ha_ord
  have hex_σ : ∀ i : Fin k, ∃ j : Fin k, a j = a' i := fun i ↦ by
    have hi : a' i ∈ Sa := Finset.mem_image_of_mem _ (Finset.mem_univ i)
    obtain ⟨j, hj⟩ := (Sa.orderIsoOfFin hSa_card).surjective ⟨a' i, hi⟩
    exact ⟨j, congrArg Subtype.val hj⟩
  let σFun : Fin k → Fin k := fun i ↦ Classical.choose (hex_σ i)
  have hσ_inj : Function.Injective σFun := fun i₁ i₂ h ↦ by
    have h1 := Classical.choose_spec (hex_σ i₁)
    have h2 := Classical.choose_spec (hex_σ i₂)
    exact ha'_inj (h1.symm.trans ((congrArg a h).trans h2))
  let σ : Equiv.Perm (Fin k) := Equiv.ofBijective σFun (Finite.injective_iff_bijective.mp hσ_inj)
  refine ⟨a, ha_pos, σ, ?_⟩
  ext i
  rw [geomPoint_def]
  change kappa ((m₁ : ℝ) * (a (σFun i) : ℝ) / (n₁ : ℝ)) = _
  rw [Classical.choose_spec (hex_σ i)]
  exact hkap_a' i

/-- For odd `n₁`, `1 ≤ m₁`, `Nat.Coprime m₁ n₁`, and `p : ℝ → Prop`,
`# {x ∈ Ω_{n₁}'^+ | p (∑ i, cos(2π x_i))} = k! * # {a ∈ S'^+(n₁, k, m₁) | p (τ_{m₁}(a))}`. -/
theorem card_omegaPosDistinct_filter_eq {n₁ k m₁ : ℕ} (hodd : Odd n₁) (hm1 : 1 ≤ m₁)
    (hcop : Nat.Coprime m₁ n₁) (p : ℝ → Prop) [DecidablePred p] :
    ((omegaPosDistinctSet n₁ k).filter fun x ↦
        p (∑ i : Fin k, Real.cos (2 * Real.pi * x i))).card =
      k.factorial *
        ((slicePosGood n₁ k m₁).filter fun a ↦ p (tauSum n₁ k m₁ a)).card := by
  have hn1_gcd : n₁ / Nat.gcd m₁ n₁ = n₁ := by rw [hcop.gcd_eq_one, Nat.div_one]
  let S₁ := (slicePosGood n₁ k m₁).filter fun a ↦ p (tauSum n₁ k m₁ a)
  let dom := S₁ ×ˢ (Finset.univ : Finset (Equiv.Perm (Fin k)))
  have hdom_card : dom.card = k.factorial * S₁.card := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, mul_comm]
  rw [← hdom_card]
  refine (Finset.card_bij
    (fun (q : (Fin k → ℕ) × Equiv.Perm (Fin k)) _ ↦ geomPoint n₁ k m₁ q.1 q.2)
    (fun q hq ↦ ?_) (fun q₁ hq₁ q₂ hq₂ heq ↦ ?_) (fun x hx ↦ ?_)).symm
  · obtain ⟨ha_pos, hpa⟩ := Finset.mem_filter.mp (Finset.mem_product.mp hq).1
    have hgeom := geomPoint_mem_omegaPosDistinctSet_and_interval_iff hodd q.2 ha_pos {y | p y}
    rw [hn1_gcd] at hgeom
    refine Finset.mem_filter.mpr ⟨hgeom.1, ?_⟩
    have hmem_int := hgeom.2.mp hpa
    rw [mem_omegaPosDistinctIntervalSet_iff] at hmem_int
    exact hmem_int.2
  · have hq₁_good := ((mem_slicePosGood_iff n₁ k m₁ q₁.1).mp
      (Finset.mem_filter.mp (Finset.mem_product.mp hq₁).1).1).1
    have hq₂_good := ((mem_slicePosGood_iff n₁ k m₁ q₂.1).mp
      (Finset.mem_filter.mp (Finset.mem_product.mp hq₂).1).1).1
    have hq₁_ord := ((mem_sliceGood_iff n₁ k m₁ q₁.1).mp hq₁_good).2.1
    have hq₂_ord := ((mem_sliceGood_iff n₁ k m₁ q₂.1).mp hq₂_good).2.1
    obtain ⟨ha_eq, hσ_eq⟩ := geomPoint_coprime_inj hodd hcop hq₁_ord hq₂_ord heq
    exact Prod.ext ha_eq hσ_eq
  · obtain ⟨hx_pos, hpx⟩ := Finset.mem_filter.mp hx
    obtain ⟨a, ha_pos, σ, hgeom_eq⟩ := geomPoint_coprime_surj hodd hm1 hcop hx_pos
    have hgeom := geomPoint_mem_omegaPosDistinctSet_and_interval_iff hodd σ ha_pos {y | p y}
    rw [hn1_gcd] at hgeom
    have ha_tau : p (tauSum n₁ k m₁ a) := hgeom.2.mpr (by
      rw [mem_omegaPosDistinctIntervalSet_iff]
      exact ⟨hgeom_eq ▸ hx_pos, hgeom_eq ▸ hpx⟩)
    exact ⟨(a, σ), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨ha_pos, ha_tau⟩,
      Finset.mem_univ σ⟩, hgeom_eq⟩

/-- For odd `n₁`, `1 ≤ m₁`, and `Nat.Coprime m₁ n₁`, `#Ω_{n₁}'^+ = k! * #S'(n₁, k, m₁)`. -/
theorem card_omegaPosDistinctSet_eq {n₁ k m₁ : ℕ} (hodd : Odd n₁) (hm1 : 1 ≤ m₁)
    (hcop : Nat.Coprime m₁ n₁) :
    (omegaPosDistinctSet n₁ k).card = k.factorial * (sliceGood n₁ k m₁).card := by
  rw [← slicePosGood_eq_sliceGood_of_coprime hcop]
  simpa using card_omegaPosDistinct_filter_eq hodd hm1 hcop (k := k) (fun _ ↦ True)

/-- For odd `n₁`, `1 ≤ m₁`, `Nat.Coprime m₁ n₁`, and `I : Set ℝ`,
`#Ω_{n₁}'^+(I) = k! * #S_I'(n₁, k, m₁)`. -/
theorem card_omegaPosDistinctIntervalSet_eq {n₁ k m₁ : ℕ} (hodd : Odd n₁) (hm1 : 1 ≤ m₁)
    (hcop : Nat.Coprime m₁ n₁) (I : Set ℝ) :
    (omegaPosDistinctIntervalSet n₁ k I).card =
      k.factorial * (sliceGoodInterval n₁ k m₁ I).card := by
  have hslice_eq : slicePosGoodInterval n₁ k m₁ I = sliceGoodInterval n₁ k m₁ I := by
    rw [slicePosGoodInterval_def, sliceGoodInterval_def,
      slicePosGood_eq_sliceGood_of_coprime hcop]
  rw [← hslice_eq, omegaPosDistinctIntervalSet_def, slicePosGoodInterval_def]
  exact @card_omegaPosDistinct_filter_eq n₁ k m₁ hodd hm1 hcop (· ∈ I) (Classical.decPred _)

/-- For odd `n₁`, `1 ≤ m₁`, and `Nat.Coprime m₁ n₁`, there exists
`Φ : (Fin k → ℝ) → (Fin k → ℕ)` mapping `Ω_{n₁}'^+ → S'(n₁, k, m₁)` surjectively with every
fiber of cardinality `k!`, and restricting to a surjection `Ω_{n₁}'^+(I) → S_I'(n₁, k, m₁)` with
`k!`-element fibers for every `I : Set ℝ`. -/
theorem exists_surj_omegaPosDistinctSet_to_sliceGood {n₁ k m₁ : ℕ} (hodd : Odd n₁) (hm1 : 1 ≤ m₁)
    (hcop : Nat.Coprime m₁ n₁) :
    ∃ Φ : (Fin k → ℝ) → (Fin k → ℕ),
      Set.MapsTo Φ (omegaPosDistinctSet n₁ k) (sliceGood n₁ k m₁) ∧
      Set.SurjOn Φ (omegaPosDistinctSet n₁ k) (sliceGood n₁ k m₁) ∧
      (∀ a ∈ sliceGood n₁ k m₁, ((omegaPosDistinctSet n₁ k).filter fun x ↦ Φ x = a).card =
        k.factorial) ∧
      ∀ I : Set ℝ,
        Set.MapsTo Φ (omegaPosDistinctIntervalSet n₁ k I) (sliceGoodInterval n₁ k m₁ I) ∧
        Set.SurjOn Φ (omegaPosDistinctIntervalSet n₁ k I) (sliceGoodInterval n₁ k m₁ I) ∧
        (∀ a ∈ sliceGoodInterval n₁ k m₁ I,
          ((omegaPosDistinctIntervalSet n₁ k I).filter fun x ↦ Φ x = a).card = k.factorial) := by
  classical
  have hn1_gcd : n₁ / Nat.gcd m₁ n₁ = n₁ := by rw [hcop.gcd_eq_one, Nat.div_one]
  let Φ : (Fin k → ℝ) → (Fin k → ℕ) := fun x ↦
    if h : ∃ a ∈ sliceGood n₁ k m₁, ∃ σ : Equiv.Perm (Fin k), geomPoint n₁ k m₁ a σ = x then
      Classical.choose h
    else 0
  have hΦ_geom : ∀ a ∈ sliceGood n₁ k m₁, ∀ σ : Equiv.Perm (Fin k),
      Φ (geomPoint n₁ k m₁ a σ) = a := by
    intro a ha σ
    have hex : ∃ a' ∈ sliceGood n₁ k m₁, ∃ σ' : Equiv.Perm (Fin k),
        geomPoint n₁ k m₁ a' σ' = geomPoint n₁ k m₁ a σ := ⟨a, ha, σ, rfl⟩
    simp only [Φ, hex, ↓reduceDIte]
    have hsp := Classical.choose_spec hex
    obtain ⟨σ', hσ'⟩ := hsp.2
    have ha'_ord := ((mem_sliceGood_iff n₁ k m₁ _).mp hsp.1).2.1
    have ha_ord := ((mem_sliceGood_iff n₁ k m₁ _).mp ha).2.1
    exact (geomPoint_coprime_inj hodd hcop ha'_ord ha_ord hσ').1
  have hΦ_maps : ∀ x ∈ (omegaPosDistinctSet n₁ k : Set (Fin k → ℝ)),
      Φ x ∈ (sliceGood n₁ k m₁ : Set (Fin k → ℕ)) := by
    intro x hx
    obtain ⟨a, ha_pos, σ, rfl⟩ := geomPoint_coprime_surj hodd hm1 hcop (Finset.mem_coe.mp hx)
    have ha_good : a ∈ sliceGood n₁ k m₁ := (slicePosGood_eq_sliceGood_of_coprime hcop) ▸ ha_pos
    rw [hΦ_geom a ha_good σ]
    exact Finset.mem_coe.mpr ha_good
  have hΦ_maps_I : ∀ I : Set ℝ, ∀ x ∈ (omegaPosDistinctIntervalSet n₁ k I : Set (Fin k → ℝ)),
      Φ x ∈ (sliceGoodInterval n₁ k m₁ I : Set (Fin k → ℕ)) := by
    intro I x hx
    rw [Finset.mem_coe, mem_omegaPosDistinctIntervalSet_iff] at hx
    obtain ⟨a, ha_pos, σ, rfl⟩ := geomPoint_coprime_surj hodd hm1 hcop hx.1
    have ha_good : a ∈ sliceGood n₁ k m₁ := (slicePosGood_eq_sliceGood_of_coprime hcop) ▸ ha_pos
    have hgeom := geomPoint_mem_omegaPosDistinctSet_and_interval_iff hodd σ ha_pos I
    rw [hn1_gcd] at hgeom
    have ha_I : tauSum n₁ k m₁ a ∈ I :=
      hgeom.2.mpr ((mem_omegaPosDistinctIntervalSet_iff _ _ _ _).mpr hx)
    rw [hΦ_geom a ha_good σ, Finset.mem_coe, mem_sliceGoodInterval_iff]
    exact ⟨ha_good, ha_I⟩
  have hΦ_fiber : ∀ (a : Fin k → ℕ), a ∈ sliceGood n₁ k m₁ →
      ((omegaPosDistinctSet n₁ k).filter fun x ↦ Φ x = a).card = k.factorial := by
    intro a ha
    have ha_pos : a ∈ slicePosGood n₁ k m₁ :=
      (slicePosGood_eq_sliceGood_of_coprime hcop).symm ▸ ha
    have hperm : k.factorial = (Finset.univ : Finset (Equiv.Perm (Fin k))).card := by
      rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    rw [hperm]
    refine (Finset.card_bij
      (fun (σ : Equiv.Perm (Fin k)) _ ↦ geomPoint n₁ k m₁ a σ)
      (fun σ _ ↦ ?_) (fun σ₁ _ σ₂ _ h ↦ ?_) (fun x hx ↦ ?_)).symm
    · have hgeom := geomPoint_mem_omegaPosDistinctSet_and_interval_iff hodd σ ha_pos Set.univ
      rw [hn1_gcd] at hgeom
      exact Finset.mem_filter.mpr ⟨hgeom.1, hΦ_geom a ha σ⟩
    · have ha_ord := ((mem_sliceGood_iff n₁ k m₁ a).mp ha).2.1
      exact (geomPoint_coprime_inj hodd hcop ha_ord ha_ord h).2
    · obtain ⟨hx_pos, hxa⟩ := Finset.mem_filter.mp hx
      obtain ⟨a', ha'_pos, σ, rfl⟩ := geomPoint_coprime_surj hodd hm1 hcop hx_pos
      have ha'_good := (slicePosGood_eq_sliceGood_of_coprime hcop) ▸ ha'_pos
      have heq_a : a' = a := (hΦ_geom a' ha'_good σ).symm.trans hxa
      subst heq_a
      exact ⟨σ, Finset.mem_univ σ, rfl⟩
  refine ⟨Φ, hΦ_maps, fun a ha ↦ ?_, hΦ_fiber, fun I ↦ ⟨hΦ_maps_I I, fun a ha ↦ ?_, fun a ha ↦ ?_⟩⟩
  · rw [Finset.mem_coe] at ha
    have ha_pos : a ∈ slicePosGood n₁ k m₁ :=
      (slicePosGood_eq_sliceGood_of_coprime hcop).symm ▸ ha
    have hgeom := geomPoint_mem_omegaPosDistinctSet_and_interval_iff hodd 1 ha_pos Set.univ
    rw [hn1_gcd] at hgeom
    exact ⟨geomPoint n₁ k m₁ a 1, Finset.mem_coe.mpr hgeom.1, hΦ_geom a ha 1⟩
  · rw [Finset.mem_coe, mem_sliceGoodInterval_iff] at ha
    have ha_pos : a ∈ slicePosGood n₁ k m₁ :=
      (slicePosGood_eq_sliceGood_of_coprime hcop).symm ▸ ha.1
    have hgeom := geomPoint_mem_omegaPosDistinctSet_and_interval_iff hodd 1 ha_pos I
    rw [hn1_gcd] at hgeom
    exact ⟨geomPoint n₁ k m₁ a 1, Finset.mem_coe.mpr (hgeom.2.mp ha.2), hΦ_geom a ha.1 1⟩
  · rw [mem_sliceGoodInterval_iff] at ha
    have hfilter_eq : (omegaPosDistinctIntervalSet n₁ k I).filter (fun x ↦ Φ x = a) =
        (omegaPosDistinctSet n₁ k).filter fun x ↦ Φ x = a := by
      ext x
      simp only [Finset.mem_filter, mem_omegaPosDistinctIntervalSet_iff]
      constructor
      · rintro ⟨⟨hx_pos, _⟩, hxa⟩
        exact ⟨hx_pos, hxa⟩
      · rintro ⟨hx_pos, hxa⟩
        obtain ⟨a', ha'_pos, σ, rfl⟩ := geomPoint_coprime_surj hodd hm1 hcop hx_pos
        have ha'_good := (slicePosGood_eq_sliceGood_of_coprime hcop) ▸ ha'_pos
        have heq_a : a' = a := (hΦ_geom a' ha'_good σ).symm.trans hxa
        subst heq_a
        have hgeom := geomPoint_mem_omegaPosDistinctSet_and_interval_iff hodd σ ha'_pos I
        rw [hn1_gcd] at hgeom
        exact ⟨(mem_omegaPosDistinctIntervalSet_iff n₁ k I _).mp (hgeom.2.mp ha.2), hxa⟩
    rw [hfilter_eq]
    exact hΦ_fiber a ha.1

private lemma reduced_coprime_triple {n m : ℕ} (hodd : Odd n) (hm : 1 ≤ m) :
    Odd (n / Nat.gcd m n) ∧ 1 ≤ m / Nat.gcd m n ∧
      Nat.Coprime (m / Nat.gcd m n) (n / Nat.gcd m n) := by
  have hd_pos : 0 < Nat.gcd m n := Nat.gcd_pos_of_pos_right m hodd.pos
  exact ⟨odd_div_gcd hodd m, Nat.div_pos (Nat.le_of_dvd hm (Nat.gcd_dvd_left m n)) hd_pos,
    Nat.coprime_div_gcd_div_gcd hd_pos⟩

private lemma cast_eq_mul_div_factorial {a b c k : ℕ} (h : k.factorial * a = c ^ k * b) :
    (a : ℝ) = (c : ℝ) ^ k * (b : ℝ) / (k.factorial : ℝ) := by
  have hfact_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos k).ne'
  have hreal : (k.factorial : ℝ) * (a : ℝ) = (c : ℝ) ^ k * (b : ℝ) := by exact_mod_cast h
  exact eq_div_of_mul_eq hfact_ne (by linarith)

/-- For odd `n` and `1 ≤ m`, `#S'^+(n, k, m) = (gcd m n)^k * #Ω_{n₁}'^+ / k!`
where `n₁ = n / gcd m n`. -/
theorem card_slicePosGood_eq_mul_omegaPosDistinctSet {n k m : ℕ} (hodd : Odd n) (hm : 1 ≤ m) :
    ((slicePosGood n k m).card : ℝ) =
      (Nat.gcd m n : ℝ) ^ k * ((omegaPosDistinctSet (n / Nat.gcd m n) k).card : ℝ) /
        (k.factorial : ℝ) := by
  obtain ⟨hodd_n₁, hm1_pos, hcop⟩ := reduced_coprime_triple hodd hm
  refine cast_eq_mul_div_factorial ?_
  rw [card_slicePosGood_eq hodd hm, card_omegaPosDistinctSet_eq hodd_n₁ hm1_pos hcop,
    slicePosGood_eq_sliceGood_of_coprime hcop]
  ring

/-- For odd `n`, `1 ≤ m`, and `I : Set ℝ`,
`#S_I'^+(n, k, m) = (gcd m n)^k * #Ω_{n₁}'^+(I) / k!` where `n₁ = n / gcd m n`. -/
theorem card_slicePosGoodInterval_eq_mul_omegaPosDistinctIntervalSet {n k m : ℕ} (hodd : Odd n)
    (hm : 1 ≤ m) (I : Set ℝ) :
    ((slicePosGoodInterval n k m I).card : ℝ) =
      (Nat.gcd m n : ℝ) ^ k * ((omegaPosDistinctIntervalSet (n / Nat.gcd m n) k I).card : ℝ) /
        (k.factorial : ℝ) := by
  obtain ⟨hodd_n₁, hm1_pos, hcop⟩ := reduced_coprime_triple hodd hm
  refine cast_eq_mul_div_factorial ?_
  rw [card_slicePosGoodInterval_eq hodd hm I,
    card_omegaPosDistinctIntervalSet_eq hodd_n₁ hm1_pos hcop I,
    slicePosGoodInterval_def, sliceGoodInterval_def, slicePosGood_eq_sliceGood_of_coprime hcop]
  ring

end RepairedProp46AndLemma37

/-! ### 3. Repaired Corollary 4.8 -/

section RepairedCorollary48

private lemma real_gcd_pow_mul_half_succ_le {n k m : ℕ} (hk : 1 ≤ k) (hodd : Odd n) :
    (Nat.gcd m n : ℝ) ^ k * (((n / Nat.gcd m n + 1) / 2 : ℕ) : ℝ) ^ (k - 1) ≤
      (Nat.gcd m n : ℝ) * (n : ℝ) ^ (k - 1) := by
  let d := Nat.gcd m n
  let n₁ := n / d
  have hdn : d * n₁ = n := Nat.mul_div_cancel' (Nat.gcd_dvd_right m n)
  have hodd_n₁ : Odd n₁ := odd_div_gcd hodd m
  have hhalf_le : (n₁ + 1) / 2 ≤ n₁ := by obtain ⟨t, ht⟩ := hodd_n₁; omega
  have hnat : d ^ k * ((n₁ + 1) / 2) ^ (k - 1) ≤ d * n ^ (k - 1) := by
    calc d ^ k * ((n₁ + 1) / 2) ^ (k - 1)
        ≤ d ^ k * n₁ ^ (k - 1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hhalf_le _)
      _ = d * (d ^ (k - 1) * n₁ ^ (k - 1)) := by
          have hdk : d ^ k = d * d ^ (k - 1) := by
            conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ']
          rw [hdk, mul_assoc]
      _ = d * (d * n₁) ^ (k - 1) := by rw [← mul_pow]
      _ = d * n ^ (k - 1) := by rw [hdn]
  exact_mod_cast hnat

private lemma abs_sub_le_of_nonneg_of_le {a b c : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ c) (hb0 : 0 ≤ b)
    (hb : b ≤ c) : |a - b| ≤ c :=
  abs_le.mpr ⟨by linarith, by linarith⟩

private lemma abs_sliceGood_sub_core {n k m : ℕ} (hk : 1 ≤ k) (hodd : Odd n)
    (a b c : ℝ) (ha0 : 0 ≤ a)
    (hac : a ≤ (Nat.gcd m n : ℝ) * (n : ℝ) ^ (k - 1))
    (hb0 : 0 ≤ b)
    (hbc : b ≤ (k : ℝ) ^ 2 * (((n / Nat.gcd m n + 1) / 2 : ℕ) : ℝ) ^ (k - 1))
    (hc : c = a - (Nat.gcd m n : ℝ) ^ k * b / (k.factorial : ℝ)) :
    |c| ≤ (k : ℝ) ^ 2 * (Nat.gcd m n : ℝ) * (n : ℝ) ^ (k - 1) := by
  let d := Nat.gcd m n
  have hk_sq : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    nlinarith
  have hbound0 : a ≤ (k : ℝ) ^ 2 * (d : ℝ) * (n : ℝ) ^ (k - 1) := by
    calc a ≤ 1 * ((d : ℝ) * (n : ℝ) ^ (k - 1)) := by simpa [d] using hac
      _ ≤ (k : ℝ) ^ 2 * ((d : ℝ) * (n : ℝ) ^ (k - 1)) :=
          mul_le_mul_of_nonneg_right hk_sq (by positivity)
      _ = (k : ℝ) ^ 2 * (d : ℝ) * (n : ℝ) ^ (k - 1) := by ring
  have hbound_om : (d : ℝ) ^ k * b / (k.factorial : ℝ) ≤
      (k : ℝ) ^ 2 * (d : ℝ) * (n : ℝ) ^ (k - 1) := by
    have hfact_ge : (1 : ℝ) ≤ (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
    calc (d : ℝ) ^ k * b / (k.factorial : ℝ)
        ≤ (d : ℝ) ^ k * b := div_le_self (by positivity) hfact_ge
      _ ≤ (d : ℝ) ^ k * ((k : ℝ) ^ 2 * (((n / d + 1) / 2 : ℕ) : ℝ) ^ (k - 1)) := by gcongr
      _ = (k : ℝ) ^ 2 * ((d : ℝ) ^ k * (((n / d + 1) / 2 : ℕ) : ℝ) ^ (k - 1)) := by ring
      _ ≤ (k : ℝ) ^ 2 * ((d : ℝ) * (n : ℝ) ^ (k - 1)) :=
          mul_le_mul_of_nonneg_left (real_gcd_pow_mul_half_succ_le hk hodd) (by positivity)
      _ = (k : ℝ) ^ 2 * (d : ℝ) * (n : ℝ) ^ (k - 1) := by ring
  rw [hc]
  exact abs_sub_le_of_nonneg_of_le ha0 hbound0 (by positivity) hbound_om

/-- For `1 ≤ k`, odd `n`, and `1 ≤ m`,
`|#S'(n, k, m) - d^k * #Ω_{n₁} / k!| ≤ k^2 * d * n^(k - 1)` where `d = gcd m n` and
`n₁ = n / d`. -/
theorem abs_card_sliceGood_sub_le {n k m : ℕ} (hk : 1 ≤ k) (hodd : Odd n) (hm : 1 ≤ m) :
    |((sliceGood n k m).card : ℝ) -
        (Nat.gcd m n : ℝ) ^ k * ((omegaSet (n / Nat.gcd m n) k).card : ℝ) / (k.factorial : ℝ)| ≤
      (k : ℝ) ^ 2 * (Nat.gcd m n : ℝ) * (n : ℝ) ^ (k - 1) := by
  let d := Nat.gcd m n
  let n₁ := n / d
  have hodd_n₁ : Odd n₁ := odd_div_gcd hodd m
  have hsub_om : omegaPosDistinctSet n₁ k ⊆ omegaSet n₁ k := fun x hx ↦
    ((mem_omegaDistinctSet_iff n₁ k x).mp ((mem_omegaPosDistinctSet_iff n₁ k x).mp hx).1).1
  have hcard_om : ((omegaSet n₁ k).card : ℝ) = ((omegaPosDistinctSet n₁ k).card : ℝ) +
      ((omegaSet n₁ k \ omegaPosDistinctSet n₁ k).card : ℝ) := by
    exact_mod_cast (Finset.card_sdiff_add_card_eq_card hsub_om).symm.trans (add_comm _ _)
  have hcard_S : ((sliceGood n k m).card : ℝ) =
      ((slicePosGood n k m).card : ℝ) + ((sliceZeroGood n k m).card : ℝ) := by
    exact_mod_cast (card_slicePosGood_add_card_sliceZeroGood n k m).symm
  have hzero_bd : ((sliceZeroGood n k m).card : ℝ) ≤ (d : ℝ) * (n : ℝ) ^ (k - 1) := by
    exact_mod_cast card_sliceZeroGood_le hk hodd
  have hom_bd : ((omegaSet n₁ k \ omegaPosDistinctSet n₁ k).card : ℝ) ≤
      (k : ℝ) ^ 2 * (((n₁ + 1) / 2 : ℕ) : ℝ) ^ (k - 1) := by
    exact_mod_cast card_omegaSet_sdiff_omegaPosDistinctSet_le hodd_n₁ hk
  refine abs_sliceGood_sub_core hk hodd ((sliceZeroGood n k m).card : ℝ)
    ((omegaSet n₁ k \ omegaPosDistinctSet n₁ k).card : ℝ) _ (by positivity) hzero_bd
    (by positivity) hom_bd ?_
  rw [hcard_S, hcard_om, card_slicePosGood_eq_mul_omegaPosDistinctSet hodd hm (k := k)]
  ring

/-- For `1 ≤ k`, odd `n`, `1 ≤ m`, and any `I : Set ℝ`,
`|#S_I'(n, k, m) - d^k * #Ω_{n₁}(I) / k!| ≤ k^2 * d * n^(k - 1)` where `d = gcd m n` and
`n₁ = n / d`. -/
theorem abs_card_sliceGoodInterval_sub_le {n k m : ℕ} (hk : 1 ≤ k) (hodd : Odd n) (hm : 1 ≤ m)
    (I : Set ℝ) :
    |((sliceGoodInterval n k m I).card : ℝ) -
        (Nat.gcd m n : ℝ) ^ k * ((omegaSetInterval (n / Nat.gcd m n) k I).card : ℝ) /
          (k.factorial : ℝ)| ≤
      (k : ℝ) ^ 2 * (Nat.gcd m n : ℝ) * (n : ℝ) ^ (k - 1) := by
  let d := Nat.gcd m n
  let n₁ := n / d
  have hodd_n₁ : Odd n₁ := odd_div_gcd hodd m
  have hsub_om : omegaPosDistinctIntervalSet n₁ k I ⊆ omegaSetInterval n₁ k I := fun x hx ↦ by
    rw [mem_omegaPosDistinctIntervalSet_iff, mem_omegaPosDistinctSet_iff,
      mem_omegaDistinctSet_iff] at hx
    exact (mem_omegaSetInterval_iff n₁ k I x).mpr ⟨hx.1.1.1, hx.2⟩
  have hcard_om : ((omegaSetInterval n₁ k I).card : ℝ) =
      ((omegaPosDistinctIntervalSet n₁ k I).card : ℝ) +
        ((omegaSetInterval n₁ k I \ omegaPosDistinctIntervalSet n₁ k I).card : ℝ) := by
    exact_mod_cast (Finset.card_sdiff_add_card_eq_card hsub_om).symm.trans (add_comm _ _)
  have hcard_S : ((sliceGoodInterval n k m I).card : ℝ) =
      ((slicePosGoodInterval n k m I).card : ℝ) +
        ((sliceZeroGoodInterval n k m I).card : ℝ) := by
    exact_mod_cast (card_slicePosGoodInterval_add_card_sliceZeroGoodInterval n k m I).symm
  have hzero_bd : ((sliceZeroGoodInterval n k m I).card : ℝ) ≤ (d : ℝ) * (n : ℝ) ^ (k - 1) := by
    exact_mod_cast card_sliceZeroGoodInterval_le hk hodd I
  have hom_bd : ((omegaSetInterval n₁ k I \ omegaPosDistinctIntervalSet n₁ k I).card : ℝ) ≤
      (k : ℝ) ^ 2 * (((n₁ + 1) / 2 : ℕ) : ℝ) ^ (k - 1) := by
    exact_mod_cast card_omegaSetInterval_sdiff_omegaPosDistinctIntervalSet_le hodd_n₁ hk I
  refine abs_sliceGood_sub_core hk hodd ((sliceZeroGoodInterval n k m I).card : ℝ)
    ((omegaSetInterval n₁ k I \ omegaPosDistinctIntervalSet n₁ k I).card : ℝ) _
    (by positivity) hzero_bd (by positivity) hom_bd ?_
  rw [hcard_S, hcard_om,
    card_slicePosGoodInterval_eq_mul_omegaPosDistinctIntervalSet hodd hm I (k := k)]
  ring

end RepairedCorollary48

/-! ### 4. Section 4 Statement-Discrepancy Counterexamples -/

section Section4Errata

private lemma sliceGood_one_eq_orderedTuples (n m : ℕ) (hm : m ≠ 0) :
    sliceGood n 1 m = orderedTuples n 1 := by
  ext a
  rw [mem_sliceGood_iff]
  refine ⟨fun h ↦ h.2.1, fun ha ↦ ⟨hm, ha, fun i j hij ↦ by omega⟩⟩

private lemma sliceGoodInterval_Icc_neg_one_eq (n m : ℕ) :
    sliceGoodInterval n 1 m (Set.Icc (-1 : ℝ) 1) = sliceGood n 1 m := by
  classical
  ext a
  rw [mem_sliceGoodInterval_iff]
  refine ⟨fun h ↦ h.1, fun ha ↦ ⟨ha, ?_⟩⟩
  simpa using tauSum_mem_Icc n 1 m a

private lemma omegaDistinctSet_one_eq_omegaSet (n : ℕ) :
    omegaDistinctSet n 1 = omegaSet n 1 := by
  classical
  ext x
  rw [mem_omegaDistinctSet_iff]
  exact ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, fun i j _ ↦ Subsingleton.elim i j⟩⟩

private lemma omegaSetInterval_Icc_neg_one_eq (n : ℕ) :
    omegaSetInterval n 1 (Set.Icc (-1 : ℝ) 1) = omegaSet n 1 := by
  classical
  ext x
  rw [mem_omegaSetInterval_iff]
  refine ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, ?_⟩⟩
  simpa using Real.cos_mem_Icc (2 * Real.pi * x 0)

/-- At `n = 9`, `k = 1`, `m = 3`, and `I = [-1, 1]`,
`#S'(9, 1, 3) = 4 ≠ 2 = ((gcd 3 9 + 1) / 2)^1 * #S'(3, 1, 1)`, and the same holds for
`S_I'`. -/
theorem erratum_lemma4_5_false :
    let n := 9
    let k := 1
    let m := 3
    let I := Set.Icc (-1 : ℝ) 1
    Odd n ∧ 1 < n ∧ 1 ≤ k ∧ k ≤ (n - 1) / 2 ∧ 1 ≤ m ∧ m < n ∧ I ⊆ Set.Icc (-1 : ℝ) 1 ∧
      ((sliceGood n k m).card : ℝ) ≠
        (((Nat.gcd m n + 1 : ℕ) : ℝ) / 2) ^ k *
          ((sliceGood (n / Nat.gcd m n) k (m / Nat.gcd m n)).card : ℝ) ∧
      ((sliceGoodInterval n k m I).card : ℝ) ≠
        (((Nat.gcd m n + 1 : ℕ) : ℝ) / 2) ^ k *
          ((sliceGoodInterval (n / Nat.gcd m n) k (m / Nat.gcd m n) I).card : ℝ) := by
  have hgcd : Nat.gcd 3 9 = 3 := by decide
  have hS9 : (sliceGood 9 1 3).card = 4 := by
    rw [sliceGood_one_eq_orderedTuples 9 3 (by decide), card_orderedTuples]
    decide
  have hS3 : (sliceGood 3 1 1).card = 1 := by
    rw [sliceGood_one_eq_orderedTuples 3 1 (by decide), card_orderedTuples]
    decide
  have hSI9 : (sliceGoodInterval 9 1 3 (Set.Icc (-1 : ℝ) 1)).card = 4 := by
    rw [sliceGoodInterval_Icc_neg_one_eq, hS9]
  have hSI3 : (sliceGoodInterval 3 1 1 (Set.Icc (-1 : ℝ) 1)).card = 1 := by
    rw [sliceGoodInterval_Icc_neg_one_eq, hS3]
  refine ⟨⟨4, rfl⟩, by decide, le_rfl, by decide, by decide, by decide, Set.Subset.rfl, ?_, ?_⟩
  · rw [hgcd, show 9 / 3 = 3 by decide, show 3 / 3 = 1 by decide, hS9, hS3]
    norm_num
  · rw [hgcd, show 9 / 3 = 3 by decide, show 3 / 3 = 1 by decide, hSI9, hSI3]
    norm_num

/-- At `n = 3`, `k = 1`, `m = 1`, `#Ω_3' = 2 ≠ 1 = 1! * #S'(3, 1, 1)`, so no map
`Ω_3' → S'(3, 1, 1)` can have all fibers of cardinality `1!`. Moreover, for
`I = [1 / 2, 1] ⊆ [-1, 1]`, `#Ω_3'(I) = 1` while `S_I'(3, 1, 1) = ∅`. -/
theorem erratum_prop4_6_false :
    let n := 3
    let k := 1
    let m := 1
    let I := Set.Icc (1 / 2 : ℝ) 1
    Odd n ∧ 1 < n ∧ 1 ≤ k ∧ k ≤ (n - 1) / 2 ∧ 1 ≤ m ∧ m < n ∧ I ⊆ Set.Icc (-1 : ℝ) 1 ∧
      ¬ (∃ Φ : (Fin k → ℝ) → (Fin k → ℕ),
        Set.MapsTo Φ (omegaDistinctSet 3 1) (sliceGood 3 1 1) ∧
        Set.SurjOn Φ (omegaDistinctSet 3 1) (sliceGood 3 1 1) ∧
        ∀ a ∈ sliceGood 3 1 1, ((omegaDistinctSet 3 1).filter fun x ↦ Φ x = a).card =
          k.factorial) ∧
      ¬ (∃ Φ : (Fin k → ℝ) → (Fin k → ℕ),
        Set.MapsTo Φ (omegaDistinctIntervalSet 3 1 I) (sliceGoodInterval 3 1 1 I)) := by
  have hS3 : (sliceGood 3 1 1).card = 1 := by
    rw [sliceGood_one_eq_orderedTuples 3 1 (by decide), card_orderedTuples]
    decide
  have hOm3 : (omegaDistinctSet 3 1).card = 2 := by
    rw [omegaDistinctSet_one_eq_omegaSet, card_omegaSet_odd (by decide : Odd 3) 1]
    decide
  have hx0_om : latticeScale 3 1 (fun _ ↦ 0) ∈ omegaDistinctSet 3 1 := by
    rw [omegaDistinctSet_one_eq_omegaSet, omegaSet_def]
    refine Finset.mem_image_of_mem _ ((mem_latticeNatTuples_iff 3 1 _).mpr fun _ ↦ by decide)
  have hcos0 : Real.cos (2 * Real.pi * latticeScale 3 1 (fun _ ↦ 0) 0) = 1 := by
    simp [latticeScale_def]
  have hx0_I :
      latticeScale 3 1 (fun _ ↦ 0) ∈ omegaDistinctIntervalSet 3 1 (Set.Icc (1 / 2 : ℝ) 1) := by
    rw [mem_omegaDistinctIntervalSet_iff]
    refine ⟨hx0_om, ?_⟩
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hcos0, Set.mem_Icc]
    norm_num
  have hcos_third : Real.cos (2 * Real.pi * 1 * 1 / 3) = -1 / 2 := by
    rw [show (2 * Real.pi * 1 * 1 / 3 : ℝ) = Real.pi - Real.pi / 3 by ring,
      Real.cos_pi_sub, Real.cos_pi_div_three]
    ring
  have hSI_empty : sliceGoodInterval 3 1 1 (Set.Icc (1 / 2 : ℝ) 1) = ∅ := by
    ext a
    simp only [mem_sliceGoodInterval_iff, Finset.notMem_empty, iff_false, not_and]
    intro ha
    have ha_ord := (mem_orderedTuples_iff 3 1 a).mp ((mem_sliceGood_iff 3 1 1 a).mp ha).2.1
    have ha0 : a 0 = 1 := by have := ha_ord.2 0; omega
    have htau : tauSum 3 1 1 a = -1 / 2 := by
      rw [tauSum_def, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, ha0]
      simpa using hcos_third
    rw [htau, Set.mem_Icc]
    norm_num
  refine ⟨⟨1, rfl⟩, by decide, le_rfl, by decide, le_rfl, by decide, fun x hx ↦ ?_, ?_, ?_⟩
  · simp only [Set.mem_Icc] at hx ⊢
    constructor <;> linarith
  · rintro ⟨Φ, hmaps, _, hfib⟩
    have hsum : (omegaDistinctSet 3 1).card =
        ∑ a ∈ sliceGood 3 1 1, ((omegaDistinctSet 3 1).filter fun x ↦ Φ x = a).card :=
      Finset.card_eq_sum_card_fiberwise hmaps
    rw [Finset.sum_congr rfl fun a ha ↦ hfib a ha, Finset.sum_const, smul_eq_mul, hS3, hOm3] at hsum
    norm_num at hsum
  · rintro ⟨Φ, hmaps⟩
    have hmem := hmaps hx0_I
    rw [hSI_empty, Finset.coe_empty] at hmem
    exact Set.notMem_empty _ hmem

/-- The factor `((gcd m n + 1) / 2)^k` fails for both coprime `(m, n) = 1`
(`n = 3, k = 1, m = 1`, where `#S'(3, 1, 1) = 1 ≠ 2 = #Ω_3' / 1!`) and `(m, n) > 1`
(`n = 15, k = 1, m = 5`, where `#S'(15, 1, 5) = 7 ≠ 6 = 3 * #Ω_3' / 1!`), and similarly for
`S_I'` with `I = [-1, 1]`. -/
theorem erratum_lemma3_7_false :
    let I := Set.Icc (-1 : ℝ) 1
    (Odd 3 ∧ 1 < 3 ∧ 1 ≤ 1 ∧ 1 ≤ (3 - 1) / 2 ∧ 1 ≤ 1 ∧ 1 < 3 ∧ I ⊆ Set.Icc (-1 : ℝ) 1 ∧
      ((sliceGood 3 1 1).card : ℝ) ≠
        (((Nat.gcd 1 3 + 1 : ℕ) : ℝ) / 2) ^ 1 *
          ((omegaDistinctSet (3 / Nat.gcd 1 3) 1).card : ℝ) / ((1 : ℕ).factorial : ℝ) ∧
      ((sliceGoodInterval 3 1 1 I).card : ℝ) ≠
        (((Nat.gcd 1 3 + 1 : ℕ) : ℝ) / 2) ^ 1 *
          ((omegaDistinctIntervalSet (3 / Nat.gcd 1 3) 1 I).card : ℝ) /
          ((1 : ℕ).factorial : ℝ)) ∧
    (Odd 15 ∧ 1 < 15 ∧ 1 ≤ 1 ∧ 1 ≤ (15 - 1) / 2 ∧ 1 ≤ 5 ∧ 5 < 15 ∧ I ⊆ Set.Icc (-1 : ℝ) 1 ∧
      ((sliceGood 15 1 5).card : ℝ) ≠
        (((Nat.gcd 5 15 + 1 : ℕ) : ℝ) / 2) ^ 1 *
          ((omegaDistinctSet (15 / Nat.gcd 5 15) 1).card : ℝ) / ((1 : ℕ).factorial : ℝ)) := by
  have hS3 : (sliceGood 3 1 1).card = 1 := by
    rw [sliceGood_one_eq_orderedTuples 3 1 (by decide), card_orderedTuples]
    decide
  have hS15 : (sliceGood 15 1 5).card = 7 := by
    rw [sliceGood_one_eq_orderedTuples 15 5 (by decide), card_orderedTuples]
    decide
  have hSI3 : (sliceGoodInterval 3 1 1 (Set.Icc (-1 : ℝ) 1)).card = 1 := by
    rw [sliceGoodInterval_Icc_neg_one_eq, hS3]
  have hOm3 : (omegaDistinctSet 3 1).card = 2 := by
    rw [omegaDistinctSet_one_eq_omegaSet, card_omegaSet_odd (by decide : Odd 3) 1]
    decide
  have hOmI3 : (omegaDistinctIntervalSet 3 1 (Set.Icc (-1 : ℝ) 1)).card = 2 := by
    have heq : omegaDistinctIntervalSet 3 1 (Set.Icc (-1 : ℝ) 1) = omegaSet 3 1 := by
      classical
      ext x
      rw [mem_omegaDistinctIntervalSet_iff, omegaDistinctSet_one_eq_omegaSet]
      exact ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, by simpa using Real.cos_mem_Icc (2 * Real.pi * x 0)⟩⟩
    rw [heq, card_omegaSet_odd (by decide : Odd 3) 1]
    decide
  have hgcd13 : Nat.gcd 1 3 = 1 := by decide
  have hgcd515 : Nat.gcd 5 15 = 5 := by decide
  refine ⟨⟨⟨1, rfl⟩, by decide, le_rfl, by decide, le_rfl, by decide, Set.Subset.rfl, ?_, ?_⟩,
    ⟨⟨7, rfl⟩, by decide, le_rfl, by decide, by decide, by decide, Set.Subset.rfl, ?_⟩⟩
  · rw [hgcd13, show 3 / 1 = 3 by decide, hS3, hOm3]; norm_num
  · rw [hgcd13, show 3 / 1 = 3 by decide, hSI3, hOmI3]; norm_num
  · rw [hgcd515, show 15 / 5 = 3 by decide, hS15, hOm3]; norm_num

/-- At `k = 1`, `m = 3`, and `n = 3 * q` (for large odd `q`),
`|#S'(n, 1, 3) - 2 * #Ω_q / 1!| = (q - 3) / 2` grows linearly in `q`, whereas
`gcd(3, 3q) * (3q)^(1 - 1) = 3` is constant, refuting any `O_1((n, m) n^(k - 1))` bound for
`((d + 1) / 2)^k * #Ω_{n₁} / k!` on either `S'` or `S_I'` (`I = [-1, 1]`). -/
theorem erratum_corollary4_8_unbounded :
    ∀ C : ℝ, ∃ n m : ℕ,
      Odd n ∧ 1 < n ∧ 1 ≤ (1 : ℕ) ∧ 1 ≤ (n - 1) / 2 ∧ 1 ≤ m ∧ m < n ∧
        C * (Nat.gcd m n : ℝ) * (n : ℝ) ^ ((1 : ℕ) - 1) <
          |((sliceGood n 1 m).card : ℝ) -
            (((Nat.gcd m n + 1 : ℕ) : ℝ) / 2) ^ (1 : ℕ) *
              ((omegaSet (n / Nat.gcd m n) 1).card : ℝ) / ((1 : ℕ).factorial : ℝ)| ∧
        C * (Nat.gcd m n : ℝ) * (n : ℝ) ^ ((1 : ℕ) - 1) <
          |((sliceGoodInterval n 1 m (Set.Icc (-1 : ℝ) 1)).card : ℝ) -
            (((Nat.gcd m n + 1 : ℕ) : ℝ) / 2) ^ (1 : ℕ) *
              ((omegaSetInterval (n / Nat.gcd m n) 1 (Set.Icc (-1 : ℝ) 1)).card : ℝ) /
              ((1 : ℕ).factorial : ℝ)| := by
  intro C
  let q := 6 * (Nat.ceil C + 2) + 1
  let n := 3 * q
  let m := 3
  have hodd_q : Odd q := ⟨3 * (Nat.ceil C + 2), by ring⟩
  have hodd_n : Odd n := ⟨1 + 3 * (3 * (Nat.ceil C + 2)), by dsimp only [n, q]; ring⟩
  have hq_ge : 13 ≤ q := by dsimp only [q]; omega
  have hgcd : Nat.gcd m n = 3 := by
    dsimp only [m, n]; exact Nat.gcd_eq_left (dvd_mul_right 3 q)
  have hndiv : n / Nat.gcd m n = q := by
    rw [hgcd]; dsimp only [n]; exact Nat.mul_div_cancel_left q (by decide)
  have hS_card : ((sliceGood n 1 m).card : ℝ) = ((3 * q - 1 : ℕ) : ℝ) / 2 := by
    rw [sliceGood_one_eq_orderedTuples n m (by decide), card_orderedTuples, Nat.choose_one_right]
    dsimp only [n]
    have hodd_3q : Odd (3 * q) := hodd_n
    obtain ⟨t, ht⟩ := hodd_3q
    have hdiv2 : (3 * q - 1) / 2 = t := by omega
    rw [hdiv2]
    have hsubR : ((3 * q - 1 : ℕ) : ℝ) = (2 * t : ℕ) := by rw [ht]; norm_num
    push_cast [hsubR]
    ring
  have hOm_card : ((omegaSet q 1).card : ℝ) = ((q + 1 : ℕ) : ℝ) / 2 := by
    rw [card_omegaSet_odd hodd_q 1, pow_one]
    obtain ⟨t, ht⟩ := hodd_q
    have hdiv2 : (q + 1) / 2 = t + 1 := by omega
    rw [hdiv2, ht]
    push_cast
    ring
  have hdiff_val :
      ((sliceGood n 1 m).card : ℝ) -
        (((Nat.gcd m n + 1 : ℕ) : ℝ) / 2) ^ (1 : ℕ) *
          ((omegaSet (n / Nat.gcd m n) 1).card : ℝ) / ((1 : ℕ).factorial : ℝ) =
      ((q : ℝ) - 3) / 2 := by
    rw [hndiv, hgcd, hS_card, hOm_card]
    have h1 : 1 ≤ 3 * q := by omega
    rw [Nat.cast_sub h1]
    push_cast
    ring
  have hC_lt : 3 * C < ((q : ℝ) - 3) / 2 := by
    have hceil : C ≤ (Nat.ceil C : ℝ) := Nat.le_ceil C
    have hq_real : (q : ℝ) = 6 * (Nat.ceil C : ℝ) + 13 := by
      dsimp only [q]; push_cast; ring
    linarith
  have hbd_main : C * (Nat.gcd m n : ℝ) * (n : ℝ) ^ ((1 : ℕ) - 1) <
      |((sliceGood n 1 m).card : ℝ) -
        (((Nat.gcd m n + 1 : ℕ) : ℝ) / 2) ^ (1 : ℕ) *
          ((omegaSet (n / Nat.gcd m n) 1).card : ℝ) / ((1 : ℕ).factorial : ℝ)| := by
    rw [hdiff_val, hgcd]
    simp only [Nat.sub_self, pow_zero, mul_one]
    have hq_pos_diff : 0 < ((q : ℝ) - 3) / 2 := by
      have : (13 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_ge
      linarith
    rw [abs_of_pos hq_pos_diff]
    linarith
  refine ⟨n, m, hodd_n, by omega, le_rfl, by omega, by omega, by omega, hbd_main, ?_⟩
  rw [sliceGoodInterval_Icc_neg_one_eq, hndiv, omegaSetInterval_Icc_neg_one_eq, ← hndiv]
  exact hbd_main

end Section4Errata

end Papers.arxiv_2303_11822
