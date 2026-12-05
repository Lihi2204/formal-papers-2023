module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. Belousov, S. Derkachov, S. Kharchev, S.
   Khoroshkin, "Hypergeometric identities related to Ruijsenaars systems", arXiv:2303.07350,
   https://arxiv.org/abs/2303.07350, DOI: https://doi.org/10.1016/j.jalgebra.2023.09.033.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
/-
Copyright (c) 2026 The Formal Papers contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Papers.arxiv_2303_07350.TrigonometricMixedAnalytic
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Topology.Algebra.Monoid

/-!
# Proof of the Trigonometric Hypergeometric Identities

Complete proof of the trigonometric hypergeometric identity `\label{I5}` and its symmetric
$q$-Pochhammer form `\label{p4}` in N. Belousov, S. Derkachov, S. Kharchev, and S. Khoroshkin,
*Hypergeometric identities related to Ruijsenaars systems* (`arXiv:2303.07350`).

## Main declarations

- `Papers.arxiv_2303_07350.TrigDenNeZero`: minimal denominator non-vanishing condition for
  `\label{I5}`.
- `Papers.arxiv_2303_07350.SymDenNeZero`: minimal denominator non-vanishing condition for
  `\label{p4}`.
- `Papers.arxiv_2303_07350.trigHypergeometricIdentity`: the trigonometric hypergeometric
  identity `\label{I5}` on `ℂ` under `TrigDenNeZero`.
- `Papers.arxiv_2303_07350.symHypergeometricIdentity`: the symmetric $q$-Pochhammer
  hypergeometric identity `\label{p4}` on `ℂ` under `SymDenNeZero`.
- `Papers.arxiv_2303_07350.exists_trigDenNeZero`,
  `Papers.arxiv_2303_07350.exists_symDenNeZero`: explicit parameter existence for all `n, M`.

## Source correspondence

Source file: `main.tex`:
- `\label{I5}`: `trigHypergeometricIdentity`.
- `\label{p4}`: `symHypergeometricIdentity`.
-/

@[expose] public section

open scoped Finset Topology
open Complex Filter Metric

namespace Papers.arxiv_2303_07350

/-! ### Minimal denominator non-vanishing conditions -/

/-- Minimal denominator non-vanishing condition on `(q, t, u, v)` ensuring that every summand in
`trigSumLHS q t M u v` and `trigSumRHS q t M u v` is well-defined without zero
denominators. -/
@[ext]
structure TrigDenNeZero {n : ℕ} (M : ℕ) {K : Type*} [Field K] (q t : K) (u v : Fin n → K) :
    Prop where
  /-- Base parameter `q` is nonzero. -/
  hq0 : q ≠ 0
  /-- Coupling parameter `t` is nonzero. -/
  ht0 : t ≠ 0
  /-- Every spectral parameter `u i` is nonzero. -/
  hu0 : ∀ i, u i ≠ 0
  /-- Every spectral parameter `v a` is nonzero. -/
  hv0 : ∀ a, v a ≠ 0
  /-- `q ^ r ≠ 1` for `1 ≤ r ≤ M`, ensuring `[q; q]_{k_i} ≠ 0`. -/
  hq : ∀ r : ℕ, 1 ≤ r → r ≤ M → q ^ r ≠ 1
  /-- No diagonal collisions `u i = q ^ p * u j` for `i ≠ j` and `-M < p < M`. -/
  huu : ∀ i j, i ≠ j → ∀ p : ℤ, -(M : ℤ) < p → p < (M : ℤ) → u i ≠ q ^ p * u j
  /-- No diagonal collisions `v a = q ^ p * v b` for `a ≠ b` and `-M < p < M`. -/
  hvv : ∀ a b, a ≠ b → ∀ p : ℤ, -(M : ℤ) < p → p < (M : ℤ) → v a ≠ q ^ p * v b
  /-- No mixed collisions `q ^ r * u j = v a` for `0 ≤ r < M`. -/
  huv : ∀ j a, ∀ r : ℕ, r < M → q ^ r * u j ≠ v a

/-- Minimal denominator non-vanishing condition on square-root parameters `(sq, st, su, sv)`
for the symmetric trigonometric hypergeometric identity `\label{p4}`. -/
@[ext]
structure SymDenNeZero {n : ℕ} (M : ℕ) {K : Type*} [Field K] (sq st : K) (su sv : Fin n → K) :
    Prop where
  /-- Underlying `TrigDenNeZero` condition on `(sq^2, st^2, su^2, sv^2)`. -/
  toTrig : TrigDenNeZero M (sq ^ 2) (st ^ 2) (fun i ↦ su i ^ 2) (fun a ↦ sv a ^ 2)

/-! ### Strong induction and Liouville proof of `\label{I5}` -/

section LiouvilleProof

private structure TrigGeneric {n : ℕ} (q t : ℂ) (u v : Fin n → ℂ) : Prop where
  hq0 : q ≠ 0
  ht0 : t ≠ 0
  hq_nontors : ∀ m : ℤ, m ≠ 0 → q ^ m ≠ 1
  hu0 : ∀ i, u i ≠ 0
  hv0 : ∀ a, v a ≠ 0
  huu : ∀ i j, i ≠ j → ∀ m : ℤ, u i ≠ q ^ m * u j
  hvv : ∀ a b, a ≠ b → ∀ m : ℤ, v a ≠ q ^ m * v b
  huv : ∀ i a, ∀ m : ℤ, u i ≠ q ^ m * v a
  ht_uu : ∀ i j, ∀ m : ℤ, t * u i ≠ q ^ m * u j
  ht_uv : ∀ i a, ∀ m : ℤ, t * u i ≠ q ^ m * v a

private structure TrigPartialGeneric {n : ℕ} (s : Finset (Fin n)) (q t : ℂ) (u v : Fin n → ℂ) :
    Prop where
  hq0 : q ≠ 0
  ht0 : t ≠ 0
  hq_nontors : ∀ m : ℤ, m ≠ 0 → q ^ m ≠ 1
  hu0 : ∀ i, u i ≠ 0
  hv0 : ∀ a, v a ≠ 0
  huu : ∀ i j, i ≠ j → ∀ m : ℤ, u i ≠ q ^ m * u j
  hvv : ∀ a b, a ≠ b → ∀ m : ℤ, v a ≠ q ^ m * v b
  huv : ∀ i a, ∀ m : ℤ, u i ≠ q ^ m * v a
  ht_uu : ∀ i j, ∀ m : ℤ, t * u i ≠ q ^ m * u j
  ht_uv : ∀ i, ∀ a ∈ s, ∀ m : ℤ, t * u i ≠ q ^ m * v a
  hplane : ∀ a ∉ s, v a = t * u a

private theorem trigGeneric_toPartial {n : ℕ} {q t : ℂ} {u v : Fin n → ℂ}
    (hgen : TrigGeneric q t u v) : TrigPartialGeneric Finset.univ q t u v :=
  { hq0 := hgen.hq0, ht0 := hgen.ht0, hq_nontors := hgen.hq_nontors, hu0 := hgen.hu0
    hv0 := hgen.hv0, huu := hgen.huu, hvv := hgen.hvv, huv := hgen.huv, ht_uu := hgen.ht_uu
    ht_uv := fun i a _ m ↦ hgen.ht_uv i a m, hplane := fun a ha ↦ absurd (Finset.mem_univ a) ha }

private theorem trigPartialGeneric_erase_update {n : ℕ} {s : Finset (Fin n)} {q t : ℂ}
    {u v : Fin n → ℂ} {i₀ : Fin n} (_hi₀ : i₀ ∈ s) (hgen : TrigPartialGeneric s q t u v) :
    TrigPartialGeneric (s.erase i₀) q t u (Function.update v i₀ (t * u i₀)) where
  hq0 := hgen.hq0; ht0 := hgen.ht0; hq_nontors := hgen.hq_nontors; hu0 := hgen.hu0; huu := hgen.huu
  hv0 a := by
    by_cases ha : a = i₀
    · simp only [ha, Function.update_self]; exact mul_ne_zero hgen.ht0 (hgen.hu0 i₀)
    · simp only [Function.update_of_ne ha]; exact hgen.hv0 a
  hvv a b hab m h := by
    by_cases ha : a = i₀
    · have hbi : b ≠ i₀ := fun h' ↦ hab (ha.trans h'.symm)
      simp only [ha, Function.update_self, Function.update_of_ne hbi] at h
      by_cases hbs : b ∈ s
      · exact hgen.ht_uv i₀ b hbs m h
      · rw [hgen.hplane b hbs] at h
        exact hgen.huu i₀ b hbi.symm m (mul_left_cancel₀ hgen.ht0 (by
          calc t * u i₀ = q ^ m * (t * u b) := h
            _ = t * (q ^ m * u b) := by ring))
    · by_cases hb : b = i₀
      · simp only [hb, Function.update_self, Function.update_of_ne ha] at h
        have h1 : t * u i₀ = q ^ (-m) * v a := by
          rw [h, ← mul_assoc, ← zpow_add₀ hgen.hq0, neg_add_cancel, zpow_zero, one_mul]
        by_cases has : a ∈ s
        · exact hgen.ht_uv i₀ a has (-m) h1
        · rw [hgen.hplane a has] at h1
          exact hgen.huu i₀ a (Ne.symm ha) (-m) (mul_left_cancel₀ hgen.ht0 (by
            calc t * u i₀ = q ^ (-m) * (t * u a) := h1
              _ = t * (q ^ (-m) * u a) := by ring))
      · simp only [Function.update_of_ne ha, Function.update_of_ne hb] at h
        exact hgen.hvv a b hab m h
  huv i a m h := by
    by_cases ha : a = i₀
    · simp only [ha, Function.update_self] at h
      exact hgen.ht_uu i₀ i (-m) (by
        rw [h, ← mul_assoc, ← zpow_add₀ hgen.hq0, neg_add_cancel, zpow_zero, one_mul])
    · simp only [Function.update_of_ne ha] at h
      exact hgen.huv i a m h
  ht_uu := hgen.ht_uu
  ht_uv i a ha m := by
    rw [Finset.mem_erase] at ha
    simpa only [Function.update_of_ne ha.1] using hgen.ht_uv i a ha.2 m
  hplane a ha := by
    by_cases hai : a = i₀
    · simp [hai]
    · simp only [Function.update_of_ne hai]
      exact hgen.hplane a fun has ↦ ha (Finset.mem_erase.mpr ⟨hai, has⟩)

private theorem q_zpow_div_eq_one'' {q a b : ℂ} (hq0 : q ≠ 0) (hb : b ≠ 0) {ka r : ℕ}
    (h : q ^ (-(ka : ℤ)) * (a / b) * q ^ r = 1) : a = q ^ ((ka : ℤ) - (r : ℤ)) * b := by
  have h3 : q ^ (-(ka : ℤ)) * q ^ r * a = b := by
    simpa [one_mul] using (div_eq_iff hb).mp (show q ^ (-(ka : ℤ)) * q ^ r * a / b = 1 by
      rw [← h]; ring)
  have ha : a = (q ^ r)⁻¹ * (q ^ (-(ka : ℤ)))⁻¹ * b := by
    rw [← h3]; field_simp [pow_ne_zero r hq0, zpow_ne_zero (-(ka : ℤ)) hq0]
  rw [ha, ← zpow_natCast q r, ← zpow_neg, ← zpow_neg, neg_neg, ← zpow_add₀ hq0, neg_add_eq_sub]

private theorem trigDenNeZero_shifted {n M p : ℕ} {q t : ℂ} {u v : Fin n → ℂ} {i₀ : Fin n}
    (hq0 : q ≠ 0) (ht0 : t ≠ 0) (hq_nontors : ∀ m : ℤ, m ≠ 0 → q ^ m ≠ 1)
    (hu0 : ∀ i, u i ≠ 0) (hv0 : ∀ b, b ≠ i₀ → v b ≠ 0)
    (huu : ∀ i j, i ≠ j → ∀ m : ℤ, u i ≠ q ^ m * u j)
    (hvv : ∀ a, a ≠ i₀ → ∀ b, b ≠ i₀ → a ≠ b → ∀ m : ℤ, v a ≠ q ^ m * v b)
    (huv : ∀ i, ∀ a, a ≠ i₀ → ∀ m : ℤ, u i ≠ q ^ m * v a)
    (hp1 : 1 ≤ p) :
    TrigDenNeZero (M - p) q t (Function.update u i₀ (q ^ p * u i₀))
      (Function.update v i₀ (q⁻¹ * u i₀)) where
  hq0 := hq0
  ht0 := ht0
  hu0 i := by
    by_cases hi : i = i₀
    · simp only [hi, Function.update_self]; exact mul_ne_zero (pow_ne_zero p hq0) (hu0 i₀)
    · simp only [Function.update_of_ne hi]; exact hu0 i
  hv0 a := by
    by_cases ha : a = i₀
    · simp only [ha, Function.update_self]; exact mul_ne_zero (inv_ne_zero hq0) (hu0 i₀)
    · simp only [Function.update_of_ne ha]; exact hv0 a ha
  hq r hr1 _ := by
    rw [← zpow_natCast]
    exact hq_nontors (r : ℤ) (by omega)
  huu i j hij m _ _ h := by
    by_cases hi : i = i₀
    · have hj : j ≠ i₀ := fun h' ↦ hij (hi.trans h'.symm)
      simp only [hi, Function.update_self, Function.update_of_ne hj] at h
      exact huu i₀ j hj.symm (m - (p : ℤ)) (by
        have h1 : u i₀ = (q ^ p)⁻¹ * (q ^ m * u j) := by
          rw [← h]; field_simp [pow_ne_zero p hq0]
        rwa [← zpow_natCast q p, ← zpow_neg, ← mul_assoc, ← zpow_add₀ hq0,
          neg_add_eq_sub] at h1)
    · by_cases hj : j = i₀
      · simp only [hj, Function.update_self, Function.update_of_ne hi] at h
        exact huu i i₀ hi (m + (p : ℤ)) (by
          rw [h, ← zpow_natCast q p, ← mul_assoc, ← zpow_add₀ hq0])
      · simp only [Function.update_of_ne hi, Function.update_of_ne hj] at h
        exact huu i j hij m h
  hvv a b hab m _ _ h := by
    by_cases ha : a = i₀
    · have hb : b ≠ i₀ := fun h' ↦ hab (ha.trans h'.symm)
      simp only [ha, Function.update_self, Function.update_of_ne hb] at h
      exact huv i₀ b hb (m + 1) (by
        have h1 : u i₀ = q * (q ^ m * v b) := by
          calc u i₀ = q * (q⁻¹ * u i₀) := (mul_inv_cancel_left₀ hq0 _).symm
            _ = q * (q ^ m * v b) := by rw [h]
        nth_rw 1 [← zpow_one q] at h1
        rwa [← mul_assoc, ← zpow_add₀ hq0, add_comm 1 m] at h1)
    · by_cases hb : b = i₀
      · simp only [hb, Function.update_self, Function.update_of_ne ha] at h
        exact huv i₀ a ha (1 - m) (by
          have h1 : q ^ (1 - m) * v a = q ^ (1 - m) * (q ^ m * (q⁻¹ * u i₀)) := by rw [h]
          rw [← mul_assoc, ← zpow_add₀ hq0,
            show 1 - m + m = 1 by ring, zpow_one, mul_inv_cancel_left₀ hq0] at h1
          exact h1.symm)
      · simp only [Function.update_of_ne ha, Function.update_of_ne hb] at h
        exact hvv a ha b hb hab m h
  huv j a r _ h := by
    by_cases hj : j = i₀ <;> by_cases ha : a = i₀
    · simp only [hj, ha, Function.update_self] at h
      have h1 : q ^ ((r + p + 1 : ℕ) : ℤ) = 1 := by
        have h2 : q ^ (r + p + 1) * u i₀ = 1 * u i₀ := by
          calc q ^ (r + p + 1) * u i₀ = q * (q ^ r * (q ^ p * u i₀)) := by
                rw [pow_succ, pow_add]; ring
            _ = q * (q⁻¹ * u i₀) := by rw [h]
            _ = 1 * u i₀ := by rw [← mul_assoc, mul_inv_cancel₀ hq0]
        rw [zpow_natCast]
        exact mul_right_cancel₀ (hu0 i₀) h2
      exact hq_nontors ((r + p + 1 : ℕ) : ℤ) (by omega) h1
    · simp only [hj, Function.update_self, Function.update_of_ne ha] at h
      exact huv i₀ a ha (-((r + p : ℕ) : ℤ)) (by
        have h1 : q ^ (r + p) * u i₀ = v a := by rw [pow_add, mul_assoc, h]
        have h2 : u i₀ = (q ^ (r + p))⁻¹ * v a := by
          rw [← h1]; field_simp [pow_ne_zero (r + p) hq0]
        rwa [← zpow_natCast, ← zpow_neg] at h2)
    · simp only [ha, Function.update_self, Function.update_of_ne hj] at h
      exact huu j i₀ hj (-1 - (r : ℤ)) (by
        have h1 : u j = (q ^ r)⁻¹ * (q⁻¹ * u i₀) := by
          rw [← h]; field_simp [pow_ne_zero r hq0]
        rwa [← zpow_natCast q r, ← zpow_neg, ← zpow_neg_one q, ← mul_assoc, ← zpow_add₀ hq0,
          show -(r : ℤ) + -1 = -1 - (r : ℤ) by ring] at h1)
    · simp only [Function.update_of_ne hj, Function.update_of_ne ha] at h
      exact huv j a ha (-(r : ℤ)) (by
        have h1 : u j = (q ^ r)⁻¹ * v a := by
          rw [← h]; field_simp [pow_ne_zero r hq0]
        rwa [← zpow_natCast, ← zpow_neg] at h1)

private theorem analyticAt_trigDiff_update_v_away {n M : ℕ} {q t : ℂ} {u v : Fin n → ℂ} {i₀ : Fin n}
    (hq0 : q ≠ 0) (hv0 : ∀ b, b ≠ i₀ → v b ≠ 0)
    (hvv : ∀ a, a ≠ i₀ → ∀ b, b ≠ i₀ → a ≠ b → ∀ m : ℤ, v a ≠ q ^ m * v b)
    (huv : ∀ i, ∀ a, a ≠ i₀ → ∀ m : ℤ, u i ≠ q ^ m * v a)
    {z : ℂ} (hz0 : z ≠ 0)
    (hz_v : ∀ b, b ≠ i₀ → ∀ m : ℤ, z ≠ q ^ m * v b)
    (hz_u : ∀ j, ∀ r : ℕ, r < M → z ≠ q ^ r * u j) :
    AnalyticAt ℂ (fun w ↦ trigSumLHS q t M u (Function.update v i₀ w) -
        trigSumRHS q t M u (Function.update v i₀ w)) z := by
  have hqp : ∀ {f : ℂ → ℂ} (m : ℕ), AnalyticAt ℂ f z →
      AnalyticAt ℂ (fun w ↦ TauCeti.qPochhammer (f w) q m) z := fun _ hf ↦ by
    simp_rw [TauCeti.qPochhammer_def]
    exact Finset.analyticAt_fun_prod _ fun _ _ ↦ analyticAt_const.sub (hf.mul analyticAt_const)
  have hupd_an : ∀ b : Fin n, AnalyticAt ℂ (fun w ↦ Function.update v i₀ w b) z := fun b ↦ by
    by_cases hb : b = i₀
    · simp only [hb, Function.update_self]; exact analyticAt_id
    · simp only [Function.update_of_ne hb]; exact analyticAt_const
  have hvz0 : ∀ b : Fin n, Function.update v i₀ z b ≠ 0 := fun b ↦ by
    by_cases hb : b = i₀
    · simp only [hb, Function.update_self]; exact hz0
    · simp only [Function.update_of_ne hb]; exact hv0 b hb
  have huv_ne : ∀ (a j : Fin n) {m : ℕ}, m ≤ M →
      TauCeti.qPochhammer (u j / Function.update v i₀ z a) q m ≠ 0 := fun a j {m} hm ↦ by
    rw [TauCeti.qPochhammer_ne_zero_iff]; intro r hr heq
    have hsol := q_zpow_div_eq_one'' hq0 (hvz0 a)
      (by simpa using heq : q ^ (-(0 : ℕ) : ℤ) * (u j / Function.update v i₀ z a) * q ^ r = 1)
    simp only [Nat.cast_zero, zero_sub] at hsol
    by_cases ha : a = i₀
    · simp only [ha, Function.update_self] at hsol
      exact hz_u j r (lt_of_lt_of_le hr hm) (by
        rw [hsol, ← zpow_natCast q r, ← mul_assoc, ← zpow_add₀ hq0, add_neg_cancel,
          zpow_zero, one_mul])
    · simp only [Function.update_of_ne ha] at hsol; exact huv j a ha (-(r : ℤ)) hsol
  have hvv_ne : ∀ (a b : Fin n), a ≠ b → ∀ (ka kb : ℕ),
      TauCeti.qPochhammer (q ^ (-(ka : ℤ)) *
        (Function.update v i₀ z a / Function.update v i₀ z b)) q kb ≠ 0 := fun a b hab ka kb ↦ by
    rw [TauCeti.qPochhammer_ne_zero_iff]; intro r _ heq
    have hsol := q_zpow_div_eq_one'' hq0 (hvz0 b) heq
    by_cases ha : a = i₀
    · have hbi : b ≠ i₀ := fun h ↦ hab (ha.trans h.symm)
      simp only [ha, Function.update_self, Function.update_of_ne hbi] at hsol
      exact hz_v b hbi _ hsol
    · by_cases hb : b = i₀
      · simp only [hb, Function.update_self, Function.update_of_ne ha] at hsol
        exact hz_v a ha (-((ka : ℤ) - (r : ℤ))) (by
          rw [hsol, ← mul_assoc, ← zpow_add₀ hq0, neg_add_cancel, zpow_zero, one_mul])
      · simp only [Function.update_of_ne ha, Function.update_of_ne hb] at hsol
        exact hvv a ha b hb hab _ hsol
  have hk_le : ∀ k ∈ weakCompositions n M, ∀ i : Fin n, k i ≤ M := fun k hk i ↦
    (mem_weakCompositions.mp hk) ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ i)
  have hL : AnalyticAt ℂ (fun w ↦ trigSumLHS q t M u (Function.update v i₀ w)) z := by
    simp_rw [trigSumLHS_def, trigTermLHS_def]
    refine Finset.analyticAt_fun_sum _ fun k hk ↦
      analyticAt_const.fun_mul (Finset.analyticAt_fun_prod _ fun a _ ↦
        Finset.analyticAt_fun_prod _ fun j _ ↦
          (hqp _ (analyticAt_const.mul (analyticAt_const.div (hupd_an a) (hvz0 a)))).fun_div
            (hqp _ (analyticAt_const.div (hupd_an a) (hvz0 a)))
            (huv_ne a j (hk_le k hk j)))
  have hR : AnalyticAt ℂ (fun w ↦ trigSumRHS q t M u (Function.update v i₀ w)) z := by
    simp_rw [trigSumRHS_def, trigTermRHS_def]
    refine Finset.analyticAt_fun_sum _ fun k hk ↦
      (analyticAt_const.fun_mul
        (Finset.analyticAt_fun_prod _ fun a _ ↦ Finset.analyticAt_fun_prod _ fun b hb ↦
          (hqp _ (analyticAt_const.mul ((hupd_an a).div (hupd_an b) (hvz0 b)))).fun_div
            (hqp _ (analyticAt_const.mul ((hupd_an a).div (hupd_an b) (hvz0 b))))
            (hvv_ne a b (Finset.ne_of_mem_erase hb).symm (k a) (k b)))).fun_mul
        (Finset.analyticAt_fun_prod _ fun a _ ↦ Finset.analyticAt_fun_prod _ fun j _ ↦
          (hqp _ (analyticAt_const.mul (analyticAt_const.div (hupd_an a) (hvz0 a)))).fun_div
            (hqp _ (analyticAt_const.div (hupd_an a) (hvz0 a)))
            (huv_ne a j (hk_le k hk a)))
  exact hL.sub hR

private theorem analyticAt_trigDiff_update_v_zero {n M : ℕ} {q t : ℂ} {u v : Fin n → ℂ} {i₀ : Fin n}
    (hq0 : q ≠ 0) (hu0 : ∀ i, u i ≠ 0) (hv0 : ∀ b, b ≠ i₀ → v b ≠ 0) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G 0 ∧
      ∀ᶠ z in 𝓝[≠] (0 : ℂ),
        trigSumLHS q t M u (Function.update v i₀ z) -
          trigSumRHS q t M u (Function.update v i₀ z) = G z := by
  have hfun_id : AnalyticAt ℂ (fun z : ℂ ↦ z) (0 : ℂ) := analyticAt_id
  have hqp_zero : ∀ (c : ℂ) (m : ℕ) {z : ℂ}, z ≠ 0 →
      z ^ m * TauCeti.qPochhammer (c / z) q m = ∏ r ∈ Finset.range m, (z - q ^ r * c) := by
    intro c m z hz0
    rw [TauCeti.qPochhammer_def, show z ^ m = ∏ _r ∈ Finset.range m, z by simp,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    field_simp [hz0]
  let G : ℂ → ℂ := fun z ↦
    (∑ k ∈ weakCompositions n M,
      (∏ i : Fin n, TauCeti.qPochhammer (q * t) q (k i) / TauCeti.qPochhammer q q (k i)) *
      (∏ i : Fin n, ∏ j ∈ Finset.univ.erase i,
        TauCeti.qPochhammer (t⁻¹ * q ^ (-(k j : ℤ)) * (u i / u j)) q (k i) /
          TauCeti.qPochhammer (q ^ (-(k j : ℤ)) * (u i / u j)) q (k i)) *
      (∏ a ∈ Finset.univ.erase i₀, ∏ j : Fin n,
        TauCeti.qPochhammer (t * (u j / v a)) q (k j) / TauCeti.qPochhammer (u j / v a) q (k j)) *
      (∏ j : Fin n,
        (∏ r ∈ Finset.range (k j), (z - q ^ r * (t * u j))) /
          (∏ r ∈ Finset.range (k j), (z - q ^ r * u j)))) -
    (∑ k ∈ weakCompositions n M,
      (∏ a : Fin n, TauCeti.qPochhammer (q * t) q (k a) / TauCeti.qPochhammer q q (k a)) *
      (∏ a ∈ Finset.univ.erase i₀, ∏ b ∈ (Finset.univ.erase a).erase i₀,
        TauCeti.qPochhammer (t⁻¹ * q ^ (-(k a : ℤ)) * (v a / v b)) q (k b) /
          TauCeti.qPochhammer (q ^ (-(k a : ℤ)) * (v a / v b)) q (k b)) *
      (∏ b ∈ Finset.univ.erase i₀,
        TauCeti.qPochhammer (t⁻¹ * q ^ (-(k i₀ : ℤ)) * (z / v b)) q (k b) /
          TauCeti.qPochhammer (q ^ (-(k i₀ : ℤ)) * (z / v b)) q (k b)) *
      (∏ a ∈ Finset.univ.erase i₀,
        (∏ r ∈ Finset.range (k i₀), (z - q ^ r * (t⁻¹ * q ^ (-(k a : ℤ)) * v a))) /
          (∏ r ∈ Finset.range (k i₀), (z - q ^ r * (q ^ (-(k a : ℤ)) * v a)))) *
      (∏ a ∈ Finset.univ.erase i₀, ∏ j : Fin n,
        TauCeti.qPochhammer (t * (u j / v a)) q (k a) / TauCeti.qPochhammer (u j / v a) q (k a)) *
      (∏ j : Fin n,
        (∏ r ∈ Finset.range (k i₀), (z - q ^ r * (t * u j))) /
          (∏ r ∈ Finset.range (k i₀), (z - q ^ r * u j))))
  refine ⟨G, ?_, ?_⟩
  · have hP_an : ∀ (c : ℂ) (m : ℕ),
        AnalyticAt ℂ (fun z ↦ ∏ r ∈ Finset.range m, (z - q ^ r * c)) (0 : ℂ) :=
      fun c m ↦ Finset.analyticAt_fun_prod _ fun _ _ ↦ hfun_id.fun_sub analyticAt_const
    have hP_ne : ∀ (c : ℂ) (m : ℕ), c ≠ 0 →
        (∏ r ∈ Finset.range m, ((0 : ℂ) - q ^ r * c)) ≠ 0 := fun c m hc ↦
      Finset.prod_ne_zero_iff.mpr fun r _ ↦ by simp [pow_ne_zero r hq0, hc]
    have hqp0_an : ∀ (c d : ℂ), d ≠ 0 → ∀ (m : ℕ),
        AnalyticAt ℂ (fun z ↦ TauCeti.qPochhammer (c * (z / d)) q m) (0 : ℂ) := fun c d hd m ↦ by
      simp_rw [TauCeti.qPochhammer_def]
      exact Finset.analyticAt_fun_prod _ fun _ _ ↦
        analyticAt_const.fun_sub
          ((analyticAt_const.fun_mul (hfun_id.fun_div analyticAt_const hd)).fun_mul
            analyticAt_const)
    refine (Finset.analyticAt_fun_sum _ fun k _ ↦
      analyticAt_const.fun_mul (Finset.analyticAt_fun_prod _ fun j _ ↦
        (hP_an _ _).fun_div (hP_an _ _) (hP_ne _ _ (hu0 j)))).fun_sub
      (Finset.analyticAt_fun_sum _ fun k _ ↦
        ((((analyticAt_const.fun_mul (Finset.analyticAt_fun_prod _ fun b hb ↦
          (hqp0_an _ _ (hv0 b (Finset.ne_of_mem_erase hb)) _).fun_div
            (hqp0_an _ _ (hv0 b (Finset.ne_of_mem_erase hb)) _)
            (by simp [TauCeti.qPochhammer_def]))).fun_mul
          (Finset.analyticAt_fun_prod _ fun a ha ↦
            (hP_an _ _).fun_div (hP_an _ _)
              (hP_ne _ _ (mul_ne_zero (zpow_ne_zero _ hq0)
                (hv0 a (Finset.ne_of_mem_erase ha)))))).fun_mul
          analyticAt_const).fun_mul
          (Finset.analyticAt_fun_prod _ fun j _ ↦
            (hP_an _ _).fun_div (hP_an _ _) (hP_ne _ _ (hu0 j)))))
  · filter_upwards [self_mem_nhdsWithin] with z hz0
    have hz0' : z ≠ 0 := hz0
    simp only [G, trigSumLHS_def, trigSumRHS_def, trigTermLHS_def, trigTermRHS_def]
    congr 1
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Finset.mul_prod_erase Finset.univ (fun a ↦ ∏ j : Fin n,
          TauCeti.qPochhammer (t * (u j / Function.update v i₀ z a)) q (k j) /
            TauCeti.qPochhammer (u j / Function.update v i₀ z a) q (k j)) (Finset.mem_univ i₀)]
      simp only [Function.update_self]
      have hrest : (∏ a ∈ Finset.univ.erase i₀, ∏ j : Fin n,
          TauCeti.qPochhammer (t * (u j / Function.update v i₀ z a)) q (k j) /
            TauCeti.qPochhammer (u j / Function.update v i₀ z a) q (k j)) =
          ∏ a ∈ Finset.univ.erase i₀, ∏ j : Fin n,
            TauCeti.qPochhammer (t * (u j / v a)) q (k j) /
              TauCeti.qPochhammer (u j / v a) q (k j) :=
        Finset.prod_congr rfl fun a ha ↦ Finset.prod_congr rfl fun j _ ↦ by
          simp [Finset.ne_of_mem_erase ha]
      have hi0 : (∏ j : Fin n,
          TauCeti.qPochhammer (t * (u j / z)) q (k j) / TauCeti.qPochhammer (u j / z) q (k j)) =
          ∏ j : Fin n,
            (∏ r ∈ Finset.range (k j), (z - q ^ r * (t * u j))) /
              (∏ r ∈ Finset.range (k j), (z - q ^ r * u j)) := by
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        have htuj : t * (u j / z) = t * u j / z := by ring
        rw [htuj, ← hqp_zero (t * u j) (k j) hz0', ← hqp_zero (u j) (k j) hz0',
          mul_div_mul_left _ _ (pow_ne_zero _ hz0')]
      rw [hrest, hi0]; ring
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Finset.mul_prod_erase Finset.univ (fun a ↦ ∏ b ∈ Finset.univ.erase a,
          TauCeti.qPochhammer (t⁻¹ * q ^ (-(k a : ℤ)) *
            (Function.update v i₀ z a / Function.update v i₀ z b)) q (k b) /
          TauCeti.qPochhammer (q ^ (-(k a : ℤ)) *
            (Function.update v i₀ z a / Function.update v i₀ z b)) q (k b)) (Finset.mem_univ i₀),
        ← Finset.mul_prod_erase Finset.univ (fun a ↦ ∏ j : Fin n,
          TauCeti.qPochhammer (t * (u j / Function.update v i₀ z a)) q (k a) /
            TauCeti.qPochhammer (u j / Function.update v i₀ z a) q (k a)) (Finset.mem_univ i₀)]
      simp only [Function.update_self]
      have hdiag_split : (∏ a ∈ Finset.univ.erase i₀, ∏ b ∈ Finset.univ.erase a,
          TauCeti.qPochhammer (t⁻¹ * q ^ (-(k a : ℤ)) *
            (Function.update v i₀ z a / Function.update v i₀ z b)) q (k b) /
          TauCeti.qPochhammer (q ^ (-(k a : ℤ)) *
            (Function.update v i₀ z a / Function.update v i₀ z b)) q (k b)) =
          (∏ a ∈ Finset.univ.erase i₀,
            TauCeti.qPochhammer (t⁻¹ * q ^ (-(k a : ℤ)) * (v a / z)) q (k i₀) /
              TauCeti.qPochhammer (q ^ (-(k a : ℤ)) * (v a / z)) q (k i₀)) *
          (∏ a ∈ Finset.univ.erase i₀, ∏ b ∈ (Finset.univ.erase a).erase i₀,
            TauCeti.qPochhammer (t⁻¹ * q ^ (-(k a : ℤ)) * (v a / v b)) q (k b) /
              TauCeti.qPochhammer (q ^ (-(k a : ℤ)) * (v a / v b)) q (k b)) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun a ha ↦ ?_
        have hai : a ≠ i₀ := Finset.ne_of_mem_erase ha
        rw [← Finset.mul_prod_erase (Finset.univ.erase a) _
          (Finset.mem_erase.mpr ⟨hai.symm, Finset.mem_univ i₀⟩)]
        simp only [Function.update_self, Function.update_of_ne hai]
        congr 1
        exact Finset.prod_congr rfl fun b hb ↦ by simp [Finset.ne_of_mem_erase hb]
      have hb_eq : (∏ b ∈ Finset.univ.erase i₀,
          TauCeti.qPochhammer (t⁻¹ * q ^ (-(k i₀ : ℤ)) * (z / Function.update v i₀ z b)) q (k b) /
            TauCeti.qPochhammer (q ^ (-(k i₀ : ℤ)) * (z / Function.update v i₀ z b)) q (k b)) =
          ∏ b ∈ Finset.univ.erase i₀,
            TauCeti.qPochhammer (t⁻¹ * q ^ (-(k i₀ : ℤ)) * (z / v b)) q (k b) /
              TauCeti.qPochhammer (q ^ (-(k i₀ : ℤ)) * (z / v b)) q (k b) :=
        Finset.prod_congr rfl fun b hb ↦ by simp [Finset.ne_of_mem_erase hb]
      have ha_zero : (∏ a ∈ Finset.univ.erase i₀,
          TauCeti.qPochhammer (t⁻¹ * q ^ (-(k a : ℤ)) * (v a / z)) q (k i₀) /
            TauCeti.qPochhammer (q ^ (-(k a : ℤ)) * (v a / z)) q (k i₀)) =
          ∏ a ∈ Finset.univ.erase i₀,
            (∏ r ∈ Finset.range (k i₀), (z - q ^ r * (t⁻¹ * q ^ (-(k a : ℤ)) * v a))) /
              (∏ r ∈ Finset.range (k i₀), (z - q ^ r * (q ^ (-(k a : ℤ)) * v a))) := by
        refine Finset.prod_congr rfl fun a _ ↦ ?_
        have harg1 : t⁻¹ * q ^ (-(k a : ℤ)) * (v a / z) = t⁻¹ * q ^ (-(k a : ℤ)) * v a / z := by
          ring
        have harg2 : q ^ (-(k a : ℤ)) * (v a / z) = q ^ (-(k a : ℤ)) * v a / z := by ring
        rw [harg1, harg2, ← hqp_zero (t⁻¹ * q ^ (-(k a : ℤ)) * v a) (k i₀) hz0',
          ← hqp_zero (q ^ (-(k a : ℤ)) * v a) (k i₀) hz0',
          mul_div_mul_left _ _ (pow_ne_zero _ hz0')]
      have hmix_rest : (∏ a ∈ Finset.univ.erase i₀, ∏ j : Fin n,
          TauCeti.qPochhammer (t * (u j / Function.update v i₀ z a)) q (k a) /
            TauCeti.qPochhammer (u j / Function.update v i₀ z a) q (k a)) =
          ∏ a ∈ Finset.univ.erase i₀, ∏ j : Fin n,
            TauCeti.qPochhammer (t * (u j / v a)) q (k a) /
              TauCeti.qPochhammer (u j / v a) q (k a) :=
        Finset.prod_congr rfl fun a ha ↦ Finset.prod_congr rfl fun j _ ↦ by
          simp [Finset.ne_of_mem_erase ha]
      have hmix_i0 : (∏ j : Fin n,
          TauCeti.qPochhammer (t * (u j / z)) q (k i₀) / TauCeti.qPochhammer (u j / z) q (k i₀)) =
          ∏ j : Fin n,
            (∏ r ∈ Finset.range (k i₀), (z - q ^ r * (t * u j))) /
              (∏ r ∈ Finset.range (k i₀), (z - q ^ r * u j)) := by
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        have htuj : t * (u j / z) = t * u j / z := by ring
        rw [htuj, ← hqp_zero (t * u j) (k i₀) hz0', ← hqp_zero (u j) (k i₀) hz0',
          mul_div_mul_left _ _ (pow_ne_zero _ hz0')]
      rw [hdiag_split, hb_eq, ha_zero, hmix_rest, hmix_i0]; ring

private theorem tendsto_finset_prod' {α ι : Type*} (s : Finset ι) {l : Filter α}
    {f : ι → α → ℂ} {a : ι → ℂ} (h : ∀ i ∈ s, Tendsto (fun x ↦ f i x) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∏ i ∈ s, f i x) l (𝓝 (∏ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact tendsto_const_nhds
  | insert i s hi ih =>
    simp_rw [Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self i s)).mul
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

private theorem tendsto_finset_sum' {α ι : Type*} (s : Finset ι) {l : Filter α}
    {f : ι → α → ℂ} {a : ι → ℂ} (h : ∀ i ∈ s, Tendsto (fun x ↦ f i x) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

private theorem exists_tendsto_prod {α ι : Type*} (s : Finset ι) {l : Filter α}
    {f : ι → α → ℂ} (h : ∀ i ∈ s, ∃ a : ℂ, Tendsto (fun x ↦ f i x) l (𝓝 a)) :
    ∃ A : ℂ, Tendsto (fun x ↦ ∏ i ∈ s, f i x) l (𝓝 A) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by simp only [Finset.prod_empty]; exact tendsto_const_nhds⟩
  | insert i s hi ih =>
    obtain ⟨a, ha⟩ := h i (Finset.mem_insert_self i s)
    obtain ⟨A, hA⟩ := ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj)
    exact ⟨a * A, by simp_rw [Finset.prod_insert hi]; exact ha.mul hA⟩

private theorem exists_tendsto_sum {α ι : Type*} (s : Finset ι) {l : Filter α}
    {f : ι → α → ℂ} (h : ∀ i ∈ s, ∃ a : ℂ, Tendsto (fun x ↦ f i x) l (𝓝 a)) :
    ∃ A : ℂ, Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 A) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp only [Finset.sum_empty]; exact tendsto_const_nhds⟩
  | insert i s hi ih =>
    obtain ⟨a, ha⟩ := h i (Finset.mem_insert_self i s)
    obtain ⟨A, hA⟩ := ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj)
    exact ⟨a + A, by simp_rw [Finset.sum_insert hi]; exact ha.add hA⟩

private theorem bounded_trigDiff_update_v_atTop {n M : ℕ} {q t : ℂ} {u v : Fin n → ℂ} {i₀ : Fin n}
    (hq0 : q ≠ 0) (hv0 : ∀ b, b ≠ i₀ → v b ≠ 0) :
    ∃ R C : ℝ, 0 < R ∧ ∀ z : ℂ, R ≤ ‖z‖ →
      ‖trigSumLHS q t M u (Function.update v i₀ z) -
        trigSumRHS q t M u (Function.update v i₀ z)‖ ≤ C := by
  let l : Filter ℂ := Filter.comap (‖·‖) atTop
  have hdiv0 : ∀ c : ℂ, Tendsto (fun z : ℂ ↦ c / z) l (𝓝 0) := fun c ↦ by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp_rw [norm_div]
    exact tendsto_const_nhds.div_atTop Filter.tendsto_comap
  have hlim_inv : ∀ (c : ℂ) (m : ℕ),
      Tendsto (fun z : ℂ ↦ TauCeti.qPochhammer (c / z) q m) l (𝓝 1) := fun c m ↦ by
    simp_rw [TauCeti.qPochhammer_def]
    have h1 : (1 : ℂ) = ∏ _r ∈ Finset.range m, (1 : ℂ) := by simp
    rw [h1]
    refine tendsto_finset_prod' _ fun r _ ↦ ?_
    have h0 : Tendsto (fun z : ℂ ↦ (c / z) * q ^ r) l (𝓝 0) := by
      simpa using (hdiv0 c).mul_const (q ^ r)
    simpa using tendsto_const_nhds.sub h0
  have hlim_lin : ∀ (a b : ℂ) (hb : b ≠ 0) (m : ℕ),
      Tendsto (fun z : ℂ ↦
        TauCeti.qPochhammer (a * (z / b)) q m / TauCeti.qPochhammer (z / b) q m)
        l (𝓝 (a ^ m)) := fun a b hb m ↦ by
    simp_rw [TauCeti.qPochhammer_def, ← Finset.prod_div_distrib]
    rw [show a ^ m = ∏ _r ∈ Finset.range m, a by simp]
    refine tendsto_finset_prod' _ fun r _ ↦ ?_
    have hqr : q ^ r ≠ 0 := pow_ne_zero r hq0
    have h0 : Tendsto (fun z : ℂ ↦ b * (q ^ r)⁻¹ * z⁻¹) l (𝓝 0) := by
      simpa [div_eq_mul_inv] using hdiv0 (b * (q ^ r)⁻¹)
    have hev : (fun z : ℂ ↦ (1 - (a * (z / b)) * q ^ r) / (1 - (z / b) * q ^ r)) =ᶠ[l]
        fun z ↦ (b * (q ^ r)⁻¹ * z⁻¹ - a) / (b * (q ^ r)⁻¹ * z⁻¹ - 1) := by
      filter_upwards [Filter.tendsto_comap.eventually_gt_atTop (0 : ℝ)] with z hz
      have hz0 : z ≠ 0 := norm_pos_iff.mp hz
      field_simp [hb, hqr, hz0]
    refine Tendsto.congr' hev.symm ?_
    have hnum := h0.sub (tendsto_const_nhds (x := a))
    have hden := h0.sub (tendsto_const_nhds (x := (1 : ℂ)))
    simpa [Pi.div_def] using hnum.div hden (by norm_num)
  have hex_L : ∃ L₁ : ℂ, Tendsto (fun z : ℂ ↦
      trigSumLHS q t M u (Function.update v i₀ z)) l (𝓝 L₁) := by
    simp_rw [trigSumLHS_def, trigTermLHS_def]
    refine exists_tendsto_sum _ fun k _ ↦ ?_
    have hex_P : ∃ P : ℂ, Tendsto (fun z : ℂ ↦ ∏ a : Fin n, ∏ j : Fin n,
        TauCeti.qPochhammer (t * (u j / Function.update v i₀ z a)) q (k j) /
          TauCeti.qPochhammer (u j / Function.update v i₀ z a) q (k j)) l (𝓝 P) :=
      exists_tendsto_prod Finset.univ fun a _ ↦
        exists_tendsto_prod Finset.univ fun j _ ↦ by
          by_cases ha : a = i₀
          · refine ⟨1, ?_⟩
            simp only [ha, Function.update_self]
            have htuj : ∀ z, t * (u j / z) = t * u j / z := fun z ↦ by ring
            simp_rw [htuj]
            simpa [Pi.div_def] using
              (hlim_inv (t * u j) (k j)).div (hlim_inv (u j) (k j)) one_ne_zero
          · exact ⟨_, by simp only [Function.update_of_ne ha]; exact tendsto_const_nhds⟩
    obtain ⟨P, hP⟩ := hex_P
    exact ⟨_, tendsto_const_nhds.mul hP⟩
  have hex_R : ∃ L₂ : ℂ, Tendsto (fun z : ℂ ↦
      trigSumRHS q t M u (Function.update v i₀ z)) l (𝓝 L₂) := by
    simp_rw [trigSumRHS_def, trigTermRHS_def]
    refine exists_tendsto_sum _ fun k _ ↦ ?_
    have hex_P₁ : ∃ P₁ : ℂ, Tendsto (fun z : ℂ ↦ ∏ a : Fin n, ∏ b ∈ Finset.univ.erase a,
        TauCeti.qPochhammer (t⁻¹ * q ^ (-(k a : ℤ)) *
          (Function.update v i₀ z a / Function.update v i₀ z b)) q (k b) /
          TauCeti.qPochhammer (q ^ (-(k a : ℤ)) *
            (Function.update v i₀ z a / Function.update v i₀ z b)) q (k b)) l (𝓝 P₁) :=
      exists_tendsto_prod Finset.univ fun a _ ↦
        exists_tendsto_prod (Finset.univ.erase a) fun b hb ↦ by
          have hab : a ≠ b := (Finset.ne_of_mem_erase hb).symm
          by_cases ha : a = i₀
          · have hbi : b ≠ i₀ := fun h ↦ hab (ha.trans h.symm)
            refine ⟨(t⁻¹) ^ (k b), ?_⟩
            simp only [ha, Function.update_self, Function.update_of_ne hbi]
            have harg1 : ∀ z, t⁻¹ * q ^ (-(k i₀ : ℤ)) * (z / v b) =
                t⁻¹ * (z / (q ^ (k i₀ : ℤ) * v b)) := fun z ↦ by rw [zpow_neg]; ring
            have harg2 : ∀ z, q ^ (-(k i₀ : ℤ)) * (z / v b) =
                z / (q ^ (k i₀ : ℤ) * v b) := fun z ↦ by rw [zpow_neg]; ring
            simp_rw [harg1, harg2]
            exact hlim_lin t⁻¹ (q ^ (k i₀ : ℤ) * v b)
              (mul_ne_zero (zpow_ne_zero _ hq0) (hv0 b hbi)) (k b)
          · by_cases hb' : b = i₀
            · refine ⟨1, ?_⟩
              simp only [hb', Function.update_self, Function.update_of_ne ha]
              have harg1 : ∀ z, t⁻¹ * q ^ (-(k a : ℤ)) * (v a / z) =
                  (t⁻¹ * q ^ (-(k a : ℤ)) * v a) / z := fun z ↦ by ring
              have harg2 : ∀ z, q ^ (-(k a : ℤ)) * (v a / z) =
                  (q ^ (-(k a : ℤ)) * v a) / z := fun z ↦ by ring
              simp_rw [harg1, harg2]
              simpa [Pi.div_def] using (hlim_inv _ (k i₀)).div (hlim_inv _ (k i₀)) one_ne_zero
            · exact ⟨_, by
                simp only [Function.update_of_ne ha, Function.update_of_ne hb']
                exact tendsto_const_nhds⟩
    have hex_P₂ : ∃ P₂ : ℂ, Tendsto (fun z : ℂ ↦ ∏ a : Fin n, ∏ j : Fin n,
        TauCeti.qPochhammer (t * (u j / Function.update v i₀ z a)) q (k a) /
          TauCeti.qPochhammer (u j / Function.update v i₀ z a) q (k a)) l (𝓝 P₂) :=
      exists_tendsto_prod Finset.univ fun a _ ↦
        exists_tendsto_prod Finset.univ fun j _ ↦ by
          by_cases ha : a = i₀
          · refine ⟨1, ?_⟩
            simp only [ha, Function.update_self]
            have htuj : ∀ z, t * (u j / z) = t * u j / z := fun z ↦ by ring
            simp_rw [htuj]
            simpa [Pi.div_def] using
              (hlim_inv (t * u j) (k i₀)).div (hlim_inv (u j) (k i₀)) one_ne_zero
          · exact ⟨_, by simp only [Function.update_of_ne ha]; exact tendsto_const_nhds⟩
    obtain ⟨P₁, hP₁⟩ := hex_P₁
    obtain ⟨P₂, hP₂⟩ := hex_P₂
    exact ⟨_, (tendsto_const_nhds.mul hP₁).mul hP₂⟩
  obtain ⟨L₁, hL₁⟩ := hex_L
  obtain ⟨L₂, hL₂⟩ := hex_R
  have hex_lim : ∃ L : ℂ, Tendsto (fun z : ℂ ↦
      trigSumLHS q t M u (Function.update v i₀ z) -
        trigSumRHS q t M u (Function.update v i₀ z)) l (𝓝 L) := ⟨L₁ - L₂, hL₁.sub hL₂⟩
  obtain ⟨L, hL⟩ := hex_lim
  have hev := Filter.eventually_comap.mp (hL.eventually (Metric.ball_mem_nhds L zero_lt_one))
  obtain ⟨B, hB⟩ := Filter.eventually_atTop.mp hev
  refine ⟨max B 1, ‖L‖ + 1, by linarith [le_max_right B 1], fun z hz ↦ ?_⟩
  have hball : trigSumLHS q t M u (Function.update v i₀ z) -
      trigSumRHS q t M u (Function.update v i₀ z) ∈ Metric.ball L 1 :=
    hB ‖z‖ (le_trans (le_max_left B 1) hz) z rfl
  rw [Metric.mem_ball, dist_eq_norm] at hball
  calc ‖trigSumLHS q t M u (Function.update v i₀ z) -
        trigSumRHS q t M u (Function.update v i₀ z)‖
      = ‖(trigSumLHS q t M u (Function.update v i₀ z) -
          trigSumRHS q t M u (Function.update v i₀ z) - L) + L‖ := by ring_nf
    _ ≤ ‖trigSumLHS q t M u (Function.update v i₀ z) -
          trigSumRHS q t M u (Function.update v i₀ z) - L‖ + ‖L‖ := norm_add_le _ _
    _ ≤ 1 + ‖L‖ := by linarith
    _ = ‖L‖ + 1 := add_comm 1 _

private theorem analyticAt_of_meromorphicOrderAt_nonneg' {f : ℂ → ℂ} {z₀ : ℂ}
    (hm : MeromorphicAt f z₀) (hord : 0 ≤ meromorphicOrderAt f z₀) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G z₀ ∧ ∀ᶠ z in 𝓝[≠] z₀, f z = G z := by
  rcases eq_or_ne (meromorphicOrderAt f z₀) ⊤ with htop | htop
  · refine ⟨fun _ ↦ 0, analyticAt_const, ?_⟩
    exact (meromorphicOrderAt_eq_top_iff.mp htop).mono fun _ hz ↦ hz
  · obtain ⟨m, hm_eq⟩ := WithTop.ne_top_iff_exists.mp htop
    have hm0 : 0 ≤ m := by rw [← WithTop.coe_le_coe, hm_eq]; exact hord
    obtain ⟨g, hg_an, _, hg_eq⟩ := (meromorphicOrderAt_eq_int_iff hm).mp hm_eq.symm
    refine ⟨fun z ↦ (z - z₀) ^ m.toNat • g z,
      ((analyticAt_id.sub analyticAt_const).pow m.toNat).smul hg_an, ?_⟩
    filter_upwards [hg_eq] with z hz
    rw [hz, ← zpow_natCast, Int.toNat_of_nonneg hm0]

private theorem liouville_const_of_local_analytic_extensions {D : ℂ → ℂ}
    (h_ext : ∀ z₀ : ℂ, ∃ G : ℂ → ℂ, AnalyticAt ℂ G z₀ ∧ ∀ᶠ z in 𝓝[≠] z₀, D z = G z)
    (h_bdd : ∃ R C : ℝ, 0 < R ∧ ∀ z : ℂ, R ≤ ‖z‖ → ‖D z‖ ≤ C)
    {w₁ w₂ : ℂ} (hw₁ : AnalyticAt ℂ D w₁) (hw₂ : AnalyticAt ℂ D w₂) :
    D w₁ = D w₂ := by
  classical
  let F : ℂ → ℂ := fun z ↦ (h_ext z).choose z
  have hF_eq : ∀ z₀ : ℂ, F =ᶠ[𝓝 z₀] (h_ext z₀).choose := by
    intro z₀
    have hG_an := (h_ext z₀).choose_spec.1
    have hG_eq := (h_ext z₀).choose_spec.2
    rw [Filter.EventuallyEq, (nhds_basis_opens z₀).eventually_iff]
    obtain ⟨U, ⟨hz₀U, hU_open⟩, hU_sub⟩ :=
      (nhds_basis_opens z₀).eventually_iff.mp ((eventually_nhdsWithin_iff.mp hG_eq).and
        hG_an.eventually_continuousAt)
    refine ⟨U, ⟨hz₀U, hU_open⟩, fun z hzU ↦ ?_⟩
    by_cases hzz₀ : z = z₀
    · subst hzz₀; rfl
    · have hGz_an := (h_ext z).choose_spec.1
      have hGz_eq := (h_ext z).choose_spec.2
      have hagree : (h_ext z₀).choose =ᶠ[𝓝[≠] z] (h_ext z).choose := by
        filter_upwards [hGz_eq,
          nhdsWithin_le_nhds
            ((hU_open.inter isOpen_compl_singleton).mem_nhds ⟨hzU, hzz₀⟩)] with w hw1 hw2
        exact ((hU_sub hw2.1).1 hw2.2).symm.trans hw1
      exact tendsto_nhds_unique (hGz_an.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (((hU_sub hzU).2.tendsto.mono_left nhdsWithin_le_nhds).congr' hagree)
  have hF_diff : Differentiable ℂ F := fun z₀ ↦
    ((h_ext z₀).choose_spec.1.differentiableAt).congr_of_eventuallyEq (hF_eq z₀)
  have hF_eq_of_an : ∀ z : ℂ, AnalyticAt ℂ D z → F z = D z := by
    intro z hDz
    have hG_an := (h_ext z).choose_spec.1
    have hG_eq := (h_ext z).choose_spec.2
    exact tendsto_nhds_unique (hG_an.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      ((hDz.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' hG_eq)
  obtain ⟨R, C, _, hR⟩ := h_bdd
  obtain ⟨M₀, hM₀⟩ :=
    (isCompact_closedBall (0 : ℂ) R).bddAbove_image hF_diff.continuous.continuousOn.norm
  have hF_bdd : Bornology.IsBounded (Set.range F) := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨max M₀ C, ?_⟩
    rintro _ ⟨z, rfl⟩
    by_cases hzR : ‖z‖ ≤ R
    · exact le_trans (hM₀ ⟨z, by simpa [Metric.mem_closedBall] using hzR, rfl⟩) (le_max_left _ _)
    · push Not at hzR
      have hG_an := (h_ext z).choose_spec.1
      have hG_eq := (h_ext z).choose_spec.2
      have hball : Metric.ball z (‖z‖ - R) ∈ 𝓝 z := Metric.ball_mem_nhds z (by linarith)
      have hsub : ∀ w ∈ Metric.ball z (‖z‖ - R), R ≤ ‖w‖ := fun w hw ↦ by
        rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev] at hw
        have htri : ‖z‖ ≤ ‖w‖ + ‖z - w‖ := by
          calc ‖z‖ = ‖w + (z - w)‖ := by ring_nf
            _ ≤ ‖w‖ + ‖z - w‖ := norm_add_le _ _
        linarith
      have hnorm_lim : Tendsto (fun w ↦ ‖(h_ext z).choose w‖) (𝓝[≠] z) (𝓝 ‖F z‖) :=
        (hG_an.continuousAt.norm.tendsto).mono_left nhdsWithin_le_nhds
      refine le_trans (le_of_tendsto hnorm_lim ?_) (le_max_right _ _)
      filter_upwards [hG_eq, nhdsWithin_le_nhds hball] with w hw1 hw2
      rw [← hw1]; exact hR w (hsub w hw2)
  have hconst : F w₁ = F w₂ := hF_diff.apply_eq_apply_of_bounded hF_bdd w₁ w₂
  rw [← hF_eq_of_an w₁ hw₁, ← hF_eq_of_an w₂ hw₂, hconst]

private theorem trigHypergeometricIdentity_generic {n M : ℕ}
    (hih : ∀ M' < M, ∀ {q' t' : ℂ} {u' v' : Fin n → ℂ},
      TrigDenNeZero M' q' t' u' v' → trigSumLHS q' t' M' u' v' = trigSumRHS q' t' M' u' v')
    {q t : ℂ} {u v : Fin n → ℂ} (hgen : TrigGeneric q t u v) :
    trigSumLHS q t M u v = trigSumRHS q t M u v := by
  rcases Nat.eq_zero_or_pos M with rfl | hMpos
  · simp only [trigSumLHS_zero_right, trigSumRHS_zero_right]
  · obtain ⟨M', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hMpos)
    suffices hpart : ∀ (s : Finset (Fin n)) {v' : Fin n → ℂ},
        TrigPartialGeneric s q t u v' →
          trigSumLHS q t (M' + 1) u v' = trigSumRHS q t (M' + 1) u v' by
      exact hpart Finset.univ (trigGeneric_toPartial hgen)
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro v' hp
      have hplane : ∀ i : Fin n, u i = t⁻¹ * v' i := fun i ↦ by
        rw [hp.hplane i (Finset.notMem_empty i), inv_mul_cancel_left₀ hp.ht0]
      rw [trigSumLHS_eq_zero_of_eq_inv_mul q hp.ht0 (Nat.succ_pos M') hp.hv0 hplane,
        trigSumRHS_eq_zero_of_eq_inv_mul q hp.ht0 (Nat.succ_pos M') hp.hv0 hplane]
    | insert i₀ s hi₀ ih_s =>
      intro v' hp
      have hp_er := trigPartialGeneric_erase_update (Finset.mem_insert_self i₀ s) hp
      rw [Finset.erase_insert hi₀] at hp_er
      have hend : trigSumLHS q t (M' + 1) u (Function.update v' i₀ (t * u i₀)) =
          trigSumRHS q t (M' + 1) u (Function.update v' i₀ (t * u i₀)) := ih_s hp_er
      let D : ℂ → ℂ := fun z ↦
        trigSumLHS q t (M' + 1) u (Function.update v' i₀ z) -
          trigSumRHS q t (M' + 1) u (Function.update v' i₀ z)
      have hv0' : ∀ b, b ≠ i₀ → v' b ≠ 0 := fun b _ ↦ hp.hv0 b
      have hvv' : ∀ a, a ≠ i₀ → ∀ b, b ≠ i₀ → a ≠ b → ∀ m : ℤ, v' a ≠ q ^ m * v' b :=
        fun a _ b _ hab m ↦ hp.hvv a b hab m
      have huv' : ∀ i, ∀ a, a ≠ i₀ → ∀ m : ℤ, u i ≠ q ^ m * v' a :=
        fun i a _ m ↦ hp.huv i a m
      have h_away : ∀ {z : ℂ}, z ≠ 0 →
          (∀ b, b ≠ i₀ → ∀ m : ℤ, z ≠ q ^ m * v' b) →
          (∀ j, ∀ r : ℕ, r < M' + 1 → z ≠ q ^ r * u j) →
          AnalyticAt ℂ D z := fun hz0 hz_v hz_u ↦
        analyticAt_trigDiff_update_v_away hp.hq0 hv0' hvv' huv' hz0 hz_v hz_u
      have h_ext : ∀ z₀ : ℂ, ∃ G : ℂ → ℂ, AnalyticAt ℂ G z₀ ∧ ∀ᶠ z in 𝓝[≠] z₀, D z = G z := by
        intro z₀
        by_cases hz0 : z₀ = 0
        · subst hz0
          exact analyticAt_trigDiff_update_v_zero hp.hq0 hp.hu0 hv0'
        · by_cases hdiag : ∃ b, b ≠ i₀ ∧ ∃ m : ℤ, z₀ = q ^ m * v' b
          · obtain ⟨b, hbi, m, rfl⟩ := hdiag
            have hL_an := analyticAt_trigSumLHS_update_v (t := t) (M := M' + 1) hbi m hp.hq0
              hp.hu0 hv0' hp.huu huv'
            obtain ⟨GR, hGR_an, hGR_eq⟩ := corollaryp1_analyticAt_v (M := M' + 1) hbi m hp.hq0
              hp.ht0 hp.hq_nontors hp.hu0 hv0' hvv' huv'
            refine ⟨fun z ↦ trigSumLHS q t (M' + 1) u (Function.update v' i₀ z) - GR z,
              hL_an.sub hGR_an, ?_⟩
            filter_upwards [hGR_eq] with z hzR
            dsimp only [D]; rw [hzR]
          · by_cases hmix : ∃ j, ∃ r : ℕ, r < M' + 1 ∧ z₀ = q ^ r * u j
            · obtain ⟨j, r, hrM, rfl⟩ := hmix
              let σ := Equiv.swap i₀ j
              have hperm_L : ∀ z : ℂ, trigSumLHS q t (M' + 1) u (Function.update v' i₀ z) =
                  trigSumLHS q t (M' + 1) (u ∘ σ) (Function.update v' i₀ z) := fun z ↦
                (trigSumLHS_perm q t (M' + 1) σ (Equiv.refl _) u (Function.update v' i₀ z)).symm
              have hperm_R : ∀ z : ℂ, trigSumRHS q t (M' + 1) u (Function.update v' i₀ z) =
                  trigSumRHS q t (M' + 1) (u ∘ σ) (Function.update v' i₀ z) := fun z ↦
                (trigSumRHS_perm q t (M' + 1) σ (Equiv.refl _) u (Function.update v' i₀ z)).symm
              have hr_eq : q ^ r * u j = q ^ ((r + 1) - 1) * (u ∘ σ) i₀ := by
                simp [σ, Equiv.swap_apply_left]
              have hu_σ0 : ∀ k, (u ∘ σ) k ≠ 0 := fun k ↦ hp.hu0 (σ k)
              have huu_σ : ∀ k l, k ≠ l → ∀ m : ℤ, (u ∘ σ) k ≠ q ^ m * (u ∘ σ) l :=
                fun k l hkl m ↦ hp.huu (σ k) (σ l) (σ.injective.ne hkl) m
              have huv_σ : ∀ k, ∀ a, a ≠ i₀ → ∀ m : ℤ, (u ∘ σ) k ≠ q ^ m * v' a :=
                fun k a ha m ↦ huv' (σ k) a ha m
              have hsub_eq : trigSumLHS q t (M' + 1 - (r + 1))
                  (Function.update (u ∘ σ) i₀ (q ^ (r + 1) * (u ∘ σ) i₀))
                  (Function.update v' i₀ (q⁻¹ * (u ∘ σ) i₀)) =
                trigSumRHS q t (M' + 1 - (r + 1))
                  (Function.update (u ∘ σ) i₀ (q ^ (r + 1) * (u ∘ σ) i₀))
                  (Function.update v' i₀ (q⁻¹ * (u ∘ σ) i₀)) :=
                hih (M' + 1 - (r + 1)) (by omega)
                  (trigDenNeZero_shifted hp.hq0 hp.ht0 hp.hq_nontors hu_σ0 hv0' huu_σ hvv' huv_σ
                    (by omega))
              have hord := mixed_nonneg_order_of_res_zero (i₀ := i₀) (p := r + 1) (by omega)
                hp.hq0 hp.ht0 hp.hq_nontors hu_σ0 hv0' huu_σ hvv' huv_σ (M := M' + 1)
                (fun _ ↦ hsub_eq)
              obtain ⟨G, hG_an, hG_eq⟩ := analyticAt_of_meromorphicOrderAt_nonneg' hord.1 hord.2
              rw [hr_eq]
              refine ⟨G, hG_an, ?_⟩
              filter_upwards [hG_eq] with z hz
              dsimp only [D]; rw [hperm_L z, hperm_R z, hz]
            · push Not at hdiag hmix
              exact ⟨D, h_away hz0 hdiag hmix, Filter.Eventually.of_forall fun _ ↦ rfl⟩
      have hw₁_an : AnalyticAt ℂ D (v' i₀) :=
        h_away (hp.hv0 i₀) (fun b hbi m ↦ hp.hvv i₀ b hbi.symm m)
          (fun j r _ ↦ fun heq ↦ hp.huv j i₀ (-(r : ℤ)) (by
            rw [heq, ← mul_assoc, ← zpow_natCast, ← zpow_add₀ hp.hq0, neg_add_cancel,
              zpow_zero, one_mul]))
      have hw₂_an : AnalyticAt ℂ D (t * u i₀) :=
        h_away (mul_ne_zero hp.ht0 (hp.hu0 i₀))
          (fun b hbi m ↦ by
            by_cases hbs : b ∈ insert i₀ s
            · exact hp.ht_uv i₀ b hbs m
            · rw [hp.hplane b hbs]
              exact fun heq ↦ hp.huu i₀ b hbi.symm m (mul_left_cancel₀ hp.ht0 (by
                calc t * u i₀ = q ^ m * (t * u b) := heq
                  _ = t * (q ^ m * u b) := by ring)))
          (fun j r _ ↦ fun heq ↦ hp.ht_uu i₀ j (r : ℤ) heq)
      have hconst := liouville_const_of_local_analytic_extensions h_ext
        (bounded_trigDiff_update_v_atTop hp.hq0 hv0') hw₁_an hw₂_an
      have hw₁_eq : D (v' i₀) = trigSumLHS q t (M' + 1) u v' - trigSumRHS q t (M' + 1) u v' := by
        simp [D]
      have hw₂_eq : D (t * u i₀) = 0 := sub_eq_zero.mpr hend
      exact sub_eq_zero.mp (hw₁_eq.symm.trans (hconst.trans hw₂_eq))

end LiouvilleProof

/-! ### Density extension from generic parameters to `TrigDenNeZero` -/

section DensityExtension

private theorem countable_zpow_eq (c : ℂ) :
    Set.Countable {q : ℂ | ∃ m : ℤ, m ≠ 0 ∧ q ^ m = c} := by
  have hpow_fin : ∀ {k : ℕ}, 1 ≤ k → ∀ d : ℂ, {q : ℂ | q ^ k = d}.Finite := fun {k} hk d ↦
    (Polynomial.X ^ k - Polynomial.C d : Polynomial ℂ).roots.toFinset.finite_toSet.subset
      fun q hq ↦ by
        rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots
          (Polynomial.X_pow_sub_C_ne_zero hk d)]
        simp [Set.mem_ofPred_eq.mp hq]
  have hsub : {q : ℂ | ∃ m : ℤ, m ≠ 0 ∧ q ^ m = c} ⊆
      ⋃ m : ℤ, ⋃ (_ : m ≠ 0), {q : ℂ | q ^ m = c} :=
    fun q ⟨m, hm, hqm⟩ ↦ Set.mem_iUnion.mpr ⟨m, Set.mem_iUnion.mpr ⟨hm, hqm⟩⟩
  refine Set.Countable.mono hsub (Set.countable_iUnion fun m ↦ Set.countable_iUnion fun hm ↦ ?_)
  rcases lt_or_gt_of_ne hm with hneg | hpos
  · obtain ⟨k, hk1, hkm⟩ : ∃ k : ℕ, 1 ≤ k ∧ m = -(k : ℤ) :=
      ⟨m.natAbs, Int.natAbs_pos.mpr hm, by omega⟩
    refine ((hpow_fin hk1 c⁻¹).subset fun q hq ↦ ?_).countable
    simp only [Set.mem_ofPred_eq, hkm, zpow_neg, zpow_natCast] at hq
    exact inv_eq_iff_eq_inv.mp hq
  · obtain ⟨k, hk1, hkm⟩ : ∃ k : ℕ, 1 ≤ k ∧ m = (k : ℤ) :=
      ⟨m.natAbs, Int.natAbs_pos.mpr hm, by omega⟩
    refine ((hpow_fin hk1 c).subset fun q hq ↦ ?_).countable
    simpa only [Set.mem_ofPred_eq, hkm, zpow_natCast] using hq

private abbrev TrigParam (n : ℕ) := ℂ × ℂ × (Fin n → ℂ) × (Fin n → ℂ)

private theorem continuous_trigParam_u {n : ℕ} (i : Fin n) :
    Continuous (fun x : TrigParam n ↦ x.2.2.1 i) :=
  (continuous_apply i).comp (continuous_fst.comp (continuous_snd.comp continuous_snd))

private theorem continuous_trigParam_v {n : ℕ} (a : Fin n) :
    Continuous (fun x : TrigParam n ↦ x.2.2.2 a) :=
  (continuous_apply a).comp (continuous_snd.comp (continuous_snd.comp continuous_snd))

private theorem isOpen_trigDenNeZero_prod {n M : ℕ} :
    IsOpen {p : TrigParam n | TrigDenNeZero M p.1 p.2.1 p.2.2.1 p.2.2.2} := by
  rw [isOpen_iff_mem_nhds]
  intro p₀ hden
  have hc_q : ContinuousAt (fun x : TrigParam n ↦ x.1) p₀ := continuous_fst.continuousAt
  have hc_t : ContinuousAt (fun x : TrigParam n ↦ x.2.1) p₀ :=
    (continuous_fst.comp continuous_snd).continuousAt
  have hc_u : ∀ i : Fin n, ContinuousAt (fun x : TrigParam n ↦ x.2.2.1 i) p₀ :=
    fun i ↦ (continuous_trigParam_u i).continuousAt
  have hc_v : ∀ a : Fin n, ContinuousAt (fun x : TrigParam n ↦ x.2.2.2 a) p₀ :=
    fun a ↦ (continuous_trigParam_v a).continuousAt
  have hev1 : ∀ᶠ p in 𝓝 p₀, p.1 ≠ 0 := hc_q.tendsto.eventually_ne hden.hq0
  have hev2 : ∀ᶠ p in 𝓝 p₀, p.2.1 ≠ 0 := hc_t.tendsto.eventually_ne hden.ht0
  have hev3 : ∀ᶠ p in 𝓝 p₀, ∀ i : Fin n, p.2.2.1 i ≠ 0 :=
    Filter.eventually_all.mpr fun i ↦ (hc_u i).tendsto.eventually_ne (hden.hu0 i)
  have hev4 : ∀ᶠ p in 𝓝 p₀, ∀ a : Fin n, p.2.2.2 a ≠ 0 :=
    Filter.eventually_all.mpr fun a ↦ (hc_v a).tendsto.eventually_ne (hden.hv0 a)
  have hev5 : ∀ᶠ p in 𝓝 p₀, ∀ r ∈ Finset.Icc 1 M, p.1 ^ r ≠ 1 :=
    Filter.eventually_all_finset (Finset.Icc 1 M) |>.mpr fun r hr ↦
      ((continuous_pow r).continuousAt.comp hc_q).tendsto.eventually_ne
        (hden.hq r (Finset.mem_Icc.mp hr).1 (Finset.mem_Icc.mp hr).2)
  have hev6 : ∀ᶠ p in 𝓝 p₀, ∀ i : Fin n, ∀ j ∈ Finset.univ.erase i,
      ∀ m ∈ Finset.Ioo (-(M : ℤ)) (M : ℤ), p.2.2.1 i ≠ p.1 ^ m * p.2.2.1 j :=
    Filter.eventually_all.mpr fun i ↦
      Filter.eventually_all_finset (Finset.univ.erase i) |>.mpr fun j hj ↦
        Filter.eventually_all_finset (Finset.Ioo (-(M : ℤ)) (M : ℤ)) |>.mpr fun m hm ↦
          ((hc_u i).sub ((hc_q.zpow₀ m (Or.inl hden.hq0)).mul (hc_u j))).tendsto.eventually_ne
            (sub_ne_zero.mpr (hden.huu i j (Finset.ne_of_mem_erase hj).symm m
              (Finset.mem_Ioo.mp hm).1 (Finset.mem_Ioo.mp hm).2))
            |>.mono fun _ hp ↦ sub_ne_zero.mp hp
  have hev7 : ∀ᶠ p in 𝓝 p₀, ∀ a : Fin n, ∀ b ∈ Finset.univ.erase a,
      ∀ m ∈ Finset.Ioo (-(M : ℤ)) (M : ℤ), p.2.2.2 a ≠ p.1 ^ m * p.2.2.2 b :=
    Filter.eventually_all.mpr fun a ↦
      Filter.eventually_all_finset (Finset.univ.erase a) |>.mpr fun b hb ↦
        Filter.eventually_all_finset (Finset.Ioo (-(M : ℤ)) (M : ℤ)) |>.mpr fun m hm ↦
          ((hc_v a).sub ((hc_q.zpow₀ m (Or.inl hden.hq0)).mul (hc_v b))).tendsto.eventually_ne
            (sub_ne_zero.mpr (hden.hvv a b (Finset.ne_of_mem_erase hb).symm m
              (Finset.mem_Ioo.mp hm).1 (Finset.mem_Ioo.mp hm).2))
            |>.mono fun _ hp ↦ sub_ne_zero.mp hp
  have hev8 : ∀ᶠ p in 𝓝 p₀, ∀ j : Fin n, ∀ a : Fin n, ∀ r ∈ Finset.range M,
      p.1 ^ r * p.2.2.1 j ≠ p.2.2.2 a :=
    Filter.eventually_all.mpr fun j ↦ Filter.eventually_all.mpr fun a ↦
      Filter.eventually_all_finset (Finset.range M) |>.mpr fun r hr ↦
        ((((continuous_pow r).continuousAt.comp hc_q).mul (hc_u j)).sub
          (hc_v a)).tendsto.eventually_ne
          (sub_ne_zero.mpr (hden.huv j a r (Finset.mem_range.mp hr)))
          |>.mono fun _ hp ↦ sub_ne_zero.mp hp
  filter_upwards [hev1, hev2, hev3, hev4, hev5, hev6, hev7, hev8] with p
    hq0 ht0 hu0 hv0 hq huu hvv huv
  exact
    { hq0 := hq0, ht0 := ht0, hu0 := hu0, hv0 := hv0
      hq := fun r hr1 hrM ↦ hq r (Finset.mem_Icc.mpr ⟨hr1, hrM⟩)
      huu := fun i j hij m hlo hhi ↦
        huu i j (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩) m
          (Finset.mem_Ioo.mpr ⟨hlo, hhi⟩)
      hvv := fun a b hab m hlo hhi ↦
        hvv a b (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩) m
          (Finset.mem_Ioo.mpr ⟨hlo, hhi⟩)
      huv := fun j a r hr ↦ huv j a r (Finset.mem_range.mpr hr) }

private theorem continuousAt_trigDiff_prod {n M : ℕ} {p₀ : TrigParam n}
    (hden : TrigDenNeZero M p₀.1 p₀.2.1 p₀.2.2.1 p₀.2.2.2) :
    ContinuousAt (fun p : TrigParam n ↦
      trigSumLHS p.1 p.2.1 M p.2.2.1 p.2.2.2 - trigSumRHS p.1 p.2.1 M p.2.2.1 p.2.2.2) p₀ := by
  have hk_le : ∀ k ∈ weakCompositions n M, ∀ i : Fin n, k i ≤ M := fun k hk i ↦
    (mem_weakCompositions.mp hk) ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ i)
  have hk_pair_le : ∀ k ∈ weakCompositions n M, ∀ i j : Fin n, i ≠ j → k i + k j ≤ M :=
    fun k hk i j hij ↦ by
      rw [mem_weakCompositions] at hk
      rw [← hk, ← Finset.add_sum_erase Finset.univ k (Finset.mem_univ i),
        ← Finset.add_sum_erase (Finset.univ.erase i) k
          (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
      omega
  have hq_c : ContinuousAt (fun p : TrigParam n ↦ p.1) p₀ := continuous_fst.continuousAt
  have ht_c : ContinuousAt (fun p : TrigParam n ↦ p.2.1) p₀ :=
    (continuous_fst.comp continuous_snd).continuousAt
  have hu_c : ∀ i : Fin n, ContinuousAt (fun p : TrigParam n ↦ p.2.2.1 i) p₀ :=
    fun i ↦ (continuous_trigParam_u i).continuousAt
  have hv_c : ∀ a : Fin n, ContinuousAt (fun p : TrigParam n ↦ p.2.2.2 a) p₀ :=
    fun a ↦ (continuous_trigParam_v a).continuousAt
  have hc_prod : ∀ {ι : Type} (s : Finset ι) {f : ι → TrigParam n → ℂ},
      (∀ i ∈ s, ContinuousAt (f i) p₀) → ContinuousAt (fun p ↦ ∏ i ∈ s, f i p) p₀ :=
    fun {_} s {_} hf ↦ tendsto_finset_prod' s hf
  have hc_sum : ∀ {ι : Type} (s : Finset ι) {f : ι → TrigParam n → ℂ},
      (∀ i ∈ s, ContinuousAt (f i) p₀) → ContinuousAt (fun p ↦ ∑ i ∈ s, f i p) p₀ :=
    fun {_} s {_} hf ↦ tendsto_finset_sum' s hf
  have hqp : ∀ (m : ℕ) {f : TrigParam n → ℂ}, ContinuousAt f p₀ →
      ContinuousAt (fun p ↦ TauCeti.qPochhammer (f p) p.1 m) p₀ := fun m {_} hf ↦ by
    simp_rw [TauCeti.qPochhammer_def]
    refine hc_prod (Finset.range m) fun r _ ↦ ?_
    have hqr : ContinuousAt (fun p : TrigParam n ↦ p.1 ^ r) p₀ :=
      (continuous_pow r).continuousAt.comp hq_c
    exact continuousAt_const.sub (hf.mul hqr)
  have hqq_ne : ∀ m : ℕ, m ≤ M → TauCeti.qPochhammer p₀.1 p₀.1 m ≠ 0 := fun m hm ↦ by
    rw [TauCeti.qPochhammer_ne_zero_iff]; intro r hr heq
    exact hden.hq (r + 1) (by omega) (by omega) (by rw [pow_succ']; exact heq)
  have huu_ne : ∀ (i j : Fin n), i ≠ j → ∀ {ki kj : ℕ}, ki + kj ≤ M →
      TauCeti.qPochhammer (p₀.1 ^ (-(kj : ℤ)) * (p₀.2.2.1 i / p₀.2.2.1 j)) p₀.1 ki ≠ 0 :=
    fun i j hij {ki kj} hkij ↦ by
      rw [TauCeti.qPochhammer_ne_zero_iff]; intro r hr heq
      exact hden.huu i j hij ((kj : ℤ) - (r : ℤ)) (by omega) (by omega)
        (q_zpow_div_eq_one'' hden.hq0 (hden.hu0 j) heq)
  have hvv_ne : ∀ (a b : Fin n), a ≠ b → ∀ {ka kb : ℕ}, ka + kb ≤ M →
      TauCeti.qPochhammer (p₀.1 ^ (-(ka : ℤ)) * (p₀.2.2.2 a / p₀.2.2.2 b)) p₀.1 kb ≠ 0 :=
    fun a b hab {ka kb} hkab ↦ by
      rw [TauCeti.qPochhammer_ne_zero_iff]; intro r hr heq
      exact hden.hvv a b hab ((ka : ℤ) - (r : ℤ)) (by omega) (by omega)
        (q_zpow_div_eq_one'' hden.hq0 (hden.hv0 b) heq)
  have huv_ne : ∀ (j a : Fin n) {m : ℕ}, m ≤ M →
      TauCeti.qPochhammer (p₀.2.2.1 j / p₀.2.2.2 a) p₀.1 m ≠ 0 := fun j a {m} hm ↦ by
    rw [TauCeti.qPochhammer_ne_zero_iff]; intro r hr heq
    have hsol := q_zpow_div_eq_one'' hden.hq0 (hden.hv0 a)
      (by simpa using heq : p₀.1 ^ (-(0 : ℕ) : ℤ) * (p₀.2.2.1 j / p₀.2.2.2 a) * p₀.1 ^ r = 1)
    simp only [Nat.cast_zero, zero_sub] at hsol
    exact hden.huv j a r (lt_of_lt_of_le hr hm) (by
      rw [hsol, ← zpow_natCast p₀.1 r, ← mul_assoc, ← zpow_add₀ hden.hq0, add_neg_cancel,
        zpow_zero, one_mul])
  have hL : ContinuousAt (fun p : TrigParam n ↦
      trigSumLHS p.1 p.2.1 M p.2.2.1 p.2.2.2) p₀ := by
    simp_rw [trigSumLHS_def, trigTermLHS_def]
    refine hc_sum (weakCompositions n M) fun k hk ↦ ?_
    have h1 : ContinuousAt (fun p : TrigParam n ↦
        ∏ i : Fin n, TauCeti.qPochhammer (p.1 * p.2.1) p.1 (k i) /
          TauCeti.qPochhammer p.1 p.1 (k i)) p₀ :=
      hc_prod Finset.univ fun i _ ↦
        (hqp (k i) (hq_c.mul ht_c)).div (hqp (k i) hq_c) (hqq_ne (k i) (hk_le k hk i))
    have h2 : ContinuousAt (fun p : TrigParam n ↦
        ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i,
          TauCeti.qPochhammer (p.2.1⁻¹ * p.1 ^ (-(k j : ℤ)) * (p.2.2.1 i / p.2.2.1 j)) p.1 (k i) /
            TauCeti.qPochhammer (p.1 ^ (-(k j : ℤ)) * (p.2.2.1 i / p.2.2.1 j)) p.1 (k i)) p₀ :=
      hc_prod Finset.univ fun i _ ↦ hc_prod (Finset.univ.erase i) fun j hj ↦ by
        have harg : ContinuousAt (fun p : TrigParam n ↦
            p.1 ^ (-(k j : ℤ)) * (p.2.2.1 i / p.2.2.1 j)) p₀ :=
          (hq_c.zpow₀ (-(k j : ℤ)) (Or.inl hden.hq0)).mul ((hu_c i).div (hu_c j) (hden.hu0 j))
        have harg_t : ContinuousAt (fun p : TrigParam n ↦
            p.2.1⁻¹ * p.1 ^ (-(k j : ℤ)) * (p.2.2.1 i / p.2.2.1 j)) p₀ := by
          have heq : (fun p : TrigParam n ↦
              p.2.1⁻¹ * p.1 ^ (-(k j : ℤ)) * (p.2.2.1 i / p.2.2.1 j)) =
              fun p ↦ p.2.1⁻¹ * (p.1 ^ (-(k j : ℤ)) * (p.2.2.1 i / p.2.2.1 j)) := by ext p; ring
          rw [heq]; exact (ht_c.inv₀ hden.ht0).mul harg
        exact (hqp (k i) harg_t).div (hqp (k i) harg)
          (huu_ne i j (Finset.ne_of_mem_erase hj).symm
            (hk_pair_le k hk i j (Finset.ne_of_mem_erase hj).symm))
    have h3 : ContinuousAt (fun p : TrigParam n ↦
        ∏ a : Fin n, ∏ j : Fin n,
          TauCeti.qPochhammer (p.2.1 * (p.2.2.1 j / p.2.2.2 a)) p.1 (k j) /
            TauCeti.qPochhammer (p.2.2.1 j / p.2.2.2 a) p.1 (k j)) p₀ :=
      hc_prod Finset.univ fun a _ ↦ hc_prod Finset.univ fun j _ ↦ by
        have harg := (hu_c j).div (hv_c a) (hden.hv0 a)
        exact (hqp (k j) (ht_c.mul harg)).div (hqp (k j) harg) (huv_ne j a (hk_le k hk j))
    exact (h1.mul h2).mul h3
  have hR : ContinuousAt (fun p : TrigParam n ↦
      trigSumRHS p.1 p.2.1 M p.2.2.1 p.2.2.2) p₀ := by
    simp_rw [trigSumRHS_def, trigTermRHS_def]
    refine hc_sum (weakCompositions n M) fun k hk ↦ ?_
    have h1 : ContinuousAt (fun p : TrigParam n ↦
        ∏ a : Fin n, TauCeti.qPochhammer (p.1 * p.2.1) p.1 (k a) /
          TauCeti.qPochhammer p.1 p.1 (k a)) p₀ :=
      hc_prod Finset.univ fun a _ ↦
        (hqp (k a) (hq_c.mul ht_c)).div (hqp (k a) hq_c) (hqq_ne (k a) (hk_le k hk a))
    have h2 : ContinuousAt (fun p : TrigParam n ↦
        ∏ a : Fin n, ∏ b ∈ Finset.univ.erase a,
          TauCeti.qPochhammer (p.2.1⁻¹ * p.1 ^ (-(k a : ℤ)) * (p.2.2.2 a / p.2.2.2 b)) p.1 (k b) /
            TauCeti.qPochhammer (p.1 ^ (-(k a : ℤ)) * (p.2.2.2 a / p.2.2.2 b)) p.1 (k b)) p₀ :=
      hc_prod Finset.univ fun a _ ↦ hc_prod (Finset.univ.erase a) fun b hb ↦ by
        have harg : ContinuousAt (fun p : TrigParam n ↦
            p.1 ^ (-(k a : ℤ)) * (p.2.2.2 a / p.2.2.2 b)) p₀ :=
          (hq_c.zpow₀ (-(k a : ℤ)) (Or.inl hden.hq0)).mul ((hv_c a).div (hv_c b) (hden.hv0 b))
        have harg_t : ContinuousAt (fun p : TrigParam n ↦
            p.2.1⁻¹ * p.1 ^ (-(k a : ℤ)) * (p.2.2.2 a / p.2.2.2 b)) p₀ := by
          have heq : (fun p : TrigParam n ↦
              p.2.1⁻¹ * p.1 ^ (-(k a : ℤ)) * (p.2.2.2 a / p.2.2.2 b)) =
              fun p ↦ p.2.1⁻¹ * (p.1 ^ (-(k a : ℤ)) * (p.2.2.2 a / p.2.2.2 b)) := by ext p; ring
          rw [heq]; exact (ht_c.inv₀ hden.ht0).mul harg
        exact (hqp (k b) harg_t).div (hqp (k b) harg)
          (hvv_ne a b (Finset.ne_of_mem_erase hb).symm
            (hk_pair_le k hk a b (Finset.ne_of_mem_erase hb).symm))
    have h3 : ContinuousAt (fun p : TrigParam n ↦
        ∏ a : Fin n, ∏ j : Fin n,
          TauCeti.qPochhammer (p.2.1 * (p.2.2.1 j / p.2.2.2 a)) p.1 (k a) /
            TauCeti.qPochhammer (p.2.2.1 j / p.2.2.2 a) p.1 (k a)) p₀ :=
      hc_prod Finset.univ fun a _ ↦ hc_prod Finset.univ fun j _ ↦ by
        have harg := (hu_c j).div (hv_c a) (hden.hv0 a)
        exact (hqp (k a) (ht_c.mul harg)).div (hqp (k a) harg) (huv_ne j a (hk_le k hk a))
    exact (h1.mul h2).mul h3
  exact hL.sub hR

private theorem trigDiff_eq_zero_of_dense {n M : ℕ}
    {f : ℂ → ℂ × ℂ × (Fin n → ℂ) × (Fin n → ℂ)} (hf : Continuous f) {z₀ : ℂ}
    (hden₀ : TrigDenNeZero M (f z₀).1 (f z₀).2.1 (f z₀).2.2.1 (f z₀).2.2.2)
    {B : Set ℂ} (hB : B.Countable)
    (hgen : ∀ z ∉ B, TrigDenNeZero M (f z).1 (f z).2.1 (f z).2.2.1 (f z).2.2.2 →
      trigSumLHS (f z).1 (f z).2.1 M (f z).2.2.1 (f z).2.2.2 =
        trigSumRHS (f z).1 (f z).2.1 M (f z).2.2.1 (f z).2.2.2) :
    trigSumLHS (f z₀).1 (f z₀).2.1 M (f z₀).2.2.1 (f z₀).2.2.2 =
      trigSumRHS (f z₀).1 (f z₀).2.1 M (f z₀).2.2.1 (f z₀).2.2.2 := by
  let U : Set ℂ := f ⁻¹' {p | TrigDenNeZero M p.1 p.2.1 p.2.2.1 p.2.2.2}
  have hU_open : IsOpen U := isOpen_trigDenNeZero_prod.preimage hf
  let g : ℂ → ℂ := fun z ↦
    trigSumLHS (f z).1 (f z).2.1 M (f z).2.2.1 (f z).2.2.2 -
      trigSumRHS (f z).1 (f z).2.1 M (f z).2.2.1 (f z).2.2.2
  have hcont : ContinuousAt g z₀ := (continuousAt_trigDiff_prod hden₀).comp hf.continuousAt
  refine sub_eq_zero.mp (by_contra fun hne ↦ ?_)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp
    (Filter.inter_mem (hcont.tendsto.eventually_ne hne) (hU_open.mem_nhds hden₀))
  let ψ : ℝ → ℂ := fun r ↦ z₀ + (((ε / 2) / (1 + Real.exp r) : ℝ) : ℂ)
  have hψ_inj : Function.Injective ψ := fun r₁ r₂ heq ↦ by
    have h1 : (ε / 2) / (1 + Real.exp r₁) = (ε / 2) / (1 + Real.exp r₂) :=
      Complex.ofReal_injective (add_left_cancel heq)
    have hd1 : 0 < 1 + Real.exp r₁ := by linarith [Real.exp_pos r₁]
    have hd2 : 0 < 1 + Real.exp r₂ := by linarith [Real.exp_pos r₂]
    have h2 : (ε / 2) * (1 + Real.exp r₂) = (ε / 2) * (1 + Real.exp r₁) := by
      rwa [div_eq_div_iff hd1.ne' hd2.ne'] at h1
    have h3 : 1 + Real.exp r₂ = 1 + Real.exp r₁ := mul_left_cancel₀ (by positivity) h2
    exact Real.exp_injective (by linarith)
  have hψ_mem : ∀ r : ℝ, ψ r ∈ B := fun r ↦ by
    have hd : 1 < 1 + Real.exp r := by linarith [Real.exp_pos r]
    have hpos : 0 < (ε / 2) / (1 + Real.exp r) := by positivity
    have hlt : (ε / 2) / (1 + Real.exp r) < ε := by
      have : (ε / 2) / (1 + Real.exp r) < (ε / 2) / 1 :=
        div_lt_div_of_pos_left (by positivity) zero_lt_one hd
      linarith
    have hdist : dist (ψ r) z₀ < ε := by
      rw [show dist (ψ r) z₀ = ‖(((ε / 2) / (1 + Real.exp r) : ℝ) : ℂ)‖ by
          simp [ψ, dist_eq_norm],
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
      exact hlt
    obtain ⟨hgnz, hzU⟩ := hball hdist
    exact by_contra fun hnotB ↦ hgnz (sub_eq_zero.mpr (hgen (ψ r) hnotB hzU))
  exact Cardinal.not_countable_real
    ((hB.preimage hψ_inj).mono fun r _ ↦ hψ_mem r)

private theorem trigHypergeometricIdentity_density_v {n M : ℕ}
    (hih : ∀ M' < M, ∀ {q' t' : ℂ} {u' v' : Fin n → ℂ},
      TrigDenNeZero M' q' t' u' v' → trigSumLHS q' t' M' u' v' = trigSumRHS q' t' M' u' v')
    {q t : ℂ} {u v : Fin n → ℂ}
    (hq0 : q ≠ 0) (ht0 : t ≠ 0) (hq_nontors : ∀ m : ℤ, m ≠ 0 → q ^ m ≠ 1)
    (hu0 : ∀ i, u i ≠ 0) (huu : ∀ i j, i ≠ j → ∀ m : ℤ, u i ≠ q ^ m * u j)
    (ht_uu : ∀ i j, ∀ m : ℤ, t * u i ≠ q ^ m * u j)
    (hden : TrigDenNeZero M q t u v) :
    trigSumLHS q t M u v = trigSumRHS q t M u v := by
  suffices hpart : ∀ (s : Finset (Fin n)) {v' : Fin n → ℂ},
      TrigDenNeZero M q t u v' →
      (∀ a ∉ s, ∀ b, a ≠ b → ∀ m : ℤ, v' a ≠ q ^ m * v' b) →
      (∀ i, ∀ a ∉ s, ∀ m : ℤ, u i ≠ q ^ m * v' a) →
      (∀ i, ∀ a ∉ s, ∀ m : ℤ, t * u i ≠ q ^ m * v' a) →
      trigSumLHS q t M u v' = trigSumRHS q t M u v' by
    exact hpart Finset.univ hden (fun a ha _ _ ↦ absurd (Finset.mem_univ a) ha)
      (fun _ a ha _ ↦ absurd (Finset.mem_univ a) ha)
      (fun _ a ha _ ↦ absurd (Finset.mem_univ a) ha)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro v' hden' hvv' huv' htuv'
    exact trigHypergeometricIdentity_generic hih
      { hq0 := hq0, ht0 := ht0, hq_nontors := hq_nontors, hu0 := hu0, hv0 := hden'.hv0,
        huu := huu,
        hvv := fun a b hab m ↦ hvv' a (Finset.notMem_empty a) b hab m,
        huv := fun i a m ↦ huv' i a (Finset.notMem_empty a) m,
        ht_uu := ht_uu,
        ht_uv := fun i a m ↦ htuv' i a (Finset.notMem_empty a) m }
  | insert a₀ s ha₀ ih =>
    intro v' hden' hvv' huv' htuv'
    let B : Set ℂ := {0} ∪
      (⋃ (b : Fin n) (_ : b ≠ a₀) (m : ℤ), {q ^ m * v' b}) ∪
      (⋃ (i : Fin n) (m : ℤ), {q ^ (-m) * u i, q ^ (-m) * (t * u i)})
    have hB : B.Countable :=
      ((Set.countable_singleton 0).union
        (Set.countable_iUnion fun _ ↦ Set.countable_iUnion fun _ ↦
          Set.countable_iUnion fun _ ↦ Set.countable_singleton _)).union
        (Set.countable_iUnion fun _ ↦ Set.countable_iUnion fun _ ↦
          (Set.countable_singleton _).insert _)
    have hf : Continuous (fun z : ℂ ↦ (q, t, u, Function.update v' a₀ z)) :=
      continuous_const.prodMk (continuous_const.prodMk (continuous_const.prodMk
        (continuous_pi fun a ↦ by
          by_cases ha : a = a₀
          · subst ha; simp only [Function.update_self]; exact continuous_id
          · simp only [Function.update_of_ne ha]; exact continuous_const)))
    have hden₀ : TrigDenNeZero M q t u (Function.update v' a₀ (v' a₀)) := by
      simpa only [Function.update_eq_self] using hden'
    have hres := trigDiff_eq_zero_of_dense hf (z₀ := v' a₀) hden₀ hB ?_
    · simpa only [Function.update_eq_self] using hres
    · intro z hzB hdenz
      simp only [B, Set.mem_union, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_insert_iff,
        not_or, not_exists] at hzB
      rcases hzB with ⟨⟨hz0, hz_vv⟩, hz_uv⟩
      refine ih hdenz (fun a ha b hab m ↦ ?_) (fun i a ha m ↦ ?_) (fun i a ha m ↦ ?_)
      · by_cases ha0 : a = a₀
        · subst ha0
          have hb0 : b ≠ a := hab.symm
          simp only [Function.update_self, Function.update_of_ne hb0]
          exact hz_vv b hb0 m
        · have ha_ins : a ∉ insert a₀ s := by simp [ha0, ha]
          simp only [Function.update_of_ne ha0]
          by_cases hb0 : b = a₀
          · subst hb0; simp only [Function.update_self]
            intro heq
            refine hz_vv a ha0 (-m) ?_
            rw [heq, ← mul_assoc, ← zpow_add₀ hq0, neg_add_cancel, zpow_zero, one_mul]
          · simp only [Function.update_of_ne hb0]
            exact hvv' a ha_ins b hab m
      · by_cases ha0 : a = a₀
        · subst ha0; simp only [Function.update_self]
          intro heq
          refine (hz_uv i m).1 ?_
          rw [heq, ← mul_assoc, ← zpow_add₀ hq0, neg_add_cancel, zpow_zero, one_mul]
        · have ha_ins : a ∉ insert a₀ s := by simp [ha0, ha]
          simp only [Function.update_of_ne ha0]
          exact huv' i a ha_ins m
      · by_cases ha0 : a = a₀
        · subst ha0; simp only [Function.update_self]
          intro heq
          refine (hz_uv i m).2 ?_
          rw [heq, ← mul_assoc, ← zpow_add₀ hq0, neg_add_cancel, zpow_zero, one_mul]
        · have ha_ins : a ∉ insert a₀ s := by simp [ha0, ha]
          simp only [Function.update_of_ne ha0]
          exact htuv' i a ha_ins m

private theorem trigHypergeometricIdentity_density_u {n M : ℕ}
    (hih : ∀ M' < M, ∀ {q' t' : ℂ} {u' v' : Fin n → ℂ},
      TrigDenNeZero M' q' t' u' v' → trigSumLHS q' t' M' u' v' = trigSumRHS q' t' M' u' v')
    {q t : ℂ} {u v : Fin n → ℂ}
    (hq0 : q ≠ 0) (ht0 : t ≠ 0) (hq_nontors : ∀ m : ℤ, m ≠ 0 → q ^ m ≠ 1)
    (ht_nontors : ∀ m : ℤ, t ≠ q ^ m)
    (hden : TrigDenNeZero M q t u v) :
    trigSumLHS q t M u v = trigSumRHS q t M u v := by
  suffices hpart : ∀ (s : Finset (Fin n)) {u' : Fin n → ℂ},
      TrigDenNeZero M q t u' v →
      (∀ i ∉ s, ∀ j, i ≠ j → ∀ m : ℤ, u' i ≠ q ^ m * u' j) →
      (∀ i ∉ s, ∀ j ∉ s, ∀ m : ℤ, t * u' i ≠ q ^ m * u' j) →
      trigSumLHS q t M u' v = trigSumRHS q t M u' v by
    exact hpart Finset.univ hden (fun i hi _ _ ↦ absurd (Finset.mem_univ i) hi)
      (fun i hi _ _ _ ↦ absurd (Finset.mem_univ i) hi)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro u' hden' huu' htuu
    exact trigHypergeometricIdentity_density_v hih hq0 ht0 hq_nontors hden'.hu0
      (fun i j hij m ↦ huu' i (Finset.notMem_empty i) j hij m)
      (fun i j m ↦ htuu i (Finset.notMem_empty i) j (Finset.notMem_empty j) m) hden'
  | insert i₀ s hi₀ ih =>
    intro u' hden' huu' htuu
    let B : Set ℂ := {0} ∪
      (⋃ (j : Fin n) (_ : j ≠ i₀) (m : ℤ),
        {q ^ m * u' j, t⁻¹ * (q ^ m * u' j), q ^ (-m) * (t * u' j)})
    have hB : B.Countable :=
      (Set.countable_singleton 0).union
        (Set.countable_iUnion fun _ ↦ Set.countable_iUnion fun _ ↦
          Set.countable_iUnion fun _ ↦
            ((Set.countable_singleton _).insert _).insert _)
    have hf : Continuous (fun z : ℂ ↦ (q, t, Function.update u' i₀ z, v)) :=
      continuous_const.prodMk (continuous_const.prodMk
        ((continuous_pi fun i ↦ by
          by_cases hi : i = i₀
          · subst hi; simp only [Function.update_self]; exact continuous_id
          · simp only [Function.update_of_ne hi]; exact continuous_const).prodMk continuous_const))
    have hden₀ : TrigDenNeZero M q t (Function.update u' i₀ (u' i₀)) v := by
      simpa only [Function.update_eq_self] using hden'
    have hres := trigDiff_eq_zero_of_dense hf (z₀ := u' i₀) hden₀ hB ?_
    · simpa only [Function.update_eq_self] using hres
    · intro z hzB hdenz
      simp only [B, Set.mem_union, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_insert_iff,
        not_or, not_exists] at hzB
      rcases hzB with ⟨hz0, hz_uu⟩
      refine ih hdenz (fun i hi j hij m ↦ ?_) (fun i hi j hj m ↦ ?_)
      · by_cases hi0 : i = i₀
        · subst hi0
          have hj0 : j ≠ i := hij.symm
          simp only [Function.update_self, Function.update_of_ne hj0]
          exact (hz_uu j hj0 m).1
        · have hi_ins : i ∉ insert i₀ s := by simp [hi0, hi]
          simp only [Function.update_of_ne hi0]
          by_cases hj0 : j = i₀
          · subst hj0; simp only [Function.update_self]; intro heq
            exact (hz_uu i hi0 (-m)).1 (by
              rw [heq, ← mul_assoc, ← zpow_add₀ hq0, neg_add_cancel, zpow_zero, one_mul])
          · simp only [Function.update_of_ne hj0]; exact huu' i hi_ins j hij m
      · by_cases hi0 : i = i₀ <;> by_cases hj0 : j = i₀
        · subst hi0; subst hj0; simp only [Function.update_self]
          exact fun heq ↦ ht_nontors m (mul_right_cancel₀ hz0 heq)
        · subst hi0; simp only [Function.update_self, Function.update_of_ne hj0]
          exact fun heq ↦ (hz_uu j hj0 m).2.1 (by rw [← heq, inv_mul_cancel_left₀ ht0])
        · subst hj0; simp only [Function.update_of_ne hi0, Function.update_self]
          exact fun heq ↦ (hz_uu i hi0 m).2.2 (by
            calc z = q ^ (-m) * (q ^ m * z) := by
                  rw [← mul_assoc, ← zpow_add₀ hq0, neg_add_cancel, zpow_zero, one_mul]
              _ = q ^ (-m) * (t * u' i) := by rw [← heq])
        · simp only [Function.update_of_ne hi0, Function.update_of_ne hj0]
          exact htuu i (by simp [hi0, hi]) j (by simp [hj0, hj]) m

private theorem trigHypergeometricIdentity_density_t {n M : ℕ}
    (hih : ∀ M' < M, ∀ {q' t' : ℂ} {u' v' : Fin n → ℂ},
      TrigDenNeZero M' q' t' u' v' → trigSumLHS q' t' M' u' v' = trigSumRHS q' t' M' u' v')
    {q t : ℂ} {u v : Fin n → ℂ}
    (hq0 : q ≠ 0) (hq_nontors : ∀ m : ℤ, m ≠ 0 → q ^ m ≠ 1)
    (hden : TrigDenNeZero M q t u v) :
    trigSumLHS q t M u v = trigSumRHS q t M u v := by
  let B : Set ℂ := {0} ∪ ⋃ m : ℤ, {q ^ m}
  have hB : B.Countable :=
    (Set.countable_singleton 0).union (Set.countable_iUnion fun _ ↦ Set.countable_singleton _)
  have hf : Continuous (fun t' : ℂ ↦ (q, t', u, v)) :=
    continuous_const.prodMk (continuous_id.prodMk (continuous_const.prodMk continuous_const))
  refine trigDiff_eq_zero_of_dense hf (z₀ := t) hden hB fun t' ht'B hdent' ↦ ?_
  simp only [B, Set.mem_union, Set.mem_singleton_iff, Set.mem_iUnion, not_or, not_exists] at ht'B
  exact trigHypergeometricIdentity_density_u hih hq0 ht'B.1 hq_nontors ht'B.2 hdent'

/-- **Trigonometric hypergeometric identity**: for any `n, M : ℕ` and complex
parameters `q, t` and `u, v : Fin n → ℂ` with nonvanishing denominators (`TrigDenNeZero M q t u v`),
`trigSumLHS q t M u v = trigSumRHS q t M u v`. -/
theorem trigHypergeometricIdentity {n M : ℕ} {q t : ℂ} {u v : Fin n → ℂ}
    (hden : TrigDenNeZero M q t u v) :
    trigSumLHS q t M u v = trigSumRHS q t M u v := by
  revert q t u v hden
  induction M using Nat.strong_induction_on with
  | ind M ih =>
    intro q t u v hden
    let B : Set ℂ := {0} ∪ {q' : ℂ | ∃ m : ℤ, m ≠ 0 ∧ q' ^ m = 1}
    have hB : B.Countable := (Set.countable_singleton 0).union (countable_zpow_eq 1)
    have hf : Continuous (fun q' : ℂ ↦ (q', t, u, v)) :=
      continuous_id.prodMk (continuous_const.prodMk (continuous_const.prodMk continuous_const))
    refine trigDiff_eq_zero_of_dense hf (z₀ := q) hden hB fun q' hq'B hdenq' ↦ ?_
    simp only [B, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq,
      not_or, not_exists] at hq'B
    exact trigHypergeometricIdentity_density_t (fun M' hM' ↦ ih M' hM') hq'B.1
      (fun m hm hqm ↦ hq'B.2 m ⟨hm, hqm⟩) hdenq'

/-- **Symmetric trigonometric hypergeometric identity**: for any `n, M : ℕ` and
complex square-root parameters `sq, st` and `su, sv : Fin n → ℂ` with nonvanishing denominators
(`SymDenNeZero M sq st su sv`), `symSumU sq st M su sv = symSumV sq st M su sv`. -/
theorem symHypergeometricIdentity {n M : ℕ} {sq st : ℂ} {su sv : Fin n → ℂ}
    (hden : SymDenNeZero M sq st su sv) :
    symSumU sq st M su sv = symSumV sq st M su sv := by
  have ht := hden.toTrig
  have hsq0 : sq ≠ 0 := fun h ↦ by simp [h] at ht; exact ht.hq0 rfl
  have hst0 : st ≠ 0 := fun h ↦ by simp [h] at ht; exact ht.ht0 rfl
  have hsu0 : ∀ i, su i ≠ 0 := fun i h ↦ by have := ht.hu0 i; simp [h] at this
  have hsv0 : ∀ a, sv a ≠ 0 := fun a h ↦ by have := ht.hv0 a; simp [h] at this
  rw [symSumU_eq_mul_trigSumLHS (M := M) hsq0 hst0 hsu0 hsv0,
    symSumV_eq_mul_trigSumRHS (M := M) hsq0 hst0 hsu0 hsv0,
    trigHypergeometricIdentity ht]

/-- Explicit parameter non-vacuity for `SymDenNeZero`: for every dimension `n` and degree `M`,
there exist complex parameters `(sq, st, su, sv)` satisfying `SymDenNeZero M sq st su sv`. -/
theorem exists_symDenNeZero (n M : ℕ) :
    ∃ (sq st : ℂ) (su sv : Fin n → ℂ), SymDenNeZero M sq st su sv := by
  refine ⟨2, 3, fun i ↦ (2 : ℂ) ^ ((M + 1) * (i.1 + 1)),
    fun a ↦ (2 : ℂ) ^ ((M + 1) * (n + a.1 + 2)), ⟨?_⟩⟩
  have h4_eq : ∀ k : ℕ, ((2 : ℂ) ^ k) ^ 2 = ((2 : ℂ) ^ 2) ^ (k : ℤ) := fun k ↦ by
    rw [← pow_mul, mul_comm k 2, pow_mul, zpow_natCast]
  have h4_inj : ∀ a b : ℤ, ((2 : ℂ) ^ 2) ^ a = ((2 : ℂ) ^ 2) ^ b → a = b := fun a b heq ↦ by
    have hn := congrArg (‖·‖) heq
    simp only [norm_zpow, norm_pow, Complex.norm_ofNat] at hn
    exact (zpow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2 ^ 2)).injective hn
  have hdiff : ∀ (c : ℕ) (i j : Fin n), i ≠ j → ∀ p : ℤ, -(M : ℤ) < p → p < (M : ℤ) →
      (((2 : ℂ) ^ ((M + 1) * (c + i.1 + 1))) ^ 2) ≠
        ((2 : ℂ) ^ 2) ^ p * (((2 : ℂ) ^ ((M + 1) * (c + j.1 + 1))) ^ 2) :=
    fun c i j hij p hlo hhi heq ↦ by
      rw [h4_eq, h4_eq, ← zpow_add₀ (by norm_num)] at heq
      have hexp := h4_inj _ _ heq
      push_cast at hexp
      have hne : (i.1 : ℤ) ≠ (j.1 : ℤ) := fun h ↦ hij (Fin.ext (Int.ofNat.inj h))
      rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
  refine
    { hq0 := by norm_num, ht0 := by norm_num
      hu0 := fun _ ↦ pow_ne_zero 2 (pow_ne_zero _ (by norm_num))
      hv0 := fun _ ↦ pow_ne_zero 2 (pow_ne_zero _ (by norm_num))
      hq := fun r hr1 _ heq ↦ by have := h4_inj (r : ℤ) 0 (by simpa [zpow_natCast] using heq); omega
      huu := fun i j hij p hlo hhi ↦ by simpa [zero_add] using hdiff 0 i j hij p hlo hhi
      hvv := fun a b hab p hlo hhi ↦ by
        simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
          hdiff (n + 1) a b hab p hlo hhi
      huv := fun j a r hr heq ↦ by
        rw [h4_eq, h4_eq, ← zpow_natCast ((2 : ℂ) ^ 2) r, ← zpow_add₀ (by norm_num)] at heq
        have hexp := h4_inj _ _ heq; push_cast at hexp
        have hj_lt : (j.1 : ℤ) < (n : ℤ) := by exact_mod_cast j.2
        nlinarith }

/-- Explicit parameter non-vacuity for `TrigDenNeZero`: for every dimension `n` and degree `M`,
there exist complex parameters `(q, t, u, v)` satisfying `TrigDenNeZero M q t u v`. -/
theorem exists_trigDenNeZero (n M : ℕ) :
    ∃ (q t : ℂ) (u v : Fin n → ℂ), TrigDenNeZero M q t u v := by
  obtain ⟨sq, st, su, sv, h⟩ := exists_symDenNeZero n M
  exact ⟨sq ^ 2, st ^ 2, fun i ↦ su i ^ 2, fun a ↦ sv a ^ 2, h.toTrig⟩

end DensityExtension

end Papers.arxiv_2303_07350

end
