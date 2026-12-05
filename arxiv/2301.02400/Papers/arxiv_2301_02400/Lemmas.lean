module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gobinda Ghosh, Sudhan Majhi, Shubhabrata
   Paul, "A Direct Construction of Optimal 2D-ZCACS with Flexible Array Size and Large Set
   Size", arXiv:2301.02400 (v1), https://arxiv.org/abs/2301.02400. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_02400.OffZeroLag
import Mathlib.Tactic.Linarith

/-!
# Lemmas 1–3 of `arXiv:2301.02400v1`

This module formalizes Section 2's three foundational lemmas from Ghosh–Majhi–Paul
(`arXiv:2301.02400v1`):

1. **Lemma 1 (`\label{318}`, `sn-article.tex:226-238`)**: the Das–Majhi 2D-ZCACS set-size bound
   $\hat{s} z_1 z_2 \le s (l_1 + z_1 - 1)(l_2 + z_2 - 1)$ (`lemma1_set_size_bound`), together
   with equivalence to the divisible optimality criterion (4) (`lemma1_divisible_optimality_iff`).
2. **Lemma 2 (`\label{DauJi}`, `sn-article.tex:274-280`)** — **Case 1 repair**: explicit
   counterexample (`p = 2, t = 0, t' = 2`) and negation of the literal prime-modulus sum claim
   without coprimality (`lemma2_literal_counterexample`, `lemma2_literal_false`), paired with the
   sharp repaired identity under $p \nmid (t - t')$ (`lemma2_repaired`, `lemma2_repaired_lt`).
3. **Lemma 3 (`\label{KB}`, `sn-article.tex:336-342`)** — **Case 2 refutation & valid regime**:
   exact zero-lag evaluation (`cccArrayA_codeCrossCorr2D_zero`), positive 2D-CCC proof in the
   unit-exponent regime `(∀ i, p i = 1 ∨ k i = 1) ∧ (∀ j, q j = 1 ∨ r j = 1)`
   (`lemma3_unit_regime_isCompleteComplementaryCode2D`), and standard-Lean-axioms disproofs +
   standing-hypothesis non-vacuity witness whenever some prime exponent exceeds $1$
   (`lemma3_disproof_of_exponent_ge_two`, `lemma3_literal_false`,
   `lemma3_standing_hypotheses_nonvacuous`).

## Main declarations

* `lemma1_set_size_bound`, `lemma1_divisible_optimality_iff`: Lemma 1.
* `lemma2_literal_counterexample`, `lemma2_literal_false`, `lemma2_repaired`,
  `lemma2_repaired_lt`: Lemma 2 disproof of literal form and sharp repair.
* `cccArrayA_codeCrossCorr2D_zero`: exact zero-lag cross-correlation formula for `cccArrayA`.
* `lemma3_unit_regime_isCompleteComplementaryCode2D`: valid unit-exponent 2D-CCC theorem.
* `lemma3_disproof_of_exponent_ge_two`, `lemma3_literal_false`,
  `lemma3_standing_hypotheses_nonvacuous`: Case-2 disproof of Lemma 3 and joint witness.

## Source correspondence

* `sn-article.tex`:
  - Lemma 1 (`\label{318}`, `sn-article.tex:226-238`): `lemma1_set_size_bound`,
    `lemma1_divisible_optimality_iff`.
  - Lemma 2 (`\label{DauJi}`, `sn-article.tex:274-280`): `lemma2_literal_counterexample`,
    `lemma2_literal_false`, `lemma2_repaired`, `lemma2_repaired_lt`.
  - Lemma 3 (`\label{KB}`, `sn-article.tex:336-342`): `cccArrayA_codeCrossCorr2D_zero`,
    `lemma3_unit_regime_isCompleteComplementaryCode2D`, `lemma3_disproof_of_exponent_ge_two`,
    `lemma3_literal_false`, `lemma3_standing_hypotheses_nonvacuous`.

## Formalization Notes

* **Lemma 2 (`\label{DauJi}`, `sn-article.tex:274-280`)**: omits $p \nmid (t - t')$ (Case 1).
* **Lemma 3 (`\label{KB}`, `sn-article.tex:336-342`)**: fails at zero lag whenever
  $2 \le r_{j_0}$ (for prime $q_{j_0}$) or $2 \le p_{i_0} \land 2 \le k_{i_0}$ (Case 2).
-/

public section

open PaperLib
open scoped BigOperators

namespace Papers.arxiv_2301_02400

section Lemma1

/-- Lemma 1 (`\label{318}`, eq. (3), `sn-article.tex:226-231`): every
$2\text{D}\text{-}(\hat{s}, z_1 \times z_2)\text{-}\mathrm{ZCACS}_s^{l_1 \times l_2}$ with
$s, z_1, z_2, l_1, l_2 \ge 1$ satisfies $\hat{s} z_1 z_2 \le s (l_1 + z_1 - 1)(l_2 + z_2 - 1)$. -/
theorem lemma1_set_size_bound {K S z₁ z₂ l₁ l₂ : ℕ}
    (hS : 1 ≤ S) (hz₁ : 1 ≤ z₁) (hz₂ : 1 ≤ z₂) (hl₁ : 1 ≤ l₁) (hl₂ : 1 ≤ l₂)
    {A : Fin K → Fin S → Matrix (Fin l₁) (Fin l₂) ℂ}
    (hA : InformationTheory.IsZCACS2D K S z₁ z₂ l₁ l₂ A) :
    K * z₁ * z₂ ≤ S * (l₁ + z₁ - 1) * (l₂ + z₂ - 1) :=
  InformationTheory.card_mul_zcz_le_of_isZCACS2D hS hz₁ hz₂ hl₁ hl₂ hA

/-- Lemma 1 (`\label{318}`, eq. (4), `sn-article.tex:232-238`): when $z_1 \mid l_1$ and
$z_2 \mid l_2$ ($z_1, z_2, l_1, l_2 \ge 1$), tight optimality `IsOptimalZCACS2D` coincides with
the divisible criterion $\hat{s} = s \lfloor l_1 / z_1 \rfloor \lfloor l_2 / z_2 \rfloor$. -/
theorem lemma1_divisible_optimality_iff {K S z₁ z₂ l₁ l₂ : ℕ}
    (hz₁ : 1 ≤ z₁) (hz₂ : 1 ≤ z₂) (hl₁ : 1 ≤ l₁) (hl₂ : 1 ≤ l₂)
    (hd₁ : z₁ ∣ l₁) (hd₂ : z₂ ∣ l₂)
    {A : Fin K → Fin S → Matrix (Fin l₁) (Fin l₂) ℂ} :
    InformationTheory.IsOptimalZCACS2D K S z₁ z₂ l₁ l₂ A ↔
      InformationTheory.IsZCACS2D K S z₁ z₂ l₁ l₂ A ∧ K = S * (l₁ / z₁) * (l₂ / z₂) := by
  constructor
  · intro hopt
    rw [InformationTheory.isOptimalZCACS2D_iff] at hopt
    refine ⟨hopt.1, ?_⟩
    rcases hd₁ with ⟨q₁, rfl⟩
    rcases hd₂ with ⟨q₂, rfl⟩
    have hq1 : 1 ≤ q₁ := Nat.pos_of_ne_zero fun h ↦ by simp_all
    have hq2 : 1 ≤ q₂ := Nat.pos_of_ne_zero fun h ↦ by simp_all
    have h1 : (z₁ * q₁ + z₁ - 1) / z₁ = q₁ := by
      have heq : z₁ * q₁ + z₁ - 1 = z₁ * q₁ + (z₁ - 1) := by omega
      rw [heq, Nat.mul_add_div hz₁, Nat.div_eq_of_lt (by omega), add_zero]
    have h2 : (z₂ * q₂ + z₂ - 1) / z₂ = q₂ := by
      have heq : z₂ * q₂ + z₂ - 1 = z₂ * q₂ + (z₂ - 1) := by omega
      rw [heq, Nat.mul_add_div hz₂, Nat.div_eq_of_lt (by omega), add_zero]
    have hcard := hopt.2
    rw [h1, h2, ← Nat.mul_div_right q₁ hz₁, ← Nat.mul_div_right q₂ hz₂] at hcard
    exact hcard
  · rintro ⟨hzc, hcard⟩
    exact InformationTheory.isOptimalZCACS2D_of_dvd hz₁ hz₂ hl₁ hl₂ hd₁ hd₂ hzc hcard

end Lemma1

section Lemma2

/-- Counterexample to literal Lemma 2 (`\label{DauJi}`, `sn-article.tex:274-280`): for prime
$p = 2$ and distinct non-negative integers $t = 0$, $t' = 2$,
$\sum_{j=0}^{p-1} \omega_p^{(t - t') j} = 2 \neq 0$. -/
theorem lemma2_literal_counterexample :
    Nat.Prime 2 ∧ (0 : ℕ) ≠ 2 ∧
      (∑ j ∈ Finset.range 2,
        omegaRoot 2 (by norm_num) ^ (((0 : ℤ) - (2 : ℤ)) * (j : ℤ))) = (2 : ℂ) ∧
      (∑ j ∈ Finset.range 2,
        omegaRoot 2 (by norm_num) ^ (((0 : ℤ) - (2 : ℤ)) * (j : ℤ))) ≠ 0 := by
  have hsum :
      (∑ j ∈ Finset.range 2,
        omegaRoot 2 (by norm_num) ^ (((0 : ℤ) - (2 : ℤ)) * (j : ℤ))) = (2 : ℂ) := by
    have hterm : ∀ j ∈ Finset.range 2,
        omegaRoot 2 (by norm_num) ^ (((0 : ℤ) - (2 : ℤ)) * (j : ℤ)) = (1 : ℂ) := by
      intro j _
      rw [omegaRoot_zpow_eq_rootOfUnity]
      have hz : ((((0 : ℤ) - (2 : ℤ)) * (j : ℤ) : ℤ) : ZMod 2) = 0 := by
        rw [Int.cast_mul, Int.cast_sub, Int.cast_zero]
        have h2 : ((2 : ℤ) : ZMod 2) = 0 := by decide
        rw [h2, zero_sub, neg_zero, zero_mul]
      rw [hz, InformationTheory.rootOfUnity_zero]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    norm_num
  exact ⟨Nat.prime_two, by decide, hsum, by rw [hsum]; norm_num⟩

/-- Negation of the literal universal statement of Lemma 2 (`\label{DauJi}`,
`sn-article.tex:274-280`) missing the non-divisibility hypothesis $p \nmid (t - t')$. -/
theorem lemma2_literal_false :
    ¬ (∀ (p : ℕ) (hp : Nat.Prime p) (t t' : ℕ), t ≠ t' →
      (∑ j ∈ Finset.range p,
        omegaRoot p hp.pos ^ (((t : ℤ) - (t' : ℤ)) * (j : ℤ))) = 0) := by
  intro hall
  obtain ⟨hp2, hne, _, hne0⟩ := lemma2_literal_counterexample
  exact hne0 (hall 2 hp2 0 2 hne)

/-- Sharp repaired Lemma 2: for any integer $p \ge 2$ and $t, t' \in \mathbb{Z}$
with $p \nmid (t - t')$, $\sum_{j=0}^{p-1} \omega_p^{(t - t') j} = 0$. -/
theorem lemma2_repaired {p : ℕ} (hp : 2 ≤ p) {t t' : ℤ} (hdvd : ¬ ((p : ℤ) ∣ t - t')) :
    (∑ j ∈ Finset.range p, omegaRoot p (by omega) ^ ((t - t') * (j : ℤ))) = 0 := by
  have hpPos : 0 < p := by omega
  rw [← Fin.sum_univ_eq_sum_range]
  have hcast : ∀ j : Fin p,
      omegaRoot p hpPos ^ ((t - t') * (j.val : ℤ)) =
        InformationTheory.rootOfUnity p hpPos (((t - t' : ℤ) : ZMod p) * (j.val : ZMod p)) := by
    intro j
    rw [omegaRoot_zpow_eq_rootOfUnity]
    congr 1
    push_cast
    rfl
  simp_rw [hcast]
  exact InformationTheory.sum_rootOfUnity_eq_zero hp hdvd

/-- Repaired Lemma 2 for distinct residues $0 \le t, t' < p$: when $t \neq t'$, the character sum
vanishes automatically. -/
theorem lemma2_repaired_lt {p : ℕ} (hp : 0 < p) {t t' : ℕ}
    (ht : t < p) (ht' : t' < p) (hne : t ≠ t') :
    (∑ j ∈ Finset.range p, omegaRoot p hp ^ (((t : ℤ) - (t' : ℤ)) * (j : ℤ))) = 0 := by
  have hp2 : 2 ≤ p := by omega
  have hdvd : ¬ ((p : ℤ) ∣ ((t : ℤ) - (t' : ℤ))) := by
    rintro ⟨k, hk⟩
    have hk0 : k = 0 := by nlinarith
    subst hk0
    omega
  exact lemma2_repaired hp2 hdvd

end Lemma2

section Lemma3

private lemma innerRow_zero_lag_factor {a : ℕ} (p m : Fin a → ℕ)
    (hp : ∀ i, 0 < p i) (hm : ∀ i, 1 ≤ m i)
    (π : ∀ i : Fin a, Equiv.Perm (Fin (m i)))
    (dx : Fin a → ℤ) :
    (∑ γ : Fin (innerRowLen p m),
      ∏ i : Fin a, InformationTheory.rootOfUnity (p i) (hp i)
        ((dx i : ZMod (p i)) *
          ((innerRowCoord p m hp γ i (π i ⟨m i - 1, Nat.sub_lt (hm i) zero_lt_one⟩)).val :
            ZMod (p i)))) =
      if ∀ i : Fin a, (p i : ℤ) ∣ dx i then (innerRowLen p m : ℂ) else 0 := by
  let F : (i : Fin a) → (Fin (m i) → Fin (p i)) → ℂ := fun i u ↦
    InformationTheory.rootOfUnity (p i) (hp i)
      ((dx i : ZMod (p i)) * ((u (π i ⟨m i - 1, Nat.sub_lt (hm i) zero_lt_one⟩)).val :
        ZMod (p i)))
  have h1 :
      (∑ γ : Fin (innerRowLen p m),
        ∏ i : Fin a, InformationTheory.rootOfUnity (p i) (hp i)
          ((dx i : ZMod (p i)) *
            ((innerRowCoord p m hp γ i (π i ⟨m i - 1, Nat.sub_lt (hm i) zero_lt_one⟩)).val :
              ZMod (p i)))) =
      ∑ X : (i : Fin a) → Fin (m i) → Fin (p i), ∏ i : Fin a, F i (X i) :=
    Fintype.sum_equiv (innerRowEquiv p m hp) _ _ (fun γ ↦ by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp only [F, innerRowEquiv_apply])
  have h2 : (∑ X : (i : Fin a) → Fin (m i) → Fin (p i), ∏ i : Fin a, F i (X i)) =
      ∏ i : Fin a, ∑ u : Fin (m i) → Fin (p i), F i u :=
    (Fintype.prod_sum F).symm
  have hcoord : ∀ i : Fin a,
      (∑ u : Fin (m i) → Fin (p i), F i u) =
        if (p i : ℤ) ∣ dx i then ((p i ^ m i : ℕ) : ℂ) else 0 := by
    intro i
    let eLast : Fin (m i) := π i ⟨m i - 1, Nat.sub_lt (hm i) zero_lt_one⟩
    let g : Fin (m i) → Fin (p i) → ℂ := fun e v ↦
      if e = eLast then
        InformationTheory.rootOfUnity (p i) (hp i) ((dx i : ZMod (p i)) * (v.val : ZMod (p i)))
      else 1
    have hF : ∀ u : Fin (m i) → Fin (p i), F i u = ∏ e : Fin (m i), g e (u e) := by
      intro u
      change InformationTheory.rootOfUnity (p i) (hp i)
          ((dx i : ZMod (p i)) * ((u eLast).val : ZMod (p i))) = _
      rw [Finset.prod_eq_single eLast]
      · simp [g]
      · intro e _ he
        simp [g, he]
      · intro hmem
        exact absurd (Finset.mem_univ eLast) hmem
    simp_rw [hF]
    rw [(Fintype.prod_sum g).symm, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ eLast)]
    have hrest :
        (∏ e ∈ Finset.univ.erase eLast, ∑ v : Fin (p i), g e v) = (p i : ℂ) ^ (m i - 1) := by
      have hterm : ∀ e ∈ Finset.univ.erase eLast, (∑ _v : Fin (p i), g e _v) = (p i : ℂ) := by
        intro e he
        have hne : e ≠ eLast := Finset.ne_of_mem_erase he
        simp [g, hne]
      rw [Finset.prod_congr rfl hterm, Finset.prod_const,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
    have hlast :
        (∑ v : Fin (p i), g eLast v) = if (p i : ℤ) ∣ dx i then (p i : ℂ) else 0 := by
      have hsimp : (∑ v : Fin (p i), g eLast v) =
          ∑ v : Fin (p i), InformationTheory.rootOfUnity (p i) (hp i)
            ((dx i : ZMod (p i)) * (v.val : ZMod (p i))) :=
        Finset.sum_congr rfl fun v _ ↦ ite_eq_left rfl
      rw [hsimp]
      by_cases hd : (p i : ℤ) ∣ dx i
      · rw [ite_eq_left hd]
        have h0 : (dx i : ZMod (p i)) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd
        simp [h0]
      · rw [ite_eq_right hd]
        have hp2 : 2 ≤ p i := by
          have hpi := hp i
          by_contra hlt
          have h1 : p i = 1 := by omega
          apply hd
          rw [h1]
          exact one_dvd _
        exact InformationTheory.sum_rootOfUnity_eq_zero hp2 hd
    rw [hrest, hlast]
    split_ifs with hd
    · have hmi := hm i
      have hm_eq : 1 + (m i - 1) = m i := by omega
      calc (p i : ℂ) * (p i : ℂ) ^ (m i - 1)
          = (p i : ℂ) ^ 1 * (p i : ℂ) ^ (m i - 1) := by rw [pow_one]
        _ = (p i : ℂ) ^ (1 + (m i - 1)) := (pow_add _ _ _).symm
        _ = ((p i ^ m i : ℕ) : ℂ) := by rw [hm_eq]; push_cast; rfl
    · rw [zero_mul]
  rw [h1, h2]
  simp_rw [hcoord]
  by_cases hall : ∀ i : Fin a, (p i : ℤ) ∣ dx i
  · rw [ite_eq_left hall]
    have hterm : ∀ i : Fin a,
        (if (p i : ℤ) ∣ dx i then ((p i ^ m i : ℕ) : ℂ) else 0) = ((p i ^ m i : ℕ) : ℂ) :=
      fun i ↦ ite_eq_left (hall i)
    rw [Finset.prod_congr rfl fun i _ ↦ hterm i, innerRowLen_def]
    push_cast
    rfl
  · rw [ite_eq_right hall]
    push Not at hall
    rcases hall with ⟨i₀, hi₀⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (ite_eq_right hi₀)

private lemma innerCol_zero_lag_factor {b : ℕ} (q n : Fin b → ℕ)
    (hq : ∀ j, 0 < q j) (hn : ∀ j, 1 ≤ n j)
    (σ : ∀ j : Fin b, Equiv.Perm (Fin (n j)))
    (dy : Fin b → ℤ) :
    (∑ μ : Fin (innerColLen q n),
      ∏ j : Fin b, InformationTheory.rootOfUnity (q j) (hq j)
        ((dy j : ZMod (q j)) *
          ((innerColCoord q n hq μ j (σ j ⟨n j - 1, Nat.sub_lt (hn j) zero_lt_one⟩)).val :
            ZMod (q j)))) =
      if ∀ j : Fin b, (q j : ℤ) ∣ dy j then (innerColLen q n : ℂ) else 0 := by
  let F : (j : Fin b) → (Fin (n j) → Fin (q j)) → ℂ := fun j u ↦
    InformationTheory.rootOfUnity (q j) (hq j)
      ((dy j : ZMod (q j)) * ((u (σ j ⟨n j - 1, Nat.sub_lt (hn j) zero_lt_one⟩)).val :
        ZMod (q j)))
  have h1 :
      (∑ μ : Fin (innerColLen q n),
        ∏ j : Fin b, InformationTheory.rootOfUnity (q j) (hq j)
          ((dy j : ZMod (q j)) *
            ((innerColCoord q n hq μ j (σ j ⟨n j - 1, Nat.sub_lt (hn j) zero_lt_one⟩)).val :
              ZMod (q j)))) =
      ∑ Y : (j : Fin b) → Fin (n j) → Fin (q j), ∏ j : Fin b, F j (Y j) :=
    Fintype.sum_equiv (innerColEquiv q n hq) _ _ (fun μ ↦ by
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      simp only [F, innerColEquiv_apply])
  have h2 : (∑ Y : (j : Fin b) → Fin (n j) → Fin (q j), ∏ j : Fin b, F j (Y j)) =
      ∏ j : Fin b, ∑ u : Fin (n j) → Fin (q j), F j u :=
    (Fintype.prod_sum F).symm
  have hcoord : ∀ j : Fin b,
      (∑ u : Fin (n j) → Fin (q j), F j u) =
        if (q j : ℤ) ∣ dy j then ((q j ^ n j : ℕ) : ℂ) else 0 := by
    intro j
    let oLast : Fin (n j) := σ j ⟨n j - 1, Nat.sub_lt (hn j) zero_lt_one⟩
    let g : Fin (n j) → Fin (q j) → ℂ := fun o v ↦
      if o = oLast then
        InformationTheory.rootOfUnity (q j) (hq j) ((dy j : ZMod (q j)) * (v.val : ZMod (q j)))
      else 1
    have hF : ∀ u : Fin (n j) → Fin (q j), F j u = ∏ o : Fin (n j), g o (u o) := by
      intro u
      change InformationTheory.rootOfUnity (q j) (hq j)
          ((dy j : ZMod (q j)) * ((u oLast).val : ZMod (q j))) = _
      rw [Finset.prod_eq_single oLast]
      · simp [g]
      · intro o _ ho
        simp [g, ho]
      · intro hmem
        exact absurd (Finset.mem_univ oLast) hmem
    simp_rw [hF]
    rw [(Fintype.prod_sum g).symm, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ oLast)]
    have hrest :
        (∏ o ∈ Finset.univ.erase oLast, ∑ v : Fin (q j), g o v) = (q j : ℂ) ^ (n j - 1) := by
      have hterm : ∀ o ∈ Finset.univ.erase oLast, (∑ _v : Fin (q j), g o _v) = (q j : ℂ) := by
        intro o ho
        have hne : o ≠ oLast := Finset.ne_of_mem_erase ho
        simp [g, hne]
      rw [Finset.prod_congr rfl hterm, Finset.prod_const,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
    have hlast :
        (∑ v : Fin (q j), g oLast v) = if (q j : ℤ) ∣ dy j then (q j : ℂ) else 0 := by
      have hsimp : (∑ v : Fin (q j), g oLast v) =
          ∑ v : Fin (q j), InformationTheory.rootOfUnity (q j) (hq j)
            ((dy j : ZMod (q j)) * (v.val : ZMod (q j))) :=
        Finset.sum_congr rfl fun v _ ↦ ite_eq_left rfl
      rw [hsimp]
      by_cases hd : (q j : ℤ) ∣ dy j
      · rw [ite_eq_left hd]
        have h0 : (dy j : ZMod (q j)) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd
        simp [h0]
      · rw [ite_eq_right hd]
        have hq2 : 2 ≤ q j := by
          have hqj := hq j
          by_contra hlt
          have h1 : q j = 1 := by omega
          apply hd
          rw [h1]
          exact one_dvd _
        exact InformationTheory.sum_rootOfUnity_eq_zero hq2 hd
    rw [hrest, hlast]
    split_ifs with hd
    · have hnj := hn j
      have hn_eq : 1 + (n j - 1) = n j := by omega
      calc (q j : ℂ) * (q j : ℂ) ^ (n j - 1)
          = (q j : ℂ) ^ 1 * (q j : ℂ) ^ (n j - 1) := by rw [pow_one]
        _ = (q j : ℂ) ^ (1 + (n j - 1)) := (pow_add _ _ _).symm
        _ = ((q j ^ n j : ℕ) : ℂ) := by rw [hn_eq]; push_cast; rfl
    · rw [zero_mul]
  rw [h1, h2]
  simp_rw [hcoord]
  by_cases hall : ∀ j : Fin b, (q j : ℤ) ∣ dy j
  · rw [ite_eq_left hall]
    have hterm : ∀ j : Fin b,
        (if (q j : ℤ) ∣ dy j then ((q j ^ n j : ℕ) : ℂ) else 0) = ((q j ^ n j : ℕ) : ℂ) :=
      fun j ↦ ite_eq_left (hall j)
    rw [Finset.prod_congr rfl fun j _ ↦ hterm j, innerColLen_def]
    push_cast
    rfl
  · rw [ite_eq_right hall]
    push Not at hall
    rcases hall with ⟨j₀, hj₀⟩
    exact Finset.prod_eq_zero (Finset.mem_univ j₀) (ite_eq_right hj₀)

/-- Exact zero-lag 2D aperiodic cross-correlation formula for $\mathbf{A}^t$ and $\mathbf{A}^{t'}$
(for all positive exponents $k_i, r_j \ge 1$):
$$\mathcal{C}(\mathbf{A}^t, \mathbf{A}^{t'})(0, 0) =
\begin{cases} \alpha m n, & \text{if } p_i \mid (x_i - x'_i) \text{ and } q_j \mid (y_j - y'_j)
  \text{ for all } i, j, \\
0, & \text{otherwise.} \end{cases}$$ -/
theorem cccArrayA_codeCrossCorr2D_zero {a b : ℕ} (p m k : Fin a → ℕ)
    (q n r : Fin b → ℕ) (hp : ∀ i, 0 < p i) (hq : ∀ j, 0 < q j)
    (hm : ∀ i, 1 ≤ m i) (hn : ∀ j, 1 ≤ n j)
    (π : ∀ i : Fin a, Equiv.Perm (Fin (m i)))
    (σ : ∀ j : Fin b, Equiv.Perm (Fin (n j)))
    (d : ∀ i : Fin a, Fin (m i) → ℤ)
    (c : ∀ j : Fin b, Fin (n j) → ℤ)
    (dTheta : Fin (alphaVal p k q r) → ℤ)
    (t t' : Fin (alphaVal p k q r)) :
    InformationTheory.codeCrossCorr2D
      (cccArrayA p m k q n r hp hq hm hn π σ d c dTheta t)
      (cccArrayA p m k q n r hp hq hm hn π σ d c dTheta t') 0 0 =
      if (∀ i : Fin a, (p i : ℤ) ∣
            (((thetaEquiv p k q r hp hq t).1 i).val : ℤ) -
              (((thetaEquiv p k q r hp hq t').1 i).val : ℤ)) ∧
          (∀ j : Fin b, (q j : ℤ) ∣
            (((thetaEquiv p k q r hp hq t).2 j).val : ℤ) -
              (((thetaEquiv p k q r hp hq t').2 j).val : ℤ))
      then (alphaVal p k q r : ℂ) * (innerRowLen p m : ℂ) * (innerColLen q n : ℂ)
      else 0 := by
  have hlam : 0 < lambdaVal p q := lambdaVal_pos hp hq
  let dx : Fin a → ℤ := fun i ↦
    (((thetaEquiv p k q r hp hq t).1 i).val : ℤ) -
      (((thetaEquiv p k q r hp hq t').1 i).val : ℤ)
  let dy : Fin b → ℤ := fun j ↦
    (((thetaEquiv p k q r hp hq t).2 j).val : ℤ) -
      (((thetaEquiv p k q r hp hq t').2 j).val : ℤ)
  have hdiff_a : ∀ (θ : Fin (alphaVal p k q r))
      (γ : Fin (innerRowLen p m)) (μ : Fin (innerColLen q n)),
      aFun p m k q n r hp hq hm hn π σ d c dTheta t θ γ μ -
        aFun p m k q n r hp hq hm hn π σ d c dTheta t' θ γ μ =
      (∑ i : Fin a, ((lambdaVal p q / p i : ℕ) : ℤ) *
        (innerRowCoord p m hp γ i (π i ⟨m i - 1, Nat.sub_lt (hm i) zero_lt_one⟩) : ℤ) * dx i) +
      (∑ j : Fin b, ((lambdaVal p q / q j : ℕ) : ℤ) *
        (innerColCoord q n hq μ j (σ j ⟨n j - 1, Nat.sub_lt (hn j) zero_lt_one⟩) : ℤ) *
          dy j) := by
    intro θ γ μ
    rw [aFun_def, aFun_def]
    have hsi :
        (∑ i : Fin a, ((lambdaVal p q / p i : ℕ) : ℤ) *
          (innerRowCoord p m hp γ i (π i ⟨m i - 1, Nat.sub_lt (hm i) zero_lt_one⟩) : ℤ) *
          ((thetaEquiv p k q r hp hq t).1 i : ℤ)) -
        (∑ i : Fin a, ((lambdaVal p q / p i : ℕ) : ℤ) *
          (innerRowCoord p m hp γ i (π i ⟨m i - 1, Nat.sub_lt (hm i) zero_lt_one⟩) : ℤ) *
          ((thetaEquiv p k q r hp hq t').1 i : ℤ)) =
        ∑ i : Fin a, ((lambdaVal p q / p i : ℕ) : ℤ) *
          (innerRowCoord p m hp γ i (π i ⟨m i - 1, Nat.sub_lt (hm i) zero_lt_one⟩) : ℤ) * dx i := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by dsimp only [dx]; ring
    have hsj :
        (∑ j : Fin b, ((lambdaVal p q / q j : ℕ) : ℤ) *
          (innerColCoord q n hq μ j (σ j ⟨n j - 1, Nat.sub_lt (hn j) zero_lt_one⟩) : ℤ) *
          ((thetaEquiv p k q r hp hq t).2 j : ℤ)) -
        (∑ j : Fin b, ((lambdaVal p q / q j : ℕ) : ℤ) *
          (innerColCoord q n hq μ j (σ j ⟨n j - 1, Nat.sub_lt (hn j) zero_lt_one⟩) : ℤ) *
          ((thetaEquiv p k q r hp hq t').2 j : ℤ)) =
        ∑ j : Fin b, ((lambdaVal p q / q j : ℕ) : ℤ) *
          (innerColCoord q n hq μ j (σ j ⟨n j - 1, Nat.sub_lt (hn j) zero_lt_one⟩) : ℤ) * dy j := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by dsimp only [dy]; ring
    linarith
  have hterm : ∀ (θ : Fin (alphaVal p k q r))
      (γ : Fin (innerRowLen p m)) (μ : Fin (innerColLen q n)),
      cccArrayA p m k q n r hp hq hm hn π σ d c dTheta t θ γ μ *
        star (cccArrayA p m k q n r hp hq hm hn π σ d c dTheta t' θ γ μ) =
      (∏ i : Fin a, InformationTheory.rootOfUnity (p i) (hp i)
        ((dx i : ZMod (p i)) *
          ((innerRowCoord p m hp γ i (π i ⟨m i - 1, Nat.sub_lt (hm i) zero_lt_one⟩)).val :
            ZMod (p i)))) *
      (∏ j : Fin b, InformationTheory.rootOfUnity (q j) (hq j)
        ((dy j : ZMod (q j)) *
          ((innerColCoord q n hq μ j (σ j ⟨n j - 1, Nat.sub_lt (hn j) zero_lt_one⟩)).val :
            ZMod (q j)))) := by
    intro θ γ μ
    rw [cccArrayA_apply, cccArrayA_apply, omegaRoot_zpow_sub_eq, hdiff_a,
      Int.cast_add, Int.cast_sum, Int.cast_sum,
      InformationTheory.rootOfUnity_add hlam,
      InformationTheory.rootOfUnity_sum hlam, InformationTheory.rootOfUnity_sum hlam]
    congr 1
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hcast :
          ((((lambdaVal p q / p i : ℕ) : ℤ) *
            (innerRowCoord p m hp γ i (π i ⟨m i - 1, Nat.sub_lt (hm i) zero_lt_one⟩) : ℤ) *
              dx i : ℤ) : ZMod (lambdaVal p q)) =
          ((lambdaVal p q / p i : ℕ) : ZMod (lambdaVal p q)) *
            (((dx i * (innerRowCoord p m hp γ i
              (π i ⟨m i - 1, Nat.sub_lt (hm i) zero_lt_one⟩) : ℤ) : ℤ) :
                ZMod (lambdaVal p q))) := by
        rw [Int.cast_mul, Int.cast_mul, Int.cast_mul, Int.cast_natCast]
        ring
      rw [hcast, InformationTheory.rootOfUnity_mul_div (hp i) hlam (dvd_lambdaVal_left p q i)]
      congr 1
      rw [Int.cast_mul, Int.cast_natCast]
    · refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hcast :
          ((((lambdaVal p q / q j : ℕ) : ℤ) *
            (innerColCoord q n hq μ j (σ j ⟨n j - 1, Nat.sub_lt (hn j) zero_lt_one⟩) : ℤ) *
              dy j : ℤ) : ZMod (lambdaVal p q)) =
          ((lambdaVal p q / q j : ℕ) : ZMod (lambdaVal p q)) *
            (((dy j * (innerColCoord q n hq μ j
              (σ j ⟨n j - 1, Nat.sub_lt (hn j) zero_lt_one⟩) : ℤ) : ℤ) :
                ZMod (lambdaVal p q))) := by
        rw [Int.cast_mul, Int.cast_mul, Int.cast_mul, Int.cast_natCast]
        ring
      rw [hcast, InformationTheory.rootOfUnity_mul_div (hq j) hlam (dvd_lambdaVal_right p q j)]
      congr 1
      rw [Int.cast_mul, Int.cast_natCast]
  rw [InformationTheory.codeCrossCorr2D_apply]
  simp only [Matrix.aperiodicCrossCorr2D_zero', hterm]
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← Finset.sum_mul_sum]
  rw [innerRow_zero_lag_factor p m hp hm π dx, innerCol_zero_lag_factor q n hq hn σ dy]
  by_cases hdx : ∀ i : Fin a, (p i : ℤ) ∣ dx i
  · by_cases hdy : ∀ j : Fin b, (q j : ℤ) ∣ dy j
    · rw [ite_eq_left hdx, ite_eq_left hdy, ite_eq_left ⟨hdx, hdy⟩]
      ring
    · rw [ite_eq_left hdx, ite_eq_right hdy, ite_eq_right (fun h ↦ hdy h.2)]
      ring
  · rw [ite_eq_right hdx, zero_mul, mul_zero, ite_eq_right (fun h ↦ hdx h.1)]

/-- Positive Lemma 3 in the unit-exponent regime
$(\forall i,\, p_i = 1 \lor k_i = 1) \land (\forall j,\, q_j = 1 \lor r_j = 1)$:
$\{\mathbf{A}^t : t \in T\}$ forms an $(\alpha, \alpha, m, n)$-2D-CCC. -/
theorem lemma3_unit_regime_isCompleteComplementaryCode2D {a b : ℕ} (p m k : Fin a → ℕ)
    (q n r : Fin b → ℕ) (hp : ∀ i, 0 < p i) (hq : ∀ j, 0 < q j)
    (hm : ∀ i, 1 ≤ m i) (hn : ∀ j, 1 ≤ n j)
    (hk : ∀ i, 1 ≤ k i) (hr : ∀ j, 1 ≤ r j)
    (hunit_p : ∀ i, p i = 1 ∨ k i = 1) (hunit_q : ∀ j, q j = 1 ∨ r j = 1)
    (π : ∀ i : Fin a, Equiv.Perm (Fin (m i)))
    (σ : ∀ j : Fin b, Equiv.Perm (Fin (n j)))
    (d : ∀ i : Fin a, Fin (m i) → ℤ)
    (c : ∀ j : Fin b, Fin (n j) → ℤ)
    (dTheta : Fin (alphaVal p k q r) → ℤ) :
    InformationTheory.IsCompleteComplementaryCode2D
      (alphaVal p k q r) (alphaVal p k q r) (innerRowLen p m) (innerColLen q n)
      (cccArrayA p m k q n r hp hq hm hn π σ d c dTheta) := by
  rw [InformationTheory.isCompleteComplementaryCode2D_iff]
  refine ⟨rfl, fun t t' τ₁ τ₂ ↦ ?_⟩
  by_cases hτ : τ₁ = 0 ∧ τ₂ = 0
  · rcases hτ with ⟨rfl, rfl⟩
    rw [cccArrayA_codeCrossCorr2D_zero]
    have heq_iff :
        ((∀ i : Fin a, (p i : ℤ) ∣
            (((thetaEquiv p k q r hp hq t).1 i).val : ℤ) -
              (((thetaEquiv p k q r hp hq t').1 i).val : ℤ)) ∧
          (∀ j : Fin b, (q j : ℤ) ∣
            (((thetaEquiv p k q r hp hq t).2 j).val : ℤ) -
              (((thetaEquiv p k q r hp hq t').2 j).val : ℤ))) ↔ t = t' := by
      constructor
      · rintro ⟨hx, hy⟩
        apply (thetaEquiv p k q r hp hq).injective
        refine Prod.ext (funext fun i ↦ Fin.ext ?_) (funext fun j ↦ Fin.ext ?_)
        · rcases hunit_p i with hp1 | hk1
          · have hpow : p i ^ k i = 1 := by rw [hp1, one_pow]
            have hlt1 := lt_of_lt_of_eq ((thetaEquiv p k q r hp hq t).1 i).isLt hpow
            have hlt2 := lt_of_lt_of_eq ((thetaEquiv p k q r hp hq t').1 i).isLt hpow
            omega
          · have hpow : p i ^ k i = p i := by rw [hk1, pow_one]
            have hlt1 := lt_of_lt_of_eq ((thetaEquiv p k q r hp hq t).1 i).isLt hpow
            have hlt2 := lt_of_lt_of_eq ((thetaEquiv p k q r hp hq t').1 i).isLt hpow
            rcases hx i with ⟨q₀, hq₀⟩
            have hq₀0 : q₀ = 0 := by nlinarith
            subst hq₀0
            omega
        · rcases hunit_q j with hq1 | hr1
          · have hpow : q j ^ r j = 1 := by rw [hq1, one_pow]
            have hlt1 := lt_of_lt_of_eq ((thetaEquiv p k q r hp hq t).2 j).isLt hpow
            have hlt2 := lt_of_lt_of_eq ((thetaEquiv p k q r hp hq t').2 j).isLt hpow
            omega
          · have hpow : q j ^ r j = q j := by rw [hr1, pow_one]
            have hlt1 := lt_of_lt_of_eq ((thetaEquiv p k q r hp hq t).2 j).isLt hpow
            have hlt2 := lt_of_lt_of_eq ((thetaEquiv p k q r hp hq t').2 j).isLt hpow
            rcases hy j with ⟨q₀, hq₀⟩
            have hq₀0 : q₀ = 0 := by nlinarith
            subst hq₀0
            omega
      · intro heq
        subst heq
        exact ⟨fun _ ↦ by simp, fun _ ↦ by simp⟩
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd ⟨heq_iff.mp h1, rfl, rfl⟩ h2
    · exact absurd (heq_iff.mpr h2.1) h1
    · rfl
  · rw [cccArrayA_codeCrossCorr2D_of_ne_zero p m k q n r hp hq hm hn hk hr π σ d c dTheta
      t t' hτ, ite_eq_right (fun h ↦ hτ h.2)]

private lemma pow_lt_pow_of_two_le {p k : ℕ} (hp : 2 ≤ p) (hk : 2 ≤ k) : p < p ^ k :=
  calc p = p ^ 1 := (pow_one p).symm
    _ < p ^ 2 := by nlinarith
    _ ≤ p ^ k := Nat.pow_le_pow_right (by omega) hk

/-- Explicit zero-lag collision witness for `cccArrayA`: whenever some prime-or-1 base has
exponent $\ge 2$ ($2 \le p_{i_0} \land 2 \le k_{i_0}$ or $2 \le q_{j_0} \land 2 \le r_{j_0}$),
there exist distinct $t \neq t'$ whose zero-lag cross-correlation equals $\alpha m n \neq 0$. -/
theorem cccArrayA_collision_of_exponent_ge_two {a b : ℕ} (p m k : Fin a → ℕ)
    (q n r : Fin b → ℕ) (hp : ∀ i, 0 < p i) (hq : ∀ j, 0 < q j)
    (hm : ∀ i, 1 ≤ m i) (hn : ∀ j, 1 ≤ n j)
    (π : ∀ i : Fin a, Equiv.Perm (Fin (m i)))
    (σ : ∀ j : Fin b, Equiv.Perm (Fin (n j)))
    (d : ∀ i : Fin a, Fin (m i) → ℤ)
    (c : ∀ j : Fin b, Fin (n j) → ℤ)
    (dTheta : Fin (alphaVal p k q r) → ℤ)
    (hexp : (∃ i₀ : Fin a, 2 ≤ p i₀ ∧ 2 ≤ k i₀) ∨ (∃ j₀ : Fin b, 2 ≤ q j₀ ∧ 2 ≤ r j₀)) :
    ∃ t t' : Fin (alphaVal p k q r), t ≠ t' ∧
      InformationTheory.codeCrossCorr2D
        (cccArrayA p m k q n r hp hq hm hn π σ d c dTheta t)
        (cccArrayA p m k q n r hp hq hm hn π σ d c dTheta t') 0 0 =
        (alphaVal p k q r : ℂ) * (innerRowLen p m : ℂ) * (innerColLen q n : ℂ) := by
  let x0 : (i : Fin a) → Fin (p i ^ k i) := fun i ↦ ⟨0, pow_pos (hp i) _⟩
  let y0 : (j : Fin b) → Fin (q j ^ r j) := fun j ↦ ⟨0, pow_pos (hq j) _⟩
  let t0 : Fin (alphaVal p k q r) := (thetaEquiv p k q r hp hq).symm (x0, y0)
  rcases hexp with ⟨i₀, hp2, hk2⟩ | ⟨j₀, hq2, hr2⟩
  · have hlt : p i₀ < p i₀ ^ k i₀ := pow_lt_pow_of_two_le hp2 hk2
    let x1 : (i : Fin a) → Fin (p i ^ k i) := Function.update x0 i₀ ⟨p i₀, hlt⟩
    let t1 : Fin (alphaVal p k q r) := (thetaEquiv p k q r hp hq).symm (x1, y0)
    have hne : t0 ≠ t1 := by
      intro heq
      have hpair := congrArg (thetaEquiv p k q r hp hq) heq
      simp only [t0, t1, Equiv.apply_symm_apply] at hpair
      have hval := congrArg (fun p ↦ (p.1 i₀).val) hpair
      simp only [x0, x1, Function.update_self] at hval
      omega
    refine ⟨t0, t1, hne, ?_⟩
    rw [cccArrayA_codeCrossCorr2D_zero]
    simp only [t0, t1, Equiv.apply_symm_apply]
    refine ite_eq_left ⟨fun i ↦ ?_, fun j ↦ by simp⟩
    by_cases hi : i = i₀
    · subst hi
      simp [x0, x1]
    · simp [x0, x1, hi]
  · have hlt : q j₀ < q j₀ ^ r j₀ := pow_lt_pow_of_two_le hq2 hr2
    let y1 : (j : Fin b) → Fin (q j ^ r j) := Function.update y0 j₀ ⟨q j₀, hlt⟩
    let t1 : Fin (alphaVal p k q r) := (thetaEquiv p k q r hp hq).symm (x0, y1)
    have hne : t0 ≠ t1 := by
      intro heq
      have hpair := congrArg (thetaEquiv p k q r hp hq) heq
      simp only [t0, t1, Equiv.apply_symm_apply] at hpair
      have hval := congrArg (fun p ↦ (p.2 j₀).val) hpair
      simp only [y0, y1, Function.update_self] at hval
      omega
    refine ⟨t0, t1, hne, ?_⟩
    rw [cccArrayA_codeCrossCorr2D_zero]
    simp only [t0, t1, Equiv.apply_symm_apply]
    refine ite_eq_left ⟨fun i ↦ by simp, fun j ↦ ?_⟩
    by_cases hj : j = j₀
    · subst hj
      simp [y0, y1]
    · simp [y0, y1, hj]

/-- Case-2 refutation of Lemma 3 (`\label{KB}`, `sn-article.tex:336-342`) under all standing
hypotheses whenever at least one base $\ge 2$ has exponent $\ge 2$. -/
theorem lemma3_disproof_of_exponent_ge_two {a b : ℕ} (p m k : Fin a → ℕ)
    (q n r : Fin b → ℕ) (hp : ∀ i, 0 < p i) (hq : ∀ j, 0 < q j)
    (hm : ∀ i, 1 ≤ m i) (hn : ∀ j, 1 ≤ n j)
    (π : ∀ i : Fin a, Equiv.Perm (Fin (m i)))
    (σ : ∀ j : Fin b, Equiv.Perm (Fin (n j)))
    (d : ∀ i : Fin a, Fin (m i) → ℤ)
    (c : ∀ j : Fin b, Fin (n j) → ℤ)
    (dTheta : Fin (alphaVal p k q r) → ℤ)
    (hexp : (∃ i₀ : Fin a, 2 ≤ p i₀ ∧ 2 ≤ k i₀) ∨ (∃ j₀ : Fin b, 2 ≤ q j₀ ∧ 2 ≤ r j₀)) :
    ¬ InformationTheory.IsCompleteComplementaryCode2D
        (alphaVal p k q r) (alphaVal p k q r) (innerRowLen p m) (innerColLen q n)
        (cccArrayA p m k q n r hp hq hm hn π σ d c dTheta) := by
  intro hccc
  rw [InformationTheory.isCompleteComplementaryCode2D_iff] at hccc
  obtain ⟨t, t', hne, hcorr⟩ :=
    cccArrayA_collision_of_exponent_ge_two p m k q n r hp hq hm hn π σ d c dTheta hexp
  have hzero := (hccc.2 t t' 0 0).trans (ite_eq_right (fun h ↦ hne h.1))
  rw [hcorr] at hzero
  have hpos : 0 < alphaVal p k q r * innerRowLen p m * innerColLen q n :=
    Nat.mul_pos (Nat.mul_pos (alphaVal_pos hp hq) (innerRowLen_pos hp)) (innerColLen_pos hq)
  have hne0 : (alphaVal p k q r : ℂ) * (innerRowLen p m : ℂ) * (innerColLen q n : ℂ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt hpos
  exact hne0 hzero

/-- Direct negation of the universal statement of Lemma 3 (`\label{KB}`, `sn-article.tex:336-342`)
under all Section 2 standing hypotheses ($a, b, m_i, n_j, k_i, r_j \ge 1$, $p_i$ prime or $1$,
$q_j$ prime, and coefficients $0 \le d_{i,e}, c_{j,o}, d_\theta < \lambda$). -/
theorem lemma3_literal_false :
    ¬ (∀ (a b : ℕ) (_ha : 1 ≤ a) (_hb : 1 ≤ b)
        (p m k : Fin a → ℕ) (q n r : Fin b → ℕ)
        (_hp_prime : ∀ i, p i = 1 ∨ Nat.Prime (p i))
        (_hq_prime : ∀ j, Nat.Prime (q j))
        (hm : ∀ i, 1 ≤ m i) (hn : ∀ j, 1 ≤ n j)
        (_hk : ∀ i, 1 ≤ k i) (_hr : ∀ j, 1 ≤ r j)
        (π : ∀ i : Fin a, Equiv.Perm (Fin (m i)))
        (σ : ∀ j : Fin b, Equiv.Perm (Fin (n j)))
        (d : ∀ i : Fin a, Fin (m i) → ℤ)
        (c : ∀ j : Fin b, Fin (n j) → ℤ)
        (dTheta : Fin (alphaVal p k q r) → ℤ)
        (_hd : ∀ i e, 0 ≤ d i e ∧ d i e < lambdaVal p q)
        (_hc : ∀ j o, 0 ≤ c j o ∧ c j o < lambdaVal p q)
        (_hdTheta : ∀ θ, 0 ≤ dTheta θ ∧ dTheta θ < lambdaVal p q),
        let hp : ∀ i, 0 < p i := fun i ↦
          Or.elim (_hp_prime i) (fun h1 ↦ h1 ▸ zero_lt_one) Nat.Prime.pos
        let hq : ∀ j, 0 < q j := fun j ↦ (_hq_prime j).pos
        InformationTheory.IsCompleteComplementaryCode2D
          (alphaVal p k q r) (alphaVal p k q r) (innerRowLen p m) (innerColLen q n)
          (cccArrayA p m k q n r hp hq hm hn π σ d c dTheta)) := by
  intro hall
  let p : Fin 1 → ℕ := fun _ ↦ 2
  let m : Fin 1 → ℕ := fun _ ↦ 1
  let k : Fin 1 → ℕ := fun _ ↦ 1
  let q : Fin 1 → ℕ := fun _ ↦ 2
  let n : Fin 1 → ℕ := fun _ ↦ 1
  let r : Fin 1 → ℕ := fun _ ↦ 2
  have hp_prime : ∀ i, p i = 1 ∨ Nat.Prime (p i) := fun _ ↦ Or.inr Nat.prime_two
  have hq_prime : ∀ j, Nat.Prime (q j) := fun _ ↦ Nat.prime_two
  have hp : ∀ i, 0 < p i := fun _ ↦ by norm_num [p]
  have hq : ∀ j, 0 < q j := fun _ ↦ by norm_num [q]
  have hlam : 0 < lambdaVal p q := lambdaVal_pos hp hq
  have hinst := hall 1 1 le_rfl le_rfl p m k q n r hp_prime hq_prime
    (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) (fun _ ↦ by norm_num [r])
    (fun _ ↦ Equiv.refl _) (fun _ ↦ Equiv.refl _) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ ↦ 0)
    (fun _ _ ↦ ⟨le_rfl, Int.natCast_pos.mpr hlam⟩)
    (fun _ _ ↦ ⟨le_rfl, Int.natCast_pos.mpr hlam⟩)
    (fun _ ↦ ⟨le_rfl, Int.natCast_pos.mpr hlam⟩)
  exact lemma3_disproof_of_exponent_ge_two p m k q n r hp hq
    (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
    (fun _ ↦ Equiv.refl _) (fun _ ↦ Equiv.refl _) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ ↦ 0)
    (Or.inr ⟨0, by norm_num [q], by norm_num [r]⟩) hinst

/-- Joint non-vacuity witness showing all Section 2 standing hypotheses of Lemma 3 are satisfied
simultaneously alongside the refutation of the 2D-CCC claim. -/
theorem lemma3_standing_hypotheses_nonvacuous :
    ∃ (a b : ℕ) (_ha : 1 ≤ a) (_hb : 1 ≤ b)
      (p m k : Fin a → ℕ) (q n r : Fin b → ℕ)
      (_hp_prime : ∀ i, p i = 1 ∨ Nat.Prime (p i))
      (_hq_prime : ∀ j, Nat.Prime (q j))
      (hm : ∀ i, 1 ≤ m i) (hn : ∀ j, 1 ≤ n j)
      (_hk : ∀ i, 1 ≤ k i) (_hr : ∀ j, 1 ≤ r j)
      (π : ∀ i : Fin a, Equiv.Perm (Fin (m i)))
      (σ : ∀ j : Fin b, Equiv.Perm (Fin (n j)))
      (d : ∀ i : Fin a, Fin (m i) → ℤ)
      (c : ∀ j : Fin b, Fin (n j) → ℤ)
      (dTheta : Fin (alphaVal p k q r) → ℤ),
      (∀ i e, 0 ≤ d i e ∧ d i e < lambdaVal p q) ∧
      (∀ j o, 0 ≤ c j o ∧ c j o < lambdaVal p q) ∧
      (∀ θ, 0 ≤ dTheta θ ∧ dTheta θ < lambdaVal p q) ∧
      ¬ InformationTheory.IsCompleteComplementaryCode2D
          (alphaVal p k q r) (alphaVal p k q r) (innerRowLen p m) (innerColLen q n)
          (cccArrayA p m k q n r
            (fun i ↦ Or.elim (_hp_prime i) (fun h1 ↦ h1 ▸ zero_lt_one) Nat.Prime.pos)
            (fun j ↦ (_hq_prime j).pos) hm hn π σ d c dTheta) := by
  let p : Fin 1 → ℕ := fun _ ↦ 2
  let m : Fin 1 → ℕ := fun _ ↦ 1
  let k : Fin 1 → ℕ := fun _ ↦ 1
  let q : Fin 1 → ℕ := fun _ ↦ 2
  let n : Fin 1 → ℕ := fun _ ↦ 1
  let r : Fin 1 → ℕ := fun _ ↦ 2
  have hp_prime : ∀ i, p i = 1 ∨ Nat.Prime (p i) := fun _ ↦ Or.inr Nat.prime_two
  have hq_prime : ∀ j, Nat.Prime (q j) := fun _ ↦ Nat.prime_two
  have hlam : 0 < lambdaVal p q :=
    lambdaVal_pos (fun _ ↦ by norm_num [p]) (fun _ ↦ by norm_num [q])
  refine ⟨1, 1, le_rfl, le_rfl, p, m, k, q, n, r, hp_prime, hq_prime,
    (fun _ ↦ le_rfl), (fun _ ↦ le_rfl), (fun _ ↦ le_rfl), (fun _ ↦ by norm_num [r]),
    (fun _ ↦ Equiv.refl _), (fun _ ↦ Equiv.refl _),
    (fun _ _ ↦ 0), (fun _ _ ↦ 0), (fun _ ↦ 0),
    (fun _ _ ↦ ⟨le_rfl, Int.natCast_pos.mpr hlam⟩),
    (fun _ _ ↦ ⟨le_rfl, Int.natCast_pos.mpr hlam⟩),
    (fun _ ↦ ⟨le_rfl, Int.natCast_pos.mpr hlam⟩), ?_⟩
  exact lemma3_disproof_of_exponent_ge_two p m k q n r _ _
    (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
    (fun _ ↦ Equiv.refl _) (fun _ ↦ Equiv.refl _) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ ↦ 0)
    (Or.inr ⟨0, by norm_num [q], by norm_num [r]⟩)

end Lemma3

end Papers.arxiv_2301_02400
