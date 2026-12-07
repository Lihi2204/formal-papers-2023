module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eleanor McSpirit, Ken Ono, "Hypergeometry
   and the AGM over Finite Fields", arXiv:2302.10387, https://arxiv.org/abs/2302.10387v2. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_10387.Defs
public import Papers.arxiv_2302_10387.LegendreCurves
public import Papers.arxiv_2302_10387.LegendreLambdas
public import Papers.arxiv_2302_10387.TwoDescent
import PaperLib.AlgebraicGeometry.EllipticCurve.QuadraticTwistTrace
import PaperLib.AlgebraicGeometry.EllipticCurve.WaterhouseClassification
import PaperLib.AlgebraicGeometry.EllipticCurve.WaterhouseTraces
import PaperLib.NumberTheory.ClassFieldHecke.EndomorphismOrder
import PaperLib.NumberTheory.ClassFieldHecke.HurwitzIdentity
import PaperLib.NumberTheory.ClassFieldHecke.IdealAction
import PaperLib.NumberTheory.ClassFieldHecke.IsogenyVolcano
import PaperLib.NumberTheory.ClassFieldHecke.SupersingularMass
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.AlgebraicGeometry.EllipticCurve.HasseBound
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Supersingular
import TauCeti.AlgebraicGeometry.EllipticCurve.QuadraticTwist.Classification

/-!
# Taxonomy of AGM Jellyfish: Hurwitz Class Numbers, Supersingular Fibers, and Appearing Traces

This module formalizes Section 3 of McSpirit and Ono (`arXiv:2302.10387`, `Hyper_Jelly_Draft.tex`
lines 398–468), relating the AGM `j`-invariant counts $M_{\mathbb{F}_q}(t)$ and isomorphism-class
counts to Hurwitz class numbers $H((4q - t^2)/4)$, primitive class numbers $h(-p)$, and
Waterhouse's Frobenius trace classification:

1. **Ordinary `j`-invariant vs. `IsoClass` bijection**: for $t \neq 0$, `IsoClass.j` is injective
   on `agmIsoClasses F h2 t`, so `traceJCount F h2 t = traceIsoClassCount F h2 t`.
2. **Mod-8 congruence and Hurwitz reduction**: for $q \equiv 3 \pmod 4$, $8 \mid q + 1 - t$, and
   $t^2 \le 4q$, the integer $M = (4q - t^2)/4$ satisfies $M \equiv 7 \pmod 8$, so
   `TauCeti.hurwitzClassNumber M = ((TauCeti.reducedForms M).card : ℚ)`.
3. **Theorems 3.2 and 3.4**: for ordinary traces ($\gcd(t, p) = 1$) with $t^2 \le 4q$ and
   $8 \mid q + 1 - t$ (both for $q \equiv 3 \pmod 8$ and $q \equiv 7 \pmod 8$),
   $H((4q - t^2)/4) = M_{\mathbb{F}_q}(t) > 0$.
4. **Remark 3.3**: when $q \equiv 3 \pmod 8$, every curve in `agmIsoClasses F h2 t` is ordinary
   with $t \neq 0$.
5. **Lemma 3.5 (repaired)**: when $q = p^r \equiv 7 \pmod 8$, `traceIsoClassCount F h2 0 =
   quadClassNumber p` ($h(-p)$) and `2 * traceJCount F h2 0 = quadClassNumber p + 1` (with prime
   specialization $r = 1$ giving $2 M_{\mathbb{F}_p}(0) = h(-p) + 1$).
6. **Theorem 3.6 and appearing-traces classification**: Waterhouse's theorem and the exact
   if-and-only-if characterization of `traceJCount F h2 t ≠ 0` and
   `(agmIsoClasses F h2 t).Nonempty`.

## Source correspondence

* Section 3 (`arXiv:2302.10387`, `Hyper_Jelly_Draft.tex` lines 398–450): Theorems 3.2, 3.4, 3.6,
  Remark 3.3, and repaired Lemma 3.5 (`lem: supersingular`).

## Formalization Notes

See `README.md#formalization-notes` for Lemma 3.5 (`lem: supersingular`).
-/

public section

namespace Papers.arxiv_2302_10387

open TauCeti TauCeti.BurnsideMass TauCeti.EndomorphismOrder
open TauCeti.IdealAction TauCeti.Isogeny TauCeti.IsogenyVolcano TauCeti.SchoofCount
open WeierstrassCurve

/-! ### Part 1: `j`-Invariant Image and Injectivity for `t ≠ 0` -/

/-- `agmJInvariants F h2 t` is the image of `agmIsoClasses F h2 t` under `IsoClass.j`. -/
theorem agmJInvariants_eq_image_j (F : Type*) [Field F] [Finite F] (h2 : (2 : F) ≠ 0) (t : ℤ) :
    agmJInvariants F h2 t = IsoClass.j '' agmIsoClasses F h2 t := by
  ext j
  simp only [mem_agmJInvariants, Set.mem_image, mem_agmIsoClasses]
  constructor
  · rintro ⟨lam, hsq, h0, h1, htr, rfl⟩
    refine ⟨legendreIsoClass h2 h0 h1, ⟨?_, lam, hsq, h0, h1, rfl⟩, ?_⟩
    · rw [legendreIsoClass_frobeniusTrace]; exact htr
    · exact legendreIsoClass_j h2 h0 h1
  · rintro ⟨c, ⟨htr, lam, hsq, h0, h1, rfl⟩, rfl⟩
    refine ⟨lam, hsq, h0, h1, ?_, ?_⟩
    · rw [legendreIsoClass_frobeniusTrace] at htr; exact htr
    · exact (legendreIsoClass_j h2 h0 h1).symm

/-- For nonzero trace `t ≠ 0` over a finite field with `-1` not a square, `IsoClass.j` is
injective on `agmIsoClasses F h2 t`. -/
theorem injOn_j_agmIsoClasses_of_ne_zero {F : Type*} [Field F] [Finite F]
    (h2 : (2 : F) ≠ 0) (hnsq : ¬ IsSquare (-1 : F)) {t : ℤ} (ht0 : t ≠ 0) :
    Set.InjOn IsoClass.j (agmIsoClasses F h2 t) := by
  intro c₁ hc₁ c₂ hc₂ hj
  rcases (mem_agmIsoClasses h2 t).mp hc₁ with ⟨ht₁, lam₁, hsq₁, h0₁, h1₁, rfl⟩
  rcases (mem_agmIsoClasses h2 t).mp hc₂ with ⟨ht₂, lam₂, hsq₂, h0₂, h1₂, rfl⟩
  let E₁ : WeierstrassCurve F := legendreCurve lam₁
  let E₂ : WeierstrassCurve F := legendreCurve lam₂
  have _ : E₁.IsElliptic := isElliptic_legendreCurve h2 h0₁ h1₁
  have _ : E₂.IsElliptic := isElliptic_legendreCurve h2 h0₂ h1₂
  have hj_eq : E₂.j = E₁.j := by
    simpa [E₁, E₂, legendreIsoClass_j] using hj.symm
  have htr₁ : E₁.frobeniusTrace = t := by
    simpa [E₁, legendreIsoClass_frobeniusTrace] using ht₁
  have htr₂ : E₂.frobeniusTrace = t := by
    simpa [E₂, legendreIsoClass_frobeniusTrace] using ht₂
  have hlam₁ : lam₁ ∈ squareParams F := mem_squareParams.mpr ⟨hsq₁, h0₁, h1₁⟩
  have hj0 : E₁.j ≠ 0 := legendreCurve_j_ne_zero_of_squareParam hnsq hlam₁
  have hj1728 : E₁.j ≠ 1728 := by
    intro heq
    by_cases h3 : (3 : F) = 0
    · apply hj0
      rw [heq, show (1728 : F) = (3 : F) * 576 by norm_num, h3, zero_mul]
    · rcases (legendreCurve_j_eq_1728_iff_of_squareParam hnsq h3 hlam₁).mp heq with rfl | rfl
      · have h0 := legendreCurve_two_frobeniusTrace hnsq
        change E₁.frobeniusTrace = 0 at h0
        omega
      · have hsq2 : IsSquare (2 : F) := by
          have hinv := (mem_squareParams.mp (inv_mem_squareParams hlam₁)).1
          simpa only [inv_inv] using hinv
        have h0 := legendreCurve_inv_two_frobeniusTrace hnsq hsq2
        change E₁.frobeniusTrace = 0 at h0
        omega
  have _ : Algebra.IsSeparable F (SeparableClosure F) := IsSepClosure.separable
  rcases E₁.exists_smul_eq_or_exists_smul_eq_quadraticTwist_of_j_eq
      (Ω := SeparableClosure F) hj0 hj1728 E₂ hj_eq with
    ⟨C, hC⟩ | ⟨L, _, C, hC⟩
  · rw [legendreIsoClass_def, legendreIsoClass_def]
    symm
    exact Quotient.sound ⟨C, hC⟩
  · exfalso
    have htr_twist : E₂.frobeniusTrace = (E₁.quadraticTwist L).frobeniusTrace := by
      rw [← hC, variableChange_frobeniusTrace]
    rw [E₁.frobeniusTrace_quadraticTwist L, htr₁, htr₂] at htr_twist
    omega

/-- When `-1` is not a square in `F` and `t ≠ 0`, `M_{\mathbb{F}_q}(t)` equals the number of
`F`-isomorphism classes in `agmIsoClasses F h2 t`. -/
theorem traceJCount_eq_traceIsoClassCount_of_ne_zero {F : Type*} [Field F] [Finite F]
    (h2 : (2 : F) ≠ 0) (hnsq : ¬ IsSquare (-1 : F)) {t : ℤ} (ht0 : t ≠ 0) :
    traceJCount F h2 t = traceIsoClassCount F h2 t := by
  rw [traceJCount_def, traceIsoClassCount_def, agmJInvariants_eq_image_j]
  exact (injOn_j_agmIsoClasses_of_ne_zero h2 hnsq ht0).ncard_image

/-! ### Part 2: Mod-8 Congruence and Hurwitz Class Number Reduction -/

/-- For `q ≡ 3 (mod 4)`, `8 ∣ q + 1 - t`, and `t^2 ≤ 4 * q`, the quotient `(4 * q - t^2) / 4` is a
positive integer congruent to `7 (mod 8)`, with `4 * M = 4 * q - t^2` and `t^2 < 4 * q`. -/
theorem four_mul_sub_sq_div_four_mod_eight {q : ℕ} (hq4 : q % 4 = 3) {t : ℤ}
    (ht_le : t ^ 2 ≤ 4 * (q : ℤ)) (h8 : (8 : ℤ) ∣ (q : ℤ) + 1 - t) :
    let M : ℕ := ((4 * (q : ℤ) - t ^ 2) / 4).toNat
    M % 8 = 7 ∧ 0 < M ∧ 4 * (M : ℤ) = 4 * (q : ℤ) - t ^ 2 ∧ t ^ 2 < 4 * (q : ℤ) := by
  intro M
  set m : ℕ := q / 4
  have hqm : q = 4 * m + 3 := by omega
  obtain ⟨k, hk⟩ := h8
  set s : ℤ := (m : ℤ) + 1 - 2 * k
  have ht_eq : t = 4 * s := by
    dsimp only [s]
    linarith
  have hdiff : 4 * (q : ℤ) - t ^ 2 = 4 * (4 * (m : ℤ) + 3 - 4 * s ^ 2) := by
    rw [hqm, ht_eq]
    push_cast
    ring
  have hM_int : (M : ℤ) = 4 * (m : ℤ) + 3 - 4 * s ^ 2 := by
    dsimp only [M]
    rw [hdiff, mul_comm 4 _, Int.mul_ediv_cancel _ (by norm_num)]
    have hnonneg : 0 ≤ 4 * (m : ℤ) + 3 - 4 * s ^ 2 := by linarith
    exact Int.toNat_of_nonneg hnonneg
  have hM_mod8 : (M : ℤ) % 8 = 7 := by
    rcases Int.emod_two_eq_zero_or_one (m : ℤ) with hm2 | hm2
    · set u : ℤ := (m : ℤ) / 2
      have hmu : (m : ℤ) = 2 * u := by omega
      have hs_odd : s = 2 * (u - k) + 1 := by
        dsimp only [s]; rw [hmu]; ring
      set v : ℤ := 2 * (u - k) * ((u - k) + 1)
      have hs2 : 4 * s ^ 2 = 8 * v + 4 := by
        rw [hs_odd]; dsimp only [v]; ring
      have hM_expr : (M : ℤ) = 8 * (u - v) - 1 := by
        rw [hM_int, hmu, hs2]; ring
      rw [hM_expr]
      omega
    · set u : ℤ := (m : ℤ) / 2
      have hmu : (m : ℤ) = 2 * u + 1 := by omega
      have hs_even : s = 2 * (u + 1 - k) := by
        dsimp only [s]; rw [hmu]; ring
      set v : ℤ := 2 * (u + 1 - k) ^ 2
      have hs2 : 4 * s ^ 2 = 8 * v := by
        rw [hs_even]; dsimp only [v]; ring
      have hM_expr : (M : ℤ) = 8 * (u - v) + 7 := by
        rw [hM_int, hmu, hs2]; ring
      rw [hM_expr]
      omega
  have hM8 : M % 8 = 7 := by omega
  have hM_pos : 0 < M := by omega
  refine ⟨hM8, hM_pos, ?_, ?_⟩
  · rw [hM_int, ← hdiff]
  · linarith

private lemma odd_sq_mod_eight {g : ℕ} (hg : g % 2 = 1) : g ^ 2 % 8 = 1 := by
  have hmod : g % 8 = 1 ∨ g % 8 = 3 ∨ g % 8 = 5 ∨ g % 8 = 7 := by omega
  rw [Nat.pow_mod]
  rcases hmod with h | h | h | h <;> rw [h]

/-- When `M ≡ 7 (mod 8)`, every primitive quadratic factor `M / g^2` (`g^2 ∣ M`) is also
congruent to `7 (mod 8)` (so never `3` or `4`), and hence `hurwitzClassNumber M` equals the
unweighted cardinality `(TauCeti.reducedForms M).card`. -/
theorem hurwitzClassNumber_eq_card_reducedForms_of_mod_eight {M : ℕ} (hM8 : M % 8 = 7) :
    TauCeti.hurwitzClassNumber M = ((TauCeti.reducedForms M).card : ℚ) := by
  have hM0 : M ≠ 0 := by omega
  rw [TauCeti.hurwitzClassNumber_eq_sum_primHurwitz hM0,
    TauCeti.BinaryQuadraticForm.card_reducedForms hM0, Nat.cast_sum]
  refine Finset.sum_congr rfl fun g hg ↦ ?_
  have hg_dvd : g ^ 2 ∣ M := (Finset.mem_filter.mp hg).2
  have hg_odd : g % 2 = 1 := by
    by_contra heven
    have h2g : 2 ∣ g := by omega
    have h2M : 2 ∣ M := dvd_trans h2g (dvd_trans (dvd_pow_self g two_ne_zero) hg_dvd)
    omega
  have hg2_mod8 : g ^ 2 % 8 = 1 := odd_sq_mod_eight hg_odd
  have hdiv_mod8 : (M / g ^ 2) % 8 = 7 := by
    have hmul := congrArg (· % 8) (Nat.mul_div_cancel' hg_dvd)
    rw [Nat.mul_mod, hg2_mod8, one_mul, Nat.mod_mod_of_dvd _ (by decide), hM8] at hmul
    exact hmul
  have hne3 : M / g ^ 2 ≠ 3 := by omega
  have hne4 : M / g ^ 2 ≠ 4 := by omega
  rw [TauCeti.primHurwitz_eq_two_mul_div, ite_eq_right_iff.mpr (fun h ↦ (hne3 h).elim),
    ite_eq_right_iff.mpr (fun h ↦ (hne4 h).elim)]
  ring

/-! ### Part 3: Theorems 3.2 and 3.4 (Hurwitz Class Number Formula for Ordinary Traces) -/

/-- Unified Hurwitz class-number evaluation for ordinary AGM traces: when `|F| ≡ 3 (mod 4)`,
`(t, p) = 1`, `t^2 ≤ 4 |F|`, and `8 ∣ |F| + 1 - t`, we have
`H((4 |F| - t^2) / 4) = M_{\mathbb{F}_q}(t) > 0`. -/
theorem hurwitz_eq_traceJCount_of_ordinary {F : Type*} [Field F] [Finite F]
    (hq4 : Nat.card F % 4 = 3) (hp : (ringChar F).Prime) {t : ℤ}
    (ht_le : t ^ 2 ≤ 4 * (Nat.card F : ℤ)) (hord : ¬ ((ringChar F : ℕ) : ℤ) ∣ t)
    (h8 : (8 : ℤ) ∣ (Nat.card F : ℤ) + 1 - t) :
    let h2 := two_ne_zero_of_card_mod_four hq4
    TauCeti.hurwitzClassNumber ((4 * (Nat.card F : ℤ) - t ^ 2) / 4).toNat =
        (traceJCount F h2 t : ℚ) ∧
      0 < traceJCount F h2 t := by
  classical
  intro h2
  have ht0 : t ≠ 0 := fun h ↦ hord (h ▸ dvd_zero _)
  have hnsq := not_isSquare_neg_one_of_card_mod_four hq4
  have hJ_iso := traceJCount_eq_traceIsoClassCount_of_ne_zero h2 hnsq ht0
  set M : ℕ := ((4 * (Nat.card F : ℤ) - t ^ 2) / 4).toNat
  obtain ⟨hM8, hM_pos, _, _⟩ := four_mul_sub_sq_div_four_mod_eight hq4 ht_le h8
  have hset_eq : agmIsoClasses F h2 t =
      {c : IsoClass F | c.frobeniusTrace = t ∧ hasFullNTorsion 2 c} := by
    ext c
    have hiff := mem_agmIsoClasses_iff hq4 t c
    dsimp only at hiff
    rw [hiff]
    simp only [Set.mem_ofPred_eq, and_congr_right_iff]
    intro _
    exact ⟨fun ⟨htor, _⟩ ↦ htor, fun htor ↦ ⟨htor, h8⟩⟩
  let _ : Fintype F := Fintype.ofFinite F
  have hq_eq : Nat.card F = Fintype.card F := Nat.card_eq_fintype_card
  have hnq : ((2 : ℕ) : ℤ) ∣ (Fintype.card F : ℤ) - 1 := by
    rw [← hq_eq]
    omega
  have hnt : ((2 : ℕ) : ℤ) ^ 2 ∣ t - ((Fintype.card F : ℤ) + 1) := by
    rw [← hq_eq]
    obtain ⟨k, hk⟩ := h8
    exact ⟨-2 * k, by norm_num; linarith⟩
  have ht_le' : t ^ 2 ≤ 4 * (Fintype.card F : ℤ) := by rwa [← hq_eq]
  have hschoof := schoof_torsionIsoClassCount (F := F) hp (by decide : 1 ≤ 2) ht_le' hord hnq hnt
  have hM_eq' : ((4 * (Fintype.card F : ℤ) - t ^ 2) / ((2 : ℕ) : ℤ) ^ 2).toNat = M := by
    rw [← hq_eq]; norm_num [M]
  rw [hM_eq'] at hschoof
  have hcard_eq : traceJCount F h2 t = (TauCeti.reducedForms M).card := by
    rw [hJ_iso, traceIsoClassCount_def, hset_eq, hschoof]
  have hH_eq : TauCeti.hurwitzClassNumber M = (traceJCount F h2 t : ℚ) := by
    rw [hcard_eq]
    exact hurwitzClassNumber_eq_card_reducedForms_of_mod_eight hM8
  have hH_pos : (0 : ℚ) < TauCeti.hurwitzClassNumber M := by
    rw [TauCeti.hurwitzClassNumber_eq_sum_primHurwitz hM_pos.ne']
    have h1mem : 1 ∈ M.divisors.filter (fun g ↦ g ^ 2 ∣ M) := by
      rw [Finset.mem_filter, Nat.mem_divisors]
      exact ⟨⟨one_dvd M, hM_pos.ne'⟩, by simp⟩
    have h1pos : 0 < TauCeti.primHurwitz (M / 1 ^ 2) := by
      rw [one_pow, Nat.div_one]
      exact TauCeti.primHurwitz_pos hM_pos.ne' (Or.inr (by omega))
    have hnonneg : ∀ g ∈ M.divisors.filter (fun g ↦ g ^ 2 ∣ M),
        0 ≤ TauCeti.primHurwitz (M / g ^ 2) := fun g _ ↦ by
      rw [TauCeti.primHurwitz_eq_two_mul_div]
      split_ifs <;> positivity
    exact lt_of_lt_of_le h1pos (Finset.single_le_sum hnonneg h1mem)
  refine ⟨hH_eq, ?_⟩
  rw [hH_eq] at hH_pos
  exact_mod_cast hH_pos

/-- **Theorem 3.2 (`thm: hurwitz3mod8`)**: when `|F| ≡ 3 (mod 8)`, `(t, p) = 1`, `t^2 ≤ 4 |F|`,
and `8 ∣ |F| + 1 - t`, we have $H((4q - t^2)/4) = M_{\mathbb{F}_q}(t) > 0$. (Holds uniformly
without needing `3 < p`.) -/
theorem thm_hurwitz3mod8 {F : Type*} [Field F] [Finite F]
    (hq8 : Nat.card F % 8 = 3) (hp : (ringChar F).Prime) {t : ℤ}
    (ht_le : t ^ 2 ≤ 4 * (Nat.card F : ℤ)) (hord : ¬ ((ringChar F : ℕ) : ℤ) ∣ t)
    (h8 : (8 : ℤ) ∣ (Nat.card F : ℤ) + 1 - t) :
    let h2 := two_ne_zero_of_card_mod_four (by omega : Nat.card F % 4 = 3)
    TauCeti.hurwitzClassNumber ((4 * (Nat.card F : ℤ) - t ^ 2) / 4).toNat =
        (traceJCount F h2 t : ℚ) ∧
      0 < traceJCount F h2 t :=
  hurwitz_eq_traceJCount_of_ordinary (by omega) hp ht_le hord h8

/-- **Theorem 3.4**: when `|F| ≡ 7 (mod 8)`, `(t, p) = 1`, `t^2 ≤ 4 |F|`, and
`8 ∣ |F| + 1 - t`, we have $H((4q - t^2)/4) = M_{\mathbb{F}_q}(t) > 0$. (Holds uniformly without
needing `3 < p`.) -/
theorem thm_hurwitz7mod8 {F : Type*} [Field F] [Finite F]
    (hq8 : Nat.card F % 8 = 7) (hp : (ringChar F).Prime) {t : ℤ}
    (ht_le : t ^ 2 ≤ 4 * (Nat.card F : ℤ)) (hord : ¬ ((ringChar F : ℕ) : ℤ) ∣ t)
    (h8 : (8 : ℤ) ∣ (Nat.card F : ℤ) + 1 - t) :
    let h2 := two_ne_zero_of_card_mod_four (by omega : Nat.card F % 4 = 3)
    TauCeti.hurwitzClassNumber ((4 * (Nat.card F : ℤ) - t ^ 2) / 4).toNat =
        (traceJCount F h2 t : ℚ) ∧
      0 < traceJCount F h2 t :=
  hurwitz_eq_traceJCount_of_ordinary (by omega) hp ht_le hord h8

/-! ### Part 4: Remark 3.3 (All Appearing Traces for `q ≡ 3 (mod 8)` are Ordinary) -/

private lemma odd_pow_of_mod_four {p r : ℕ} (hq4 : p ^ r % 4 = 3) :
    Odd r ∧ p ≠ 2 := by
  have hr_odd : Odd r := by
    rcases Nat.even_or_odd r with ⟨k, hk⟩ | hr
    · exfalso
      have hsq : p ^ r = (p ^ k) ^ 2 := by rw [hk, ← two_mul, mul_comm, pow_mul]
      have hm : (p ^ k) ^ 2 % 4 = 0 ∨ (p ^ k) ^ 2 % 4 = 1 := by
        have h4 : (p ^ k) % 4 = 0 ∨ (p ^ k) % 4 = 1 ∨ (p ^ k) % 4 = 2 ∨ (p ^ k) % 4 = 3 := by
          omega
        rw [Nat.pow_mod]
        rcases h4 with h | h | h | h <;> rw [h] <;> decide
      omega
    · exact hr
  have hp2 : p ≠ 2 := by
    rintro rfl
    rcases hr_odd with ⟨k, rfl⟩
    rcases k with _ | k
    · norm_num at hq4
    · have h4dvd : 4 ∣ 2 ^ (2 * (k + 1) + 1) := by
        have : 2 * (k + 1) + 1 = 2 + (2 * k + 1) := by omega
        rw [this, pow_add]
        exact dvd_mul_right 4 _
      have hmod4 : 2 ^ (2 * (k + 1) + 1) % 4 = 0 := Nat.mod_eq_zero_of_dvd h4dvd
      rw [hmod4] at hq4
      cases hq4
  exact ⟨hr_odd, hp2⟩

private lemma card_eq_ringChar_pow (F : Type*) [Field F] [Finite F] :
    ∃ r : ℕ, Nat.card F = (ringChar F) ^ r := by
  let _ : Fintype F := Fintype.ofFinite F
  have _ : CharP F (ringChar F) := ringChar.charP F
  obtain ⟨a, -, ha⟩ := FiniteField.card F (ringChar F)
  exact ⟨a, by rw [Nat.card_eq_fintype_card, ha]⟩

private lemma not_dvd_and_ne_zero_of_eight_dvd_mod_three_eight {F : Type*} [Field F] [Finite F]
    (hq8 : Nat.card F % 8 = 3) (hp : (ringChar F).Prime) (W : WeierstrassCurve F) [W.IsElliptic]
    (h8 : (8 : ℤ) ∣ (Nat.card F : ℤ) + 1 - W.frobeniusTrace) :
    ¬ ((ringChar F : ℕ) : ℤ) ∣ W.frobeniusTrace ∧ W.frobeniusTrace ≠ 0 := by
  set p := ringChar F
  have _ : CharP F p := ringChar.charP F
  obtain ⟨r, hq_pow⟩ := card_eq_ringChar_pow F
  have hq4 : p ^ r % 4 = 3 := by rw [← hq_pow]; omega
  obtain ⟨hr_odd, hp2⟩ := odd_pow_of_mod_four hq4
  have ht_mod8 : W.frobeniusTrace % 8 = 4 := by
    obtain ⟨k, hk⟩ := h8
    omega
  have ht0 : W.frobeniusTrace ≠ 0 := by omega
  have hcases := PaperLib.WeierstrassCurve.frobeniusTrace_waterhouse_cases p r W hq_pow
  rcases hcases with hgcd | ⟨heven, _⟩ | ⟨heven, _⟩ | ⟨_, hp23, hpow⟩ | ⟨_, htzero⟩ |
      ⟨heven, _⟩
  · refine ⟨fun hdvd ↦ ?_, ht0⟩
    have hdvd_nat : p ∣ W.frobeniusTrace.natAbs := Int.natCast_dvd.mp hdvd
    have hgcd_dvd : p ∣ Int.gcd W.frobeniusTrace p := Nat.dvd_gcd hdvd_nat dvd_rfl
    rw [hgcd] at hgcd_dvd
    exact hp.ne_one (Nat.dvd_one.mp hgcd_dvd)
  · exact ((Nat.not_even_iff_odd.mpr hr_odd) heven).elim
  · exact ((Nat.not_even_iff_odd.mpr hr_odd) heven).elim
  · exfalso
    have hp3 : p = 3 := hp23.resolve_left hp2
    have heven_t : (2 : ℤ) ∣ W.frobeniusTrace := by omega
    have hp_odd : Odd (p : ℤ) := by rw [hp3]; decide
    have hpow_odd : Odd ((p : ℤ) ^ ((r + 1) / 2)) := hp_odd.pow
    rcases hpow with h | h <;> rw [h] at heven_t
    · exact (Int.not_even_iff_odd.mpr hpow_odd) (even_iff_two_dvd.mpr heven_t)
    · exact (Int.not_even_iff_odd.mpr hpow_odd.neg) (even_iff_two_dvd.mpr heven_t)
  · exact (ht0 htzero).elim
  · exact ((Nat.not_even_iff_odd.mpr hr_odd) heven).elim

/-- **Remark 3.3**: when `|F| ≡ 3 (mod 8)`, every curve in `agmIsoClasses F h2 t` is ordinary
(`¬ (p : ℤ) ∣ t`) and has `t ≠ 0`. (Holds uniformly without needing `3 < p`.) -/
theorem ordinary_of_agmIsoClasses_mod_three_eight {F : Type*} [Field F] [Finite F]
    (hq8 : Nat.card F % 8 = 3) (hp : (ringChar F).Prime) {t : ℤ} {c : IsoClass F}
    (hc : c ∈ agmIsoClasses F (two_ne_zero_of_card_mod_four (by omega : Nat.card F % 4 = 3)) t) :
    ¬ ((ringChar F : ℕ) : ℤ) ∣ t ∧ t ≠ 0 := by
  have hq4 : Nat.card F % 4 = 3 := by omega
  have hiff := mem_agmIsoClasses_iff hq4 t c
  dsimp only at hiff
  rcases hiff.mp hc with ⟨htr, _, h8⟩
  obtain ⟨⟨W, hW⟩, rfl⟩ := Quotient.exists_rep c
  rw [IsoClass.frobeniusTrace_mk] at htr
  subst htr
  exact not_dvd_and_ne_zero_of_eight_dvd_mod_three_eight hq8 hp W h8

/-! ### Part 5: Repaired Lemma 3.5 (`lem: supersingular`) -/

private lemma prime_mod_eight_of_pow_mod_eight {p r : ℕ} (hp : p.Prime)
    (hq8 : p ^ r % 8 = 7) : p % 8 = 7 ∧ Odd r ∧ 5 ≤ p := by
  have hq4 : p ^ r % 4 = 3 := by omega
  obtain ⟨hr_odd, hp2⟩ := odd_pow_of_mod_four hq4
  have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have hp2_mod8 : p ^ 2 % 8 = 1 := odd_sq_mod_eight hp_odd
  have hpow_mod8 : p ^ r % 8 = p % 8 := by
    obtain ⟨k, hk⟩ := hr_odd
    rw [hk, pow_add, pow_one, pow_mul p 2 k, Nat.mul_mod, Nat.pow_mod (p ^ 2) k 8, hp2_mod8,
      one_pow, Nat.mod_eq_of_lt (by decide : 1 < 8), one_mul, Nat.mod_mod]
  have hp8 : p % 8 = 7 := by omega
  have hp5 : 5 ≤ p := by omega
  exact ⟨hp8, hr_odd, hp5⟩

private lemma sq_mul_eq_four_prime_cases {D p d : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hd : 0 < d)
    (heq : d ^ 2 * D = 4 * p) : D = p ∨ D = 4 * p := by
  have hd_not_p : ¬ p ∣ d := by
    intro hpd
    have hp2_dvd : p ^ 2 ∣ d ^ 2 := pow_dvd_pow_of_dvd hpd 2
    have hp2_4p : p ^ 2 ∣ 4 * p := dvd_trans hp2_dvd ⟨D, heq.symm⟩
    have hp_4 : p ∣ 4 := by
      have hp0 : 0 < p := hp.pos
      rw [sq] at hp2_4p
      exact (Nat.mul_dvd_mul_iff_right hp0).mp (by simpa [mul_comm] using hp2_4p)
    have hle : p ≤ 4 := Nat.le_of_dvd (by decide) hp_4
    have hp_odd := hp.eq_two_or_odd.resolve_left hp2
    have h2le := hp.two_le
    interval_cases p <;> omega
  have hcop : Nat.Coprime (d ^ 2) p := (hp.coprime_iff_not_dvd.mpr hd_not_p).symm.pow_left 2
  have hd2_dvd4 : d ^ 2 ∣ 4 := hcop.dvd_of_dvd_mul_right ⟨D, heq.symm⟩
  have hd2_le4 : d ^ 2 ≤ 4 := Nat.le_of_dvd (by decide) hd2_dvd4
  have hd_le2 : d ≤ 2 := by nlinarith
  interval_cases d
  · right; linarith
  · left; linarith

private lemma endDiscr_cases_trace_zero_of_mod_eight {F : Type*} [Field F] [Finite F]
    (hq8 : Nat.card F % 8 = 7) (hp : (ringChar F).Prime) (W : WeierstrassCurve F) [W.IsElliptic]
    (hπ : Hom.ofIsogeny (frobeniusIsogeny W.toAffine) ∉
      Set.range (Int.cast : ℤ → Hom W.toAffine W.toAffine))
    (htr : W.frobeniusTrace = 0) :
    QuadraticEnd.endDiscr W hπ = ringChar F ∨ QuadraticEnd.endDiscr W hπ = 4 * ringChar F := by
  set p := ringChar F
  have _ : CharP F p := ringChar.charP F
  have _ : ExpChar F p := ExpChar.prime hp
  obtain ⟨r, hq_pow⟩ := card_eq_ringChar_pow F
  obtain ⟨_, hr_odd, hp5⟩ := prime_mod_eight_of_pow_mod_eight hp (hq_pow ▸ hq8)
  have hss : W.IsSupersingular p :=
    (WeierstrassCurve.isSupersingular_iff_dvd_frobeniusTrace p W).mpr
      (by rw [htr]; exact dvd_zero _)
  obtain ⟨d', hd', heq⟩ :=
    QuadraticEnd.exists_sq_mul_endDiscr_eq_four_prime_of_isSupersingular_odd
      hπ hp hp5 hr_odd hq_pow hss
  exact sq_mul_eq_four_prime_cases hp (by omega) hd' heq

private lemma hasFullTwoTorsion_iff_endDiscr_eq_prime_of_trace_zero {F : Type*} [Field F]
    [Finite F] (hq8 : Nat.card F % 8 = 7) (hp : (ringChar F).Prime) (W : WeierstrassCurve F)
    [W.IsElliptic] (htr : W.frobeniusTrace = 0)
    (hπ : Hom.ofIsogeny (frobeniusIsogeny W.toAffine) ∉
      Set.range (Int.cast : ℤ → Hom W.toAffine W.toAffine)) :
    hasFullNTorsion 2 (Quotient.mk (isoSetoid F) ⟨W, inferInstance⟩) ↔
      QuadraticEnd.endDiscr W hπ = ringChar F := by
  classical
  set p := ringChar F
  have _ : CharP F p := ringChar.charP F
  obtain ⟨r, hq_pow⟩ := card_eq_ringChar_pow F
  obtain ⟨_, hr_odd, _⟩ := prime_mod_eight_of_pow_mod_eight hp (hq_pow ▸ hq8)
  have h2F : ((2 : ℕ) : F) ≠ 0 := by
    simpa using two_ne_zero_of_card_mod_four (by omega : Nat.card F % 4 = 3)
  rw [hasFullNTorsion_mk_iff,
    hasFullNTorsion_iff_exists_nsmul_eq_one_sub_frobenius W h2F]
  set α : QuadraticEnd.FractionField hπ := (1 - QuadraticEnd.frobenius hπ) / 2
  have hhom_iff :
      (∃ f : Hom W.toAffine W.toAffine,
          2 • f = 1 - Hom.ofIsogeny (frobeniusIsogeny W.toAffine)) ↔
        α ∈ (QuadraticEnd.order hπ).toSubalgebra := by
    constructor
    · rintro ⟨f, hf⟩
      rw [QuadraticEnd.mem_order_iff_exists_hom]
      refine ⟨f, ?_⟩
      have hmap := congrArg (QuadraticEnd.toFractionField hπ) hf
      rw [map_nsmul, map_sub, map_one, ← QuadraticEnd.frobenius_def, nsmul_eq_mul,
        Nat.cast_ofNat] at hmap
      have h2K : (2 : QuadraticEnd.FractionField hπ) ≠ 0 := by norm_num
      exact (eq_div_iff_mul_eq h2K).mpr (by rw [mul_comm]; exact hmap)
    · intro hα
      obtain ⟨f, hf⟩ := (QuadraticEnd.mem_order_iff_exists_hom hπ).mp hα
      refine ⟨f, QuadraticEnd.toFractionField_injective hπ ?_⟩
      rw [map_nsmul, nsmul_eq_mul, Nat.cast_ofNat, hf, map_sub, map_one,
        ← QuadraticEnd.frobenius_def]
      have h2K : (2 : QuadraticEnd.FractionField hπ) ≠ 0 := by norm_num
      have hα_def : α = (1 - QuadraticEnd.frobenius hπ) / 2 := rfl
      rw [hα_def]
      field_simp [h2K]
  rw [hhom_iff]
  set c : ℤ := (((Nat.card F + 1) / 4 : ℕ) : ℤ)
  have hc4 : 4 * c = (Nat.card F : ℤ) + 1 := by
    have hnat : 4 * ((Nat.card F + 1) / 4) = Nat.card F + 1 := by omega
    dsimp only [c]
    exact_mod_cast hnat
  have hdisc : (1 : ℤ) ^ 2 < 4 * c := by omega
  have hα_eq : α ^ 2 - (1 : ℤ) * α + (c : ℤ) = 0 := by
    have hπ_sq := QuadraticEnd.frobenius_sq_sub_trace_mul_add_card hπ
    rw [htr, Int.cast_zero, zero_mul, sub_zero] at hπ_sq
    have h4K : (4 : QuadraticEnd.FractionField hπ) ≠ 0 := by norm_num
    have hc4K : (4 : QuadraticEnd.FractionField hπ) * (c : QuadraticEnd.FractionField hπ) =
        (Nat.card F : QuadraticEnd.FractionField hπ) + 1 := by
      exact_mod_cast hc4
    apply mul_left_cancel₀ h4K
    rw [mul_zero]
    have hid : (4 : QuadraticEnd.FractionField hπ) * (α ^ 2 - (1 : ℤ) * α + (c : ℤ)) =
        (QuadraticEnd.frobenius hπ ^ 2 + Nat.card F) +
          (4 * (c : QuadraticEnd.FractionField hπ) - (Nat.card F + 1)) := by
      dsimp only [α]
      push_cast
      ring
    rw [hid, hπ_sq, hc4K, sub_self, add_zero]
  rw [QuadraticEnd.mem_order_iff_exists_sq_mul_endDiscr hπ hα_eq hdisc]
  have h4c_sub : (4 * c - (1 : ℤ) ^ 2).toNat = Nat.card F := by omega
  rw [h4c_sub]
  constructor
  · rintro ⟨d, _, hd⟩
    rcases endDiscr_cases_trace_zero_of_mod_eight hq8 hp W hπ htr with h | h
    · exact h
    · exfalso
      rw [h] at hd
      have h4dvd : 4 ∣ Nat.card F := ⟨d ^ 2 * p, by linarith⟩
      have hmod4 : Nat.card F % 4 = 0 := Nat.mod_eq_zero_of_dvd h4dvd
      omega
  · intro hD
    obtain ⟨k, hk⟩ := hr_odd
    refine ⟨p ^ k, pow_pos hp.pos k, ?_⟩
    rw [hD, hq_pow, hk, ← pow_mul, mul_comm k 2, ← pow_succ]

private lemma card_reducedForms_four_mul_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    (TauCeti.reducedForms (4 * p)).card =
      (TauCeti.primitiveReducedForms (4 * p)).card + (TauCeti.primitiveReducedForms p).card := by
  have h4p : 4 * p ≠ 0 := by have := hp.pos; omega
  rw [TauCeti.BinaryQuadraticForm.card_reducedForms h4p]
  have hfilt : (4 * p).divisors.filter (fun g ↦ g ^ 2 ∣ 4 * p) = {1, 2} := by
    ext g
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hg_dvd, _⟩, hg2⟩
      have hgpos : 0 < g := Nat.pos_of_dvd_of_pos hg_dvd (Nat.pos_of_ne_zero h4p)
      obtain ⟨D, hD⟩ := hg2
      have hD_cases := sq_mul_eq_four_prime_cases hp hp2 hgpos hD.symm
      rcases hD_cases with rfl | rfl
      · have hg2_4 : g ^ 2 = 4 := mul_right_cancel₀ hp.ne_zero (by linarith)
        have : g = 2 := Nat.pow_left_injective two_ne_zero (by simpa using hg2_4)
        exact Or.inr this
      · have hg2_1 : g ^ 2 = 1 := mul_right_cancel₀ h4p (by linarith)
        have : g = 1 := Nat.pow_left_injective two_ne_zero (by simpa using hg2_1)
        exact Or.inl this
    · rintro (rfl | rfl)
      · exact ⟨⟨one_dvd _, h4p⟩, one_dvd _⟩
      · exact ⟨⟨(dvd_mul_right 2 p).trans ⟨2, by ring⟩, h4p⟩, ⟨p, by ring⟩⟩
  rw [hfilt, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
  have h1 : 4 * p / 1 ^ 2 = 4 * p := by norm_num
  have h2 : 4 * p / 2 ^ 2 = p := by norm_num
  rw [h1, h2]

/-- **Lemma 3.5 (`lem: supersingular`), repaired**: when `|F| ≡ 7 (mod 8)` and `p = ringChar F`
is prime, the number of supersingular AGM isomorphism classes of trace `0` equals `h(-p)`, and
the number of distinct `j`-invariants of trace `0` satisfies `2 * M_{\mathbb{F}_q}(0) =
h(-p) + 1`. -/
theorem lemma_3_5_repaired {F : Type*} [Field F] [Finite F]
    (hq8 : Nat.card F % 8 = 7) (hp : (ringChar F).Prime) :
    let h2 := two_ne_zero_of_card_mod_four (by omega : Nat.card F % 4 = 3)
    traceIsoClassCount F h2 0 = quadClassNumber (ringChar F) ∧
      2 * traceJCount F h2 0 = quadClassNumber (ringChar F) + 1 := by
  classical
  intro h2
  set p := ringChar F
  have _ : CharP F p := ringChar.charP F
  have hq4 : Nat.card F % 4 = 3 := by omega
  have hnsq := not_isSquare_neg_one_of_card_mod_four hq4
  obtain ⟨r, hq_pow⟩ := card_eq_ringChar_pow F
  obtain ⟨_, hr_odd, hp5⟩ := prime_mod_eight_of_pow_mod_eight hp (hq_pow ▸ hq8)
  have h3F : (3 : F) ≠ 0 := by
    intro h30
    have hd : p ∣ 3 := (CharP.cast_eq_zero_iff F p 3).mp (by norm_cast)
    have hle : p ≤ 3 := Nat.le_of_dvd (by decide) hd
    omega
  have hnsq_card : ¬ IsSquare (Nat.card F) := by
    rintro ⟨m, hm⟩
    have hm4 : (m * m) % 4 = 0 ∨ (m * m) % 4 = 1 := by
      have h4 : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
      rw [Nat.mul_mod]
      rcases h4 with h | h | h | h <;> rw [h] <;> decide
    omega
  have htor_eq_p : ∀ c : IsoClass F, c.frobeniusTrace = 0 →
      (hasFullNTorsion 2 c ↔ isoClassEndDiscr c = p) := by
    intro c htr
    obtain ⟨⟨W, hW⟩, rfl⟩ := Quotient.exists_rep c
    have hW_tr : W.frobeniusTrace = 0 := by simpa [IsoClass.frobeniusTrace_mk] using htr
    have hπ := frobenius_notMem_intCast_of_not_isSquare (W := W) hnsq_card
    rw [isoClassEndDiscr_mk ⟨W, hW⟩ hπ]
    exact hasFullTwoTorsion_iff_endDiscr_eq_prime_of_trace_zero hq8 hp W hW_tr hπ
  have heq_agm_fiber : agmIsoClasses F h2 0 = curveFiber F 0 p := by
    ext c
    have hiff := mem_agmIsoClasses_iff hq4 0 c
    dsimp only at hiff
    rw [hiff, mem_curveFiber]
    have h8 : (8 : ℤ) ∣ (Nat.card F : ℤ) + 1 - 0 := by omega
    constructor
    · rintro ⟨htr, htor, _⟩
      exact ⟨htr, (htor_eq_p c htr).mp htor⟩
    · rintro ⟨htr, hD⟩
      exact ⟨htr, (htor_eq_p c htr).mpr hD, h8⟩
  have heq_zero_union :
      {c : IsoClass F | c.frobeniusTrace = 0} = curveFiber F 0 p ∪ curveFiber F 0 (4 * p) := by
    ext c
    simp only [Set.mem_ofPred_eq, Set.mem_union, mem_curveFiber]
    constructor
    · intro htr
      obtain ⟨⟨W, hW⟩, rfl⟩ := Quotient.exists_rep c
      have hW_tr : W.frobeniusTrace = 0 := by simpa [IsoClass.frobeniusTrace_mk] using htr
      have hπ := frobenius_notMem_intCast_of_not_isSquare (W := W) hnsq_card
      rw [isoClassEndDiscr_mk ⟨W, hW⟩ hπ]
      rcases endDiscr_cases_trace_zero_of_mod_eight hq8 hp W hπ hW_tr with h | h
      · exact Or.inl ⟨htr, h⟩
      · exact Or.inr ⟨htr, h⟩
    · rintro (⟨htr, _⟩ | ⟨htr, _⟩) <;> exact htr
  have hdisj : Disjoint (curveFiber F 0 p) (curveFiber F 0 (4 * p)) := by
    rw [Set.disjoint_left]
    intro c hc1 hc2
    have h1 := hc1.2
    have h2' := hc2.2
    have hp0 : 0 < p := hp.pos
    omega
  obtain ⟨h2mem, _, ⟨hj2, htr2⟩, _⟩ := two_and_inv_two_mem_squareParams_of_mod_eight hq8 h3F
  have h2_0 := (mem_squareParams.mp h2mem).2.1
  have h2_1 := (mem_squareParams.mp h2mem).2.2
  have hne_p : (curveFiber F 0 p).Nonempty := by
    rw [← heq_agm_fiber]
    refine ⟨legendreIsoClass h2 h2_0 h2_1, (mem_agmIsoClasses h2 0).mpr ⟨?_, 2, ?_, h2_0, h2_1,
      rfl⟩⟩
    · rw [legendreIsoClass_frobeniusTrace]; exact htr2
    · exact (mem_squareParams.mp h2mem).1
  have hne_4p : (curveFiber F 0 (4 * p)).Nonempty := by
    have hdvd : ((2 : ℤ) ^ 2 * (p : ℤ)) ∣ 4 * (Nat.card F : ℤ) - 0 ^ 2 := by
      have hpq : (p : ℤ) ∣ (Nat.card F : ℤ) := by
        rw [hq_pow, Nat.cast_pow]
        exact dvd_pow_self _ hr_odd.pos.ne'
      rcases hpq with ⟨m, hm⟩
      refine ⟨m, ?_⟩
      linarith
    have h := nonempty_curveFiber_mul_sq_of_nonempty hp hp.pos Nat.prime_two (by omega) hdvd hne_p
    simpa only [show (2 : ℕ) ^ 2 * p = 4 * p by ring] using h
  have _ : Finite (IsoClass F) := finite_isoClass F
  let _ : Fintype (IsoClass F) := Fintype.ofFinite (IsoClass F)
  obtain ⟨m₁, hm₁_card, _, hm₁_pos⟩ := exists_orbitCount_of_curveFiber (F := F) hp 0 hp.pos
  obtain ⟨m₂, hm₂_card, _, hm₂_pos⟩ :=
    exists_orbitCount_of_curveFiber (F := F) hp 0 (show 0 < 4 * p by omega)
  have hm₁_ge1 : 1 ≤ m₁ := hm₁_pos.mp hne_p
  have hm₂_ge1 : 1 ≤ m₂ := hm₂_pos.mp hne_4p
  have hpos_p : 0 < (TauCeti.primitiveReducedForms p).card := by
    have hnc : 0 < (curveFiber F 0 p).ncard := (Set.ncard_pos (Set.toFinite _)).mpr hne_p
    rw [hm₁_card] at hnc
    exact Nat.pos_of_mul_pos_left hnc
  have hpos_4p : 0 < (TauCeti.primitiveReducedForms (4 * p)).card := by
    have hnc : 0 < (curveFiber F 0 (4 * p)).ncard := (Set.ncard_pos (Set.toFinite _)).mpr hne_4p
    rw [hm₂_card] at hnc
    exact Nat.pos_of_mul_pos_left hnc
  let _ : Fintype F := Fintype.ofFinite F
  have hq_eq : Nat.card F = Fintype.card F := Nat.card_eq_fintype_card
  have hnsq_fin : ¬ IsSquare (Fintype.card F) := by rwa [← hq_eq]
  have ht0_lt : (0 : ℤ) ^ 2 < 4 * (Fintype.card F : ℤ) := by
    rw [← hq_eq]
    omega
  have hschoof0 := schoof_isoClassCount (F := F) hp ht0_lt (Or.inr ⟨rfl, hnsq_fin⟩)
  rw [ite_eq_left rfl] at hschoof0
  have hsum_ncard :
      {c : IsoClass F | c.frobeniusTrace = 0}.ncard =
        (curveFiber F 0 p).ncard + (curveFiber F 0 (4 * p)).ncard := by
    rw [heq_zero_union, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)]
  rw [hsum_ncard, hm₁_card, hm₂_card, card_reducedForms_four_mul_prime hp (by omega)] at hschoof0
  have hm₁_eq : m₁ = 1 := by nlinarith
  have hIsoCount : traceIsoClassCount F h2 0 = quadClassNumber p := by
    rw [traceIsoClassCount_def, heq_agm_fiber, hm₁_card, hm₁_eq, one_mul, quadClassNumber_def]
  -- Double count `S = {lam ∈ squareParams F | (legendreCurve lam).frobeniusTrace = 0}`
  let S : Set F := {lam : F | ∃ h : lam ∈ squareParams F,
    let _ := isElliptic_legendreCurve h2 (mem_squareParams.mp h).2.1 (mem_squareParams.mp h).2.2
    (legendreCurve lam).frobeniusTrace = 0}
  let Sfin : Finset F := Finset.univ.filter (fun lam ↦ lam ∈ S)
  let Cfin : Finset (IsoClass F) := Finset.univ.filter (fun c ↦ c ∈ agmIsoClasses F h2 0)
  let fibC : IsoClass F → Finset F := fun c ↦
    Sfin.filter (fun lam ↦ ∃ h : lam ∈ squareParams F,
      legendreIsoClass h2 (mem_squareParams.mp h).2.1 (mem_squareParams.mp h).2.2 = c)
  have hS_biUnion_C : Sfin = Cfin.biUnion fibC := by
    ext lam
    simp only [Sfin, Cfin, fibC, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
      true_and, S, Set.mem_ofPred_eq, mem_agmIsoClasses]
    constructor
    · rintro ⟨hlam, htr⟩
      have hlam' := mem_squareParams.mp hlam
      refine ⟨legendreIsoClass h2 hlam'.2.1 hlam'.2.2,
        ⟨?_, lam, hlam'.1, hlam'.2.1, hlam'.2.2, rfl⟩, ⟨hlam, htr⟩, hlam, rfl⟩
      rw [legendreIsoClass_frobeniusTrace]; exact htr
    · rintro ⟨_, _, ⟨hlam, htr⟩, _⟩
      exact ⟨hlam, htr⟩
  have hdisj_C : (Cfin : Set (IsoClass F)).PairwiseDisjoint fibC := by
    intro c₁ _ c₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro lam h₁ h₂
    simp only [fibC, Finset.mem_filter] at h₁ h₂
    rcases h₁.2 with ⟨hlam₁, rfl⟩
    rcases h₂.2 with ⟨hlam₂, hc₂⟩
    exact hne hc₂
  have hfibC_card : ∀ c ∈ Cfin, (fibC c).card = 2 := by
    intro c hc
    simp only [Cfin, Finset.mem_filter, Finset.mem_univ, true_and, mem_agmIsoClasses] at hc
    rcases hc with ⟨hc_tr, lam₀, hsq₀, h0₀, h1₀, rfl⟩
    have hlam₀ : lam₀ ∈ squareParams F := mem_squareParams.mpr ⟨hsq₀, h0₀, h1₀⟩
    have hset_fib : (fibC (legendreIsoClass h2 h0₀ h1₀) : Set F) =
        {lam' : F | ∃ h' : lam' ∈ squareParams F,
          legendreIsoClass h2 (mem_squareParams.mp h').2.1 (mem_squareParams.mp h').2.2 =
            legendreIsoClass h2 h0₀ h1₀} := by
      ext lam'
      simp only [Finset.mem_coe, fibC, Sfin, Finset.mem_filter, Finset.mem_univ, true_and,
        Set.mem_ofPred_eq, S]
      constructor
      · rintro ⟨_, h', heq⟩
        exact ⟨h', heq⟩
      · rintro ⟨h', heq⟩
        refine ⟨⟨h', ?_⟩, h', heq⟩
        have htr_eq := congrArg IsoClass.frobeniusTrace heq
        rw [legendreIsoClass_frobeniusTrace, legendreIsoClass_frobeniusTrace] at htr_eq
        rw [htr_eq, ← legendreIsoClass_frobeniusTrace h2 h0₀ h1₀]
        exact hc_tr
    rw [← Set.ncard_coe_finset, hset_fib]
    exact (card_squareParams_isoClass_eq_two hnsq h3F hlam₀).2
  have hS_way1 : Sfin.card = 2 * traceIsoClassCount F h2 0 := by
    rw [hS_biUnion_C, Finset.card_biUnion hdisj_C, Finset.sum_congr rfl hfibC_card,
      Finset.sum_const, smul_eq_mul, mul_comm]
    congr 1
    rw [traceIsoClassCount_def, ← Set.ncard_coe_finset]
    congr 1; ext c; simp [Cfin]
  let Jfin : Finset F := Finset.univ.filter (fun j ↦ j ∈ agmJInvariants F h2 0)
  let fibJ : F → Finset F := fun j ↦ Finset.univ.filter (fun lam ↦ lam ∈ agmLambdas F h2 0 j)
  have hS_biUnion_J : Sfin = Jfin.biUnion fibJ := by
    ext lam
    simp only [Sfin, Jfin, fibJ, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
      true_and, S, Set.mem_ofPred_eq, mem_agmJInvariants, mem_agmLambdas]
    constructor
    · rintro ⟨hlam, htr⟩
      have hlam' := mem_squareParams.mp hlam
      let _ := isElliptic_legendreCurve h2 hlam'.2.1 hlam'.2.2
      exact ⟨(legendreCurve lam).j, ⟨lam, hlam'.1, hlam'.2.1, hlam'.2.2, htr, rfl⟩,
        hlam'.1, hlam'.2.1, hlam'.2.2, htr, rfl⟩
    · rintro ⟨_, _, hsq, h0, h1, htr, _⟩
      exact ⟨mem_squareParams.mpr ⟨hsq, h0, h1⟩, htr⟩
  have hdisj_J : (Jfin : Set F).PairwiseDisjoint fibJ := by
    intro j₁ _ j₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro lam h₁ h₂
    simp only [fibJ, Finset.mem_filter, Finset.mem_univ, true_and, mem_agmLambdas] at h₁ h₂
    rcases h₁ with ⟨_, h0₁, h1₁, _, hj₁⟩
    rcases h₂ with ⟨_, h0₂, h1₂, _, hj₂⟩
    exact hne (hj₁.symm.trans hj₂)
  have h1728_mem : (1728 : F) ∈ Jfin := by
    simp only [Jfin, Finset.mem_filter, Finset.mem_univ, true_and, mem_agmJInvariants]
    exact ⟨2, (mem_squareParams.mp h2mem).1, h2_0, h2_1, htr2, hj2⟩
  have hfibJ_card_eq_lambda : ∀ j : F, (fibJ j).card = lambdaCount F h2 0 j := by
    intro j
    rw [lambdaCount_def, ← Set.ncard_coe_finset]
    congr 1; ext lam; simp [fibJ]
  have hfibJ_ne : ∀ j ∈ Jfin, lambdaCount F h2 0 j ≠ 0 := by
    intro j hj
    simp only [Jfin, Finset.mem_filter, Finset.mem_univ, true_and, mem_agmJInvariants] at hj
    rcases hj with ⟨lam, hsq, h0, h1, htr, rfl⟩
    rw [lambdaCount_def]
    apply Nat.ne_of_gt
    rw [Set.ncard_pos]
    exact ⟨lam, (mem_agmLambdas h2 0 _).mpr ⟨hsq, h0, h1, htr, rfl⟩⟩
  have hfibJ_1728 : (fibJ 1728).card = 2 := by
    rw [hfibJ_card_eq_lambda]
    exact lambdaCount_eq_two_of_ne_zero_or_1728 hq4 h3F (hfibJ_ne 1728 h1728_mem) (Or.inr rfl)
  have hfibJ_other : ∀ j ∈ Jfin.erase 1728, (fibJ j).card = 4 := by
    intro j hj
    rw [Finset.mem_erase] at hj
    rw [hfibJ_card_eq_lambda]
    exact lambdaCount_zero_eq_four_of_ne_1728 hq4 h3F (hfibJ_ne j hj.2) hj.1
  have hS_way2 : Sfin.card = 2 + 4 * (traceJCount F h2 0 - 1) := by
    rw [hS_biUnion_J, Finset.card_biUnion hdisj_J, ← Finset.add_sum_erase _ _ h1728_mem,
      hfibJ_1728, Finset.sum_congr rfl hfibJ_other, Finset.sum_const, smul_eq_mul,
      Finset.card_erase_of_mem h1728_mem, mul_comm]
    have hJ_card : Jfin.card = traceJCount F h2 0 := by
      rw [traceJCount_def, ← Set.ncard_coe_finset]
      congr 1; ext j; simp [Jfin]
    rw [hJ_card]
  have hJ_pos : 1 ≤ traceJCount F h2 0 := by
    have h1 : 1 ≤ Jfin.card := Finset.card_pos.mpr ⟨1728, h1728_mem⟩
    have hJ_card : Jfin.card = traceJCount F h2 0 := by
      rw [traceJCount_def, ← Set.ncard_coe_finset]
      congr 1; ext j; simp [Jfin]
    omega
  refine ⟨hIsoCount, ?_⟩
  omega

/-- Prime specialization (`q = p`) of repaired Lemma 3.5: when `|F| = ringChar F ≡ 7 (mod 8)`,
`traceIsoClassCount F h2 0 = quadClassNumber q` and `2 * M_{\mathbb{F}_q}(0) = h(-q) + 1`. -/
theorem lemma_3_5_repaired_prime {F : Type*} [Field F] [Finite F]
    (hq8 : Nat.card F % 8 = 7) (hp : (ringChar F).Prime) (hprime : Nat.card F = ringChar F) :
    let h2 := two_ne_zero_of_card_mod_four (by omega : Nat.card F % 4 = 3)
    traceIsoClassCount F h2 0 = quadClassNumber (Nat.card F) ∧
      2 * traceJCount F h2 0 = quadClassNumber (Nat.card F) + 1 := by
  have h := lemma_3_5_repaired hq8 hp
  simpa only [hprime] using h

/-! ### Part 6: Theorem 3.6 (Waterhouse Classification) and Appearing Traces -/

/-- **Theorem 3.6 (Waterhouse, Theorem 4.1)**: exact characterization of the integers `t : ℤ`
that occur as the Frobenius trace `W.frobeniusTrace` of an elliptic curve `W / F` over a finite
field of characteristic `p` and cardinality `p^a`. -/
theorem waterhouse_trace_classification {F : Type*} [Field F] [Finite F] (p a : ℕ) [CharP F p]
    (hq : Nat.card F = p ^ a) (t : ℤ) :
    (∃ (W : WeierstrassCurve F) (_ : W.IsElliptic), W.frobeniusTrace = t) ↔
      t ^ 2 ≤ 4 * (p : ℤ) ^ a ∧
        (Int.gcd t p = 1 ∨
          (Even a ∧ (t = 2 * (p : ℤ) ^ (a / 2) ∨ t = -(2 * (p : ℤ) ^ (a / 2)))) ∨
          (Even a ∧ p % 3 ≠ 1 ∧ (t = (p : ℤ) ^ (a / 2) ∨ t = -((p : ℤ) ^ (a / 2)))) ∨
          (Odd a ∧ (p = 2 ∨ p = 3) ∧
            (t = (p : ℤ) ^ ((a + 1) / 2) ∨ t = -((p : ℤ) ^ ((a + 1) / 2)))) ∨
          (Odd a ∧ t = 0) ∨
          (Even a ∧ p % 4 ≠ 1 ∧ t = 0)) :=
  WeierstrassCurve.frobeniusTrace_waterhouse_iff p a hq t

/-- **Appearing traces classification (isomorphism classes)**: over a finite field `F` with
`|F| ≡ 3 (mod 4)` and `p = ringChar F` prime, `agmIsoClasses F h2 t` is nonempty iff
`t^2 ≤ 4 |F|`, `8 ∣ |F| + 1 - t`, and either `(t, p) = 1` or `t = 0`. -/
theorem agmIsoClasses_nonempty_iff {F : Type*} [Field F] [Finite F]
    (hq4 : Nat.card F % 4 = 3) (hp : (ringChar F).Prime) (t : ℤ) :
    let h2 := two_ne_zero_of_card_mod_four hq4
    (agmIsoClasses F h2 t).Nonempty ↔
      t ^ 2 ≤ 4 * (Nat.card F : ℤ) ∧ (8 : ℤ) ∣ (Nat.card F : ℤ) + 1 - t ∧
        (¬ ((ringChar F : ℕ) : ℤ) ∣ t ∨ t = 0) := by
  classical
  intro h2
  set p := ringChar F
  have _ : CharP F p := ringChar.charP F
  have h8_cases : Nat.card F % 8 = 3 ∨ Nat.card F % 8 = 7 := by omega
  constructor
  · rintro ⟨c, hc⟩
    have hiff := mem_agmIsoClasses_iff hq4 t c
    dsimp only at hiff
    rcases hiff.mp hc with ⟨htr, _, h8⟩
    obtain ⟨⟨W, hW⟩, rfl⟩ := Quotient.exists_rep c
    rw [IsoClass.frobeniusTrace_mk] at htr
    have hHasse : t ^ 2 ≤ 4 * (Nat.card F : ℤ) := by
      rw [← htr]
      exact W.frobeniusTrace_sq_le_four_mul_card
    refine ⟨hHasse, h8, ?_⟩
    rcases h8_cases with hq8 | hq8
    · left
      exact (ordinary_of_agmIsoClasses_mod_three_eight hq8 hp hc).1
    · obtain ⟨r, hq_pow⟩ := card_eq_ringChar_pow F
      obtain ⟨_, hr_odd, hp5⟩ := prime_mod_eight_of_pow_mod_eight hp (hq_pow ▸ hq8)
      have hcases := PaperLib.WeierstrassCurve.frobeniusTrace_waterhouse_cases p r W hq_pow
      rw [htr] at hcases
      rcases hcases with hgcd | ⟨heven, _⟩ | ⟨heven, _⟩ | ⟨_, hp23, _⟩ | ⟨_, rfl⟩ |
          ⟨heven, _⟩
      · left
        intro hdvd
        have hgcd_dvd : p ∣ Int.gcd t p := Nat.dvd_gcd (Int.natCast_dvd.mp hdvd) dvd_rfl
        rw [hgcd] at hgcd_dvd
        exact hp.ne_one (Nat.dvd_one.mp hgcd_dvd)
      · exact ((Nat.not_even_iff_odd.mpr hr_odd) heven).elim
      · exact ((Nat.not_even_iff_odd.mpr hr_odd) heven).elim
      · exfalso; omega
      · exact Or.inr rfl
      · exact ((Nat.not_even_iff_odd.mpr hr_odd) heven).elim
  · rintro ⟨ht_le, h8, hord | rfl⟩
    · have hpos := (hurwitz_eq_traceJCount_of_ordinary hq4 hp ht_le hord h8).2
      rw [traceJCount_def, agmJInvariants_eq_image_j] at hpos
      have _ : Finite (IsoClass F) := finite_isoClass F
      obtain ⟨j, hj⟩ := (Set.ncard_pos (Set.toFinite _)).mp hpos
      obtain ⟨c, hc, _⟩ := (Set.mem_image _ _ _).mp hj
      exact ⟨c, hc⟩
    · have hq8 : Nat.card F % 8 = 7 := by omega
      have h35 := (lemma_3_5_repaired hq8 hp).2
      have hpos : 0 < traceJCount F h2 0 := by omega
      rw [traceJCount_def, agmJInvariants_eq_image_j] at hpos
      have _ : Finite (IsoClass F) := finite_isoClass F
      obtain ⟨j, hj⟩ := (Set.ncard_pos (Set.toFinite _)).mp hpos
      obtain ⟨c, hc, _⟩ := (Set.mem_image _ _ _).mp hj
      exact ⟨c, hc⟩

/-- **Appearing traces classification (`M_{\mathbb{F}_q}(t) ≠ 0`)**: over a finite field `F` with
`|F| ≡ 3 (mod 4)` and `p = ringChar F` prime, `M_{\mathbb{F}_q}(t) ≠ 0` if and only if
`t^2 ≤ 4 |F|`, `8 ∣ |F| + 1 - t`, and either `(t, p) = 1` or `t = 0`. (Holds uniformly without
needing `3 < p`.) -/
theorem traceJCount_pos_iff {F : Type*} [Field F] [Finite F]
    (hq4 : Nat.card F % 4 = 3) (hp : (ringChar F).Prime) (t : ℤ) :
    let h2 := two_ne_zero_of_card_mod_four hq4
    traceJCount F h2 t ≠ 0 ↔
      t ^ 2 ≤ 4 * (Nat.card F : ℤ) ∧ (8 : ℤ) ∣ (Nat.card F : ℤ) + 1 - t ∧
        (¬ ((ringChar F : ℕ) : ℤ) ∣ t ∨ t = 0) := by
  intro h2
  have _ : Finite (IsoClass F) := finite_isoClass F
  rw [traceJCount_def, agmJInvariants_eq_image_j, ← Nat.pos_iff_ne_zero,
    Set.ncard_pos (Set.toFinite _), Set.image_nonempty]
  exact agmIsoClasses_nonempty_iff hq4 hp t

/-- Specialized appearing-traces classification when `|F| ≡ 3 (mod 8)`: `M_{\mathbb{F}_q}(t) ≠ 0`
if and only if `t^2 ≤ 4 |F|`, `8 ∣ |F| + 1 - t`, and `¬ (p : ℤ) ∣ t` (every appearing trace is
ordinary). -/
theorem traceJCount_pos_iff_of_mod_three_eight {F : Type*} [Field F] [Finite F]
    (hq8 : Nat.card F % 8 = 3) (hp : (ringChar F).Prime) (t : ℤ) :
    let h2 := two_ne_zero_of_card_mod_four (by omega : Nat.card F % 4 = 3)
    traceJCount F h2 t ≠ 0 ↔
      t ^ 2 ≤ 4 * (Nat.card F : ℤ) ∧ (8 : ℤ) ∣ (Nat.card F : ℤ) + 1 - t ∧
        ¬ ((ringChar F : ℕ) : ℤ) ∣ t := by
  intro h2
  have hq4 : Nat.card F % 4 = 3 := by omega
  have hiff := traceJCount_pos_iff hq4 hp t
  dsimp only at hiff
  rw [hiff]
  constructor
  · rintro ⟨ht_le, h8, hord | rfl⟩
    · exact ⟨ht_le, h8, hord⟩
    · exfalso; omega
  · rintro ⟨ht_le, h8, hord⟩
    exact ⟨ht_le, h8, Or.inl hord⟩

end Papers.arxiv_2302_10387
