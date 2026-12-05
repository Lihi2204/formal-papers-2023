module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Y. Wang, "Prime Hasse principles via
   Diophantine second moments", arXiv:2304.08674, https://arxiv.org/abs/2304.08674, DOI:
   https://doi.org/10.56994/JAMR.003.001.001. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_08674.Defs

import PaperLib.AlgebraicGeometry.LangWeilHypersurface.DiagonalWeil
import TauCeti.Algebra.BigOperators.Finset.Range
import TauCeti.Data.ZMod.Count

/-!
# Prime-Power Bounds and Dirichlet Convolution Identities for Mollified Singular Series

Prime-power bounds, vanishing theorems, Dirichlet convolution identities, and powerful-part support
bounds for truncated singular series and their approximate-inverse mollifier in Section 3.1
(`main.tex`, lines 1198--1466 and 1561--1580) of Victor Y. Wang, *Prime Hasse principles via
Diophantine second moments* (`arXiv:2304.08674v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2304_08674.cubefullPart_prime_pow`,
  `Papers.arxiv_2304_08674.abs_normedLocalExpSum_le_mul_cubefullPart`,
  `Papers.arxiv_2304_08674.exists_pos_abs_normedLocalExpSum_le`.
- `Papers.arxiv_2304_08674.localExpSum_prime_pow_eq_card_sub`,
  `Papers.arxiv_2304_08674.localExpSum_prime_eq_card_sub`,
  `Papers.arxiv_2304_08674.abs_normedLocalExpSum_prime_le_of_not_dvd`,
  `Papers.arxiv_2304_08674.abs_normedLocalExpSum_prime_le_of_dvd_of_ne_three`,
  `Papers.arxiv_2304_08674.abs_normedLocalExpSum_prime_le_of_dvd`,
  `Papers.arxiv_2304_08674.abs_normedLocalExpSum_prime_lt_of_ge_seven`.
- `Papers.arxiv_2304_08674.localExpSum_prime_pow_eq_zero`,
  `Papers.arxiv_2304_08674.normedLocalExpSum_prime_pow_eq_zero`.
- `Papers.arxiv_2304_08674.truncatedSingularSeries_mul_mollifierSum`,
  `Papers.arxiv_2304_08674.mollifiedCoeff_mul_of_coprime`,
  `Papers.arxiv_2304_08674.mollifiedCoeff_prime_pow`,
  `Papers.arxiv_2304_08674.mollifiedCoeff_prime_pow_eq_normed`,
  `Papers.arxiv_2304_08674.factorization_squarefullPart`,
  `Papers.arxiv_2304_08674.factorization_cubefullPart`,
  `Papers.arxiv_2304_08674.squarefullPart_div_cubefullPart_eq_sq`,
  `Papers.arxiv_2304_08674.isSquare_squarefullPart_div_cubefullPart`,
  `Papers.arxiv_2304_08674.abs_mollifiedCoeff_le`,
  `Papers.arxiv_2304_08674.exists_pos_abs_mollifiedCoeff_le`.
- `Papers.arxiv_2304_08674.mem_nearlyCubefullSet_of_localExpSum_ne_zero`.

## Source correspondence

* `arXiv:2304.08674v1` (`main.tex`, lines 1198--1466, 1561--1580):
  - `\label{LEM:T_a-bound-for-nearly-cube-free-n}` (`main.tex:1245`),
    `\label{PROP:mod-p-bounds-on-T_a}` (`main.tex:1280`),
    `\label{EQN:T_a(p)-via-point-counts}` (`main.tex:1296`).
  - `\label{PROP:T_a(p^l)-support-bound}` (`main.tex:1326`),
    `\label{EQN:T_a(p^l)-via-point-counts}` (`main.tex:1338`).
  - `\label{EQN:s_a(K)M_a(K)-expand}` (`main.tex:1393`),
    `\label{EQN:c_a(p^l)-expand}` (`main.tex:1405`),
    `\label{LEM:general-bound-on-c_a(n)}` (`main.tex:1416`),
    `\label{INEQ:technical-multiplicative-form-of-general-bound-on-c_a(n)}` (`main.tex:1423`).
  - `\label{LEM:T_a-support-bound-for-nearly-square-free-a}` (`main.tex:1561`).

## Formalization Notes

None.
-/

public section

open Complex Diophantine Filter Finset Function PaperLib
open scoped Topology

namespace Papers.arxiv_2304_08674

/-! ### 1. Multiplicativity Helpers and Prime-Power Bounds on $T^\natural_a(n)$ -/

private lemma modAddExp_mul_left {c : ℤ} (hc : c ≠ 0) (m x : ℤ) :
    GaussSum.modAddExp (c * m) (c * x) = GaussSum.modAddExp m x := by
  rcases eq_or_ne m 0 with rfl | hm; · simp [GaussSum.modAddExp_zero_left]
  rw [GaussSum.modAddExp_def, GaussSum.modAddExp_def]
  have hc0 : (c : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hc
  have hm0 : (m : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hm
  congr 1; push_cast; field_simp

private lemma sum_range_modAddExp_mul (m : ℕ) [NeZero m] (b : ℤ) :
    ∑ x ∈ range m, GaussSum.modAddExp (m : ℤ) (b * (x : ℤ)) =
      if (m : ℤ) ∣ b then (m : ℂ) else 0 := by
  rw [← ZMod.sum_val_eq_sum_range (fun x ↦ GaussSum.modAddExp (m : ℤ) (b * (x : ℤ)))]
  have hterm : ∀ x : ZMod m, GaussSum.modAddExp (m : ℤ) (b * (x.val : ℤ)) =
      ZMod.stdAddChar (x * (b : ZMod m)) := fun x ↦ by
    rw [GaussSum.modAddExp_natCast_eq_stdAddChar]; congr 1; simp [mul_comm]
  simp_rw [hterm]
  rw [AddChar.sum_mulShift (b : ZMod m) (ZMod.isPrimitive_stdAddChar m), ZMod.card]
  by_cases h0 : (b : ZMod m) = 0
  · simp [h0, (ZMod.intCast_zmod_eq_zero_iff_dvd b m).mp h0]
  · simp [h0, mt (ZMod.intCast_zmod_eq_zero_iff_dvd b m).mpr h0]

private lemma sum_filter_dvd_range {p : ℕ} (hp : 0 < p) (m : ℕ) {M : Type*} [AddCommMonoid M]
    (g : ℕ → M) :
    ∑ u ∈ (range (p * m)).filter (p ∣ ·), g u = ∑ v ∈ range m, g (p * v) := by
  refine (sum_bij (fun v _ ↦ p * v)
    (fun v hv ↦ mem_filter.mpr ⟨mem_range.mpr ((Nat.mul_lt_mul_left hp).mpr (mem_range.mp hv)),
      Nat.dvd_mul_right p v⟩)
    (fun _ _ _ _ heq ↦ Nat.eq_of_mul_eq_mul_left hp heq) ?_ fun _ _ ↦ rfl).symm
  intro u hu; obtain ⟨hult, v, rfl⟩ := mem_filter.mp hu
  exact ⟨v, mem_range.mpr ((Nat.mul_lt_mul_left hp).mp (mem_range.mp hult)), rfl⟩

private lemma stdAddChar_chineseRemainder_symm {m n : ℕ} [NeZero m] [NeZero n] [NeZero (m * n)]
    (hcop : Nat.Coprime m n) (x₁ : ZMod m) (x₂ : ZMod n) :
    ZMod.stdAddChar ((ZMod.chineseRemainder hcop).symm ((n : ZMod m) * x₁, (m : ZMod n) * x₂)) =
      ZMod.stdAddChar x₁ * ZMod.stdAddChar x₂ := by
  set e := ZMod.chineseRemainder hcop
  set k : ℤ := (n : ℤ) * (x₁.val : ℤ) + (m : ℤ) * (x₂.val : ℤ)
  have hk : (k : ZMod (m * n)) = e.symm ((n : ZMod m) * x₁, (m : ZMod n) * x₂) := by
    apply e.injective; rw [RingEquiv.apply_symm_apply]
    ext
    · rw [show (e (k : ZMod (m * n))).1 = (k : ZMod m) by simp [e]]; simp [k]
    · rw [show (e (k : ZMod (m * n))).2 = (k : ZMod n) by simp [e]]; simp [k]
  rw [← hk, ← GaussSum.modAddExp_natCast_eq_stdAddChar (m * n) k, Nat.cast_mul,
    GaussSum.modAddExp_add, show (m : ℤ) * (n : ℤ) = (n : ℤ) * (m : ℤ) by ring,
    modAddExp_mul_left (Int.natCast_ne_zero.mpr (NeZero.ne n)),
    show (n : ℤ) * (m : ℤ) = (m : ℤ) * (n : ℤ) by ring,
    modAddExp_mul_left (Int.natCast_ne_zero.mpr (NeZero.ne m)),
    GaussSum.modAddExp_natCast_eq_stdAddChar, GaussSum.modAddExp_natCast_eq_stdAddChar]
  simp

private lemma localExpSum_mul_of_coprime (a : ℤ) {m n : ℕ} (hcop : Nat.Coprime m n) :
    localExpSum a (m * n) = localExpSum a m * localExpSum a n := by
  rcases eq_or_ne m 0 with rfl | hm; · simp
  rcases eq_or_ne n 0 with rfl | hn; · simp
  let _ : NeZero m := ⟨hm⟩; let _ : NeZero n := ⟨hn⟩; let _ : NeZero (m * n) := ⟨mul_ne_zero hm hn⟩
  apply Complex.ofReal_injective; push_cast
  rw [localExpSum_eq_sum_zmod, localExpSum_eq_sum_zmod, localExpSum_eq_sum_zmod]
  set e := ZMod.chineseRemainder hcop
  let eu : (ZMod m)ˣ × (ZMod n)ˣ ≃ (ZMod (m * n))ˣ :=
    (Equiv.prodCongr (Equiv.mulLeft (ZMod.unitOfCoprime n hcop.symm))
      (Equiv.mulLeft (ZMod.unitOfCoprime m hcop))).trans
      (MulEquiv.prodUnits.symm.trans (Units.mapEquiv e.symm.toMulEquiv)).toEquiv
  let ey : (Fin 3 → ZMod m) × (Fin 3 → ZMod n) ≃ (Fin 3 → ZMod (m * n)) :=
    { toFun := fun p i ↦ e.symm (p.1 i, p.2 i)
      invFun := fun y ↦ (fun i ↦ (e (y i)).1, fun i ↦ (e (y i)).2)
      left_inv := fun p ↦ by ext i <;> simp
      right_inv := fun y ↦ by ext i; exact e.symm_apply_apply (y i) }
  rw [← eu.sum_comp, Fintype.sum_prod_type]
  simp_rw [← ey.sum_comp, Fintype.sum_prod_type]
  have hterm : ∀ (u₁ : (ZMod m)ˣ) (u₂ : (ZMod n)ˣ) (y₁ : Fin 3 → ZMod m) (y₂ : Fin 3 → ZMod n),
      ZMod.stdAddChar (((eu (u₁, u₂) : (ZMod (m * n))ˣ) : ZMod (m * n)) *
        shiftedCubicForm (a : ZMod (m * n)) (ey (y₁, y₂))) =
        ZMod.stdAddChar ((u₁ : ZMod m) * shiftedCubicForm (a : ZMod m) y₁) *
          ZMod.stdAddChar ((u₂ : ZMod n) * shiftedCubicForm (a : ZMod n) y₂) := by
    intro u₁ u₂ y₁ y₂
    have harg : ((eu (u₁, u₂) : (ZMod (m * n))ˣ) : ZMod (m * n)) *
        shiftedCubicForm (a : ZMod (m * n)) (ey (y₁, y₂)) =
        e.symm ((n : ZMod m) * ((u₁ : ZMod m) * shiftedCubicForm (a : ZMod m) y₁),
          (m : ZMod n) * ((u₂ : ZMod n) * shiftedCubicForm (a : ZMod n) y₂)) := by
      apply e.injective; rw [map_mul, RingEquiv.apply_symm_apply]
      have heu : e ((eu (u₁, u₂) : (ZMod (m * n))ˣ) : ZMod (m * n)) =
          ((n : ZMod m) * (u₁ : ZMod m), (m : ZMod n) * (u₂ : ZMod n)) := by
        simp [eu, MulEquiv.prodUnits]
      have hey : e (shiftedCubicForm (a : ZMod (m * n)) (ey (y₁, y₂))) =
          (shiftedCubicForm (a : ZMod m) y₁, shiftedCubicForm (a : ZMod n) y₂) := by
        rw [show (e : ZMod (m * n) → ZMod m × ZMod n) =
          (e : ZMod (m * n) →+* ZMod m × ZMod n) from rfl, map_shiftedCubicForm]
        ext <;> simp [ey, shiftedCubicForm_def, sumThreeCubes_def]
      rw [heu, hey]; ext <;> simp [mul_assoc]
    rw [harg, stdAddChar_chineseRemainder_symm]
  simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul]

private lemma normedLocalExpSum_mul_of_coprime (a : ℤ) {m n : ℕ} (hcop : Nat.Coprime m n) :
    normedLocalExpSum a (m * n) = normedLocalExpSum a m * normedLocalExpSum a n := by
  rw [normedLocalExpSum_def, normedLocalExpSum_def, normedLocalExpSum_def,
    localExpSum_mul_of_coprime a hcop]; push_cast; ring

/-- Evaluation of `cubefullPart` on a prime power $p^l$ ($l \ge 1$). -/
theorem cubefullPart_prime_pow {p : ℕ} (hp : p.Prime) {l : ℕ} (hl : 1 ≤ l) :
    cubefullPart (p ^ l) = if 3 ≤ l then p ^ l else 1 := by
  rw [cubefullPart_def, Nat.primeFactors_prime_pow (Nat.one_le_iff_ne_zero.mp hl) hp,
    Finset.filter_singleton]
  by_cases h3 : 3 ≤ l <;> simp [h3, hp.factorization_self]

private lemma abs_normedLocalExpSum_prime_pow_le (a : ℤ) {p : ℕ} (hp : p.Prime) {l : ℕ}
    (hl : 1 ≤ l) :
    |normedLocalExpSum a (p ^ l)| ≤
      27 * ((cubefullPart (p ^ l) * p ^ l : ℕ) : ℝ) ^ ((1 : ℝ) / 2) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hpl_pos : (0 : ℝ) < (p ^ l : ℕ) := Nat.cast_pos.mpr (pow_pos hp.pos l)
  have hcard : ((Icc 1 (p ^ l)).filter (Nat.Coprime · (p ^ l))).card ≤ p ^ l :=
    (card_filter_le _ _).trans (by simp)
  have hcop_ndvd : ∀ u ∈ (Icc 1 (p ^ l)).filter (Nat.Coprime · (p ^ l)), ¬ (p : ℤ) ∣ (u : ℤ) := by
    intro u hu hdiv
    have hg := Nat.dvd_gcd (Int.natCast_dvd_natCast.mp hdiv)
      (dvd_pow_self p (Nat.one_le_iff_ne_zero.mp hl))
    rw [(mem_filter.mp hu).2.gcd_eq_one] at hg; exact hp.not_dvd_one hg
  have hsum_le : ∀ B : ℝ, 0 ≤ B →
      (∀ u ∈ (Icc 1 (p ^ l)).filter (Nat.Coprime · (p ^ l)),
        ‖GaussSum.cubicExpSum (u : ℤ) (p ^ l)‖ ≤ B) →
      |localExpSum a (p ^ l)| ≤ ((p ^ l : ℕ) : ℝ) * B ^ 3 := fun B _ hB ↦ by
    rw [show |localExpSum a (p ^ l)| = ‖(localExpSum a (p ^ l) : ℂ)‖ from
      (Complex.norm_real _).symm, localExpSum_eq_sum_cubicExpSum]
    refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun _ ↦ B ^ 3) fun u hu ↦ ?_).trans ?_)
    · rw [norm_mul, GaussSum.norm_modAddExp, one_mul, norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hB u hu) 3
    · rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
  rw [normedLocalExpSum_def, abs_mul, abs_of_pos (by positivity), cubefullPart_prime_pow hp hl]
  rcases eq_or_lt_of_le hl with rfl | hl2
  · simp only [show ¬ (3 ≤ 1) by decide, ↓reduceIte, pow_one, one_mul]
    have hle := hsum_le (2 * Real.sqrt (p : ℝ)) (by positivity) fun u hu ↦ by
      simpa using GaussSum.norm_cubicExpSum_prime_le hp (hcop_ndvd u hu)
    rw [pow_one] at hle
    refine (mul_le_mul_of_nonneg_left hle (by positivity)).trans ?_
    rw [← Real.sqrt_eq_rpow]
    have hp0 : (p : ℝ) ≠ 0 := hp_pos.ne'
    have h8 : ((p : ℝ) ^ 2)⁻¹ * ((p : ℝ) * (2 * Real.sqrt (p : ℝ)) ^ 3) =
        8 * Real.sqrt (p : ℝ) := by
      have := Real.sq_sqrt hp_pos.le; field_simp; nlinarith
    linarith [Real.sqrt_nonneg (p : ℝ)]
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hl2) with rfl | hl3
    · simp only [show ¬ (3 ≤ 2) by decide, ↓reduceIte, one_mul]
      have hle := hsum_le (3 * (p : ℝ)) (by positivity) fun u hu ↦
        GaussSum.norm_cubicExpSum_prime_sq_le hp (hcop_ndvd u hu)
      rw [← Real.sqrt_eq_rpow, Nat.cast_pow, Real.sqrt_sq hp_pos.le]
      refine (mul_le_mul_of_nonneg_left hle (by positivity)).trans (le_of_eq ?_)
      push_cast; have hp0 : (p : ℝ) ≠ 0 := hp_pos.ne'; field_simp; ring
    · have h3 : 3 ≤ l := Nat.succ_le_of_lt hl3
      simp only [h3, ↓reduceIte]
      have hle := hsum_le (3 * (p : ℝ) ^ ((2 : ℝ) * (l : ℝ) / 3)) (by positivity) fun u hu ↦
        GaussSum.norm_cubicExpSum_prime_pow_le hp l (hcop_ndvd u hu)
      have hrpow3 : ((p : ℝ) ^ ((2 : ℝ) * (l : ℝ) / 3)) ^ 3 = ((p ^ l : ℕ) : ℝ) ^ 2 := by
        rw [← Real.rpow_mul_natCast hp_pos.le,
          show (2 : ℝ) * (l : ℝ) / 3 * (3 : ℕ) = ((2 * l : ℕ) : ℝ) by push_cast; ring,
          Real.rpow_natCast, pow_mul', Nat.cast_pow]
      rw [← Real.sqrt_eq_rpow, Nat.cast_mul, ← sq, Real.sqrt_sq hpl_pos.le]
      refine (mul_le_mul_of_nonneg_left hle (by positivity)).trans (le_of_eq ?_)
      rw [mul_pow, hrpow3]; have hpl0 : ((p ^ l : ℕ) : ℝ) ≠ 0 := hpl_pos.ne'; field_simp; ring

private lemma multiplicative_prod_primeFactors {R : Type*} [CommMonoid R] (f : ℕ → R)
    (hf1 : f 1 = 1) (hfmul : ∀ {m n : ℕ}, Nat.Coprime m n → f (m * n) = f m * f n) {n : ℕ}
    (hn : n ≠ 0) :
    f n = ∏ p ∈ n.primeFactors, f (p ^ n.factorization p) := by
  rw [Nat.multiplicative_factorization f @hfmul hf1 hn]; rfl

/-- Concrete multiplicative bound $|T^\natural_a(n)| \le 27^{\omega(n)} (\mathrm{cub}(n) n)^{1/2}$
for all $a \in \mathbb{Z}$ and $1 \le n$. -/
theorem abs_normedLocalExpSum_le_mul_cubefullPart (a : ℤ) {n : ℕ} (hn : 1 ≤ n) :
    |normedLocalExpSum a n| ≤
      (27 : ℝ) ^ n.primeFactors.card * ((cubefullPart n * n : ℕ) : ℝ) ^ ((1 : ℝ) / 2) := by
  have hn0 : n ≠ 0 := by omega
  have hmul : ∀ {x y : ℕ}, Nat.Coprime x y →
      |normedLocalExpSum a (x * y)| = |normedLocalExpSum a x| * |normedLocalExpSum a y| :=
    fun hxy ↦ by rw [normedLocalExpSum_mul_of_coprime a hxy, abs_mul]
  rw [multiplicative_prod_primeFactors (fun m ↦ |normedLocalExpSum a m|) (by simp) hmul hn0]
  refine (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun p hp ↦
    abs_normedLocalExpSum_prime_pow_le a (Nat.prime_of_mem_primeFactors hp)
      (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ hp)))
    ).trans (le_of_eq ?_)
  rw [prod_mul_distrib, prod_const]; congr 1
  rw [Real.finsetProd_rpow _ _ (fun _ _ ↦ Nat.cast_nonneg _), ← Nat.cast_prod, prod_mul_distrib,
    ← multiplicative_prod_primeFactors cubefullPart cubefullPart_one cubefullPart_mul hn0]
  have hself : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
    simpa [Nat.prod_factorization_eq_prod_primeFactors] using Nat.prod_factorization_pow_eq_self hn0
  rw [hself]

/-- Multiplicative upper bound $|T^\natural_a(n)| \le C^{\omega(n)} (\mathrm{cub}(n) n)^{1/2}$
with an absolute constant $C > 0$. -/
theorem exists_pos_abs_normedLocalExpSum_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : ℤ) {n : ℕ}, 1 ≤ n →
      |normedLocalExpSum a n| ≤
        C ^ n.primeFactors.card * ((cubefullPart n * n : ℕ) : ℝ) ^ ((1 : ℝ) / 2) :=
  ⟨27, by norm_num, fun a _ hn ↦ abs_normedLocalExpSum_le_mul_cubefullPart a hn⟩

/-! ### 2. Prime-Modulus Weil Bounds and Prime-Power Vanishing -/

private lemma filter_coprime_prime_pow_eq_filter_range {p : ℕ} (hp : p.Prime) {l : ℕ}
    (hl : 1 ≤ l) :
    (Icc 1 (p ^ l)).filter (Nat.Coprime · (p ^ l)) = (range (p ^ l)).filter (¬ p ∣ ·) := by
  ext u; simp only [mem_filter, mem_Icc, mem_range]
  refine ⟨fun ⟨⟨_, hule⟩, hcop⟩ ↦ ?_, fun ⟨hult, hndvd⟩ ↦ ?_⟩
  · have hndvd : ¬ p ∣ u := fun hdiv ↦ hp.not_dvd_one
      (hcop.gcd_eq_one ▸ Nat.dvd_gcd hdiv (dvd_pow_self p (by omega)))
    exact ⟨lt_of_le_of_ne hule fun heq ↦ hndvd (heq ▸ dvd_pow_self p (by omega)), hndvd⟩
  · have hu0 : u ≠ 0 := fun h0 ↦ hndvd (h0 ▸ dvd_zero p)
    exact ⟨⟨by omega, hult.le⟩, (hp.coprime_iff_not_dvd.mpr hndvd).symm.pow_right l⟩

private lemma card_piFinset_dvd_shiftedCubicForm (a : ℤ) (m : ℕ) [NeZero m] :
    ((Fintype.piFinset fun _ : Fin 3 ↦ range m).filter
      (fun y : Fin 3 → ℕ ↦ (m : ℤ) ∣ shiftedCubicForm a (fun i ↦ (y i : ℤ)))).card =
      Nat.card {y : Fin 3 → ZMod m // sumThreeCubes y = (a : ZMod m)} := by
  set S := (Fintype.piFinset fun _ : Fin 3 ↦ range m).filter
    (fun y : Fin 3 → ℕ ↦ (m : ℤ) ∣ shiftedCubicForm a (fun i ↦ (y i : ℤ)))
  rw [← Fintype.card_coe S, ← Nat.card_eq_fintype_card]
  refine Nat.card_congr
    { toFun := fun y ↦ ⟨fun i ↦ (y.1 i : ZMod m), ?_⟩
      invFun := fun z ↦ ⟨fun i ↦ (z.1 i).val, ?_⟩
      left_inv := fun y ↦ Subtype.ext <| funext fun i ↦
        ZMod.val_natCast_of_lt (mem_range.mp ((Fintype.mem_piFinset.mp (mem_filter.mp y.2).1) i))
      right_inv := fun z ↦ Subtype.ext <| funext fun i ↦ ZMod.natCast_zmod_val (z.1 i) }
  · have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mpr (mem_filter.mp y.2).2
    rw [shiftedCubicForm_def, Int.cast_sub] at hz
    exact sub_eq_zero.mp (by simpa [sumThreeCubes_def] using hz)
  · simp only [S, mem_filter, Fintype.mem_piFinset, mem_range]
    refine ⟨fun i ↦ ZMod.val_lt (z.1 i), ?_⟩
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, shiftedCubicForm_def, Int.cast_sub,
      show ((sumThreeCubes fun i ↦ ((z.1 i).val : ℤ) : ℤ) : ZMod m) = sumThreeCubes z.1 by
        simp [sumThreeCubes_def], z.2, sub_self]

/-- Point-count identity $T_a(p^l) = p^l N_a(p^l) - p^{l+2} N_a(p^{l-1})$ for every prime $p$ and
integer $l \ge 1$. -/
theorem localExpSum_prime_pow_eq_card_sub (a : ℤ) {p : ℕ} (hp : p.Prime) {l : ℕ} (hl : 1 ≤ l) :
    localExpSum a (p ^ l) =
      (p : ℝ) ^ l *
        (Nat.card {y : Fin 3 → ZMod (p ^ l) // sumThreeCubes y = (a : ZMod (p ^ l))} : ℝ) -
      (p : ℝ) ^ (l + 2) *
        (Nat.card
          {y : Fin 3 → ZMod (p ^ (l - 1)) // sumThreeCubes y = (a : ZMod (p ^ (l - 1)))} : ℝ) := by
  let _ : NeZero (p ^ l) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let _ : NeZero (p ^ (l - 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  apply Complex.ofReal_injective; push_cast
  rw [coe_localExpSum, filter_coprime_prime_pow_eq_filter_range hp hl]
  set P := Fintype.piFinset fun _ : Fin 3 ↦ range (p ^ l)
  set g : ℕ → ℂ := fun u ↦
    ∑ y ∈ P, GaussSum.modAddExp ((p ^ l : ℕ) : ℤ) ((u : ℤ) * shiftedCubicForm a (fun i ↦ (y i : ℤ)))
  have hpart := sum_filter_add_sum_filter_not (range (p ^ l)) (p ∣ ·) g
  have hfull : ∑ u ∈ range (p ^ l), g u =
      (p : ℂ) ^ l *
        (Nat.card {y : Fin 3 → ZMod (p ^ l) // sumThreeCubes y = (a : ZMod (p ^ l))} : ℂ) := by
    simp only [g]; rw [sum_comm]
    have hy : ∀ y ∈ P,
        (∑ u ∈ range (p ^ l), GaussSum.modAddExp ((p ^ l : ℕ) : ℤ)
            ((u : ℤ) * shiftedCubicForm a (fun i ↦ (y i : ℤ)))) =
          if ((p ^ l : ℕ) : ℤ) ∣ shiftedCubicForm a (fun i ↦ (y i : ℤ))
          then ((p ^ l : ℕ) : ℂ) else 0 := fun y _ ↦ by
      simp_rw [mul_comm (_ : ℤ) (shiftedCubicForm a _)]; exact sum_range_modAddExp_mul (p ^ l) _
    rw [sum_congr rfl hy, ← sum_filter, sum_const, nsmul_eq_mul,
      card_piFinset_dvd_shiftedCubicForm a (p ^ l)]; push_cast; ring
  have hdvd_sum : ∑ u ∈ (range (p ^ l)).filter (p ∣ ·), g u =
      (p : ℂ) ^ (l + 2) *
        (Nat.card
          {y : Fin 3 → ZMod (p ^ (l - 1)) // sumThreeCubes y = (a : ZMod (p ^ (l - 1)))} : ℂ) := by
    set m := p ^ (l - 1)
    have hpow : p ^ l = p * m := by dsimp [m]; conv_lhs => rw [← Nat.sub_add_cancel hl, pow_succ']
    rw [hpow, sum_filter_dvd_range hp.pos m g]; simp only [g]; rw [sum_comm]
    have hp_ne : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.ne_zero
    have hy : ∀ y ∈ P,
        (∑ v ∈ range m, GaussSum.modAddExp ((p ^ l : ℕ) : ℤ)
            (((p * v : ℕ) : ℤ) * shiftedCubicForm a (fun i ↦ (y i : ℤ)))) =
          if (m : ℤ) ∣ shiftedCubicForm a (fun i ↦ (y i : ℤ)) then (m : ℂ) else 0 := fun y _ ↦ by
      have hterm : ∀ v ∈ range m,
          GaussSum.modAddExp ((p ^ l : ℕ) : ℤ)
              (((p * v : ℕ) : ℤ) * shiftedCubicForm a (fun i ↦ (y i : ℤ))) =
            GaussSum.modAddExp (m : ℤ)
              (shiftedCubicForm a (fun i ↦ (y i : ℤ)) * (v : ℤ)) := fun v _ ↦ by
        rw [hpow, show ((p * m : ℕ) : ℤ) = (p : ℤ) * (m : ℤ) by push_cast; rfl,
          show ((p * v : ℕ) : ℤ) * shiftedCubicForm a (fun i ↦ (y i : ℤ)) =
            (p : ℤ) * (shiftedCubicForm a (fun i ↦ (y i : ℤ)) * (v : ℤ)) by push_cast; ring,
          modAddExp_mul_left hp_ne]
      rw [sum_congr rfl hterm]; exact sum_range_modAddExp_mul m _
    rw [sum_congr rfl hy]
    set R := (Fintype.piFinset fun _ : Fin 3 ↦ range m).filter
      (fun r : Fin 3 → ℕ ↦ (m : ℤ) ∣ shiftedCubicForm a (fun i ↦ (r i : ℤ)))
    set Q := Fintype.piFinset fun _ : Fin 3 ↦ range p
    have hcard_lift : (P.filter (fun y : Fin 3 → ℕ ↦
        (m : ℤ) ∣ shiftedCubicForm a (fun i ↦ (y i : ℤ)))).card = p ^ 3 * R.card := by
      rw [show p ^ 3 = Q.card by simp [Q], ← card_product]
      refine (card_bij (fun (qr : (Fin 3 → ℕ) × (Fin 3 → ℕ)) _ i ↦ m * qr.1 i + qr.2 i)
        ?_ ?_ ?_).symm
      · rintro ⟨q, r⟩ hqr
        simp only [mem_product, Q, R, mem_filter, Fintype.mem_piFinset, mem_range] at hqr
        simp only [P, mem_filter, Fintype.mem_piFinset, mem_range]
        refine ⟨fun i ↦ ?_, ?_⟩
        · have hqi := hqr.1 i; have hri := hqr.2.1 i
          calc m * q i + r i < m * (q i + 1) := by ring_nf; omega
            _ ≤ m * p := Nat.mul_le_mul_left m hqi
            _ = p ^ l := by rw [mul_comm, ← hpow]
        · have hmod : shiftedCubicForm a (fun i ↦ ((m * q i + r i : ℕ) : ℤ)) ≡
              shiftedCubicForm a (fun i ↦ (r i : ℤ)) [ZMOD (m : ℤ)] := by
            refine Int.modEq_iff_dvd.mpr ⟨-(∑ i : Fin 3, ((q i : ℤ) ^ 3 * (m : ℤ) ^ 2 +
              3 * (q i : ℤ) ^ 2 * (r i : ℤ) * (m : ℤ) + 3 * (q i : ℤ) * (r i : ℤ) ^ 2)), ?_⟩
            simp only [shiftedCubicForm_def, sumThreeCubes_def, Fin.sum_univ_three]; push_cast; ring
          exact (Int.ModEq.dvd_iff hmod.symm).mp hqr.2.2
      · rintro ⟨q₁, r₁⟩ h₁ ⟨q₂, r₂⟩ h₂ heq
        simp only [mem_product, Q, R, mem_filter, Fintype.mem_piFinset, mem_range] at h₁ h₂
        have hmpos : 0 < m := pow_pos hp.pos _
        ext i
        · have hi := congr_fun heq i; dsimp only at hi ⊢
          rw [← show (m * q₁ i + r₁ i) / m = q₁ i by
              rw [Nat.mul_add_div hmpos, Nat.div_eq_of_lt (h₁.2.1 i), add_zero],
            ← show (m * q₂ i + r₂ i) / m = q₂ i by
              rw [Nat.mul_add_div hmpos, Nat.div_eq_of_lt (h₂.2.1 i), add_zero], hi]
        · have hi := congr_fun heq i; dsimp only at hi ⊢
          rw [← show (m * q₁ i + r₁ i) % m = r₁ i by
              rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (h₁.2.1 i)],
            ← show (m * q₂ i + r₂ i) % m = r₂ i by
              rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (h₂.2.1 i)], hi]
      · intro y hy
        simp only [P, mem_filter, Fintype.mem_piFinset, mem_range] at hy
        refine ⟨(fun i ↦ y i / m, fun i ↦ y i % m), ?_, funext fun i ↦ Nat.div_add_mod (y i) m⟩
        simp only [mem_product, Q, R, mem_filter, Fintype.mem_piFinset, mem_range]
        refine ⟨fun i ↦ Nat.div_lt_of_lt_mul (by rw [mul_comm, ← hpow]; exact hy.1 i),
          fun i ↦ Nat.mod_lt _ (pow_pos hp.pos _), ?_⟩
        have hyi : ∀ i : Fin 3, ((y i % m : ℕ) : ℤ) ≡ (y i : ℤ) [ZMOD (m : ℤ)] := fun i ↦ by
          exact_mod_cast Nat.mod_modEq (y i) m
        have hmod : shiftedCubicForm a (fun i ↦ ((y i % m : ℕ) : ℤ)) ≡
            shiftedCubicForm a (fun i ↦ (y i : ℤ)) [ZMOD (m : ℤ)] := by
          simp only [shiftedCubicForm_def, sumThreeCubes_def]
          exact (((hyi 0).pow 3).add ((hyi 1).pow 3) |>.add ((hyi 2).pow 3)).sub_right a
        exact (Int.ModEq.dvd_iff hmod.symm).mp hy.2
    rw [← sum_filter, sum_const, nsmul_eq_mul, hcard_lift,
      show R.card = _ from card_piFinset_dvd_shiftedCubicForm a m]
    push_cast; rw [show ((m : ℕ) : ℂ) = (p : ℂ) ^ (l - 1) by simp [m],
      show (p : ℂ) ^ (l + 2) = (p : ℂ) ^ 3 * (p : ℂ) ^ (l - 1) by
        rw [← pow_add, show 3 + (l - 1) = l + 2 by omega]]; ring
  rw [hfull, hdvd_sum] at hpart; exact eq_sub_of_add_eq' hpart

/-- Prime-modulus point-count identity $T_a(p) = p N_a(p) - p^3$. -/
theorem localExpSum_prime_eq_card_sub (a : ℤ) {p : ℕ} (hp : p.Prime) :
    localExpSum a p =
      (p : ℝ) * (Nat.card {y : Fin 3 → ZMod p // sumThreeCubes y = (a : ZMod p)} : ℝ) -
        (p : ℝ) ^ 3 := by
  have h1 := localExpSum_prime_pow_eq_card_sub a hp (le_refl 1)
  have hcard1 : Nat.card {y : Fin 3 → ZMod (p ^ (1 - 1)) //
      sumThreeCubes y = (a : ZMod (p ^ (1 - 1)))} = 1 := by
    change Nat.card {y : Fin 3 → ZMod 1 // sumThreeCubes y = (a : ZMod 1)} = 1
    rw [Nat.card_eq_fintype_card]
    have : Unique {y : Fin 3 → ZMod 1 // sumThreeCubes y = (a : ZMod 1)} :=
      ⟨⟨0, Subsingleton.elim _ _⟩, fun _ ↦ Subtype.ext (Subsingleton.elim _ _)⟩
    exact Fintype.card_unique
  rwa [hcard1, pow_one (p : ℝ), pow_one p, show 1 + 2 = 3 from rfl, Nat.cast_one, mul_one] at h1

/-- Smooth ternary cubic Weil bound $|T^\natural_a(p)| \le 6 + 2 p^{-1/2}$ when $p \nmid 3a$. -/
theorem abs_normedLocalExpSum_prime_le_of_not_dvd {a : ℤ} {p : ℕ} (hp : p.Prime)
    (hndvd : ¬ ((p : ℤ) ∣ 3 * a)) :
    |normedLocalExpSum a p| ≤ 6 + 2 * (p : ℝ) ^ (-(1 : ℝ) / 2) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have ha0 : (a : ZMod p) ≠ 0 := fun h0 ↦
    hndvd (dvd_mul_of_dvd_right ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp h0) 3)
  have hweil := GaussSum.abs_card_zmod_cubic_three_eq_const_sub_sq_le hp ha0
  simp_rw [← sumThreeCubes_def] at hweil
  have heq : normedLocalExpSum a p = (p : ℝ)⁻¹ *
      ((Nat.card {y : Fin 3 → ZMod p // sumThreeCubes y = (a : ZMod p)} : ℝ) - (p : ℝ) ^ 2) := by
    rw [normedLocalExpSum_def, localExpSum_prime_eq_card_sub a hp]
    have hp0 : (p : ℝ) ≠ 0 := hp_pos.ne'; field_simp
  rw [heq, abs_mul, abs_of_pos (inv_pos.mpr hp_pos)]
  refine (mul_le_mul_of_nonneg_left hweil (by positivity)).trans (le_of_eq ?_)
  have h1 : (p : ℝ)⁻¹ * (6 * (p : ℝ)) = 6 := by have := hp_pos.ne'; field_simp
  have h2 : (p : ℝ)⁻¹ * Real.sqrt (p : ℝ) = (p : ℝ) ^ (-(1 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg_one (p : ℝ), ← Real.rpow_add hp_pos]; norm_num
  linear_combination h1 + 2 * h2

/-- Sharp diagonal-cone Weil bound $|T^\natural_a(p)| \le 2 (p^{1/2} - p^{-1/2})$ when $p \ne 3$
and $p \mid 3a$. -/
theorem abs_normedLocalExpSum_prime_le_of_dvd_of_ne_three {a : ℤ} {p : ℕ} (hp : p.Prime)
    (hp3 : p ≠ 3) (hdvd : (p : ℤ) ∣ 3 * a) :
    |normedLocalExpSum a p| ≤ 2 * ((p : ℝ) ^ ((1 : ℝ) / 2) - (p : ℝ) ^ (-(1 : ℝ) / 2)) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hp_not_3 : ¬ ((p : ℤ) ∣ 3) := fun h ↦
    hp3 (((Nat.dvd_prime Nat.prime_three).mp (Int.natCast_dvd_natCast.mp h)).resolve_left hp.ne_one)
  have hpa : (p : ℤ) ∣ a := ((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hdvd).resolve_left hp_not_3
  rw [normedLocalExpSum_congr (Int.modEq_zero_iff_dvd.mpr hpa)]
  have hcone := MulChar.abs_card_diagonal_three_const_eq_zero_sub_sq_le
    (F := ZMod p) (c := fun _ ↦ 1) (fun _ ↦ one_ne_zero) (d₀ := 3) (by decide)
  have hcard_eq : Fintype.card {x : Fin 3 → ZMod p //
      MvPolynomial.eval x (MvPolynomial.diagonalPoly (fun _ : Fin 3 ↦ (1 : ZMod p))
        (fun _ ↦ 3)) = 0} =
      Nat.card {y : Fin 3 → ZMod p // sumThreeCubes y = ((0 : ℤ) : ZMod p)} := by
    rw [Nat.card_eq_fintype_card]
    refine Fintype.card_congr (Equiv.subtypeEquivRight fun x ↦ ?_)
    rw [MvPolynomial.eval_diagonalPoly, Fin.sum_univ_three]; simp [sumThreeCubes_def]
  rw [hcard_eq, ZMod.card p] at hcone
  have heq : normedLocalExpSum 0 p = (p : ℝ)⁻¹ *
      ((Nat.card {y : Fin 3 → ZMod p // sumThreeCubes y = ((0 : ℤ) : ZMod p)} : ℝ) -
        (p : ℝ) ^ 2) := by
    rw [normedLocalExpSum_def, localExpSum_prime_eq_card_sub 0 hp]
    have hp0 : (p : ℝ) ≠ 0 := hp_pos.ne'; field_simp
  rw [heq, abs_mul, abs_of_pos (inv_pos.mpr hp_pos)]
  refine (mul_le_mul_of_nonneg_left hcone (by positivity)).trans (le_of_eq ?_)
  have h1 : (p : ℝ)⁻¹ * ((p : ℝ) * Real.sqrt (p : ℝ)) = (p : ℝ) ^ ((1 : ℝ) / 2) := by
    rw [← mul_assoc, inv_mul_cancel₀ hp_pos.ne', one_mul, Real.sqrt_eq_rpow]
  have h2 : (p : ℝ)⁻¹ * Real.sqrt (p : ℝ) = (p : ℝ) ^ (-(1 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg_one (p : ℝ), ← Real.rpow_add hp_pos]; norm_num
  push_cast; linear_combination 2 * h1 - 2 * h2

/-- Singular-fiber prime bound $|T^\natural_a(p)| \le 6 p^{1/2}$ when $p \mid 3a$. -/
theorem abs_normedLocalExpSum_prime_le_of_dvd {a : ℤ} {p : ℕ} (hp : p.Prime)
    (hdvd : (p : ℤ) ∣ 3 * a) :
    |normedLocalExpSum a p| ≤ 6 * (p : ℝ) ^ ((1 : ℝ) / 2) := by
  by_cases hp3 : p = 3
  · subst hp3; refine (abs_normedLocalExpSum_le a 3).trans ?_
    rw [Nat.cast_ofNat, ← Real.sqrt_eq_rpow]
    have : (0 : ℝ) ≤ 6 * Real.sqrt 3 := by positivity
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  · refine (abs_normedLocalExpSum_prime_le_of_dvd_of_ne_three hp hp3 hdvd).trans ?_
    linarith [Real.rpow_nonneg (Nat.cast_nonneg p) ((1 : ℝ) / 2),
      Real.rpow_nonneg (Nat.cast_nonneg p) (-(1 : ℝ) / 2)]

/-- Uniform strict bound $|T^\natural_a(p)| < \frac{99}{100} p$ for all primes $p \ge 7$. -/
theorem abs_normedLocalExpSum_prime_lt_of_ge_seven (a : ℤ) {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) :
    |normedLocalExpSum a p| < (99 / 100 : ℝ) * (p : ℝ) := by
  have hp_real : (7 : ℝ) ≤ p := by exact_mod_cast hp7
  have hp_pos : (0 : ℝ) < p := by linarith
  by_cases hdvd : (p : ℤ) ∣ 3 * a
  · have hle := abs_normedLocalExpSum_prime_le_of_dvd_of_ne_three hp (by omega) hdvd
    rw [← Real.sqrt_eq_rpow] at hle
    nlinarith [Real.sq_sqrt hp_pos.le, Real.sqrt_nonneg (p : ℝ),
      Real.rpow_nonneg hp_pos.le (-(1 : ℝ) / 2)]
  · have hle := abs_normedLocalExpSum_prime_le_of_not_dvd hp hdvd
    rw [show (p : ℝ) ^ (-(1 : ℝ) / 2) = (Real.sqrt (p : ℝ))⁻¹ by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hp_pos.le]; ring_nf] at hle
    have hsqrt7 : (200 / 93 : ℝ) < Real.sqrt (p : ℝ) := lt_of_lt_of_le
      (by have := Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 7)
          nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7)])
      (Real.sqrt_le_sqrt hp_real)
    have hinv_lt : (Real.sqrt (p : ℝ))⁻¹ < (93 / 200 : ℝ) := by
      rw [inv_lt_comm₀ (Real.sqrt_pos.mpr hp_pos) (by norm_num), inv_div]; linarith
    linarith

private lemma sum_coprime_modAddExp_prime_pow_eq_zero {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : 1 ≤ k)
    {b : ℤ} (hb : ¬ ((p : ℤ) ^ (k - 1) ∣ b)) :
    ∑ u ∈ (range (p ^ k)).filter (¬ p ∣ ·),
      GaussSum.modAddExp ((p ^ k : ℕ) : ℤ) (b * (u : ℤ)) = 0 := by
  let _ : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let _ : NeZero (p ^ (k - 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hpart := sum_filter_add_sum_filter_not (range (p ^ k)) (p ∣ ·)
    (fun u ↦ GaussSum.modAddExp ((p ^ k : ℕ) : ℤ) (b * (u : ℤ)))
  have hfull : ∑ u ∈ range (p ^ k), GaussSum.modAddExp ((p ^ k : ℕ) : ℤ) (b * (u : ℤ)) = 0 := by
    rw [sum_range_modAddExp_mul]
    exact ite_eq_right_iff.mpr fun hdvd ↦
      False.elim (hb ((pow_dvd_pow (p : ℤ) (Nat.sub_le k 1)).trans (by simpa using hdvd)))
  have hdvd_sum : ∑ u ∈ (range (p ^ k)).filter (p ∣ ·),
      GaussSum.modAddExp ((p ^ k : ℕ) : ℤ) (b * (u : ℤ)) = 0 := by
    rw [show p ^ k = p * p ^ (k - 1) by conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ'],
      sum_filter_dvd_range hp.pos (p ^ (k - 1))]
    have hterm : ∀ v ∈ range (p ^ (k - 1)),
        GaussSum.modAddExp ((p * p ^ (k - 1) : ℕ) : ℤ) (b * ((p * v : ℕ) : ℤ)) =
          GaussSum.modAddExp ((p ^ (k - 1) : ℕ) : ℤ) (b * (v : ℤ)) := fun v _ ↦ by
      rw [show ((p * p ^ (k - 1) : ℕ) : ℤ) = (p : ℤ) * ((p ^ (k - 1) : ℕ) : ℤ) by push_cast; rfl,
        show b * ((p * v : ℕ) : ℤ) = (p : ℤ) * (b * (v : ℤ)) by push_cast; ring,
        modAddExp_mul_left (Int.natCast_ne_zero.mpr hp.ne_zero)]
    rw [sum_congr rfl hterm, sum_range_modAddExp_mul]
    exact ite_eq_right_iff.mpr fun hdvd ↦ False.elim (hb (by simpa using hdvd))
  rwa [hfull, hdvd_sum, zero_add] at hpart

/-- Prime-power vanishing $T_a(p^l) = 0$ for every prime $p$, $a \in \mathbb{Z}$, and $l \ge 2$
whenever $p^{l-1} \nmid 3a$. -/
theorem localExpSum_prime_pow_eq_zero {p : ℕ} (hp : p.Prime) {a : ℤ} {l : ℕ} (hl : 2 ≤ l)
    (hndvd : ¬ ((p : ℤ) ^ (l - 1) ∣ 3 * a)) :
    localExpSum a (p ^ l) = 0 := by
  induction l using Nat.strong_induction_on generalizing a with
  | ind l ih =>
    apply Complex.ofReal_injective
    rw [Complex.ofReal_zero, localExpSum_eq_sum_cubicExpSum,
      filter_coprime_prime_pow_eq_filter_range hp (by omega)]
    have hu_int : ∀ u ∈ (range (p ^ l)).filter (¬ p ∣ ·), ¬ (p : ℤ) ∣ (u : ℤ) :=
      fun u hu hdiv ↦ (mem_filter.mp hu).2 (Int.natCast_dvd_natCast.mp hdiv)
    rcases eq_or_lt_of_le hl with rfl | hl3
    · have hp3 : p ≠ 3 := fun h3 ↦ hndvd (by subst h3; simp [dvd_mul_right])
      have hna : ¬ ((p : ℤ) ^ (2 - 1) ∣ -a) := fun h ↦
        hndvd (by simpa using dvd_mul_of_dvd_right (dvd_neg.mp h) 3)
      have hterm : ∀ u ∈ (range (p ^ 2)).filter (¬ p ∣ ·),
          GaussSum.modAddExp ((p ^ 2 : ℕ) : ℤ) (-(u : ℤ) * a) *
              GaussSum.cubicExpSum (u : ℤ) (p ^ 2) ^ 3 =
            (p : ℂ) ^ 3 * GaussSum.modAddExp ((p ^ 2 : ℕ) : ℤ) ((-a) * (u : ℤ)) := fun u hu ↦ by
        rw [GaussSum.cubicExpSum_prime_sq_of_ne_three hp hp3 (hu_int u hu),
          show -(u : ℤ) * a = (-a) * (u : ℤ) by ring, mul_comm]
      rw [sum_congr rfl hterm, ← mul_sum,
        sum_coprime_modAddExp_prime_pow_eq_zero hp (by decide) hna, mul_zero]
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hl3) with rfl | hl4
      · have hna : ¬ ((p : ℤ) ^ (3 - 1) ∣ -a) := fun h ↦
          hndvd (dvd_mul_of_dvd_right (dvd_neg.mp h) 3)
        have hterm : ∀ u ∈ (range (p ^ 3)).filter (¬ p ∣ ·),
            GaussSum.modAddExp ((p ^ 3 : ℕ) : ℤ) (-(u : ℤ) * a) *
                GaussSum.cubicExpSum (u : ℤ) (p ^ 3) ^ 3 =
              (p : ℂ) ^ 6 * GaussSum.modAddExp ((p ^ 3 : ℕ) : ℤ) ((-a) * (u : ℤ)) := fun u hu ↦ by
          rw [GaussSum.cubicExpSum_prime_pow_recurrence hp (le_refl 3) (hu_int u hu),
            Nat.sub_self, pow_zero, GaussSum.cubicExpSum_one, mul_one,
            show -(u : ℤ) * a = (-a) * (u : ℤ) by ring]; ring
        rw [sum_congr rfl hterm, ← mul_sum,
          sum_coprime_modAddExp_prime_pow_eq_zero hp (by decide) hna, mul_zero]
      · set m := l - 3; have hm1 : 1 ≤ m := by omega
        have hl_eq : l = m + 3 := by omega
        have hrec : ∀ u ∈ (range (p ^ l)).filter (¬ p ∣ ·),
            GaussSum.modAddExp ((p ^ l : ℕ) : ℤ) (-(u : ℤ) * a) *
                GaussSum.cubicExpSum (u : ℤ) (p ^ l) ^ 3 =
              (p : ℂ) ^ 6 * (GaussSum.modAddExp ((p ^ l : ℕ) : ℤ) (-(u : ℤ) * a) *
                GaussSum.cubicExpSum (u : ℤ) (p ^ m) ^ 3) := fun u hu ↦ by
          rw [GaussSum.cubicExpSum_prime_pow_recurrence hp (by omega) (hu_int u hu)]; ring
        rw [sum_congr rfl hrec, ← mul_sum, sum_filter,
          show p ^ l = p ^ m * p ^ 3 by rw [hl_eq, pow_add],
          Finset.sum_range_mul_eq_sum_sum, sum_comm]
        have hpm_ne : ((p ^ m : ℕ) : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero _ hp.ne_zero)
        let _ : NeZero (p ^ 3) := ⟨pow_ne_zero _ hp.ne_zero⟩
        have hinner : ∀ u₀ ∈ range (p ^ m),
            (∑ w ∈ range (p ^ 3), if ¬ p ∣ p ^ m * w + u₀ then
                GaussSum.modAddExp ((p ^ m * p ^ 3 : ℕ) : ℤ) (-((p ^ m * w + u₀ : ℕ) : ℤ) * a) *
                  GaussSum.cubicExpSum ((p ^ m * w + u₀ : ℕ) : ℤ) (p ^ m) ^ 3 else 0) =
              if ¬ p ∣ u₀ then GaussSum.modAddExp ((p ^ l : ℕ) : ℤ) (-(u₀ : ℤ) * a) *
                GaussSum.cubicExpSum (u₀ : ℤ) (p ^ m) ^ 3 *
                  (if ((p ^ 3 : ℕ) : ℤ) ∣ -a then ((p ^ 3 : ℕ) : ℂ) else 0) else 0 := fun u₀ _ ↦ by
          have hdvd_iff : ∀ w : ℕ, p ∣ p ^ m * w + u₀ ↔ p ∣ u₀ := fun w ↦ Nat.dvd_add_right
            ((dvd_pow_self p (Nat.one_le_iff_ne_zero.mp hm1)).trans (Nat.dvd_mul_right _ _))
          simp_rw [hdvd_iff]
          by_cases hpu₀ : p ∣ u₀; · simp [hpu₀]
          simp only [hpu₀, not_false_eq_true, ↓reduceIte]
          have hw : ∀ w ∈ range (p ^ 3),
              GaussSum.modAddExp ((p ^ m * p ^ 3 : ℕ) : ℤ) (-((p ^ m * w + u₀ : ℕ) : ℤ) * a) *
                GaussSum.cubicExpSum ((p ^ m * w + u₀ : ℕ) : ℤ) (p ^ m) ^ 3 =
              (GaussSum.modAddExp ((p ^ l : ℕ) : ℤ) (-(u₀ : ℤ) * a) *
                GaussSum.cubicExpSum (u₀ : ℤ) (p ^ m) ^ 3) *
                  GaussSum.modAddExp ((p ^ 3 : ℕ) : ℤ) ((-a) * (w : ℤ)) := fun w _ ↦ by
            have hcub : GaussSum.cubicExpSum ((p ^ m * w + u₀ : ℕ) : ℤ) (p ^ m) =
                GaussSum.cubicExpSum (u₀ : ℤ) (p ^ m) :=
              GaussSum.cubicExpSum_congr (Int.modEq_iff_dvd.mpr ⟨-(w : ℤ), by push_cast; ring⟩)
            have hexp : GaussSum.modAddExp ((p ^ m * p ^ 3 : ℕ) : ℤ)
                  (-((p ^ m * w + u₀ : ℕ) : ℤ) * a) =
                GaussSum.modAddExp ((p ^ l : ℕ) : ℤ) (-(u₀ : ℤ) * a) *
                  GaussSum.modAddExp ((p ^ 3 : ℕ) : ℤ) ((-a) * (w : ℤ)) := by
              rw [show -((p ^ m * w + u₀ : ℕ) : ℤ) * a =
                  -(u₀ : ℤ) * a + ((p ^ m : ℕ) : ℤ) * ((-a) * (w : ℤ)) by push_cast; ring,
                GaussSum.modAddExp_add,
                show ((p ^ m * p ^ 3 : ℕ) : ℤ) = ((p ^ m : ℕ) : ℤ) * ((p ^ 3 : ℕ) : ℤ) by
                  push_cast; rfl,
                modAddExp_mul_left hpm_ne,
                show ((p ^ m : ℕ) : ℤ) * ((p ^ 3 : ℕ) : ℤ) = ((p ^ l : ℕ) : ℤ) by
                  rw [hl_eq, pow_add]; push_cast; rfl]
            rw [hcub, hexp]; ring
          rw [sum_congr rfl hw, ← mul_sum, sum_range_modAddExp_mul (p ^ 3) (-a)]
        rw [sum_congr rfl hinner]
        by_cases hp3a : ((p ^ 3 : ℕ) : ℤ) ∣ -a
        · obtain ⟨a', ha'⟩ := dvd_neg.mp hp3a
          have hm2 : 2 ≤ m := by
            by_contra! hm_lt; apply hndvd
            rw [hl_eq, show m = 1 by omega, show 1 + 3 - 1 = 3 from rfl, ha']
            exact ⟨3 * a', by push_cast; ring⟩
          have hndvd' : ¬ ((p : ℤ) ^ (m - 1) ∣ 3 * a') := by
            rintro ⟨q, hq⟩; refine hndvd ⟨q, ?_⟩
            rw [show l - 1 = 3 + (m - 1) by omega, pow_add, ha']
            push_cast at ha' ⊢; linear_combination (p : ℤ) ^ 3 * hq
          have hp3_ne : ((p ^ 3 : ℕ) : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero _ hp.ne_zero)
          simp_rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hp3a), ← sum_filter]
          have hterm' : ∀ u₀ ∈ (range (p ^ m)).filter (¬ p ∣ ·),
              GaussSum.modAddExp ((p ^ l : ℕ) : ℤ) (-(u₀ : ℤ) * a) *
                  GaussSum.cubicExpSum (u₀ : ℤ) (p ^ m) ^ 3 * ((p ^ 3 : ℕ) : ℂ) =
                ((p ^ 3 : ℕ) : ℂ) * (GaussSum.modAddExp ((p ^ m : ℕ) : ℤ) (-(u₀ : ℤ) * a') *
                  GaussSum.cubicExpSum (u₀ : ℤ) (p ^ m) ^ 3) := fun u₀ _ ↦ by
            rw [ha', show ((p ^ l : ℕ) : ℤ) = ((p ^ 3 : ℕ) : ℤ) * ((p ^ m : ℕ) : ℤ) by
                rw [hl_eq, pow_add]; push_cast; ring,
              show -(u₀ : ℤ) * (((p ^ 3 : ℕ) : ℤ) * a') =
                ((p ^ 3 : ℕ) : ℤ) * (-(u₀ : ℤ) * a') by ring,
              modAddExp_mul_left hp3_ne]; ring
          rw [sum_congr rfl hterm', ← mul_sum,
            ← filter_coprime_prime_pow_eq_filter_range hp (by omega),
            ← localExpSum_eq_sum_cubicExpSum, ih m (by omega) hm2 hndvd', Complex.ofReal_zero,
            mul_zero, mul_zero]
        · simp_rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hp3a h), mul_zero, ite_self,
            sum_const_zero, mul_zero]

/-- Normalized prime-power vanishing $T^\natural_a(p^l) = 0$ for $l \ge 2$ when
$p^{l-1} \nmid 3a$. -/
theorem normedLocalExpSum_prime_pow_eq_zero {p : ℕ} (hp : p.Prime) {a : ℤ} {l : ℕ} (hl : 2 ≤ l)
    (hndvd : ¬ ((p : ℤ) ^ (l - 1) ∣ 3 * a)) :
    normedLocalExpSum a (p ^ l) = 0 := by
  rw [normedLocalExpSum_def, localExpSum_prime_pow_eq_zero hp hl hndvd, mul_zero]

/-! ### 3. Mollified Singular Series Expansion, Multiplicative Bound, and Support -/

/-- Expansion of $s_a(K) M_a(K)$ into $\sum_{1 \le n \le K} c_a(n)$ plus the hyperbolic tail
$n_1 n_2 > K$. -/
theorem truncatedSingularSeries_mul_mollifierSum (a : ℤ) (K : ℕ) :
    truncatedSingularSeries a K * mollifierSum a K =
      (∑ n ∈ Icc 1 K, mollifiedCoeff a n) +
        ∑ p ∈ ((Icc 1 K) ×ˢ ((Icc 1 K).filter (Nat.Coprime · 30))).filter
            (fun p ↦ K < p.1 * p.2),
          (((p.1 : ℝ) ^ 3)⁻¹ * localExpSum a p.1) *
            ((ArithmeticFunction.moebius p.2 : ℝ) * ((p.2 : ℝ) ^ 3)⁻¹ * localExpSum a p.2) := by
  rw [truncatedSingularSeries_def, mollifierSum_def, sum_mul_sum, ← sum_product']
  set S := (Icc 1 K) ×ˢ ((Icc 1 K).filter (Nat.Coprime · 30))
  set g : ℕ × ℕ → ℝ := fun p ↦ (((p.1 : ℝ) ^ 3)⁻¹ * localExpSum a p.1) *
    ((ArithmeticFunction.moebius p.2 : ℝ) * ((p.2 : ℝ) ^ 3)⁻¹ * localExpSum a p.2)
  rw [← sum_filter_add_sum_filter_not S (fun p ↦ p.1 * p.2 ≤ K)]
  congr 1
  · rw [← sum_fiberwise_of_maps_to (t := Icc 1 K) (g := fun p ↦ p.1 * p.2)]
    · refine sum_congr rfl fun n hn ↦ ?_
      have hn1 := (mem_Icc.mp hn).1; have hnK := (mem_Icc.mp hn).2
      have hfib : (S.filter (fun p ↦ p.1 * p.2 ≤ K)).filter (fun p ↦ p.1 * p.2 = n) =
          (Nat.divisorsAntidiagonal n).filter (fun p ↦ Nat.Coprime p.2 30) := by
        ext ⟨d₁, d₂⟩
        simp only [S, mem_filter, mem_product, mem_Icc, Nat.mem_divisorsAntidiagonal]
        refine ⟨fun ⟨⟨⟨_, _, hcop⟩, _⟩, hmul⟩ ↦ ⟨⟨hmul, by omega⟩, hcop⟩,
          fun ⟨⟨hmul, _⟩, hcop⟩ ↦ ?_⟩
        have hd₁0 : 1 ≤ d₁ := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ by simp [h0] at hmul; omega
        have hd₂0 : 1 ≤ d₂ := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ by simp [h0] at hmul; omega
        exact ⟨⟨⟨⟨hd₁0, (Nat.le_mul_of_pos_right d₁ hd₂0).trans (hmul.le.trans hnK)⟩,
          ⟨hd₂0, (Nat.le_mul_of_pos_left d₂ hd₁0).trans (hmul.le.trans hnK)⟩, hcop⟩,
          hmul.le.trans hnK⟩, hmul⟩
      rw [hfib, mollifiedCoeff_def, mul_sum]
      refine sum_congr rfl fun ⟨d₁, d₂⟩ hd ↦ ?_
      have hmul : d₁ * d₂ = n := (Nat.mem_divisorsAntidiagonal.mp (mem_filter.mp hd).1).1
      dsimp only [g]; rw [← hmul]; push_cast; ring
    · intro ⟨d₁, d₂⟩ hp
      simp only [S, mem_filter, mem_product, mem_Icc] at hp ⊢
      exact ⟨Nat.mul_pos hp.1.1.1 hp.1.2.1.1, hp.2⟩
  · congr 1; ext p; simp [not_le]

private noncomputable def singularTermArith (a : ℤ) : ArithmeticFunction ℝ :=
  ⟨fun n ↦ if n = 0 then 0 else ((n : ℝ) ^ 3)⁻¹ * localExpSum a n, by simp⟩

private noncomputable def mollifierTermArith (a : ℤ) : ArithmeticFunction ℝ :=
  ⟨fun n ↦ if n = 0 then 0 else if Nat.Coprime n 30 then
    (ArithmeticFunction.moebius n : ℝ) * ((n : ℝ) ^ 3)⁻¹ * localExpSum a n else 0, by simp⟩

/-- Multiplicativity $c_a(m n) = c_a(m) c_a(n)$ for coprime moduli $m, n \in \mathbb{N}$. -/
theorem mollifiedCoeff_mul_of_coprime (a : ℤ) {m n : ℕ} (hcop : Nat.Coprime m n) :
    mollifiedCoeff a (m * n) = mollifiedCoeff a m * mollifiedCoeff a n := by
  have heq : ∀ k : ℕ, (singularTermArith a * mollifierTermArith a) k = mollifiedCoeff a k := by
    intro k; rcases eq_or_ne k 0 with rfl | hk; · simp
    rw [ArithmeticFunction.mul_apply, mollifiedCoeff_def, sum_filter, mul_sum]
    refine sum_congr rfl fun ⟨d₁, d₂⟩ hd ↦ ?_
    have hmul := (Nat.mem_divisorsAntidiagonal.mp hd).1
    have hd₁ : d₁ ≠ 0 := fun h ↦ hk (by simpa [h] using hmul.symm)
    have hd₂ : d₂ ≠ 0 := fun h ↦ hk (by simpa [h] using hmul.symm)
    simp only [singularTermArith, mollifierTermArith, ArithmeticFunction.coe_mk, hd₁, hd₂,
      ↓reduceIte]
    split_ifs with hc
    · rw [← hmul]; push_cast; ring
    · simp
  have hf : (singularTermArith a).IsMultiplicative := by
    refine ⟨by simp [singularTermArith], fun {x y} hxy ↦ ?_⟩
    rcases eq_or_ne x 0 with rfl | hx; · simp
    rcases eq_or_ne y 0 with rfl | hy; · simp
    simp only [singularTermArith, ArithmeticFunction.coe_mk, mul_eq_zero, hx, hy, or_self,
      ↓reduceIte, localExpSum_mul_of_coprime a hxy]; push_cast; ring
  have hg : (mollifierTermArith a).IsMultiplicative := by
    refine ⟨by simp [mollifierTermArith], fun {x y} hxy ↦ ?_⟩
    rcases eq_or_ne x 0 with rfl | hx; · simp
    rcases eq_or_ne y 0 with rfl | hy; · simp
    simp only [mollifierTermArith, ArithmeticFunction.coe_mk, mul_eq_zero, hx, hy, or_self,
      ↓reduceIte, Nat.coprime_mul_iff_left]
    by_cases h1 : Nat.Coprime x 30 <;> by_cases h2 : Nat.Coprime y 30
    · rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨h1, h2⟩), ite_eq_left_of_eq_true _ _ (eq_true h1),
        ite_eq_left_of_eq_true _ _ (eq_true h2), ArithmeticFunction.isMultiplicative_moebius.2 hxy,
        Int.cast_mul, localExpSum_mul_of_coprime a hxy]
      push_cast; ring
    · simp [h2]
    · simp [h1]
    · simp [h1]
  rw [← heq, ← heq, ← heq]; exact (hf.mul hg).2 hcop

private lemma prime_coprime_thirty_iff {p : ℕ} (hp : p.Prime) : Nat.Coprime p 30 ↔ 7 ≤ p := by
  rw [hp.coprime_iff_not_dvd]
  refine ⟨fun hnd ↦ ?_, fun h7 hdiv ↦ ?_⟩
  · by_contra! hlt
    have : p = 2 ∨ p = 3 ∨ p = 5 := by have := hp.two_le; interval_cases p <;> simp_all +decide
    rcases this with rfl | rfl | rfl <;> exact hnd (by decide)
  · have := Nat.le_of_dvd (by decide) hdiv; interval_cases p <;> simp_all +decide

/-- Prime-power formula $c_a(p^l) = p^{-3l}[T_a(p^l) - \mathbf{1}_{p \ge 7}\,T_a(p^{l-1}) T_a(p)]$
for $l \ge 1$. -/
theorem mollifiedCoeff_prime_pow (a : ℤ) {p : ℕ} (hp : p.Prime) {l : ℕ} (hl : 1 ≤ l) :
    mollifiedCoeff a (p ^ l) =
      (((p ^ l : ℕ) : ℝ) ^ 3)⁻¹ *
        (localExpSum a (p ^ l) -
          if 7 ≤ p then localExpSum a (p ^ (l - 1)) * localExpSum a p else 0) := by
  rw [mollifiedCoeff_def, sum_filter]; congr 1
  have hsub : {(p ^ l, 1), (p ^ (l - 1), p)} ⊆ Nat.divisorsAntidiagonal (p ^ l) := by
    intro d hd; simp only [mem_insert, mem_singleton] at hd; rw [Nat.mem_divisorsAntidiagonal]
    rcases hd with rfl | rfl
    · exact ⟨mul_one _, pow_ne_zero _ hp.ne_zero⟩
    · exact ⟨by rw [← pow_succ, Nat.sub_add_cancel hl], pow_ne_zero _ hp.ne_zero⟩
  rw [← sum_subset hsub]
  · rw [sum_pair (fun h ↦ hp.ne_one (Prod.mk.inj h).2.symm)]
    simp only [prime_coprime_thirty_iff hp, ArithmeticFunction.moebius_apply_one,
      ArithmeticFunction.moebius_apply_prime hp, Int.cast_one, Int.cast_neg, localExpSum_one,
      mul_one]
    (by_cases h7 : 7 ≤ p <;> simp [h7]); ring
  · rintro ⟨d₁, d₂⟩ hd hnot
    have hmul := (Nat.mem_divisorsAntidiagonal.mp hd).1
    obtain ⟨j, _, rfl⟩ := (Nat.dvd_prime_pow hp).mp ⟨d₁, by rw [mul_comm, hmul]⟩
    have hj2 : 2 ≤ j := by
      by_contra! hjlt; interval_cases j
      · dsimp only at hmul; rw [pow_zero, mul_one] at hmul; subst hmul; exact hnot (by simp)
      · dsimp only at hmul; rw [pow_one] at hmul
        have hd₁ : d₁ = p ^ (l - 1) := Nat.eq_of_mul_eq_mul_right hp.pos
          (by rw [hmul, ← pow_succ, Nat.sub_add_cancel hl])
        subst hd₁; exact hnot (by simp)
    have hnsq : ¬ Squarefree (p ^ j) := by
      rw [Nat.squarefree_pow_iff hp.ne_one (by omega)]; exact fun ⟨_, hj1⟩ ↦ by omega
    simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq]

/-- Normalized prime-power formula
$c_a(p^l) = p^{-l}[T^\natural_a(p^l) - \mathbf{1}_{p \ge 7}\,T^\natural_a(p^{l-1}) T^\natural_a(p)]$
for $l \ge 1$. -/
theorem mollifiedCoeff_prime_pow_eq_normed (a : ℤ) {p : ℕ} (hp : p.Prime) {l : ℕ} (hl : 1 ≤ l) :
    mollifiedCoeff a (p ^ l) =
      ((p : ℝ) ^ l)⁻¹ *
        (normedLocalExpSum a (p ^ l) -
          if 7 ≤ p then normedLocalExpSum a (p ^ (l - 1)) * normedLocalExpSum a p else 0) := by
  rw [mollifiedCoeff_prime_pow a hp hl, normedLocalExpSum_def, normedLocalExpSum_def,
    normedLocalExpSum_def]
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hpow : (p : ℝ) ^ l = (p : ℝ) ^ (l - 1) * (p : ℝ) := by
    conv_lhs => rw [← Nat.sub_add_cancel hl, pow_succ]
  push_cast; by_cases h7 : 7 ≤ p
  · simp only [h7, ↓reduceIte]; rw [hpow]; field_simp
  · simp only [h7, ↓reduceIte, sub_zero]; field_simp

private lemma factorization_prod_prime_pow {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) (e : ℕ → ℕ)
    (p : ℕ) :
    (∏ q ∈ S, q ^ e q).factorization p = if p ∈ S then e p else 0 := by
  rw [Nat.factorization_prod (fun q hq ↦ pow_ne_zero _ (hS q hq).ne_zero), Finsupp.finsetSum_apply]
  have h : ∀ q ∈ S, (q ^ e q).factorization p = if q = p then e q else 0 := fun q hq ↦ by
    rw [(hS q hq).factorization_pow, Finsupp.single_apply]
  rw [sum_congr rfl h, sum_ite_eq']

/-- Prime-adic valuation of the square-full part $\mathrm{sq}(n)$. -/
theorem factorization_squarefullPart (n p : ℕ) :
    (squarefullPart n).factorization p =
      if 2 ≤ n.factorization p then n.factorization p else 0 := by
  rw [squarefullPart_def, factorization_prod_prime_pow
    (fun q hq ↦ Nat.prime_of_mem_primeFactors (mem_of_mem_filter q hq)) n.factorization p]
  simp only [mem_filter, ← Nat.support_factorization, Finsupp.mem_support_iff]
  by_cases hp2 : 2 ≤ n.factorization p <;>
    simp [hp2, show 2 ≤ n.factorization p → n.factorization p ≠ 0 by omega]

/-- Prime-adic valuation of the cube-full part $\mathrm{cub}(n)$. -/
theorem factorization_cubefullPart (n p : ℕ) :
    (cubefullPart n).factorization p =
      if 3 ≤ n.factorization p then n.factorization p else 0 := by
  rw [cubefullPart_def, factorization_prod_prime_pow
    (fun q hq ↦ Nat.prime_of_mem_primeFactors (mem_of_mem_filter q hq)) n.factorization p]
  simp only [mem_filter, ← Nat.support_factorization, Finsupp.mem_support_iff]
  by_cases hp3 : 3 ≤ n.factorization p <;>
    simp [hp3, show 3 ≤ n.factorization p → n.factorization p ≠ 0 by omega]

private lemma le_factorization_nine_mul_squarefullPart {p m : ℕ} (hp : p.Prime) (hm : 2 ≤ m)
    {a : ℤ} (ha : a ≠ 0) (hdvd : (p : ℤ) ^ m ∣ 3 * a) :
    m ≤ (9 * squarefullPart a.natAbs).factorization p := by
  have ha0 : a.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr ha
  have hpm : p ^ m ∣ 3 * a.natAbs := by
    simpa [Int.natAbs_mul, Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr hdvd
  have hle : m ≤ (3 : ℕ).factorization p + a.natAbs.factorization p := by
    have := (hp.pow_dvd_iff_le_factorization (mul_ne_zero (by decide) ha0)).mp hpm
    rwa [Nat.factorization_mul (by decide) ha0, Finsupp.add_apply] at this
  rw [Nat.factorization_mul (by decide) (squarefullPart_pos a.natAbs).ne', Finsupp.add_apply,
    show (9 : ℕ) = 3 ^ 2 by decide, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
    factorization_squarefullPart]
  by_cases h2 : 2 ≤ a.natAbs.factorization p; · simp only [h2, ↓reduceIte]; omega
  simp only [h2, ↓reduceIte, add_zero]
  have hp3 : p = 3 := ((Nat.dvd_prime Nat.prime_three).mp
    ((hp.dvd_iff_one_le_factorization (by decide)).mpr (by omega))).resolve_left hp.ne_one
  subst hp3; rw [Nat.Prime.factorization_self Nat.prime_three] at hle ⊢; omega

/-- Explicit square formula for $\mathrm{sq}(n / \mathrm{cub}(n))$ in terms of exact-square prime
factors of $n$. -/
theorem squarefullPart_div_cubefullPart_eq_sq (n : ℕ) :
    squarefullPart (n / cubefullPart n) =
      (∏ p ∈ n.primeFactors.filter (n.factorization · = 2), p) ^ 2 := by
  set P₂ := n.primeFactors.filter (n.factorization · = 2)
  have hmem : ∀ p ∈ P₂, p.Prime := fun p hp ↦ Nat.prime_of_mem_primeFactors (mem_of_mem_filter p hp)
  have hpos : ∏ p ∈ P₂, p ≠ 0 := prod_ne_zero_iff.mpr fun p hp ↦ (hmem p hp).ne_zero
  refine Nat.eq_of_factorization_eq (squarefullPart_pos _).ne' (pow_ne_zero 2 hpos) fun p ↦ ?_
  rw [factorization_squarefullPart, Nat.factorization_div (cubefullPart_dvd n), Finsupp.tsub_apply,
    factorization_cubefullPart, ← prod_pow, factorization_prod_prime_pow hmem (fun _ ↦ 2) p]
  simp only [P₂, mem_filter, ← Nat.support_factorization, Finsupp.mem_support_iff]
  by_cases hp2 : n.factorization p = 2
  · simp [hp2]
  · simp only [hp2, and_false, ↓reduceIte]
    by_cases h3 : 3 ≤ n.factorization p
    · simp [h3]
    · simp [h3, show ¬ (2 ≤ n.factorization p) by omega]

/-- For every $n \ge 1$, the square-full part $n_2 = \mathrm{sq}(n / \mathrm{cub}(n))$ is a
square. -/
theorem isSquare_squarefullPart_div_cubefullPart {n : ℕ} (_hn : 1 ≤ n) :
    IsSquare (squarefullPart (n / cubefullPart n)) := by
  rw [squarefullPart_div_cubefullPart_eq_sq n]; exact ⟨_, sq _⟩

private lemma gcd_prod_primes {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (B : ℕ) :
    Nat.gcd (∏ p ∈ S, p) B = ∏ p ∈ S, Nat.gcd p B := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert p s hps ih =>
    have hp := hS p (mem_insert_self p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq ↦ hS q (mem_insert_of_mem hq)
    set M := ∏ q ∈ s, q
    have hcop : Nat.Coprime p M := Nat.Coprime.prod_right fun q hq ↦
      (Nat.coprime_primes hp (hs q hq)).mpr fun heq ↦ hps (heq ▸ hq)
    rw [prod_insert hps, prod_insert hps, ← ih hs]
    refine Nat.dvd_antisymm ?_ ?_
    · set g := Nat.gcd (p * M) B
      by_cases hpg : p ∣ g
      · have hpB : p ∣ B := dvd_trans hpg (Nat.gcd_dvd_right _ _)
        have hdivM : g / p ∣ M := Nat.dvd_of_mul_dvd_mul_left hp.pos
          (by rw [Nat.mul_div_cancel' hpg]; exact Nat.gcd_dvd_left _ _)
        have hdivB : g / p ∣ B := dvd_trans (Nat.div_dvd_of_dvd hpg) (Nat.gcd_dvd_right _ _)
        rw [← Nat.mul_div_cancel' hpg, Nat.gcd_eq_left hpB]
        exact mul_dvd_mul_left p (Nat.dvd_gcd hdivM hdivB)
      · have hgM : g ∣ M := (hp.coprime_iff_not_dvd.mpr hpg).symm.dvd_of_dvd_mul_left
          (Nat.gcd_dvd_left _ _)
        exact dvd_mul_of_dvd_right (Nat.dvd_gcd hgM (Nat.gcd_dvd_right _ _)) _
    · have hcop' : Nat.Coprime (Nat.gcd p B) (Nat.gcd M B) :=
        (hcop.coprime_dvd_left (Nat.gcd_dvd_left p B)).coprime_dvd_right (Nat.gcd_dvd_left M B)
      exact Nat.dvd_gcd (mul_dvd_mul (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _))
        (hcop'.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _))

private lemma abs_normedLocalExpSum_prime_sq_le (a : ℤ) {p : ℕ} (hp : p.Prime) :
    |normedLocalExpSum a (p ^ 2)| ≤ 27 * (p : ℝ) := by
  have h := abs_normedLocalExpSum_prime_pow_le a hp (l := 2) (by decide)
  rw [cubefullPart_prime_pow hp (by decide)] at h
  simpa only [show ¬ (3 ≤ 2) by decide, ↓reduceIte, one_mul, ← Real.sqrt_eq_rpow, Nat.cast_pow,
    Real.sqrt_sq (Nat.cast_nonneg p)] using h

private lemma abs_normedLocalExpSum_prime_pow_ge_three_le (a : ℤ) {p : ℕ} (hp : p.Prime) {k : ℕ}
    (hk : 3 ≤ k) :
    |normedLocalExpSum a (p ^ k)| ≤ 27 * (p : ℝ) ^ k := by
  have h := abs_normedLocalExpSum_prime_pow_le a hp (l := k) (by omega)
  rw [cubefullPart_prime_pow hp (by omega), ite_eq_left_iff.mpr fun hc ↦ False.elim (hc hk),
    ← Real.sqrt_eq_rpow, Nat.cast_mul, ← sq, Real.sqrt_sq (Nat.cast_nonneg _), Nat.cast_pow] at h
  exact h

private lemma prime_pow_mollifiedCoeff_le {a : ℤ} (ha : a ≠ 0) {p : ℕ} (hp : p.Prime) {l : ℕ}
    (hl : 1 ≤ l) :
    |mollifiedCoeff a (p ^ l)| ≤
      162 * (if l = 1 then ((p : ℝ) ^ 2)⁻¹
        else if l = 2 then ((p : ℝ) ^ 2)⁻¹ * (Nat.gcd p (3 * a).natAbs : ℝ)
        else (((p ^ l : ℕ) : ℝ) ^ (-(1 : ℝ) / 2)) *
          (if l ≤ 2 * (9 * squarefullPart a.natAbs).factorization p then
            (p : ℝ) ^ ((l : ℝ) / 2) else 1)) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.pos
  have hB0 : (3 * a).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (mul_ne_zero (by decide) ha)
  rcases eq_or_lt_of_le hl with rfl | hl2
  · simp only [↓reduceIte]
    rw [mollifiedCoeff_prime_pow_eq_normed a hp (le_refl 1), pow_one, pow_zero,
      normedLocalExpSum_one, one_mul]
    by_cases h7 : 7 ≤ p
    · simp [h7]
    · simp only [h7, ↓reduceIte, sub_zero, abs_mul, abs_of_pos (inv_pos.mpr hp_pos)]
      have hp5 : (p : ℝ) ≤ 5 := by
        have : p ≤ 5 := by
          by_contra! hgt; have : p = 6 := by omega
          subst this; exact absurd hp (by decide)
        exact_mod_cast this
      have hstep : (p : ℝ)⁻¹ * |normedLocalExpSum a p| ≤ (p : ℝ)⁻¹ * (p : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left (abs_normedLocalExpSum_le a p) (inv_nonneg.mpr hp_pos.le)
      rw [pow_one]
      refine hstep.trans ?_
      rw [← div_eq_mul_inv, le_div_iff₀ (sq_pos_of_pos hp_pos)]
      have : (p : ℝ)⁻¹ * (p : ℝ) ^ 2 * (p : ℝ) ^ 2 = (p : ℝ) ^ 3 := by
        have := hp_pos.ne'; field_simp
      nlinarith
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hl2) with rfl | hl3
    · simp only [show ¬ (2 = 1) by decide, ↓reduceIte]
      rw [mollifiedCoeff_prime_pow_eq_normed a hp (by decide), show 2 - 1 = 1 from rfl, pow_one,
        abs_mul, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hp_pos))]
      by_cases hdvd : (p : ℤ) ∣ 3 * a
      · rw [Nat.gcd_eq_left (Int.natCast_dvd.mp hdvd)]
        have ht2 := abs_normedLocalExpSum_prime_sq_le a hp
        have ht1 : |if 7 ≤ p then normedLocalExpSum a p * normedLocalExpSum a p else 0| ≤
            4 * (p : ℝ) := by
          by_cases h7 : 7 ≤ p
          · simp only [h7, ↓reduceIte, abs_mul]
            have h := abs_normedLocalExpSum_prime_le_of_dvd_of_ne_three hp (by omega) hdvd
            rw [← Real.sqrt_eq_rpow] at h
            have hle2 : |normedLocalExpSum a p| ≤ 2 * Real.sqrt (p : ℝ) := by
              linarith [Real.rpow_nonneg hp_pos.le (-(1 : ℝ) / 2)]
            nlinarith [mul_le_mul hle2 hle2 (abs_nonneg _) (by positivity), Real.sq_sqrt hp_pos.le]
          · simp only [h7, ↓reduceIte, abs_zero]; positivity
        have hsub : |normedLocalExpSum a (p ^ 2) -
            (if 7 ≤ p then normedLocalExpSum a p * normedLocalExpSum a p else 0)| ≤
            162 * (p : ℝ) := (abs_sub _ _).trans (by linarith)
        exact (mul_le_mul_of_nonneg_left hsub (by positivity)).trans (le_of_eq (by ring))
      · rw [normedLocalExpSum_prime_pow_eq_zero hp (le_refl 2) (by simpa using hdvd), zero_sub,
          abs_neg]
        have hgcd_pos : (1 : ℝ) ≤ (Nat.gcd p (3 * a).natAbs : ℝ) := by
          exact_mod_cast Nat.gcd_pos_of_pos_right p (Nat.pos_of_ne_zero hB0)
        have ht1 : |if 7 ≤ p then normedLocalExpSum a p * normedLocalExpSum a p else 0| ≤ 64 := by
          by_cases h7 : 7 ≤ p
          · simp only [h7, ↓reduceIte, abs_mul]
            have h := abs_normedLocalExpSum_prime_le_of_not_dvd hp hdvd
            have hinv := Real.rpow_le_one_of_one_le_of_nonpos hp1 (by norm_num : -(1 : ℝ) / 2 ≤ 0)
            nlinarith [abs_nonneg (normedLocalExpSum a p)]
          · simp [h7]
        calc ((p : ℝ) ^ 2)⁻¹ *
              |if 7 ≤ p then normedLocalExpSum a p * normedLocalExpSum a p else 0|
            ≤ ((p : ℝ) ^ 2)⁻¹ * 64 := mul_le_mul_of_nonneg_left ht1 (by positivity)
          _ ≤ 162 * (((p : ℝ) ^ 2)⁻¹ * 1) := by nlinarith [inv_nonneg.mpr (sq_nonneg (p : ℝ))]
          _ ≤ 162 * (((p : ℝ) ^ 2)⁻¹ * (Nat.gcd p (3 * a).natAbs : ℝ)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hgcd_pos (by positivity)) (by norm_num)
    · have h3 : 3 ≤ l := Nat.succ_le_of_lt hl3
      simp only [show l ≠ 1 by omega, show l ≠ 2 by omega, ↓reduceIte]
      rw [mollifiedCoeff_prime_pow_eq_normed a hp hl, abs_mul,
        abs_of_pos (inv_pos.mpr (pow_pos hp_pos l))]
      set m := max 2 (l - 2)
      by_cases hdvd : (p : ℤ) ^ m ∣ 3 * a
      · have hle_fac : l ≤ 2 * (9 * squarefullPart a.natAbs).factorization p := by
          have := le_factorization_nine_mul_squarefullPart hp (le_max_left 2 (l - 2)) ha hdvd; omega
        have hrpow_cancel : (((p ^ l : ℕ) : ℝ) ^ (-(1 : ℝ) / 2)) * (p : ℝ) ^ ((l : ℝ) / 2) = 1 := by
          rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le,
            show (l : ℝ) * (-(1 : ℝ) / 2) = -((l : ℝ) / 2) by ring,
            ← Real.rpow_add hp_pos, neg_add_cancel, Real.rpow_zero]
        simp only [hle_fac, ↓reduceIte, hrpow_cancel, mul_one]
        have ht_l := abs_normedLocalExpSum_prime_pow_ge_three_le a hp h3
        have ht_l1 : |if 7 ≤ p then normedLocalExpSum a (p ^ (l - 1)) * normedLocalExpSum a p
            else 0| ≤ 27 * (p : ℝ) ^ l := by
          by_cases h7 : 7 ≤ p
          · simp only [h7, ↓reduceIte, abs_mul]
            have hp_lt := (abs_normedLocalExpSum_prime_lt_of_ge_seven a hp h7).le.trans
              (by linarith : (99 / 100 : ℝ) * (p : ℝ) ≤ (p : ℝ))
            have hl1_le : |normedLocalExpSum a (p ^ (l - 1))| ≤ 27 * (p : ℝ) ^ (l - 1) := by
              by_cases h3' : 3 ≤ l - 1
              · exact abs_normedLocalExpSum_prime_pow_ge_three_le a hp h3'
              · rw [show l - 1 = 2 by omega]
                nlinarith [abs_normedLocalExpSum_prime_sq_le a hp]
            calc |normedLocalExpSum a (p ^ (l - 1))| * |normedLocalExpSum a p|
                ≤ (27 * (p : ℝ) ^ (l - 1)) * (p : ℝ) :=
                  mul_le_mul hl1_le hp_lt (abs_nonneg _) (by positivity)
              _ = 27 * (p : ℝ) ^ l := by rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hl]
          · simp only [h7, ↓reduceIte, abs_zero]; positivity
        have hsub : |normedLocalExpSum a (p ^ l) -
            (if 7 ≤ p then normedLocalExpSum a (p ^ (l - 1)) * normedLocalExpSum a p else 0)| ≤
            54 * (p : ℝ) ^ l := (abs_sub _ _).trans (by linarith)
        refine (mul_le_mul_of_nonneg_left hsub (by positivity)).trans ?_
        have hpl0 : (p : ℝ) ^ l ≠ 0 := pow_ne_zero l hp_pos.ne'
        rw [show ((p : ℝ) ^ l)⁻¹ * (54 * (p : ℝ) ^ l) = 54 by field_simp]; norm_num
      · have hndvd_l1 : ¬ ((p : ℤ) ^ (l - 1) ∣ 3 * a) := fun h ↦
          hdvd ((pow_dvd_pow (p : ℤ) (by omega : m ≤ l - 1)).trans h)
        rw [normedLocalExpSum_prime_pow_eq_zero hp (by omega) hndvd_l1, zero_sub, abs_neg]
        have h1_le_fac : 1 ≤ if l ≤ 2 * (9 * squarefullPart a.natAbs).factorization p then
            (p : ℝ) ^ ((l : ℝ) / 2) else 1 := by
          split_ifs
          · exact Real.one_le_rpow hp1 (by positivity)
          · exact le_rfl
        have hprod_bound : |if 7 ≤ p then normedLocalExpSum a (p ^ (l - 1)) * normedLocalExpSum a p
            else 0| ≤ 162 * (p : ℝ) ^ ((l : ℝ) / 2) := by
          by_cases h7 : 7 ≤ p
          · simp only [h7, ↓reduceIte, abs_mul]
            rcases eq_or_lt_of_le h3 with rfl | hl4
            · by_cases hp3a : (p : ℤ) ∣ 3 * a
              · have hp1_le := abs_normedLocalExpSum_prime_le_of_dvd hp hp3a
                have hp2_le := abs_normedLocalExpSum_prime_sq_le a hp
                have hr3 : (p : ℝ) * (p : ℝ) ^ ((1 : ℝ) / 2) = (p : ℝ) ^ ((3 : ℝ) / 2) := by
                  have h := Real.rpow_add hp_pos (1 : ℝ) ((1 : ℝ) / 2)
                  rw [Real.rpow_one] at h; norm_num at h; exact h.symm
                calc |normedLocalExpSum a (p ^ (3 - 1))| * |normedLocalExpSum a p|
                    ≤ (27 * (p : ℝ)) * (6 * (p : ℝ) ^ ((1 : ℝ) / 2)) :=
                      mul_le_mul hp2_le hp1_le (abs_nonneg _) (by positivity)
                  _ = 162 * (p : ℝ) ^ (((3 : ℕ) : ℝ) / 2) := by
                      push_cast; linear_combination 162 * hr3
              · rw [show 3 - 1 = 2 from rfl,
                  normedLocalExpSum_prime_pow_eq_zero hp (le_refl 2) (by simpa using hp3a),
                  abs_zero, zero_mul]; positivity
            · have hndvd_l2 : ¬ ((p : ℤ) ^ (l - 1 - 1) ∣ 3 * a) := by
                rwa [show l - 1 - 1 = m by omega]
              rw [normedLocalExpSum_prime_pow_eq_zero hp (by omega) hndvd_l2, abs_zero, zero_mul]
              positivity
          · simp only [h7, ↓reduceIte, abs_zero]; positivity
        have hrpow_diff : ((p : ℝ) ^ l)⁻¹ * (p : ℝ) ^ ((l : ℝ) / 2) =
            (((p ^ l : ℕ) : ℝ) ^ (-(1 : ℝ) / 2)) := by
          rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_neg hp_pos.le,
            ← Real.rpow_add hp_pos, ← Real.rpow_mul hp_pos.le]; congr 1; ring
        calc ((p : ℝ) ^ l)⁻¹ *
              |if 7 ≤ p then normedLocalExpSum a (p ^ (l - 1)) * normedLocalExpSum a p else 0|
            ≤ ((p : ℝ) ^ l)⁻¹ * (162 * (p : ℝ) ^ ((l : ℝ) / 2)) :=
              mul_le_mul_of_nonneg_left hprod_bound (by positivity)
          _ = 162 * ((((p ^ l : ℕ) : ℝ) ^ (-(1 : ℝ) / 2)) * 1) := by
              rw [mul_one, ← mul_assoc, mul_comm ((p : ℝ) ^ l)⁻¹ 162, mul_assoc, hrpow_diff]
          _ ≤ 162 * ((((p ^ l : ℕ) : ℝ) ^ (-(1 : ℝ) / 2)) *
                (if l ≤ 2 * (9 * squarefullPart a.natAbs).factorization p then
                  (p : ℝ) ^ ((l : ℝ) / 2) else 1)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left h1_le_fac (by positivity)) (by norm_num)

/-- Concrete multiplicative upper bound on $|c_a(n)|$ for $a \ne 0$ and $1 \le n$. -/
theorem abs_mollifiedCoeff_le {a : ℤ} (ha : a ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    let a₂ := squarefullPart a.natAbs
    let n₃ := cubefullPart n
    let n₂ := squarefullPart (n / n₃)
    let n₁ := n / (n₂ * n₃)
    |mollifiedCoeff a n| ≤
      (162 : ℝ) ^ n.primeFactors.card * ((n₁ : ℝ) ^ 2)⁻¹ *
        ((n₂ : ℝ)⁻¹ * (Nat.gcd (Nat.sqrt n₂) (3 * a).natAbs : ℝ)) *
        (((n₃ : ℝ) ^ (-(1 : ℝ) / 2)) *
          ∏ p ∈ n₃.primeFactors.filter
              (fun p ↦ n₃.factorization p ≤ 2 * (9 * a₂).factorization p),
            (p : ℝ) ^ ((n₃.factorization p : ℝ) / 2)) := by
  intro a₂ n₃ n₂ n₁
  have hn0 : n ≠ 0 := by omega
  set B := (3 * a).natAbs
  set P₁ := n.primeFactors.filter (n.factorization · = 1)
  set P₂ := n.primeFactors.filter (n.factorization · = 2)
  set P₃ := n.primeFactors.filter (3 ≤ n.factorization ·)
  have hn₂_eq : n₂ = (∏ p ∈ P₂, p) ^ 2 := squarefullPart_div_cubefullPart_eq_sq n
  have hsqrt_n₂ : Nat.sqrt n₂ = ∏ p ∈ P₂, p := by rw [hn₂_eq, Nat.sqrt_eq']
  have hn₃_eq : n₃ = ∏ p ∈ P₃, p ^ n.factorization p := cubefullPart_def n
  have hpart1 : n.primeFactors = P₁ ∪ (P₂ ∪ P₃) := by
    ext p; simp only [P₁, P₂, P₃, mem_union, mem_filter]
    refine ⟨fun hp ↦ ?_, fun h ↦ by rcases h with ⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩ <;> exact hp⟩
    have hpos : 1 ≤ n.factorization p :=
      Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ hp))
    rcases (by omega : n.factorization p = 1 ∨ n.factorization p = 2 ∨ 3 ≤ n.factorization p)
      with h | h | h
    · exact Or.inl ⟨hp, h⟩
    · exact Or.inr (Or.inl ⟨hp, h⟩)
    · exact Or.inr (Or.inr ⟨hp, h⟩)
  have hd1 : Disjoint P₁ (P₂ ∪ P₃) := by
    rw [disjoint_left]; intro p hp1 hp23; simp only [P₁, P₂, P₃, mem_union, mem_filter] at *; omega
  have hd2 : Disjoint P₂ P₃ := by
    rw [disjoint_left]; intro p hp2 hp3; simp only [P₂, P₃, mem_filter] at *; omega
  have hn_decomp : (∏ p ∈ P₁, p) * n₂ * n₃ = n := by
    rw [hn₂_eq, ← prod_pow, hn₃_eq]
    conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hn0,
      Nat.prod_factorization_eq_prod_primeFactors, hpart1, prod_union hd1, prod_union hd2,
      ← mul_assoc]
    congr 2
    · exact prod_congr rfl fun p hp ↦ by rw [(mem_filter.mp hp).2, pow_one]
    · exact prod_congr rfl fun p hp ↦ by rw [(mem_filter.mp hp).2]
  have hn₁_eq : n₁ = ∏ p ∈ P₁, p := by
    dsimp [n₁]; rw [← hn_decomp, mul_assoc]
    exact Nat.mul_div_cancel _ (mul_pos (squarefullPart_pos _) (cubefullPart_pos _))
  have hn₃_pf : n₃.primeFactors = P₃ := by
    have hn₃0 : n₃ ≠ 0 := (cubefullPart_pos n).ne'
    ext p; simp only [P₃, mem_filter, Nat.mem_primeFactors, ne_eq, hn₃0, not_false_eq_true,
      and_true]
    refine ⟨fun ⟨hpp, hdvd⟩ ↦ ?_, fun ⟨⟨hpp, hdvd, _⟩, h3⟩ ↦ ⟨hpp, ?_⟩⟩
    · have hf := (hpp.dvd_iff_one_le_factorization hn₃0).mp hdvd
      rw [show n₃ = cubefullPart n from rfl, factorization_cubefullPart] at hf
      by_cases h3 : 3 ≤ n.factorization p
      · exact ⟨⟨hpp, dvd_trans hdvd (cubefullPart_dvd n), hn0⟩, h3⟩
      · simp [h3] at hf
    · rw [show n₃ = cubefullPart n from rfl, cubefullPart_def]
      exact dvd_trans (dvd_pow_self p (by omega))
        (dvd_prod_of_mem _ (mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpp, hdvd, hn0⟩, h3⟩))
  let g : ℕ → ℝ := fun p ↦
    let l := n.factorization p
    if l = 1 then ((p : ℝ) ^ 2)⁻¹ else if l = 2 then ((p : ℝ) ^ 2)⁻¹ * (Nat.gcd p B : ℝ)
    else (((p ^ l : ℕ) : ℝ) ^ (-(1 : ℝ) / 2)) *
      (if l ≤ 2 * (9 * a₂).factorization p then (p : ℝ) ^ ((l : ℝ) / 2) else 1)
  have hmul_abs : ∀ {x y : ℕ}, Nat.Coprime x y →
      |mollifiedCoeff a (x * y)| = |mollifiedCoeff a x| * |mollifiedCoeff a y| :=
    fun hxy ↦ by rw [mollifiedCoeff_mul_of_coprime a hxy, abs_mul]
  rw [multiplicative_prod_primeFactors (fun m ↦ |mollifiedCoeff a m|) (by simp) hmul_abs hn0]
  refine (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun p hp ↦
    prime_pow_mollifiedCoeff_le ha (Nat.prime_of_mem_primeFactors hp)
      (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ hp)))
    ).trans (le_of_eq ?_)
  rw [prod_mul_distrib, prod_const, hpart1, prod_union hd1, prod_union hd2]
  have hprod1 : ∏ p ∈ P₁, g p = ((n₁ : ℝ) ^ 2)⁻¹ := by
    have ht : ∀ p ∈ P₁, g p = ((p : ℝ) ^ 2)⁻¹ := fun p hp ↦ by
      dsimp [g]; rw [(mem_filter.mp hp).2]; simp
    rw [prod_congr rfl ht, Finset.prod_inv_distrib, Finset.prod_pow, hn₁_eq, Nat.cast_prod]
  have hprod2 : ∏ p ∈ P₂, g p = (n₂ : ℝ)⁻¹ * (Nat.gcd (Nat.sqrt n₂) B : ℝ) := by
    have ht : ∀ p ∈ P₂, g p = ((p : ℝ) ^ 2)⁻¹ * (Nat.gcd p B : ℝ) := fun p hp ↦ by
      dsimp [g]; rw [(mem_filter.mp hp).2]; simp
    rw [prod_congr rfl ht, prod_mul_distrib, Finset.prod_inv_distrib, Finset.prod_pow,
      hsqrt_n₂, hn₂_eq, gcd_prod_primes
        (fun p hp ↦ Nat.prime_of_mem_primeFactors (mem_of_mem_filter p hp)) B]
    push_cast; rfl
  have hprod3 : ∏ p ∈ P₃, g p = ((n₃ : ℝ) ^ (-(1 : ℝ) / 2)) *
      ∏ p ∈ n₃.primeFactors.filter (fun p ↦ n₃.factorization p ≤ 2 * (9 * a₂).factorization p),
        (p : ℝ) ^ ((n₃.factorization p : ℝ) / 2) := by
    have ht : ∀ p ∈ P₃, g p = (((p ^ n.factorization p : ℕ) : ℝ) ^ (-(1 : ℝ) / 2)) *
        (if n₃.factorization p ≤ 2 * (9 * a₂).factorization p then
          (p : ℝ) ^ ((n₃.factorization p : ℝ) / 2) else 1) := fun p hp ↦ by
      have h3 := (mem_filter.mp hp).2
      have hf3 : n₃.factorization p = n.factorization p := by
        rw [show n₃ = cubefullPart n from rfl, factorization_cubefullPart,
          ite_eq_left_iff.mpr fun h ↦ False.elim (h h3)]
      dsimp [g]; simp [show n.factorization p ≠ 1 by omega, show n.factorization p ≠ 2 by omega,
        hf3]
    rw [prod_congr rfl ht, prod_mul_distrib, Real.finsetProd_rpow _ _ (fun _ _ ↦ Nat.cast_nonneg _),
      ← Nat.cast_prod, ← hn₃_eq, ← prod_filter, hn₃_pf]
  rw [show (P₁ ∪ (P₂ ∪ P₃)).card = n.primeFactors.card by rw [← hpart1], hprod1, hprod2, hprod3]
  ring

/-- Multiplicative upper bound on $|c_a(n)|$ with an absolute constant $C > 0$, bundled with the
square property of $n_2 = \mathrm{sq}(n / \mathrm{cub}(n))$. -/
theorem exists_pos_abs_mollifiedCoeff_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {a : ℤ}, a ≠ 0 → ∀ {n : ℕ}, 1 ≤ n →
      let a₂ := squarefullPart a.natAbs
      let n₃ := cubefullPart n
      let n₂ := squarefullPart (n / n₃)
      let n₁ := n / (n₂ * n₃)
      IsSquare n₂ ∧
        |mollifiedCoeff a n| ≤
          C ^ n.primeFactors.card * ((n₁ : ℝ) ^ 2)⁻¹ *
            ((n₂ : ℝ)⁻¹ * (Nat.gcd (Nat.sqrt n₂) (3 * a).natAbs : ℝ)) *
            (((n₃ : ℝ) ^ (-(1 : ℝ) / 2)) *
              ∏ p ∈ n₃.primeFactors.filter
                  (fun p ↦ n₃.factorization p ≤ 2 * (9 * a₂).factorization p),
                (p : ℝ) ^ ((n₃.factorization p : ℝ) / 2)) :=
  ⟨162, by norm_num, fun {_} ha {_} hn ↦
    ⟨isSquare_squarefullPart_div_cubefullPart hn, abs_mollifiedCoeff_le ha hn⟩⟩

/-- Support bound on $T_a(n)$ for nearly square-free $a \in \mathcal{S}(D)$: if $1 \le D$,
$1 \le n$, and $T_a(n) \ne 0$, then $n \in \mathcal{C}(27 D^{3/2})$. -/
theorem mem_nearlyCubefullSet_of_localExpSum_ne_zero {D n : ℕ} (hD : 1 ≤ D) (hn : 1 ≤ n)
    {a : ℤ} (ha : a ∈ nearlySquarefreeSet (D : ℝ)) (hT : localExpSum a n ≠ 0) :
    (n : ℤ) ∈ nearlyCubefullSet (27 * (D : ℝ) ^ ((3 : ℝ) / 2)) := by
  obtain ⟨ha0, ha₂_le⟩ := mem_nearlySquarefreeSet_iff.mp ha
  have hn0 : n ≠ 0 := by omega
  have hD_pos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  rw [mem_nearlyCubefullSet_iff, Int.natAbs_natCast]
  refine ⟨Int.natCast_ne_zero.mpr hn0, ?_⟩
  set a₂ := squarefullPart a.natAbs
  set S := n.primeFactors.filter (3 ≤ n.factorization ·)
  have hprod_eq := multiplicative_prod_primeFactors (localExpSum a) (localExpSum_one a)
    (localExpSum_mul_of_coprime a) hn0
  have hdvd_9a₂ : (∏ p ∈ S, p ^ (n.factorization p - 1)) ∣ 9 * a₂ := by
    have h90 : 9 * a₂ ≠ 0 := mul_ne_zero (by decide) (squarefullPart_pos a.natAbs).ne'
    have hmem : ∀ p ∈ S, p.Prime :=
      fun p hp ↦ Nat.prime_of_mem_primeFactors (mem_of_mem_filter p hp)
    rw [← Nat.factorization_le_iff_dvd
      (prod_ne_zero_iff.mpr fun p hp ↦ pow_ne_zero _ (hmem p hp).ne_zero) h90]
    intro p; rw [factorization_prod_prime_pow hmem (fun q ↦ n.factorization q - 1) p]
    split_ifs with hpS; · (
      have h3 := (mem_filter.mp hpS).2
      have hT_p : localExpSum a (p ^ n.factorization p) ≠ 0 := fun h0 ↦
        hT (hprod_eq ▸ prod_eq_zero (mem_of_mem_filter p hpS) h0)
      have hdvd_3a : (p : ℤ) ^ (n.factorization p - 1) ∣ 3 * a := by
        by_contra hndvd
        exact hT_p (localExpSum_prime_pow_eq_zero (hmem p hpS) (by omega) hndvd)
      exact le_factorization_nine_mul_squarefullPart (hmem p hpS) (by omega) ha0 hdvd_3a)
    · exact Nat.zero_le _
  have hle_9a₂ : ∏ p ∈ S, p ^ (n.factorization p - 1) ≤ 9 * a₂ :=
    Nat.le_of_dvd (mul_pos (by decide) (squarefullPart_pos a.natAbs)) hdvd_9a₂
  have hsq_nat : (cubefullPart n) ^ 2 ≤ (9 * a₂) ^ 3 := by
    calc (cubefullPart n) ^ 2
        = ∏ p ∈ S, p ^ (2 * n.factorization p) := by
          rw [cubefullPart_def, ← prod_pow]
          exact prod_congr rfl fun p _ ↦ by rw [← pow_mul, mul_comm]
      _ ≤ ∏ p ∈ S, p ^ (3 * (n.factorization p - 1)) :=
          Finset.prod_le_prod fun p hp ↦ Nat.pow_le_pow_right
            (Nat.prime_of_mem_primeFactors (mem_of_mem_filter p hp)).pos
            (by have := (mem_filter.mp hp).2; omega)
      _ = (∏ p ∈ S, p ^ (n.factorization p - 1)) ^ 3 := by
          rw [← prod_pow]; exact prod_congr rfl fun p _ ↦ by rw [← pow_mul, mul_comm]
      _ ≤ (9 * a₂) ^ 3 := Nat.pow_le_pow_left hle_9a₂ 3
  have hcast : ((cubefullPart n : ℝ)) ^ 2 ≤ (9 * (a₂ : ℝ)) ^ 3 := by exact_mod_cast hsq_nat
  have ha_le : (9 * (a₂ : ℝ)) ^ 3 ≤ 729 * (D : ℝ) ^ 3 := by
    have := pow_le_pow_left₀ (Nat.cast_nonneg _) ha₂_le 3; linarith
  have hrhs : (27 * (D : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 = 729 * (D : ℝ) ^ 3 := by
    rw [mul_pow, ← Real.rpow_mul_natCast hD_pos.le,
      show (3 : ℝ) / 2 * (2 : ℕ) = ((3 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]; ring
  exact nonneg_le_nonneg_of_sq_le_sq (by positivity) (by rw [← sq, ← sq]; linarith)

end Papers.arxiv_2304_08674
