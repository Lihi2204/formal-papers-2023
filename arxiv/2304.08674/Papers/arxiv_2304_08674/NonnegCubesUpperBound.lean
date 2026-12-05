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

public import PaperLib.NumberTheory.Sieve.SelbergMultiplicative
public import Papers.arxiv_2304_08674.Defs

import TauCeti.NumberTheory.ArithmeticFunction.DivisorBounds

/-!
# Cubic Zero-Density Selberg Sieve and Nonnegative Cubes Upper Bound

This module formalizes the ternary cubic zero-density function $g(n)$ from Section 2, its
Hasse--Weil prime asymptotic and dimension-one Selberg density lower bound, and the Section 5
Selberg sieve upper bound for representations of primes as sums of three nonnegative cubes in
Victor Y. Wang, *Prime Hasse principles via Diophantine second moments* (`arXiv:2304.08674v1`),
under standard Lean axioms:

1. **Cubic zero-density function $g(n)$**: `rhoCubicZero`, its multiplicativity on coprime moduli
   via the Chinese Remainder Theorem, strict positivity and `< 1` bounds, and its congruence box
   count identity `card_modThreeBox_zero_eq`.
2. **Prime asymptotic and Selberg denominator lower bound**: `abs_rhoCubicZero_prime_sub_inv_le`
   via additive character orthogonality and the Weil bound `GaussSum.norm_cubicExpSum_prime_le`,
   instantiating `Nat.HasSelbergPrimeDensity` (`hasSelbergPrimeDensity_rhoCubicZero`) and deriving
   the logarithmic Selberg lower bound `exists_pos_mul_log_le_sum_rhoCubicSelbergTerm` for
   `rhoCubicSelbergTerm`.
3. **Section 5 nonnegative cubes upper bound**: `exists_pos_sum_primes_nonnegCubesCount_le`,
   proving $\sum_{p \le A} r_3(p) \ll A / \log A$ for all integers $A \ge 2$ via the multiplicative
   Selberg sieve `Finset.siftedSum_le_div_sum_selberg_add`.

## Main declarations

- `Papers.arxiv_2304_08674.rhoCubicZero`
- `Papers.arxiv_2304_08674.rhoCubicZero_mul_of_coprime`
- `Papers.arxiv_2304_08674.card_modThreeBox_zero_eq`
- `Papers.arxiv_2304_08674.abs_rhoCubicZero_prime_sub_inv_le`
- `Papers.arxiv_2304_08674.hasSelbergPrimeDensity_rhoCubicZero`
- `Papers.arxiv_2304_08674.rhoCubicSelbergTerm`
- `Papers.arxiv_2304_08674.exists_pos_mul_log_le_sum_rhoCubicSelbergTerm`
- `Papers.arxiv_2304_08674.exists_pos_sum_primes_nonnegCubesCount_le`

## Source correspondence

* `arXiv:2304.08674v1` (`main.tex`):
  - Section 2 (`main.tex:1156-1194`): `rhoCubicZero`, `rhoCubicZero_mul_of_coprime`,
    `abs_rhoCubicZero_prime_sub_inv_le`, `hasSelbergPrimeDensity_rhoCubicZero`,
    `rhoCubicSelbergTerm`, `exists_pos_mul_log_le_sum_rhoCubicSelbergTerm`.
  - `\label{SEC:nonnegative-cubes}` (`main.tex:2071-2077`):
    `exists_pos_sum_primes_nonnegCubesCount_le`.

## Formalization Notes

None.
-/

public section

open Complex Diophantine Finset PaperLib
open scoped BigOperators

namespace Papers.arxiv_2304_08674

/-! ### 1. Cubic Zero-Density Function $g(n)$ -/

/-- The modular zero-density $g(n) = n^{-3} \#\{e \in (\mathbb{Z}/n\mathbb{Z})^3 : F_0(e) = 0\}$
for $n \ge 1$, extended by $g(0) = 0$. -/
noncomputable def rhoCubicZero (n : ℕ) : ℝ :=
  if h : n = 0 then 0 else
    let _ : NeZero n := ⟨h⟩
    ((n : ℝ) ^ 3)⁻¹ *
      (((Finset.univ.filter fun e : Fin 3 → ZMod n ↦ sumThreeCubes e = 0).card : ℝ))

theorem rhoCubicZero_def (n : ℕ) :
    rhoCubicZero n =
      if h : n = 0 then 0 else
        let _ : NeZero n := ⟨h⟩
        ((n : ℝ) ^ 3)⁻¹ *
          (((Finset.univ.filter fun e : Fin 3 → ZMod n ↦ sumThreeCubes e = 0).card : ℝ)) := by
  rfl

@[simp, grind =]
theorem rhoCubicZero_zero : rhoCubicZero 0 = 0 := by
  simp [rhoCubicZero_def]

theorem rhoCubicZero_of_neZero (n : ℕ) [NeZero n] :
    rhoCubicZero n =
      ((n : ℝ) ^ 3)⁻¹ *
        (((Finset.univ.filter fun e : Fin 3 → ZMod n ↦ sumThreeCubes e = 0).card : ℝ)) := by
  rw [rhoCubicZero_def]
  split_ifs with h
  · exact absurd h (NeZero.ne n)
  · rfl

@[simp, grind =]
theorem rhoCubicZero_one : rhoCubicZero 1 = 1 := by
  rw [rhoCubicZero_of_neZero 1]
  have hfilt : (Finset.univ.filter fun e : Fin 3 → ZMod 1 ↦ sumThreeCubes e = 0) = Finset.univ := by
    ext e
    simp only [mem_filter, mem_univ, true_and, iff_true]
    exact Subsingleton.elim _ _
  rw [hfilt, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  norm_num

/-- Multiplicativity of $g(n)$ on coprime moduli via the Chinese Remainder Theorem. -/
theorem rhoCubicZero_mul_of_coprime {m n : ℕ} (hcop : Nat.Coprime m n) :
    rhoCubicZero (m * n) = rhoCubicZero m * rhoCubicZero n := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  let _ : NeZero m := ⟨hm⟩
  let _ : NeZero n := ⟨hn⟩
  let _ : NeZero (m * n) := ⟨mul_ne_zero hm hn⟩
  rw [rhoCubicZero_of_neZero (m * n), rhoCubicZero_of_neZero m, rhoCubicZero_of_neZero n]
  let eCRT : ZMod (m * n) ≃+* ZMod m × ZMod n := ZMod.chineseRemainder hcop
  have hcard :
      (Finset.univ.filter fun e : Fin 3 → ZMod (m * n) ↦ sumThreeCubes e = 0).card =
        (Finset.univ.filter fun e : Fin 3 → ZMod m ↦ sumThreeCubes e = 0).card *
          (Finset.univ.filter fun e : Fin 3 → ZMod n ↦ sumThreeCubes e = 0).card := by
    rw [← Finset.card_product]
    refine Finset.card_bij
      (fun (e : Fin 3 → ZMod (m * n)) _ ↦
        (fun i ↦ (eCRT (e i)).1, fun i ↦ (eCRT (e i)).2)) ?_ ?_ ?_
    · intro e he
      simp only [mem_filter, mem_univ, true_and] at he
      have hmap := map_sumThreeCubes eCRT.toRingHom e
      rw [he, map_zero] at hmap
      have h1 : sumThreeCubes (fun i ↦ (eCRT (e i)).1) = 0 := by
        simpa [sumThreeCubes_def] using congrArg Prod.fst hmap.symm
      have h2 : sumThreeCubes (fun i ↦ (eCRT (e i)).2) = 0 := by
        simpa [sumThreeCubes_def] using congrArg Prod.snd hmap.symm
      exact Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩⟩
    · intro e₁ _ e₂ _ heq
      funext i
      have h1 : (eCRT (e₁ i)).1 = (eCRT (e₂ i)).1 := congrFun (congrArg Prod.fst heq) i
      have h2 : (eCRT (e₁ i)).2 = (eCRT (e₂ i)).2 := congrFun (congrArg Prod.snd heq) i
      exact eCRT.injective (Prod.ext h1 h2)
    · intro p hp
      rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
      simp only [mem_filter, mem_univ, true_and] at hp1 hp2
      refine ⟨fun i ↦ eCRT.symm (p.1 i, p.2 i), ?_, ?_⟩
      · simp only [mem_filter, mem_univ, true_and]
        apply eCRT.injective
        have hmap := map_sumThreeCubes eCRT.toRingHom (fun i ↦ eCRT.symm (p.1 i, p.2 i))
        change eCRT.toRingHom _ = eCRT.toRingHom 0
        rw [hmap, map_zero]
        have happly : ∀ i : Fin 3, eCRT.toRingHom (eCRT.symm (p.1 i, p.2 i)) = (p.1 i, p.2 i) :=
          fun i ↦ eCRT.apply_symm_apply _
        simp_rw [happly]
        exact Prod.ext (by simpa [sumThreeCubes_def] using hp1)
          (by simpa [sumThreeCubes_def] using hp2)
      · exact Prod.ext (funext fun i ↦ by simp) (funext fun i ↦ by simp)
  rw [hcard]
  push_cast
  ring

theorem rhoCubicZero_nonneg (n : ℕ) : 0 ≤ rhoCubicZero n := by
  rw [rhoCubicZero_def]
  split_ifs
  · exact le_rfl
  · positivity

theorem rhoCubicZero_pos {n : ℕ} (hn : 1 ≤ n) : 0 < rhoCubicZero n := by
  let _ : NeZero n := ⟨by omega⟩
  rw [rhoCubicZero_of_neZero n]
  have hmem : (0 : Fin 3 → ZMod n) ∈
      Finset.univ.filter (fun e : Fin 3 → ZMod n ↦ sumThreeCubes e = 0) := by
    simp [sumThreeCubes_zero]
  have hcard : 0 < (Finset.univ.filter fun e : Fin 3 → ZMod n ↦ sumThreeCubes e = 0).card :=
    Finset.card_pos.mpr ⟨0, hmem⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  positivity

theorem rhoCubicZero_lt_one {n : ℕ} (hn : 2 ≤ n) : rhoCubicZero n < 1 := by
  let _ : NeZero n := ⟨by omega⟩
  let _ : Fact (1 < n) := ⟨by omega⟩
  rw [rhoCubicZero_of_neZero n]
  let e₁ : Fin 3 → ZMod n := fun i ↦ if i = 0 then 1 else 0
  have he₁ : e₁ ∉ Finset.univ.filter (fun e : Fin 3 → ZMod n ↦ sumThreeCubes e = 0) := by
    simp only [mem_filter, mem_univ, true_and, sumThreeCubes_def, e₁]
    norm_num
  have hss : (Finset.univ.filter fun e : Fin 3 → ZMod n ↦ sumThreeCubes e = 0) ⊂ Finset.univ :=
    Finset.ssubset_univ_iff.mpr fun h ↦ by rw [h] at he₁; exact he₁ (Finset.mem_univ e₁)
  have hlt_nat :
      (Finset.univ.filter fun e : Fin 3 → ZMod n ↦ sumThreeCubes e = 0).card < n ^ 3 := by
    have hcard_univ : (Finset.univ : Finset (Fin 3 → ZMod n)).card = n ^ 3 := by
      rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    exact hcard_univ ▸ Finset.card_lt_card hss
  have hlt_real :
      ((Finset.univ.filter fun e : Fin 3 → ZMod n ↦ sumThreeCubes e = 0).card : ℝ) <
        (n : ℝ) ^ 3 := by
    exact_mod_cast hlt_nat
  have hn_pos : (0 : ℝ) < (n : ℝ) ^ 3 := by
    have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    positivity
  calc
    ((n : ℝ) ^ 3)⁻¹ *
        ((Finset.univ.filter fun e : Fin 3 → ZMod n ↦ sumThreeCubes e = 0).card : ℝ)
      < ((n : ℝ) ^ 3)⁻¹ * (n : ℝ) ^ 3 := mul_lt_mul_of_pos_left hlt_real (inv_pos.mpr hn_pos)
    _ = 1 := inv_mul_cancel₀ hn_pos.ne'

theorem rhoCubicZero_le_one (n : ℕ) : rhoCubicZero n ≤ 1 := by
  rcases n with _ | _ | k
  · simp
  · simp
  · exact (rhoCubicZero_lt_one (by omega)).le

/-- Congruence box count identity connecting integer vectors in $[0, n)^3$ with $n \mid F_0(e)$
to $n^3 g(n)$. -/
theorem card_modThreeBox_zero_eq (n : ℕ) (hn : 1 ≤ n) :
    (((Fintype.piFinset fun _ : Fin 3 ↦ Finset.range n).filter
        (fun e ↦ (n : ℤ) ∣ sumThreeCubes (fun i ↦ (e i : ℤ)))).card : ℝ) =
      (n : ℝ) ^ 3 * rhoCubicZero n := by
  let _ : NeZero n := ⟨by omega⟩
  rw [rhoCubicZero_of_neZero n]
  have hn0 : ((n : ℝ) ^ 3) ≠ 0 := by
    have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    positivity
  rw [← mul_assoc, mul_inv_cancel₀ hn0, one_mul]
  congr 1
  refine Finset.card_bij (fun (e : Fin 3 → ℕ) _ i ↦ (e i : ZMod n)) ?_ ?_ ?_
  · intro e he
    simp only [mem_filter, Fintype.mem_piFinset, mem_range, mem_univ, true_and] at he ⊢
    have hz : ((sumThreeCubes (fun i ↦ (e i : ℤ)) : ℤ) : ZMod n) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).mpr he.2
    have hmap := map_sumThreeCubes (Int.castRingHom (ZMod n)) (fun i ↦ (e i : ℤ))
    simp only [Int.coe_castRingHom, Int.cast_natCast] at hmap
    rw [← hmap]
    exact hz
  · intro e₁ he₁ e₂ he₂ heq
    simp only [mem_filter, Fintype.mem_piFinset, mem_range] at he₁ he₂
    funext i
    have hi : (e₁ i : ZMod n) = (e₂ i : ZMod n) := congrFun heq i
    rw [← ZMod.val_natCast_of_lt (he₁.1 i), ← ZMod.val_natCast_of_lt (he₂.1 i), hi]
  · intro z hz
    simp only [mem_filter, mem_univ, true_and] at hz
    refine ⟨fun i ↦ (z i).val, ?_, funext fun i ↦ ZMod.natCast_zmod_val (z i)⟩
    simp only [mem_filter, Fintype.mem_piFinset, mem_range]
    refine ⟨fun i ↦ ZMod.val_lt (z i), ?_⟩
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hmap := map_sumThreeCubes (Int.castRingHom (ZMod n)) (fun i ↦ ((z i).val : ℤ))
    simpa [ZMod.natCast_zmod_val, hz] using hmap

/-! ### 2. Hasse--Weil Prime Asymptotic and Selberg Density -/

private lemma sum_stdAddChar_sumThreeCubes (p : ℕ) [NeZero p] (u : ZMod p) :
    (∑ e : Fin 3 → ZMod p, ZMod.stdAddChar (u * sumThreeCubes e)) =
      GaussSum.cubicExpSum (u.val : ℤ) p ^ 3 := by
  have hterm : ∀ e : Fin 3 → ZMod p,
      ZMod.stdAddChar (u * sumThreeCubes e) =
        ∏ i : Fin 3, ZMod.stdAddChar (u * e i ^ 3) := fun e ↦ by
    rw [Fin.prod_univ_three, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
    congr 1
    simp only [sumThreeCubes_def]
    ring
  simp_rw [hterm]
  rw [← Fintype.prod_sum (f := fun _ : Fin 3 ↦ fun x : ZMod p ↦ ZMod.stdAddChar (u * x ^ 3)),
    Fin.prod_univ_three, GaussSum.cubicExpSum_eq_sum_zmod (u.val : ℤ) p]
  have hu : ((u.val : ℤ) : ZMod p) = u := by simp
  simp_rw [hu]
  ring

/-- Prime asymptotic $|g(p) - p^{-1}| \le 8 p^{-3/2}$ from additive character orthogonality and
the Weil bound `GaussSum.norm_cubicExpSum_prime_le`. -/
theorem abs_rhoCubicZero_prime_sub_inv_le {p : ℕ} (hp : p.Prime) :
    |rhoCubicZero p - (p : ℝ)⁻¹| ≤ 8 / (p : ℝ) ^ ((3 : ℝ) / 2) := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  set S := Finset.univ.filter fun e : Fin 3 → ZMod p ↦ sumThreeCubes e = 0
  have horth : ∀ z : ZMod p,
      (∑ u : ZMod p, ZMod.stdAddChar (u * z)) = if z = 0 then (p : ℂ) else 0 := fun z ↦ by
    have h := AddChar.sum_mulShift z (ZMod.isPrimitive_stdAddChar p)
    simpa [ZMod.card] using h
  have hcount : (S.card : ℂ) * (p : ℂ) =
      ∑ u : ZMod p, ∑ e : Fin 3 → ZMod p, ZMod.stdAddChar (u * sumThreeCubes e) := by
    rw [Finset.sum_comm]
    simp_rw [horth, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
      nsmul_eq_mul]
    rfl
  have hzero : (∑ e : Fin 3 → ZMod p, ZMod.stdAddChar ((0 : ZMod p) * sumThreeCubes e)) =
      (p : ℂ) ^ 3 := by
    simp [ZMod.card]
  have hsplit : (S.card : ℂ) * (p : ℂ) - (p : ℂ) ^ 3 =
      ∑ u ∈ Finset.univ.erase (0 : ZMod p), GaussSum.cubicExpSum (u.val : ℤ) p ^ 3 := by
    rw [hcount, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod p)), hzero,
      add_sub_cancel_left]
    exact Finset.sum_congr rfl fun u _ ↦ sum_stdAddChar_sumThreeCubes p u
  have hnorm_le :
      ‖(S.card : ℂ) * (p : ℂ) - (p : ℂ) ^ 3‖ ≤ (p : ℝ) * (8 * Real.sqrt (p : ℝ) ^ 3) := by
    rw [hsplit]
    refine (norm_sum_le _ _).trans ?_
    calc
      ∑ u ∈ Finset.univ.erase (0 : ZMod p), ‖GaussSum.cubicExpSum (u.val : ℤ) p ^ 3‖
        ≤ ∑ _u ∈ Finset.univ.erase (0 : ZMod p), (8 * Real.sqrt (p : ℝ) ^ 3) := by
          refine Finset.sum_le_sum fun u hu ↦ ?_
          have hu_ne : u ≠ 0 := (Finset.mem_erase.mp hu).1
          have hval_pos : 0 < u.val := Nat.pos_of_ne_zero fun h0 ↦
            hu_ne (by rw [← ZMod.natCast_zmod_val u, h0, Nat.cast_zero])
          have hval_lt : u.val < p := ZMod.val_lt u
          have hndvd : ¬ (p : ℤ) ∣ (u.val : ℤ) := by
            rw [Int.natCast_dvd_natCast]
            exact Nat.not_dvd_of_pos_of_lt hval_pos hval_lt
          have hb := GaussSum.norm_cubicExpSum_prime_le hp hndvd
          rw [norm_pow]
          calc
            ‖GaussSum.cubicExpSum (u.val : ℤ) p‖ ^ 3 ≤ (2 * Real.sqrt (p : ℝ)) ^ 3 :=
              pow_le_pow_left₀ (norm_nonneg _) hb 3
            _ = 8 * Real.sqrt (p : ℝ) ^ 3 := by ring
      _ = ((Finset.univ.erase (0 : ZMod p)).card : ℝ) * (8 * Real.sqrt (p : ℝ) ^ 3) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (p : ℝ) * (8 * Real.sqrt (p : ℝ) ^ 3) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hcard : (Finset.univ.erase (0 : ZMod p)).card ≤ p := by
            simp [ZMod.card]
          exact_mod_cast hcard
  have habs_num : |(S.card : ℝ) * (p : ℝ) - (p : ℝ) ^ 3| ≤
      (p : ℝ) * (8 * Real.sqrt (p : ℝ) ^ 3) := by
    have hreal : (((S.card : ℝ) * (p : ℝ) - (p : ℝ) ^ 3 : ℝ) : ℂ) =
        (S.card : ℂ) * (p : ℂ) - (p : ℂ) ^ 3 := by push_cast; ring
    rw [← Real.norm_eq_abs, ← Complex.norm_real, hreal]
    exact hnorm_le
  have hdiff : rhoCubicZero p - (p : ℝ)⁻¹ =
      ((S.card : ℝ) * (p : ℝ) - (p : ℝ) ^ 3) / (p : ℝ) ^ 4 := by
    rw [rhoCubicZero_of_neZero p]
    change ((p : ℝ) ^ 3)⁻¹ * (S.card : ℝ) - (p : ℝ)⁻¹ = _
    field_simp [hp_pos.ne']
  have hsqrt_pow : Real.sqrt (p : ℝ) ^ 3 = (p : ℝ) ^ ((3 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]
    norm_num
  have hp3_split : (p : ℝ) ^ (3 : ℕ) = (p : ℝ) ^ ((3 : ℝ) / 2) * (p : ℝ) ^ ((3 : ℝ) / 2) := by
    rw [← Real.rpow_add hp_pos, ← Real.rpow_natCast]
    norm_num
  rw [hdiff, abs_div, abs_of_pos (pow_pos hp_pos 4)]
  calc
    |(S.card : ℝ) * (p : ℝ) - (p : ℝ) ^ 3| / (p : ℝ) ^ 4
      ≤ ((p : ℝ) * (8 * Real.sqrt (p : ℝ) ^ 3)) / (p : ℝ) ^ 4 :=
        div_le_div_of_nonneg_right habs_num (by positivity)
    _ = 8 / (p : ℝ) ^ ((3 : ℝ) / 2) := by
        rw [hsqrt_pow]
        have hp32_ne : (p : ℝ) ^ ((3 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hp_pos _).ne'
        have h4 : (p : ℝ) ^ 4 = (p : ℝ) * ((p : ℝ) ^ ((3 : ℝ) / 2) * (p : ℝ) ^ ((3 : ℝ) / 2)) := by
          rw [← hp3_split]; ring
        rw [h4]
        field_simp [hp_pos.ne', hp32_ne]

/-- Dimension-one Selberg prime-density hypothesis for `rhoCubicZero` with empty bad-prime set,
constant $8$, and error exponent $3/2$. -/
theorem hasSelbergPrimeDensity_rhoCubicZero :
    Nat.HasSelbergPrimeDensity ∅ rhoCubicZero 1 8 ((3 : ℝ) / 2) := by
  rw [Nat.hasSelbergPrimeDensity_iff]
  refine ⟨by norm_num, by norm_num, fun p hp _ ↦ ?_⟩
  refine ⟨rhoCubicZero_pos hp.one_le, rhoCubicZero_lt_one hp.two_le, ?_⟩
  simpa [one_div] using abs_rhoCubicZero_prime_sub_inv_le hp

/-- Selberg weight $h(d) = \prod_{p \mid d} g(p) / (1 - g(p))$ associated to `rhoCubicZero`. -/
noncomputable def rhoCubicSelbergTerm (d : ℕ) : ℝ :=
  ∏ p ∈ d.primeFactors, (rhoCubicZero p / (1 - rhoCubicZero p))

theorem rhoCubicSelbergTerm_def (d : ℕ) :
    rhoCubicSelbergTerm d =
      ∏ p ∈ d.primeFactors, (rhoCubicZero p / (1 - rhoCubicZero p)) := by rfl

@[simp, grind =]
theorem rhoCubicSelbergTerm_one : rhoCubicSelbergTerm 1 = 1 := by
  simp [rhoCubicSelbergTerm_def]

theorem rhoCubicSelbergTerm_nonneg (d : ℕ) : 0 ≤ rhoCubicSelbergTerm d := by
  rw [rhoCubicSelbergTerm_def]
  exact Finset.prod_nonneg fun p _ ↦
    div_nonneg (rhoCubicZero_nonneg p) (sub_nonneg.mpr (rhoCubicZero_le_one p))

/-- Logarithmic Selberg denominator lower bound
$c \log z \le \sum_{d \mid P,\, d < z} h(d)$ for `rhoCubicSelbergTerm`. -/
theorem exists_pos_mul_log_le_sum_rhoCubicSelbergTerm :
    ∃ c : ℝ, 0 < c ∧ ∀ {P : ℕ}, Squarefree P → ∀ {z : ℝ}, 1 ≤ z →
      (∀ p : ℕ, p.Prime → (p : ℝ) < z → p ∣ P) →
      c * Real.log z ≤
        ∑ d ∈ P.divisors.filter (fun d : ℕ ↦ (d : ℝ) < z), rhoCubicSelbergTerm d := by
  obtain ⟨c, hc, hbound⟩ :=
    hasSelbergPrimeDensity_rhoCubicZero.exists_pos_mul_log_le_sum_selberg (by simp)
  exact ⟨c, hc, fun {P} hP {z} hz hPz ↦
    hbound hP (by simp) (fun d _ ↦ rhoCubicSelbergTerm_def d) hz (fun p hp hpz _ ↦ hPz p hp hpz)⟩

/-! ### 3. Section 5 Nonnegative Cubes Upper Bound -/

private lemma card_range_mul_zero_eq (q d : ℕ) (hd : 1 ≤ d) :
    (((Fintype.piFinset fun _ : Fin 3 ↦ Finset.range (q * d)).filter
        (fun y ↦ d ∣ y 0 ^ 3 + y 1 ^ 3 + y 2 ^ 3)).card : ℝ) =
      ((q * d : ℕ) : ℝ) ^ 3 * rhoCubicZero d := by
  have hd_pos : 0 < d := by omega
  have hcard_nat :
      ((Fintype.piFinset fun _ : Fin 3 ↦ Finset.range (q * d)).filter
          (fun y ↦ d ∣ y 0 ^ 3 + y 1 ^ 3 + y 2 ^ 3)).card =
        (Fintype.piFinset fun _ : Fin 3 ↦ Finset.range q).card *
          ((Fintype.piFinset fun _ : Fin 3 ↦ Finset.range d).filter
            (fun e ↦ (d : ℤ) ∣ sumThreeCubes (fun i ↦ (e i : ℤ)))).card := by
    rw [← Finset.card_product]
    refine Finset.card_bij
      (fun (y : Fin 3 → ℕ) _ ↦ (fun i ↦ y i / d, fun i ↦ y i % d)) ?_ ?_ ?_
    · intro y hy
      simp only [mem_filter, Fintype.mem_piFinset, mem_range] at hy
      refine Finset.mem_product.mpr ⟨?_, ?_⟩
      · simp only [Fintype.mem_piFinset, mem_range]
        intro i
        exact Nat.div_lt_of_lt_mul (by simpa [mul_comm] using hy.1 i)
      · simp only [mem_filter, Fintype.mem_piFinset, mem_range]
        refine ⟨fun i ↦ Nat.mod_lt _ hd_pos, ?_⟩
        rw [sumThreeCubes_def]
        have hcast :
            (d : ℤ) ∣ ((y 0 % d : ℕ) : ℤ) ^ 3 + ((y 1 % d : ℕ) : ℤ) ^ 3 +
              ((y 2 % d : ℕ) : ℤ) ^ 3 ↔
              d ∣ (y 0 % d) ^ 3 + (y 1 % d) ^ 3 + (y 2 % d) ^ 3 := by
          norm_cast
        rw [hcast]
        have hmod : y 0 ^ 3 + y 1 ^ 3 + y 2 ^ 3 ≡
            (y 0 % d) ^ 3 + (y 1 % d) ^ 3 + (y 2 % d) ^ 3 [MOD d] :=
          (((Nat.mod_modEq (y 0) d).symm.pow 3).add ((Nat.mod_modEq (y 1) d).symm.pow 3)).add
            ((Nat.mod_modEq (y 2) d).symm.pow 3)
        exact (Nat.ModEq.dvd_iff hmod (dvd_refl d)).mp hy.2
    · intro y₁ _ y₂ _ heq
      funext i
      have hq_eq : y₁ i / d = y₂ i / d := congrFun (congrArg Prod.fst heq) i
      have hr_eq : y₁ i % d = y₂ i % d := congrFun (congrArg Prod.snd heq) i
      rw [← Nat.div_add_mod (y₁ i) d, ← Nat.div_add_mod (y₂ i) d, hq_eq, hr_eq]
    · intro p hp
      rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
      simp only [Fintype.mem_piFinset, mem_range] at hp1
      simp only [mem_filter, Fintype.mem_piFinset, mem_range] at hp2
      refine ⟨fun i ↦ d * p.1 i + p.2 i, ?_, ?_⟩
      · simp only [mem_filter, Fintype.mem_piFinset, mem_range]
        refine ⟨fun i ↦ ?_, ?_⟩
        · have h1 : d * p.1 i + p.2 i < d * (p.1 i + 1) := by
            have := hp2.1 i; linarith
          have h2 : d * (p.1 i + 1) ≤ d * q := Nat.mul_le_mul_left d (hp1 i)
          linarith [mul_comm q d]
        · have hcast : d ∣ p.2 0 ^ 3 + p.2 1 ^ 3 + p.2 2 ^ 3 := by
            have h := hp2.2
            rw [sumThreeCubes_def] at h
            exact_mod_cast h
          have hmod_i : ∀ i : Fin 3, d * p.1 i + p.2 i ≡ p.2 i [MOD d] := fun i ↦ by
            rw [Nat.ModEq, Nat.mul_add_mod]
          have hmod : (d * p.1 0 + p.2 0) ^ 3 + (d * p.1 1 + p.2 1) ^ 3 +
              (d * p.1 2 + p.2 2) ^ 3 ≡ p.2 0 ^ 3 + p.2 1 ^ 3 + p.2 2 ^ 3 [MOD d] :=
            (((hmod_i 0).pow 3).add ((hmod_i 1).pow 3)).add ((hmod_i 2).pow 3)
          exact (Nat.ModEq.dvd_iff hmod (dvd_refl d)).mpr hcast
      · refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
        · dsimp only
          rw [Nat.mul_add_div hd_pos, Nat.div_eq_of_lt (hp2.1 i), add_zero]
        · dsimp only
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (hp2.1 i)]
  have hcard_q : (Fintype.piFinset fun _ : Fin 3 ↦ Finset.range q).card = q ^ 3 := by
    simp [Fintype.card_piFinset]
  rw [hcard_nat, hcard_q, Nat.cast_mul, card_modThreeBox_zero_eq d hd]
  push_cast
  ring

private lemma abs_card_range_zero_sub_le (N d : ℕ) (hd : 1 ≤ d) :
    |(((Fintype.piFinset fun _ : Fin 3 ↦ Finset.range N).filter
        (fun y ↦ d ∣ y 0 ^ 3 + y 1 ^ 3 + y 2 ^ 3)).card : ℝ) -
        rhoCubicZero d * (N : ℝ) ^ 3| ≤
      3 * (d : ℝ) * (N : ℝ) ^ 2 := by
  set q := N / d
  set s := q * d
  have hs_le : s ≤ N := Nat.div_mul_le_self N d
  have hsub_le : N - s ≤ d := by
    have hrem : N % d < d := Nat.mod_lt N (by omega)
    have hdiv : d * q + N % d = N := Nat.div_add_mod N d
    have hmul : q * d = d * q := mul_comm q d
    omega
  set BN := Fintype.piFinset fun _ : Fin 3 ↦ Finset.range N
  set Bs := Fintype.piFinset fun _ : Fin 3 ↦ Finset.range s
  set P : (Fin 3 → ℕ) → Prop := fun y ↦ d ∣ y 0 ^ 3 + y 1 ^ 3 + y 2 ^ 3
  have hBs_sub : Bs ⊆ BN := by
    intro y hy
    simp only [Bs, BN, Fintype.mem_piFinset, mem_range] at hy ⊢
    exact fun i ↦ lt_of_lt_of_le (hy i) hs_le
  have hcard_Bs_le : (Bs.filter P).card ≤ (BN.filter P).card :=
    Finset.card_le_card (Finset.filter_subset_filter P hBs_sub)
  have hcard_diff_le : (BN.filter P).card - (Bs.filter P).card ≤ N ^ 3 - s ^ 3 := by
    have hsub_f : Bs.filter P ⊆ BN.filter P := Finset.filter_subset_filter P hBs_sub
    have hsf : ((BN.filter P) \ (Bs.filter P)).card =
        (BN.filter P).card - (Bs.filter P).card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub_f]
    have hsb : (BN \ Bs).card = BN.card - Bs.card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hBs_sub]
    rw [← hsf]
    have hsdiff_sub : (BN.filter P) \ (Bs.filter P) ⊆ BN \ Bs := by
      intro y hy
      rcases Finset.mem_sdiff.mp hy with ⟨hyN, hyNotS⟩
      rw [Finset.mem_filter] at hyN hyNotS
      exact Finset.mem_sdiff.mpr ⟨hyN.1, fun hys ↦ hyNotS ⟨hys, hyN.2⟩⟩
    calc
      ((BN.filter P) \ (Bs.filter P)).card ≤ (BN \ Bs).card := Finset.card_le_card hsdiff_sub
      _ = BN.card - Bs.card := hsb
      _ = N ^ 3 - s ^ 3 := by simp [BN, Bs, Fintype.card_piFinset]
  have hCs_eq : ((Bs.filter P).card : ℝ) = rhoCubicZero d * (s : ℝ) ^ 3 := by
    rw [card_range_mul_zero_eq q d hd, mul_comm]
  have hs_le_R : (s : ℝ) ≤ (N : ℝ) := by exact_mod_cast hs_le
  have hs3_le_R : (s : ℝ) ^ 3 ≤ (N : ℝ) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg s) hs_le_R 3
  have hCN_ge : rhoCubicZero d * (s : ℝ) ^ 3 ≤ ((BN.filter P).card : ℝ) := by
    rw [← hCs_eq]; exact_mod_cast hcard_Bs_le
  have hCN_le : ((BN.filter P).card : ℝ) ≤
      rhoCubicZero d * (s : ℝ) ^ 3 + ((N : ℝ) ^ 3 - (s : ℝ) ^ 3) := by
    have h1 : (((BN.filter P).card - (Bs.filter P).card : ℕ) : ℝ) ≤
        ((N ^ 3 - s ^ 3 : ℕ) : ℝ) := by exact_mod_cast hcard_diff_le
    rw [Nat.cast_sub hcard_Bs_le, Nat.cast_sub (Nat.pow_le_pow_left hs_le 3), hCs_eq] at h1
    push_cast at h1
    linarith
  have hmain_ge : rhoCubicZero d * (s : ℝ) ^ 3 ≤ rhoCubicZero d * (N : ℝ) ^ 3 :=
    mul_le_mul_of_nonneg_left hs3_le_R (rhoCubicZero_nonneg d)
  have hmain_le : rhoCubicZero d * (N : ℝ) ^ 3 ≤
      rhoCubicZero d * (s : ℝ) ^ 3 + ((N : ℝ) ^ 3 - (s : ℝ) ^ 3) := by
    have hdiff_nn : 0 ≤ (N : ℝ) ^ 3 - (s : ℝ) ^ 3 := sub_nonneg.mpr hs3_le_R
    have h1 := mul_le_mul_of_nonneg_right (rhoCubicZero_le_one d) hdiff_nn
    linarith
  have habs_le_cube : |((BN.filter P).card : ℝ) - rhoCubicZero d * (N : ℝ) ^ 3| ≤
      (N : ℝ) ^ 3 - (s : ℝ) ^ 3 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have hsub_R : (N : ℝ) - (s : ℝ) ≤ (d : ℝ) := by
    have h1 : ((N - s : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast hsub_le
    rwa [Nat.cast_sub hs_le] at h1
  have hcube_bound : (N : ℝ) ^ 3 - (s : ℝ) ^ 3 ≤ 3 * (d : ℝ) * (N : ℝ) ^ 2 := by
    have hfac : (N : ℝ) ^ 3 - (s : ℝ) ^ 3 =
        ((N : ℝ) - (s : ℝ)) * ((N : ℝ) ^ 2 + (N : ℝ) * (s : ℝ) + (s : ℝ) ^ 2) := by ring
    rw [hfac]
    have hquad : (N : ℝ) ^ 2 + (N : ℝ) * (s : ℝ) + (s : ℝ) ^ 2 ≤ 3 * (N : ℝ) ^ 2 := by
      have hNs : (N : ℝ) * (s : ℝ) ≤ (N : ℝ) ^ 2 := by
        rw [sq]; exact mul_le_mul_of_nonneg_left hs_le_R (Nat.cast_nonneg N)
      have hs2 : (s : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg s) hs_le_R 2
      linarith
    have h1 := mul_le_mul hsub_R hquad (by positivity) (Nat.cast_nonneg d)
    linarith
  exact habs_le_cube.trans hcube_bound

private lemma tauThree_le_card_divisors_sq (d : ℕ) : Nat.tauThree d ≤ d.divisors.card ^ 2 := by
  rw [Nat.tauThree_eq_sum_divisors_card]
  calc
    ∑ a ∈ d.divisors, a.divisors.card
      ≤ ∑ _a ∈ d.divisors, d.divisors.card := by
        refine Finset.sum_le_sum fun a ha ↦ Finset.card_le_card ?_
        exact Nat.divisors_subset_of_dvd (Nat.ne_zero_of_mem_divisors ha)
          (Nat.dvd_of_mem_divisors ha)
    _ = d.divisors.card ^ 2 := by rw [Finset.sum_const, smul_eq_mul, sq]

private lemma rpow_nine_tenths_le_ten_div_log {x : ℝ} (hx : 2 ≤ x) :
    x ^ ((9 : ℝ) / 10) ≤ 10 * x / Real.log x := by
  have hx_pos : 0 < x := by linarith
  have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hlog_le : Real.log x ≤ 10 * x ^ ((1 : ℝ) / 10) := by
    have h := Real.log_le_rpow_div hx_pos.le (show (0 : ℝ) < 1 / 10 by norm_num)
    linarith
  rw [le_div_iff₀ hlog_pos]
  calc
    x ^ ((9 : ℝ) / 10) * Real.log x
      ≤ x ^ ((9 : ℝ) / 10) * (10 * x ^ ((1 : ℝ) / 10)) :=
        mul_le_mul_of_nonneg_left hlog_le (Real.rpow_nonneg hx_pos.le _)
    _ = 10 * (x ^ ((9 : ℝ) / 10) * x ^ ((1 : ℝ) / 10)) := by ring
    _ = 10 * x := by
        rw [← Real.rpow_add hx_pos]
        norm_num

private lemma nonnegCubesCount_le_cube_succ (n : ℕ) : nonnegCubesCount n ≤ (n + 1) ^ 3 := by
  rw [nonnegCubesCount_def]
  calc
    ((Fintype.piFinset fun _ : Fin 3 ↦ Finset.range (n + 1)).filter
        fun y : Fin 3 → ℕ ↦ y 0 ^ 3 + y 1 ^ 3 + y 2 ^ 3 = n).card
      ≤ (Fintype.piFinset fun _ : Fin 3 ↦ Finset.range (n + 1)).card := Finset.card_filter_le _ _
    _ = (n + 1) ^ 3 := by simp [Fintype.card_piFinset]

private lemma sum_nonnegCubesCount_large (c Cd : ℝ) (hc : 0 < c) (hCd : 0 < Cd)
    (hSel : ∀ {P : ℕ}, Squarefree P → ∀ {z : ℝ}, 1 ≤ z →
      (∀ p : ℕ, p.Prime → (p : ℝ) < z → p ∣ P) →
      c * Real.log z ≤
        ∑ d ∈ P.divisors.filter (fun d : ℕ ↦ (d : ℝ) < z), rhoCubicSelbergTerm d)
    (hDiv : ∀ n : ℕ, (n.divisors.card : ℝ) ≤ Cd * (n : ℝ) ^ ((1 : ℝ) / 200))
    {A : ℕ} (hA : 2 ^ 20 ≤ A) :
    ∑ p ∈ (Finset.Icc 1 A).filter Nat.Prime, (nonnegCubesCount p : ℝ) ≤
      (160 + 160 / c + 240 * Cd ^ 2) * (A : ℝ) / Real.log (A : ℝ) := by
  have hA2 : (2 : ℝ) ≤ (A : ℝ) := by
    have : 2 ≤ A := le_trans (by decide : 2 ≤ 2 ^ 20) hA
    exact_mod_cast this
  have hA_pos : (0 : ℝ) < (A : ℝ) := by linarith
  have hA1 : (1 : ℝ) ≤ (A : ℝ) := by linarith
  have hlogA_pos : 0 < Real.log (A : ℝ) := Real.log_pos (by linarith)
  set z : ℝ := (A : ℝ) ^ ((1 : ℝ) / 20)
  have hz2 : 2 ≤ z := by
    have h20 : ((2 : ℝ) ^ (20 : ℕ)) ≤ (A : ℝ) := by exact_mod_cast hA
    have h1 := Real.rpow_le_rpow (by positivity) h20 (show (0 : ℝ) ≤ 1 / 20 by norm_num)
    have h2 : ((2 : ℝ) ^ (20 : ℕ)) ^ ((1 : ℝ) / 20) = 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    linarith
  have hz1 : 1 ≤ z := by linarith
  have hz_pos : 0 < z := by linarith
  set D : ℝ := z ^ 2
  have hD_eq : D = (A : ℝ) ^ ((1 : ℝ) / 10) := by
    dsimp [D, z]
    rw [sq, ← Real.rpow_add hA_pos]
    norm_num
  have hD4 : 4 ≤ D := by nlinarith [hz2]
  have hD1 : 1 < D := by linarith
  have hsqrtD : Real.sqrt D = z := Real.sqrt_sq hz_pos.le
  set M : ℕ := ⌊(A : ℝ) ^ ((1 : ℝ) / 3)⌋₊
  have hA_cbrt_ge1 : 1 ≤ (A : ℝ) ^ ((1 : ℝ) / 3) :=
    Real.one_le_rpow hA1 (by norm_num)
  have hM_ge1 : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr <| by
    intro h0
    have hlt : (A : ℝ) ^ ((1 : ℝ) / 3) < (M : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [h0] at hlt
    norm_num at hlt
    linarith
  have hM_le : (M : ℝ) ≤ (A : ℝ) ^ ((1 : ℝ) / 3) := Nat.floor_le (by positivity)
  have hM_succ_gt : (A : ℝ) ^ ((1 : ℝ) / 3) < (M + 1 : ℝ) := Nat.lt_floor_add_one _
  have hM_succ_le : (M + 1 : ℝ) ≤ 2 * (A : ℝ) ^ ((1 : ℝ) / 3) := by
    have h1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge1
    linarith
  have hM_succ_cubed_le : (M + 1 : ℝ) ^ 3 ≤ 8 * (A : ℝ) := by
    calc
      (M + 1 : ℝ) ^ 3 ≤ (2 * (A : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 :=
        pow_le_pow_left₀ (by positivity) hM_succ_le 3
      _ = 8 * ((A : ℝ) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) := by ring
      _ = 8 * (A : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hA_pos.le]
          norm_num
  have hM_succ_sq_le : (M + 1 : ℝ) ^ 2 ≤ 4 * (A : ℝ) ^ ((2 : ℝ) / 3) := by
    calc
      (M + 1 : ℝ) ^ 2 ≤ (2 * (A : ℝ) ^ ((1 : ℝ) / 3)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hM_succ_le 2
      _ = 4 * ((A : ℝ) ^ ((1 : ℝ) / 3)) ^ (2 : ℕ) := by ring
      _ = 4 * (A : ℝ) ^ ((2 : ℝ) / 3) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hA_pos.le]
          norm_num
  have hA_lt_Msucc3 : A < (M + 1) ^ 3 := by
    have hR : (A : ℝ) < ((M + 1 : ℝ)) ^ 3 := by
      have h1 : ((A : ℝ) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) = (A : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hA_pos.le]
        norm_num
      rw [← h1]
      exact pow_lt_pow_left₀ hM_succ_gt (by positivity) (by norm_num)
    exact_mod_cast hR
  set primesLt := (Finset.range ⌈z⌉₊).filter Nat.Prime
  set P : ℕ := ∏ p ∈ primesLt, p
  have hP_sq : Squarefree P := by
    refine Finset.squarefree_prod_of_pairwise_isCoprime ?_ ?_
    · intro p hp q hq hpq
      exact Nat.coprime_iff_isRelPrime.mp
        ((Nat.coprime_primes (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2).mpr hpq)
    · intro p hp
      exact (Finset.mem_filter.mp hp).2.squarefree
  have hPz : ∀ p : ℕ, p.Prime → (p : ℝ) < z → p ∣ P := fun p hp hpz ↦ by
    refine Finset.dvd_prod_of_mem _ ?_
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_ceil.mpr hpz), hp⟩
  set B := Fintype.piFinset fun _ : Fin 3 ↦ Finset.range (M + 1)
  set Aset := Finset.Icc 0 (3 * (M + 1) ^ 3)
  let a : ℕ → ℝ := fun n ↦
    ((B.filter fun y : Fin 3 → ℕ ↦ y 0 ^ 3 + y 1 ^ 3 + y 2 ^ 3 = n).card : ℝ)
  have ha_nn : ∀ n : ℕ, 0 ≤ a n := fun _ ↦ Nat.cast_nonneg _
  have hsum_dvd : ∀ d : ℕ,
      (∑ n ∈ Aset, if d ∣ n then a n else 0) =
        ((B.filter fun y : Fin 3 → ℕ ↦ d ∣ y 0 ^ 3 + y 1 ^ 3 + y 2 ^ 3).card : ℝ) := by
    intro d
    dsimp only [a]
    simp_rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_filter]
    have hpush :
        (∑ n ∈ Aset, if d ∣ n then
            (∑ y ∈ B, if y 0 ^ 3 + y 1 ^ 3 + y 2 ^ 3 = n then (1 : ℝ) else 0) else 0) =
          ∑ n ∈ Aset, ∑ y ∈ B,
            if d ∣ n then (if y 0 ^ 3 + y 1 ^ 3 + y 2 ^ 3 = n then (1 : ℝ) else 0) else 0 :=
      Finset.sum_congr rfl fun n _ ↦ by split_ifs <;> simp
    rw [hpush, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    have hy_mem : y 0 ^ 3 + y 1 ^ 3 + y 2 ^ 3 ∈ Aset := by
      simp only [B, Fintype.mem_piFinset, mem_range] at hy
      have h0 : y 0 ^ 3 ≤ (M + 1) ^ 3 := Nat.pow_le_pow_left (hy 0).le 3
      have h1 : y 1 ^ 3 ≤ (M + 1) ^ 3 := Nat.pow_le_pow_left (hy 1).le 3
      have h2 : y 2 ^ 3 ≤ (M + 1) ^ 3 := Nat.pow_le_pow_left (hy 2).le 3
      exact Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩
    have hinner :
        (∑ n ∈ Aset, if d ∣ n then (if y 0 ^ 3 + y 1 ^ 3 + y 2 ^ 3 = n then (1 : ℝ) else 0)
            else 0) =
          if d ∣ y 0 ^ 3 + y 1 ^ 3 + y 2 ^ 3 then 1 else 0 := by
      rw [Finset.sum_eq_single (y 0 ^ 3 + y 1 ^ 3 + y 2 ^ 3)]
      · simp
      · intro n _ hne
        split_ifs with hd hyn
        · exact absurd hyn.symm hne
        · rfl
        · rfl
      · intro hnot; exact absurd hy_mem hnot
    exact hinner
  set primesA := (Finset.Icc 1 A).filter Nat.Prime
  have hsplit_primes :
      (∑ p ∈ primesA, (nonnegCubesCount p : ℝ)) =
        (∑ p ∈ primesA.filter (fun p ↦ p < ⌈z⌉₊), (nonnegCubesCount p : ℝ)) +
          ∑ p ∈ primesA.filter (fun p ↦ ¬ p < ⌈z⌉₊), (nonnegCubesCount p : ℝ) :=
    (Finset.sum_filter_add_sum_filter_not primesA (fun p ↦ p < ⌈z⌉₊) _).symm
  have hceil_z_le : (⌈z⌉₊ : ℝ) ≤ 2 * z := by
    have h := Nat.ceil_lt_add_one hz_pos.le
    linarith
  have hsmall_primes :
      (∑ p ∈ primesA.filter (fun p ↦ p < ⌈z⌉₊), (nonnegCubesCount p : ℝ)) ≤
        160 * (A : ℝ) / Real.log (A : ℝ) := by
    have hterm : ∀ p ∈ primesA.filter (fun p ↦ p < ⌈z⌉₊),
        (nonnegCubesCount p : ℝ) ≤ (2 * z) ^ 3 := fun p hp ↦ by
      have hp_lt : p < ⌈z⌉₊ := (Finset.mem_filter.mp hp).2
      have hp1_le : (p + 1 : ℝ) ≤ 2 * z := by
        have h1 : p + 1 ≤ ⌈z⌉₊ := hp_lt
        have h2 : ((p + 1 : ℕ) : ℝ) ≤ (⌈z⌉₊ : ℝ) := by exact_mod_cast h1
        push_cast at h2
        linarith
      calc
        (nonnegCubesCount p : ℝ) ≤ ((p + 1) ^ 3 : ℕ) := by
          exact_mod_cast nonnegCubesCount_le_cube_succ p
        _ = (p + 1 : ℝ) ^ 3 := by push_cast; ring
        _ ≤ (2 * z) ^ 3 := pow_le_pow_left₀ (by positivity) hp1_le 3
    have hcard_le : ((primesA.filter (fun p ↦ p < ⌈z⌉₊)).card : ℝ) ≤ 2 * z := by
      have hsub : primesA.filter (fun p ↦ p < ⌈z⌉₊) ⊆ Finset.range ⌈z⌉₊ := fun p hp ↦
        Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
      have h1 : (primesA.filter (fun p ↦ p < ⌈z⌉₊)).card ≤ ⌈z⌉₊ := by
        simpa using Finset.card_le_card hsub
      exact (show ((primesA.filter (fun p ↦ p < ⌈z⌉₊)).card : ℝ) ≤ (⌈z⌉₊ : ℝ) by
        exact_mod_cast h1).trans hceil_z_le
    calc
      ∑ p ∈ primesA.filter (fun p ↦ p < ⌈z⌉₊), (nonnegCubesCount p : ℝ)
        ≤ ∑ _p ∈ primesA.filter (fun p ↦ p < ⌈z⌉₊), (2 * z) ^ 3 := Finset.sum_le_sum hterm
      _ = ((primesA.filter (fun p ↦ p < ⌈z⌉₊)).card : ℝ) * (2 * z) ^ 3 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * z) * (2 * z) ^ 3 := mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = 16 * z ^ (4 : ℕ) := by ring
      _ = 16 * (A : ℝ) ^ ((1 : ℝ) / 5) := by
          dsimp [z]
          rw [← Real.rpow_natCast, ← Real.rpow_mul hA_pos.le]
          norm_num
      _ ≤ 16 * (A : ℝ) ^ ((9 : ℝ) / 10) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hA1 (by norm_num)) (by norm_num)
      _ ≤ 16 * (10 * (A : ℝ) / Real.log (A : ℝ)) :=
          mul_le_mul_of_nonneg_left (rpow_nine_tenths_le_ten_div_log hA2) (by norm_num)
      _ = 160 * (A : ℝ) / Real.log (A : ℝ) := by ring
  have hlarge_to_sift :
      (∑ p ∈ primesA.filter (fun p ↦ ¬ p < ⌈z⌉₊), (nonnegCubesCount p : ℝ)) ≤
        ∑ n ∈ Aset, if P.Coprime n then a n else 0 := by
    have hsub : primesA.filter (fun p ↦ ¬ p < ⌈z⌉₊) ⊆ Aset := by
      intro p hp
      have hpA : p ≤ A :=
        (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).2
      exact Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩
    calc
      ∑ p ∈ primesA.filter (fun p ↦ ¬ p < ⌈z⌉₊), (nonnegCubesCount p : ℝ)
        ≤ ∑ p ∈ primesA.filter (fun p ↦ ¬ p < ⌈z⌉₊), if P.Coprime p then a p else 0 := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          rcases Finset.mem_filter.mp hp with ⟨hpA, hp_ge⟩
          rcases Finset.mem_filter.mp hpA with ⟨hpIcc, hp_prime⟩
          have hp_le_A : p ≤ A := (Finset.mem_Icc.mp hpIcc).2
          have hcop : P.Coprime p := by
            refine Nat.Coprime.prod_left fun q hq ↦ ?_
            rcases Finset.mem_filter.mp hq with ⟨hq_lt, hq_prime⟩
            rw [Finset.mem_range] at hq_lt
            exact (Nat.coprime_primes hq_prime hp_prime).mpr (by omega)
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hcop h]
          rw [nonnegCubesCount_def]
          dsimp only [a]
          exact_mod_cast Finset.card_le_card fun y hy ↦ by
            rcases Finset.mem_filter.mp hy with ⟨_, hy_sum⟩
            refine Finset.mem_filter.mpr ⟨?_, hy_sum⟩
            rw [Fintype.mem_piFinset]
            intro i
            rw [Finset.mem_range]
            have hyi3 : y i ^ 3 ≤ A := by
              have hle : y i ^ 3 ≤ y 0 ^ 3 + y 1 ^ 3 + y 2 ^ 3 := by
                fin_cases i <;> dsimp <;> omega
              omega
            have hyi_le : (y i : ℝ) ≤ (A : ℝ) ^ ((1 : ℝ) / 3) := by
              have hR : ((y i : ℝ) ^ (3 : ℕ)) ≤ (A : ℝ) := by exact_mod_cast hyi3
              have h1 := Real.rpow_le_rpow (by positivity) hR (show (0 : ℝ) ≤ 1 / 3 by norm_num)
              have h2 : ((y i : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) = (y i : ℝ) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
                norm_num
              linarith
            exact Nat.lt_succ_of_le (Nat.le_floor hyi_le)
      _ ≤ ∑ n ∈ Aset, if P.Coprime n then a n else 0 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ ↦ by
            split_ifs
            · exact ha_nn n
            · exact le_rfl
  let r : ℕ → ℝ := fun d ↦
    (∑ n ∈ Aset, if d ∣ n then a n else 0) - rhoCubicZero d * (M + 1 : ℝ) ^ 3
  have hsieve := Finset.siftedSum_le_div_sum_selberg_add Aset ha_nn hP_sq (S := ∅) (by simp)
    (by simp) ((M + 1 : ℝ) ^ 3) (g := rhoCubicZero) (h := rhoCubicSelbergTerm) (r := r)
    rhoCubicZero_one
    (fun d₁ d₂ _ _ _ _ hcop ↦ rhoCubicZero_mul_of_coprime hcop)
    (fun p hp _ ↦ rhoCubicZero_pos hp.one_le)
    (fun p hp _ ↦ rhoCubicZero_lt_one hp.two_le)
    (fun d _ ↦ rhoCubicSelbergTerm_def d)
    (fun d _ ↦ by dsimp [r]; ring) hD1
  rw [hsqrtD] at hsieve
  have hmain_term :
      (M + 1 : ℝ) ^ 3 *
        (∑ d ∈ P.divisors.filter (fun d : ℕ ↦ (d : ℝ) < z), rhoCubicSelbergTerm d)⁻¹ ≤
        (160 / c) * (A : ℝ) / Real.log (A : ℝ) := by
    have hden := hSel hP_sq hz1 hPz
    have hlogz : Real.log z = ((1 : ℝ) / 20) * Real.log (A : ℝ) := by
      dsimp [z]
      rw [Real.log_rpow hA_pos]
    have hc_logz_pos : 0 < c * Real.log z := by
      rw [hlogz]; positivity
    have hinv_le :
        (∑ d ∈ P.divisors.filter (fun d : ℕ ↦ (d : ℝ) < z), rhoCubicSelbergTerm d)⁻¹ ≤
          (c * Real.log z)⁻¹ :=
      inv_anti₀ hc_logz_pos hden
    calc
      (M + 1 : ℝ) ^ 3 *
          (∑ d ∈ P.divisors.filter (fun d : ℕ ↦ (d : ℝ) < z), rhoCubicSelbergTerm d)⁻¹
        ≤ (8 * (A : ℝ)) * (c * Real.log z)⁻¹ :=
          mul_le_mul hM_succ_cubed_le hinv_le (inv_nonneg.mpr (hc_logz_pos.le.trans hden))
            (by positivity)
      _ = (160 / c) * (A : ℝ) / Real.log (A : ℝ) := by
          rw [hlogz]
          field_simp [hc.ne', hlogA_pos.ne']
          ring
  have herr_term :
      (∑ d ∈ P.divisors.filter (fun d : ℕ ↦ (d : ℝ) < D), (Nat.tauThree d : ℝ) * |r d|) ≤
        (240 * Cd ^ 2) * (A : ℝ) / Real.log (A : ℝ) := by
    have hterm : ∀ d ∈ P.divisors.filter (fun d : ℕ ↦ (d : ℝ) < D),
        (Nat.tauThree d : ℝ) * |r d| ≤
          12 * Cd ^ 2 * D ^ ((101 : ℝ) / 100) * (A : ℝ) ^ ((2 : ℝ) / 3) := by
      intro d hd
      rcases Finset.mem_filter.mp hd with ⟨hdP, hdD⟩
      have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hdP
      have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
      have htau : (Nat.tauThree d : ℝ) ≤ Cd ^ 2 * D ^ ((1 : ℝ) / 100) := by
        have h1 : (Nat.tauThree d : ℝ) ≤ (d.divisors.card : ℝ) ^ 2 := by
          exact_mod_cast tauThree_le_card_divisors_sq d
        have h2 : (d.divisors.card : ℝ) ^ 2 ≤ (Cd * (d : ℝ) ^ ((1 : ℝ) / 200)) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) (hDiv d) 2
        have h3 : (Cd * (d : ℝ) ^ ((1 : ℝ) / 200)) ^ 2 = Cd ^ 2 * (d : ℝ) ^ ((1 : ℝ) / 100) := by
          rw [mul_pow, ← Real.rpow_natCast ((d : ℝ) ^ ((1 : ℝ) / 200)) 2, ← Real.rpow_mul hd_nn]
          norm_num
        have h4 : (d : ℝ) ^ ((1 : ℝ) / 100) ≤ D ^ ((1 : ℝ) / 100) :=
          Real.rpow_le_rpow hd_nn hdD.le (by norm_num)
        exact h1.trans (h2.trans (h3.le.trans (mul_le_mul_of_nonneg_left h4 (by positivity))))
      have hrem : |r d| ≤ 12 * D * (A : ℝ) ^ ((2 : ℝ) / 3) := by
        have hr1 : |r d| ≤ 3 * (d : ℝ) * (M + 1 : ℝ) ^ 2 := by
          dsimp only [r]
          rw [hsum_dvd d]
          have h := abs_card_range_zero_sub_le (M + 1) d hd1
          simpa [B] using h
        calc
          |r d| ≤ 3 * (d : ℝ) * (M + 1 : ℝ) ^ 2 := hr1
          _ ≤ 3 * D * (4 * (A : ℝ) ^ ((2 : ℝ) / 3)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hdD.le (by norm_num)) hM_succ_sq_le
                (by positivity) (by positivity)
          _ = 12 * D * (A : ℝ) ^ ((2 : ℝ) / 3) := by ring
      calc
        (Nat.tauThree d : ℝ) * |r d|
          ≤ (Cd ^ 2 * D ^ ((1 : ℝ) / 100)) * (12 * D * (A : ℝ) ^ ((2 : ℝ) / 3)) :=
            mul_le_mul htau hrem (abs_nonneg _) (by positivity)
        _ = 12 * Cd ^ 2 * (D ^ ((1 : ℝ) / 100) * D ^ (1 : ℝ)) * (A : ℝ) ^ ((2 : ℝ) / 3) := by
            rw [Real.rpow_one]; ring
        _ = 12 * Cd ^ 2 * D ^ ((101 : ℝ) / 100) * (A : ℝ) ^ ((2 : ℝ) / 3) := by
            rw [← Real.rpow_add (by linarith)]
            norm_num
    have hcard_le :
        ((P.divisors.filter (fun d : ℕ ↦ (d : ℝ) < D)).card : ℝ) ≤ 2 * D := by
      have hsub : P.divisors.filter (fun d : ℕ ↦ (d : ℝ) < D) ⊆ Finset.range ⌈D⌉₊ := fun d hd ↦
        Finset.mem_range.mpr (Nat.lt_ceil.mpr (Finset.mem_filter.mp hd).2)
      have h1 : (P.divisors.filter (fun d : ℕ ↦ (d : ℝ) < D)).card ≤ ⌈D⌉₊ := by
        simpa using Finset.card_le_card hsub
      have h2 : ((P.divisors.filter (fun d : ℕ ↦ (d : ℝ) < D)).card : ℝ) ≤ (⌈D⌉₊ : ℝ) := by
        exact_mod_cast h1
      have h3 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ D by linarith)
      linarith
    calc
      ∑ d ∈ P.divisors.filter (fun d : ℕ ↦ (d : ℝ) < D), (Nat.tauThree d : ℝ) * |r d|
        ≤ ∑ _d ∈ P.divisors.filter (fun d : ℕ ↦ (d : ℝ) < D),
            12 * Cd ^ 2 * D ^ ((101 : ℝ) / 100) * (A : ℝ) ^ ((2 : ℝ) / 3) :=
          Finset.sum_le_sum hterm
      _ = ((P.divisors.filter (fun d : ℕ ↦ (d : ℝ) < D)).card : ℝ) *
            (12 * Cd ^ 2 * D ^ ((101 : ℝ) / 100) * (A : ℝ) ^ ((2 : ℝ) / 3)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * D) * (12 * Cd ^ 2 * D ^ ((101 : ℝ) / 100) * (A : ℝ) ^ ((2 : ℝ) / 3)) :=
          mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = 24 * Cd ^ 2 * (D ^ (1 : ℝ) * D ^ ((101 : ℝ) / 100)) * (A : ℝ) ^ ((2 : ℝ) / 3) := by
          rw [Real.rpow_one]; ring
      _ = 24 * Cd ^ 2 * ((A : ℝ) ^ ((201 : ℝ) / 1000 + (2 : ℝ) / 3)) := by
          rw [← Real.rpow_add (by linarith), hD_eq, ← Real.rpow_mul hA_pos.le,
            mul_assoc (24 * Cd ^ 2), ← Real.rpow_add hA_pos]
          norm_num
      _ ≤ 24 * Cd ^ 2 * (A : ℝ) ^ ((9 : ℝ) / 10) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hA1 (by norm_num))
            (by positivity)
      _ ≤ 24 * Cd ^ 2 * (10 * (A : ℝ) / Real.log (A : ℝ)) :=
          mul_le_mul_of_nonneg_left (rpow_nine_tenths_le_ten_div_log hA2) (by positivity)
      _ = (240 * Cd ^ 2) * (A : ℝ) / Real.log (A : ℝ) := by ring
  rw [hsplit_primes]
  have hlarge : (∑ p ∈ primesA.filter (fun p ↦ ¬ p < ⌈z⌉₊), (nonnegCubesCount p : ℝ)) ≤
      (160 / c) * (A : ℝ) / Real.log (A : ℝ) + (240 * Cd ^ 2) * (A : ℝ) / Real.log (A : ℝ) :=
    hlarge_to_sift.trans (hsieve.trans (add_le_add hmain_term herr_term))
  calc
    (∑ p ∈ primesA.filter (fun p ↦ p < ⌈z⌉₊), (nonnegCubesCount p : ℝ)) +
        ∑ p ∈ primesA.filter (fun p ↦ ¬ p < ⌈z⌉₊), (nonnegCubesCount p : ℝ)
      ≤ 160 * (A : ℝ) / Real.log (A : ℝ) +
          ((160 / c) * (A : ℝ) / Real.log (A : ℝ) +
            (240 * Cd ^ 2) * (A : ℝ) / Real.log (A : ℝ)) := add_le_add hsmall_primes hlarge
    _ = (160 + 160 / c + 240 * Cd ^ 2) * (A : ℝ) / Real.log (A : ℝ) := by ring

/-- Section 5 Selberg sieve upper bound for nonnegative cubes:
$\sum_{p \le A} r_3(p) \ll A / \log A$ uniformly over all integers $A \ge 2$. -/
theorem exists_pos_sum_primes_nonnegCubesCount_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {A : ℕ}, 2 ≤ A →
      ∑ p ∈ (Finset.Icc 1 A).filter Nat.Prime, (nonnegCubesCount p : ℝ) ≤
        C * (A : ℝ) / Real.log (A : ℝ) := by
  obtain ⟨c, hc, hSel⟩ := exists_pos_mul_log_le_sum_rhoCubicSelbergTerm
  obtain ⟨Cd, hCd, hDiv⟩ :=
    TauCeti.exists_pos_card_divisors_le_rpow (ε := (1 : ℝ) / 200) (by norm_num)
  set C_large : ℝ := 160 + 160 / c + 240 * Cd ^ 2
  set N0 : ℕ := 2 ^ 20
  have hlogN0_pos : 0 < Real.log (N0 : ℝ) :=
    Real.log_pos (by exact_mod_cast (by decide : 1 < 2 ^ 20))
  set C_small : ℝ := ((N0 : ℝ) * ((N0 + 1 : ℝ) ^ 3)) * Real.log (N0 : ℝ) / 2
  have hC_small_pos : 0 < C_small := by positivity
  have hC_large_pos : 0 < C_large := by positivity
  refine ⟨max C_small C_large, lt_of_lt_of_le hC_large_pos (le_max_right _ _), fun {A} hA ↦ ?_⟩
  have hA2 : (2 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
  have hlogA_pos : 0 < Real.log (A : ℝ) := Real.log_pos (by linarith)
  by_cases hbig : N0 ≤ A
  · refine (sum_nonnegCubesCount_large c Cd hc hCd hSel hDiv hbig).trans ?_
    refine div_le_div_of_nonneg_right ?_ hlogA_pos.le
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)
  · have hA_le_N0 : (A : ℝ) ≤ (N0 : ℝ) := by exact_mod_cast (show A ≤ N0 by omega)
    have hsum_le :
        (∑ p ∈ (Finset.Icc 1 A).filter Nat.Prime, (nonnegCubesCount p : ℝ)) ≤
          (N0 : ℝ) * (N0 + 1 : ℝ) ^ 3 := by
      calc
        ∑ p ∈ (Finset.Icc 1 A).filter Nat.Prime, (nonnegCubesCount p : ℝ)
          ≤ ∑ _p ∈ (Finset.Icc 1 A).filter Nat.Prime, (N0 + 1 : ℝ) ^ 3 := by
            refine Finset.sum_le_sum fun p hp ↦ ?_
            have hp_le : p ≤ N0 := by
              have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
              omega
            calc
              (nonnegCubesCount p : ℝ) ≤ ((p + 1) ^ 3 : ℕ) := by
                exact_mod_cast nonnegCubesCount_le_cube_succ p
              _ = (p + 1 : ℝ) ^ 3 := by push_cast; ring
              _ ≤ (N0 + 1 : ℝ) ^ 3 :=
                pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.succ_le_succ hp_le) 3
        _ = (((Finset.Icc 1 A).filter Nat.Prime).card : ℝ) * (N0 + 1 : ℝ) ^ 3 := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (N0 : ℝ) * (N0 + 1 : ℝ) ^ 3 := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have hcard : ((Finset.Icc 1 A).filter Nat.Prime).card ≤ N0 :=
              (Finset.card_filter_le _ _).trans (by simp; omega)
            exact_mod_cast hcard
    have hlog_le : Real.log (A : ℝ) ≤ Real.log (N0 : ℝ) :=
      Real.log_le_log (by linarith) hA_le_N0
    have hfrac_le : 2 / Real.log (N0 : ℝ) ≤ (A : ℝ) / Real.log (A : ℝ) := by
      rw [div_le_div_iff₀ hlogN0_pos hlogA_pos]
      calc
        2 * Real.log (A : ℝ) ≤ (A : ℝ) * Real.log (A : ℝ) :=
          mul_le_mul_of_nonneg_right hA2 hlogA_pos.le
        _ ≤ (A : ℝ) * Real.log (N0 : ℝ) := mul_le_mul_of_nonneg_left hlog_le (by linarith)
    calc
      ∑ p ∈ (Finset.Icc 1 A).filter Nat.Prime, (nonnegCubesCount p : ℝ)
        ≤ (N0 : ℝ) * (N0 + 1 : ℝ) ^ 3 := hsum_le
      _ = C_small * (2 / Real.log (N0 : ℝ)) := by
          dsimp only [C_small]
          field_simp [hlogN0_pos.ne']
      _ ≤ C_small * ((A : ℝ) / Real.log (A : ℝ)) :=
          mul_le_mul_of_nonneg_left hfrac_le hC_small_pos.le
      _ = C_small * (A : ℝ) / Real.log (A : ℝ) := by ring
      _ ≤ max C_small C_large * (A : ℝ) / Real.log (A : ℝ) := by
          refine div_le_div_of_nonneg_right ?_ hlogA_pos.le
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)

end Papers.arxiv_2304_08674
