module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesca Aicardi, "Fuss-Catalan
   Triangles", arXiv:2310.07317 (v1), https://arxiv.org/abs/2310.07317v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Analytic.LagrangeInversion
public import PaperLib.Combinatorics.Enumerative.BallotPath.SlopeBallot
public import PaperLib.Combinatorics.Enumerative.NoncrossingPartition.BoxedConvolution
public import Papers.arxiv_2310_07317.Triangle

import Mathlib.Tactic.FieldSimp

/-!
# Fuss–Catalan Triangle Row Sums and Closed Formulas (`arXiv:2310.07317v1`, Sections 1–2)

Power-series representation, Proposition `P3` row-sum identity (`f3`), Catalan-triangle
row-sum specialization, Remark `formul` explicit binomial formula and slope-$1/(p-1)$
lattice-path enumeration, and the `Nat.raneyCatalan` / `Nat.fussCatalan` bridge from Sections 1–2
of Francesca Aicardi, *"Fuss-Catalan Triangles"* (`arXiv:2310.07317v1`).

## Main declarations

- `fussCatalanTriangle_eq_coeff_raneyCatalanSeries_pow`: power-series representation
  $T^p(n, k) = [X^k] G_p(X)^{(p - 1)(n - k)}$ for $k \le n$ and $p \ge 1$.
- `sum_fussCatalanTriangle_eq_raneyCatalan`: Proposition `P3`, row sum
  $\sum_{k=0}^n T^p(n, k) = A^p_n$.
- `sum_fussCatalanTriangle_two_eq_catalan`: Section 1 row sum $\sum_{k=0}^n T^2(n, k) = C_n$.
- `mul_fussCatalanTriangle_eq`, `fussCatalanTriangle_eq_div`, `cast_fussCatalanTriangle_eq_rat`,
  `card_isSlopeSubdiagonal_eq_fussCatalanTriangle`: Remark `formul` explicit formula and
  slope-$1/(p-1)$ lattice path enumeration.
- `card_isSlopeSubdiagonal_formul_boundary_ne`, `rat_formul_boundary_nonunique`: boundary
  counterexamples at $(p, n, k) = (2, 0, 0)$ and $(1, 1, 0)$ showing $p \ge 2$ and $n \ge 1$ are
  essential in Remark `formul`.
- `raneyCatalan_eq_fussCatalan_sub_one`: bridge between `Nat.raneyCatalan p n` and
  `Nat.fussCatalan (p - 1) n`.

## Source correspondence

- `fusscatalantrianglesK.tex`:
  - Section 1 (Catalan row sum): `sum_fussCatalanTriangle_two_eq_catalan`.
  - Proposition `\ref{P3}` (`\ref{f3}`): `sum_fussCatalanTriangle_eq_raneyCatalan`.
  - Remark `\ref{formul}`: `mul_fussCatalanTriangle_eq`, `fussCatalanTriangle_eq_div`,
    `cast_fussCatalanTriangle_eq_rat`, `card_isSlopeSubdiagonal_eq_fussCatalanTriangle`,
    `card_isSlopeSubdiagonal_formul_boundary_ne`, `rat_formul_boundary_nonunique`.

## Formalization Notes

- Remark `formul` omits the hypotheses $p \ge 2, n \ge 1$ for its division and lattice-path
  formulas: at $(p, n, k) = (2, 0, 0)$ and $(1, 1, 0)$, the denominator $(p - 1) n + k$ vanishes
  and the endpoint $((p - 1) n - 1, k) = (-1, 0)$ has zero lattice paths, whereas $T^p(n, 0) = 1$
  (`card_isSlopeSubdiagonal_formul_boundary_ne`, `rat_formul_boundary_nonunique`). The
  denominator-free multiplicative form `mul_fussCatalanTriangle_eq` holds for all
  $p \ge 1, k \le n$.
-/

public section

namespace Papers.arxiv_2310_07317

open Finset PowerSeries PaperLib

private lemma coeff_raneyCatalanSeries_pow_rec_E3 {p : ℕ} (hp : 1 ≤ p) (n k : ℕ)
    (hk : k < n + 1) :
    ((coeff k ((raneyCatalanSeries p : ℕ⟦X⟧) ^ ((p - 1) * (n + 1 - k))) : ℕ) : ℤ) =
      ((coeff k ((raneyCatalanSeries p : ℕ⟦X⟧) ^ ((p - 1) * (n - k))) : ℕ) : ℤ) +
        ∑ j ∈ Icc 1 (p - 1),
          (-1 : ℤ) ^ (j - 1) * ((p - 1).choose j : ℤ) *
            (if j ≤ k then
              ((coeff (k - j)
                ((raneyCatalanSeries p : ℕ⟦X⟧) ^ ((p - 1) * (n + 1 - (k - j)))) : ℕ) : ℤ)
            else 0) := by
  let G : ℤ⟦X⟧ := (raneyCatalanSeries p).map (Nat.castRingHom ℤ)
  have hG : G = 1 + X * G ^ p := by
    simpa [G, map_add, map_mul, map_pow] using
      congrArg (map (Nat.castRingHom ℤ)) (raneyCatalanSeries_eq_one_add_X_mul_pow p)
  have hcast_coeff : ∀ e i : ℕ,
      ((coeff i ((raneyCatalanSeries p : ℕ⟦X⟧) ^ e) : ℕ) : ℤ) = coeff i (G ^ e) := fun e i ↦ by
    dsimp only [G]
    rw [← map_pow, coeff_map]
    rfl
  simp_rw [hcast_coeff]
  let a : ℕ := (p - 1) * (n - k)
  have ha : (p - 1) * (n + 1 - k) = a + (p - 1) := by
    have : n + 1 - k = (n - k) + 1 := by omega
    rw [this, mul_add, mul_one]
  have hbin : (1 - X * G ^ (p - 1)) ^ (p - 1) =
      ∑ j ∈ range p,
        C ((-1 : ℤ) ^ j * ((p - 1).choose j : ℤ)) * X ^ j * G ^ ((p - 1) * j) := by
    rw [sub_eq_add_neg, add_comm, add_pow, show p - 1 + 1 = p by omega]
    refine sum_congr rfl fun j _ ↦ ?_
    have hpow : (-(X * G ^ (p - 1)) : ℤ⟦X⟧) ^ j =
        C ((-1 : ℤ) ^ j) * X ^ j * G ^ ((p - 1) * j) := by
      rw [neg_eq_neg_one_mul, mul_pow, mul_pow, ← pow_mul]
      have hneg1 : (-1 : ℤ⟦X⟧) ^ j = C ((-1 : ℤ) ^ j) := by
        rw [map_pow, map_neg, map_one]
      rw [hneg1]
      ring
    rw [one_pow, mul_one, hpow, map_mul, map_natCast]
    ring
  have hG_inv : G * (1 - X * G ^ (p - 1)) = 1 := by
    have hpow : G * (X * G ^ (p - 1)) = X * G ^ p := by
      conv_rhs => rw [show p = (p - 1) + 1 by omega, pow_succ']
      ring
    rw [mul_sub, mul_one, hpow]
    calc
      G - X * G ^ p = (1 + X * G ^ p) - X * G ^ p := by conv_lhs => lhs; rw [hG]
      _ = 1 := by ring
  have hprod_one : G ^ (a + (p - 1)) * (1 - X * G ^ (p - 1)) ^ (p - 1) = G ^ a := by
    rw [pow_add, mul_assoc, ← mul_pow, hG_inv, one_pow, mul_one]
  have hcoeff := congrArg (coeff k) hprod_one
  rw [hbin, mul_sum] at hcoeff
  have hsum :
      coeff k (∑ j ∈ range p,
        G ^ (a + (p - 1)) *
          (C ((-1 : ℤ) ^ j * ((p - 1).choose j : ℤ)) * X ^ j * G ^ ((p - 1) * j))) =
      coeff k (G ^ (a + (p - 1))) +
        ∑ j ∈ Icc 1 (p - 1),
          (-1 : ℤ) ^ j * ((p - 1).choose j : ℤ) *
            (if j ≤ k then coeff (k - j) (G ^ ((p - 1) * (n + 1 - (k - j)))) else 0) := by
    rw [map_sum]
    have hsplit : range p = insert 0 (Icc 1 (p - 1)) := by
      ext j; simp only [mem_range, mem_insert, mem_Icc]; omega
    rw [hsplit, sum_insert (by simp)]
    simp only [pow_zero, mul_zero, Nat.choose_zero_right, Nat.cast_one, map_one, mul_one]
    congr 1
    refine sum_congr rfl fun j _ ↦ ?_
    by_cases hjk : j ≤ k
    · have hexp : a + (p - 1) + (p - 1) * j = (p - 1) * (n + 1 - (k - j)) := by
        rw [← ha, ← mul_add]
        congr 1
        omega
      have hterm :
          G ^ (a + (p - 1)) *
            (C ((-1 : ℤ) ^ j * ((p - 1).choose j : ℤ)) * X ^ j * G ^ ((p - 1) * j)) =
          C ((-1 : ℤ) ^ j * ((p - 1).choose j : ℤ)) *
            (X ^ j * G ^ ((p - 1) * (n + 1 - (k - j)))) := by
        calc
          G ^ (a + (p - 1)) *
              (C ((-1 : ℤ) ^ j * ((p - 1).choose j : ℤ)) * X ^ j * G ^ ((p - 1) * j))
            = C ((-1 : ℤ) ^ j * ((p - 1).choose j : ℤ)) *
                (X ^ j * (G ^ (a + (p - 1)) * G ^ ((p - 1) * j))) := by ring
          _ = C ((-1 : ℤ) ^ j * ((p - 1).choose j : ℤ)) *
                (X ^ j * G ^ ((p - 1) * (n + 1 - (k - j)))) := by
            rw [← pow_add, hexp]
      rw [hterm, coeff_C_mul, coeff_X_pow_mul', ite_eq_left hjk]
    · have hterm :
          G ^ (a + (p - 1)) *
            (C ((-1 : ℤ) ^ j * ((p - 1).choose j : ℤ)) * X ^ j * G ^ ((p - 1) * j)) =
          X ^ j * (C ((-1 : ℤ) ^ j * ((p - 1).choose j : ℤ)) *
            (G ^ (a + (p - 1)) * G ^ ((p - 1) * j))) := by
        ring
      rw [hterm, coeff_X_pow_mul', ite_eq_right (fun h ↦ absurd h hjk),
        ite_eq_right (fun h ↦ absurd h hjk), mul_zero]
  rw [hsum, ← ha] at hcoeff
  have hneg :
      ∑ j ∈ Icc 1 (p - 1),
        (-1 : ℤ) ^ j * ((p - 1).choose j : ℤ) *
          (if j ≤ k then coeff (k - j) (G ^ ((p - 1) * (n + 1 - (k - j)))) else 0) =
      - ∑ j ∈ Icc 1 (p - 1),
          (-1 : ℤ) ^ (j - 1) * ((p - 1).choose j : ℤ) *
            (if j ≤ k then coeff (k - j) (G ^ ((p - 1) * (n + 1 - (k - j)))) else 0) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun j hj ↦ ?_
    have hj1 : 1 ≤ j := (mem_Icc.mp hj).1
    have hp_neg : (-1 : ℤ) ^ j = -((-1 : ℤ) ^ (j - 1)) := by
      conv_lhs => rw [← Nat.sub_add_cancel hj1, pow_succ]
      ring
    rw [hp_neg]; ring
  rw [hneg] at hcoeff
  linarith

/-- Power-series representation of the Fuss–Catalan triangle: for all $p \ge 1$ and $k \le n$,
$$T^p(n, k) = [X^k] G_p(X)^{(p - 1)(n - k)},$$
where $G_p(X) = \sum_{m \ge 0} A^p_m X^m = 1 + X G_p(X)^p$. -/
theorem fussCatalanTriangle_eq_coeff_raneyCatalanSeries_pow {p : ℕ} (hp : 1 ≤ p)
    {n k : ℕ} (hk : k ≤ n) :
    fussCatalanTriangle p n k =
      coeff k ((raneyCatalanSeries p : ℕ⟦X⟧) ^ ((p - 1) * (n - k))) := by
  have hZ :
      ((coeff k ((raneyCatalanSeries p : ℕ⟦X⟧) ^ ((p - 1) * (n - k))) : ℕ) : ℤ) =
        (fussCatalanTriangle p n k : ℤ) := by
    refine eq_fussCatalanTriangle_of_rec_E3 hp
      (fun a b ↦ ((coeff b ((raneyCatalanSeries p : ℕ⟦X⟧) ^ ((p - 1) * (a - b))) : ℕ) : ℤ))
      (by simp)
      (fun a ↦ by simp [coeff_one])
      (fun a b hb ↦ coeff_raneyCatalanSeries_pow_rec_E3 hp a b hb) n k hk
  exact Int.ofNat.inj hZ.symm

/-- Row-sum identity: for all $p \ge 1$ and $n \in \mathbb{N}$, the $n$-th row sum of $T^p$
equals the Fuss–Catalan number $A^p_n$: $\sum_{k=0}^n T^p(n, k) = A^p_n$. -/
theorem sum_fussCatalanTriangle_eq_raneyCatalan {p : ℕ} (hp : 1 ≤ p) (n : ℕ) :
    ∑ k ∈ range (n + 1), fussCatalanTriangle p n k = Nat.raneyCatalan p n := by
  let G : ℤ⟦X⟧ := (raneyCatalanSeries p).map (Nat.castRingHom ℤ)
  have hG : G = 1 + X * G ^ p := by
    simpa [G, map_add, map_mul, map_pow] using
      congrArg (map (Nat.castRingHom ℤ)) (raneyCatalanSeries_eq_one_add_X_mul_pow p)
  let U : ℤ⟦X⟧ := X * G ^ (p - 1)
  have hGU : G * (1 - U) = 1 := by
    have hpow : G * U = X * G ^ p := by
      dsimp only [U]
      conv_rhs => rw [show p = (p - 1) + 1 by omega, pow_succ']
      ring
    rw [mul_sub, mul_one, hpow]
    calc
      G - X * G ^ p = (1 + X * G ^ p) - X * G ^ p := by conv_lhs => lhs; rw [hG]
      _ = 1 := by ring
  have hgeom : ∑ m ∈ range (n + 1), U ^ m = G - U ^ (n + 1) * G := by
    have hmg := mul_geom_sum (R := ℤ⟦X⟧) U (n + 1)
    calc
      ∑ m ∈ range (n + 1), U ^ m
        = (∑ m ∈ range (n + 1), U ^ m) * ((1 - U) * G) := by
          rw [mul_comm (1 - U) G, hGU, mul_one]
      _ = -((U - 1) * ∑ m ∈ range (n + 1), U ^ m) * G := by ring
      _ = -(U ^ (n + 1) - 1) * G := by rw [hmg]
      _ = G - U ^ (n + 1) * G := by ring
  have hcoeff := congrArg (coeff n) hgeom
  have hU_pow : coeff n (U ^ (n + 1) * G) = 0 := by
    have hrew : U ^ (n + 1) * G = X ^ (n + 1) * (G ^ ((p - 1) * (n + 1)) * G) := by
      dsimp only [U]; rw [mul_pow, ← pow_mul]; ring
    rw [hrew, coeff_X_pow_mul', ite_eq_right (by omega)]
  rw [sub_eq_add_neg, map_add, map_neg, hU_pow, neg_zero, add_zero, map_sum] at hcoeff
  have hsum_cast :
      (∑ k ∈ range (n + 1), (fussCatalanTriangle p n k : ℤ)) = (Nat.raneyCatalan p n : ℤ) := by
    have hG_coeff : coeff n G = (Nat.raneyCatalan p n : ℤ) := by simp [G, coeff_map]
    rw [← hG_coeff, ← hcoeff]
    refine sum_bij (fun k _ ↦ n - k) ?_ ?_ ?_ ?_
    · intro k hk; rw [mem_range] at hk ⊢; omega
    · intro k₁ hk₁ k₂ hk₂ h; rw [mem_range] at hk₁ hk₂; omega
    · intro m hm; rw [mem_range] at hm; exact ⟨n - m, mem_range.mpr (by omega), by omega⟩
    · intro k hk
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
      have hpow : U ^ (n - k) = X ^ (n - k) * G ^ ((p - 1) * (n - k)) := by
        dsimp only [U]; rw [mul_pow, ← pow_mul]
      rw [hpow, coeff_X_pow_mul', ite_eq_left (by omega : n - k ≤ n),
        show n - (n - k) = k by omega,
        fussCatalanTriangle_eq_coeff_raneyCatalanSeries_pow hp hkn]
      simp [G, ← map_pow, coeff_map]
  exact Int.ofNat.inj (by simpa using hsum_cast)

/-- Catalan triangle row sum: $\sum_{k=0}^n T^2(n, k) = C_n$ for every $n \in \mathbb{N}$. -/
theorem sum_fussCatalanTriangle_two_eq_catalan (n : ℕ) :
    ∑ k ∈ range (n + 1), fussCatalanTriangle 2 n k = catalan n := by
  rw [sum_fussCatalanTriangle_eq_raneyCatalan (by decide) n, Nat.raneyCatalan_two]

/-- Multiplicative closed-form identity: for all $p \ge 1$ and $0 \le k \le n$,
$$((p - 1) n + k) \cdot T^p(n, k) = (p - 1)(n - k) \binom{(p - 1) n + k}{k}.$$ -/
theorem mul_fussCatalanTriangle_eq {p : ℕ} (hp : 1 ≤ p) {n k : ℕ} (hk : k ≤ n) :
    ((p - 1) * n + k) * fussCatalanTriangle p n k =
      (p - 1) * (n - k) * ((p - 1) * n + k).choose k := by
  let F : ℚ⟦X⟧ := (raneyCatalanSeries p).map (Nat.castRingHom ℚ)
  have hF : F = 1 + X * F ^ p := by
    simpa [F, map_add, map_mul, map_pow] using
      congrArg (map (Nat.castRingHom ℚ)) (raneyCatalanSeries_eq_one_add_X_mul_pow p)
  have hq := PaperLib.PowerSeries.mul_coeff_pow_eq_mul_choose_of_eq_one_add_X_mul_pow
    hp hF k ((p - 1) * (n - k))
  have hidx : p * k + (p - 1) * (n - k) = (p - 1) * n + k := by zify [hp, hk]; ring
  rw [hidx, ← map_pow, coeff_map, Nat.coe_castRingHom,
    ← fussCatalanTriangle_eq_coeff_raneyCatalanSeries_pow hp hk] at hq
  exact_mod_cast hq

/-- Natural-number division closed form: for $p \ge 2$, $n \ge 1$, and $k \le n$,
$$T^p(n, k) = \frac{(p - 1)(n - k) \binom{(p - 1) n + k}{k}}{(p - 1) n + k}.$$ -/
theorem fussCatalanTriangle_eq_div {p : ℕ} (hp : 2 ≤ p) {n k : ℕ} (hn : 1 ≤ n)
    (hk : k ≤ n) :
    fussCatalanTriangle p n k =
      (p - 1) * (n - k) * ((p - 1) * n + k).choose k / ((p - 1) * n + k) := by
  have hpos : 0 < (p - 1) * n + k := by
    have : 0 < (p - 1) * n := Nat.mul_pos (by omega) hn
    omega
  rw [← mul_fussCatalanTriangle_eq (by omega) hk, Nat.mul_div_cancel_left _ hpos]

/-- Rational closed form: for $p \ge 2$, $n \ge 1$, and $k \le n$,
$$T^p(n, k) = \frac{(p - 1)(n - k)}{(p - 1) n + k} \binom{(p - 1) n + k}{k}.$$ -/
theorem cast_fussCatalanTriangle_eq_rat {p : ℕ} (hp : 2 ≤ p) {n k : ℕ} (hn : 1 ≤ n)
    (hk : k ≤ n) :
    (fussCatalanTriangle p n k : ℚ) =
      ((p - 1 : ℚ) * ((n - k : ℕ) : ℚ) / ((p - 1 : ℚ) * n + k)) *
        (((p - 1) * n + k).choose k : ℚ) := by
  have hmul : (((p - 1) * n + k : ℕ) : ℚ) * (fussCatalanTriangle p n k : ℚ) =
      (((p - 1) * (n - k) * ((p - 1) * n + k).choose k : ℕ) : ℚ) := by
    exact_mod_cast mul_fussCatalanTriangle_eq (by omega) hk
  have hden : (p - 1 : ℚ) * n + k ≠ 0 := by
    have hpq : (1 : ℚ) ≤ (p - 1 : ℚ) := by
      have : (2 : ℚ) ≤ p := by exact_mod_cast hp
      linarith
    have hnq : (1 : ℚ) ≤ n := by exact_mod_cast hn
    nlinarith
  push_cast [Nat.cast_sub (by omega : 1 ≤ p)] at hmul
  field_simp [hden]
  linarith

/-- Lattice-path correspondence: for $p \ge 2$, $n \ge 1$, and $0 \le k \le n$, the entry
$T^p(n, k)$ counts East–North lattice paths from $(0, 0)$ to $((p - 1) n - 1, k)$ staying on or
below the line $x = (p - 1) y$. -/
theorem card_isSlopeSubdiagonal_eq_fussCatalanTriangle {p : ℕ} (hp : 2 ≤ p) {n k : ℕ}
    (hn : 1 ≤ n) (hk : k ≤ n) :
    Fintype.card
        {P : CylindricPartition.LatticePath (0, 0) ((((p - 1) * n - 1 : ℕ) : ℤ), (k : ℤ)) //
          Combinatorics.IsSlopeSubdiagonal (p - 1) P} =
      fussCatalanTriangle p n k := by
  have hpn : 1 ≤ (p - 1) * n := Nat.succ_le_of_lt (Nat.mul_pos (by omega) hn)
  rcases eq_or_lt_of_le hk with hk_eq | hlt
  · subst hk_eq
    have hlt_end : (p - 1) * k - 1 < (p - 1) * k := by omega
    have := Combinatorics.isEmpty_isSlopeSubdiagonal_of_lt hlt_end
    rw [Fintype.card_eq_zero, fussCatalanTriangle_self_of_pos p hn]
  · have hslope : (p - 1) * k ≤ (p - 1) * n - 1 := by
      have h1 : (p - 1) * k + (p - 1) ≤ (p - 1) * n := by
        rw [← mul_add_one]
        exact Nat.mul_le_mul_left (p - 1) hlt
      omega
    rw [Combinatorics.card_isSlopeSubdiagonal_eq_div hslope]
    have hsub1 : (p - 1) * n - 1 - (p - 1) * k + 1 = (p - 1) * (n - k) := by
      zify [hpn, hslope, hk]
      ring
    have hsub2 : (p - 1) * n - 1 + 1 = (p - 1) * n := by omega
    have hadd : (p - 1) * n - 1 + k = (p - 1) * n + k - 1 := by omega
    rw [hsub1, hsub2, hadd]
    have hchoose :
        ((p - 1) * n + k - 1).choose k * ((p - 1) * n + k) =
          ((p - 1) * n + k).choose k * ((p - 1) * n) := by
      have hM : 1 ≤ (p - 1) * n + k := by omega
      have h := Nat.choose_mul_succ_eq ((p - 1) * n + k - 1) k
      rwa [Nat.sub_add_cancel hM, show (p - 1) * n + k - k = (p - 1) * n by omega] at h
    have hden2 : 0 < (p - 1) * n + k := by omega
    have hmul_c :
        ((p - 1) * n + k) *
            ((p - 1) * (n - k) * ((p - 1) * n + k - 1).choose k) =
          ((p - 1) * n + k) * (((p - 1) * n) * fussCatalanTriangle p n k) := by
      calc
        ((p - 1) * n + k) * ((p - 1) * (n - k) * ((p - 1) * n + k - 1).choose k)
          = (p - 1) * (n - k) *
              (((p - 1) * n + k - 1).choose k * ((p - 1) * n + k)) := by ring
        _ = (p - 1) * (n - k) * (((p - 1) * n + k).choose k * ((p - 1) * n)) := by
          rw [hchoose]
        _ = ((p - 1) * n) * ((p - 1) * (n - k) * ((p - 1) * n + k).choose k) := by ring
        _ = ((p - 1) * n) * (((p - 1) * n + k) * fussCatalanTriangle p n k) := by
          rw [← mul_fussCatalanTriangle_eq (by omega) hk]
        _ = ((p - 1) * n + k) * (((p - 1) * n) * fussCatalanTriangle p n k) := by ring
    have hmul_eq :
        (p - 1) * (n - k) * ((p - 1) * n + k - 1).choose k =
          (p - 1) * n * fussCatalanTriangle p n k :=
      Nat.eq_of_mul_eq_mul_left hden2 hmul_c
    rw [hmul_eq, Nat.mul_div_cancel_left _ hpn]

/-- Boundary counterexample showing both $p \ge 2$ and $n \ge 1$ are required for the lattice-path
and division closed forms: at $(p, n, k) = (2, 0, 0)$ and $(1, 1, 0)$, the endpoint
$((p - 1) n - 1, k) = (-1, 0)$ admits zero East–North lattice paths and the denominator
$(p - 1) n + k$ vanishes, whereas $T^p(n, 0) = 1$. -/
theorem card_isSlopeSubdiagonal_formul_boundary_ne :
    (Fintype.card
        {P : CylindricPartition.LatticePath (0, 0) (((2 - 1 : ℤ) * 0 - 1), (0 : ℤ)) //
          Combinatorics.IsSlopeSubdiagonal (2 - 1) P} ≠
      fussCatalanTriangle 2 0 0) ∧
    (Fintype.card
        {P : CylindricPartition.LatticePath (0, 0) (((1 - 1 : ℤ) * 1 - 1), (0 : ℤ)) //
          Combinatorics.IsSlopeSubdiagonal (1 - 1) P} ≠
      fussCatalanTriangle 1 1 0) ∧
    ((2 - 1) * 0 + 0 = 0 ∧ fussCatalanTriangle 2 0 0 = 1) ∧
    ((1 - 1) * 1 + 0 = 0 ∧ fussCatalanTriangle 1 1 0 = 1) := by
  have he1 : IsEmpty
      {P : CylindricPartition.LatticePath (0, 0) (((2 - 1 : ℤ) * 0 - 1), (0 : ℤ)) //
        Combinatorics.IsSlopeSubdiagonal (2 - 1) P} := by
    refine ⟨fun P ↦ ?_⟩
    have hle := CylindricPartition.endPoint_le_fst (0, 0) P.1.steps
    rw [P.1.endPoint_eq] at hle
    norm_num at hle
  have he2 : IsEmpty
      {P : CylindricPartition.LatticePath (0, 0) (((1 - 1 : ℤ) * 1 - 1), (0 : ℤ)) //
        Combinatorics.IsSlopeSubdiagonal (1 - 1) P} := by
    refine ⟨fun P ↦ ?_⟩
    have hle := CylindricPartition.endPoint_le_fst (0, 0) P.1.steps
    rw [P.1.endPoint_eq] at hle
    norm_num at hle
  refine ⟨?_, ?_, by simp, by simp⟩
  · rw [Fintype.card_eq_zero, fussCatalanTriangle_zero_zero]
    decide
  · rw [Fintype.card_eq_zero, fussCatalanTriangle_zero_right]
    decide

/-- Rational degeneracy at $(p, n, k) = (2, 0, 0)$ and $(1, 1, 0)$: the denominator
$(p - 1) n + k$ vanishes, so the defining quotient equation fails uniqueness while
$T^p(n, 0) = 1$. -/
theorem rat_formul_boundary_nonunique :
    (((2 - 1 : ℚ) * 0 + 0 = 0 ∧ (fussCatalanTriangle 2 0 0 : ℚ) = 1) ∧
      ¬ ∃! q : ℚ, ((2 - 1 : ℚ) * 0 + 0) * q =
        (2 - 1 : ℚ) * ((0 - 0 : ℕ) : ℚ) * (((2 - 1) * 0 + 0).choose 0 : ℚ)) ∧
    (((1 - 1 : ℚ) * 1 + 0 = 0 ∧ (fussCatalanTriangle 1 1 0 : ℚ) = 1) ∧
      ¬ ∃! q : ℚ, ((1 - 1 : ℚ) * 1 + 0) * q =
        (1 - 1 : ℚ) * ((1 - 0 : ℕ) : ℚ) * (((1 - 1) * 1 + 0).choose 0 : ℚ)) := by
  refine ⟨⟨⟨by norm_num, by simp⟩, fun ⟨q, _, hq⟩ ↦ ?_⟩,
      ⟨⟨by norm_num, by simp⟩, fun ⟨q, _, hq⟩ ↦ ?_⟩⟩
  · have h0 : (0 : ℚ) = q := hq 0 (by norm_num)
    have h1 : (1 : ℚ) = q := hq 1 (by norm_num)
    linarith
  · have h0 : (0 : ℚ) = q := hq 0 (by norm_num)
    have h1 : (1 : ℚ) = q := hq 1 (by norm_num)
    linarith

/-- Bridge between $A^p_n = \frac{1}{pn + 1} \binom{pn + 1}{n}$ (`Nat.raneyCatalan`) and
`Nat.fussCatalan (p - 1) n` for $p \ge 1$. -/
theorem raneyCatalan_eq_fussCatalan_sub_one {p : ℕ} (hp : 1 ≤ p) (n : ℕ) :
    Nat.raneyCatalan p n = Nat.fussCatalan (p - 1) n := by
  have h1 : (p * n + 1) * Nat.raneyCatalan p n = (p * n + 1).choose n :=
    Nat.mul_raneyCatalan_eq_choose p n
  have h2 : ((p - 1) * n + 1) * Nat.fussCatalan (p - 1) n = (p * n).choose n := by
    have := Nat.mul_fussCatalan_eq_choose (p - 1) n
    rwa [Nat.sub_add_cancel hp] at this
  have hbin : ((p - 1) * n + 1) * (p * n + 1).choose n = (p * n + 1) * (p * n).choose n := by
    have h := Nat.choose_mul_succ_eq (p * n) n
    have hle : n ≤ p * n + 1 := Nat.le_succ_of_le (Nat.le_mul_of_pos_left n hp)
    have hsub : p * n + 1 - n = (p - 1) * n + 1 := by
      zify [hp, hle]
      ring
    rw [hsub] at h
    rw [mul_comm ((p - 1) * n + 1), ← h, mul_comm]
  have hpos : 0 < (p * n + 1) * ((p - 1) * n + 1) := by positivity
  refine Nat.eq_of_mul_eq_mul_left hpos ?_
  calc
    (p * n + 1) * ((p - 1) * n + 1) * Nat.raneyCatalan p n
      = ((p - 1) * n + 1) * ((p * n + 1) * Nat.raneyCatalan p n) := by ring
    _ = ((p - 1) * n + 1) * (p * n + 1).choose n := by rw [h1]
    _ = (p * n + 1) * (p * n).choose n := hbin
    _ = (p * n + 1) * (((p - 1) * n + 1) * Nat.fussCatalan (p - 1) n) := by rw [h2]
    _ = (p * n + 1) * ((p - 1) * n + 1) * Nat.fussCatalan (p - 1) n := by ring

end Papers.arxiv_2310_07317
