module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: István Tomon, "Coloring lines and Delaunay
   graphs with respect to boxes", arXiv:2301.10129, https://arxiv.org/abs/2301.10129, DOI:
   https://doi.org/10.1002/rsa.21193. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Units
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.NumberTheory.Bertrand

/-!
# Indivisible Linearly Independent Integer Vectors in `ℤ³`

This module formalizes the lattice-vector construction in Section 2 of István Tomon's
*Coloring lines and Delaunay graphs with respect to boxes*
(`main.tex`, ):

1. **Indivisible integer vectors in `ℤ³`**:
   the indivisibility predicate `IsIndivisibleVec` on `Fin 3 → ℤ` (coprimality of the three
   coordinate magnitudes) and Bézout integrality `int_of_rat_smul_mem_int_of_isIndivisibleVec`.
2. **Moment-curve construction in `[⌈ε N⌉, N]³`**:
   `exists_indivisible_linearIndependent_vectors` and `linearIndependent_three_of_mem`, proving the
   existence of `Ω(N ^ (3 / 2))` indivisible integer vectors in `[⌈ε N⌉, N]³` every `≤ 3` of which
   are `ℝ`-linearly independent, via Bertrand's postulate, pigeonhole lattice representatives
   modulo `p`, moment-curve double counting over `((ZMod p)ˣ)³`, `3 × 3` Vandermonde determinants,
   and sign-pattern pigeonholing.

## Main declarations

- `IsIndivisibleVec`, `isIndivisibleVec_def`, `isIndivisibleVec_iff`, `IsIndivisibleVec.ne_zero`,
  `IsIndivisibleVec.eq_one_of_dvd`, `IsIndivisibleVec.sign_mul`,
  `int_of_rat_smul_mem_int_of_isIndivisibleVec`: indivisible integer vectors in `ℤ³`.
- `exists_indivisible_linearIndependent_vectors`, `linearIndependent_three_of_mem`: existence of
  `Ω(N ^ (3 / 2))` indivisible linearly independent vectors in `[⌈ε N⌉, N]³`.

## Source correspondence

- `main.tex` (`arXiv:2301.10129`):
  - Indivisible vector definition (Section 2, line 131): `IsIndivisibleVec`, `isIndivisibleVec_def`,
    `isIndivisibleVec_iff`, `IsIndivisibleVec.ne_zero`, `IsIndivisibleVec.eq_one_of_dvd`,
    `IsIndivisibleVec.sign_mul`, `int_of_rat_smul_mem_int_of_isIndivisibleVec`.
  -  (Lemma 2.1):
    `exists_indivisible_linearIndependent_vectors`, `linearIndependent_three_of_mem`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2301_10129

/-- An integer vector `v : Fin 3 → ℤ` in `ℤ³` is *indivisible* if the greatest common divisor of
the absolute values of its three coordinates equals `1`. -/
def IsIndivisibleVec (v : Fin 3 → ℤ) : Prop :=
  Nat.gcd (v 0).natAbs (Nat.gcd (v 1).natAbs (v 2).natAbs) = 1

/-- Definitional expansion of `IsIndivisibleVec`. -/
theorem isIndivisibleVec_def (v : Fin 3 → ℤ) :
    IsIndivisibleVec v ↔ Nat.gcd (v 0).natAbs (Nat.gcd (v 1).natAbs (v 2).natAbs) = 1 :=
  Iff.rfl

/-- Characterization of `IsIndivisibleVec v` by coprimality of the three coordinate magnitudes. -/
@[simp, grind =]
theorem isIndivisibleVec_iff {v : Fin 3 → ℤ} :
    IsIndivisibleVec v ↔ Nat.gcd (v 0).natAbs (Nat.gcd (v 1).natAbs (v 2).natAbs) = 1 :=
  Iff.rfl

/-- Every indivisible integer vector in `ℤ³` is nonzero. -/
theorem IsIndivisibleVec.ne_zero {v : Fin 3 → ℤ} (hv : IsIndivisibleVec v) : v ≠ 0 := by
  rintro rfl; simp at hv

/-- Any natural number whose integer cast divides every coordinate of an indivisible vector in `ℤ³`
equals `1`. -/
theorem IsIndivisibleVec.eq_one_of_dvd {v : Fin 3 → ℤ} (hv : IsIndivisibleVec v) {d : ℕ}
    (hd : ∀ i : Fin 3, (d : ℤ) ∣ v i) : d = 1 := by
  have hdg : d ∣ Nat.gcd (v 0).natAbs (Nat.gcd (v 1).natAbs (v 2).natAbs) :=
    Nat.dvd_gcd (Int.ofNat_dvd_left.mp (hd 0))
      (Nat.dvd_gcd (Int.ofNat_dvd_left.mp (hd 1)) (Int.ofNat_dvd_left.mp (hd 2)))
  rw [(isIndivisibleVec_def v).mp hv] at hdg
  exact Nat.eq_one_of_dvd_one hdg

/-- Multiplying each coordinate of an indivisible vector in `ℤ³` by `±1` preserves
indivisibility. -/
theorem IsIndivisibleVec.sign_mul {v s : Fin 3 → ℤ} (hv : IsIndivisibleVec v)
    (hs : ∀ i : Fin 3, s i = 1 ∨ s i = -1) :
    IsIndivisibleVec (fun i ↦ s i * v i) := by
  rw [isIndivisibleVec_iff] at hv ⊢
  have hnat : ∀ i : Fin 3, (s i * v i).natAbs = (v i).natAbs := fun i ↦ by
    rcases hs i with h | h <;> simp [h]
  simpa only [hnat] using hv

/-- If `u : Fin 3 → ℤ` is indivisible and a real scalar `q : ℝ` maps every coordinate `u i` to an
integer, then `q` is itself an integer. -/
theorem int_of_rat_smul_mem_int_of_isIndivisibleVec {u : Fin 3 → ℤ} {q : ℝ}
    (hu : IsIndivisibleVec u) (hq : ∀ i : Fin 3, ∃ m : ℤ, q * (u i : ℝ) = (m : ℝ)) :
    ∃ t : ℤ, q = (t : ℝ) := by
  obtain ⟨m₀, hm₀⟩ := hq 0
  obtain ⟨m₁, hm₁⟩ := hq 1
  obtain ⟨m₂, hm₂⟩ := hq 2
  set g : ℕ := Int.gcd (u 1) (u 2)
  have hg0 : Int.gcd (u 0) (g : ℤ) = 1 := by simpa [Int.gcd, g] using (isIndivisibleVec_def u).mp hu
  have h1_int : (1 : ℤ) = u 0 * Int.gcdA (u 0) (g : ℤ) +
      (u 1 * Int.gcdA (u 1) (u 2) + u 2 * Int.gcdB (u 1) (u 2)) * Int.gcdB (u 0) (g : ℤ) := by
    calc
      (1 : ℤ) = (Int.gcd (u 0) (g : ℤ) : ℤ) := by rw [hg0, Nat.cast_one]
      _ = u 0 * Int.gcdA (u 0) (g : ℤ) + (g : ℤ) * Int.gcdB (u 0) (g : ℤ) :=
        Int.gcd_eq_gcd_ab (u 0) (g : ℤ)
      _ = u 0 * Int.gcdA (u 0) (g : ℤ) +
          (u 1 * Int.gcdA (u 1) (u 2) + u 2 * Int.gcdB (u 1) (u 2)) * Int.gcdB (u 0) (g : ℤ) := by
        rw [Int.gcd_eq_gcd_ab (u 1) (u 2)]
  have h1_real : (1 : ℝ) = (u 0 : ℝ) * (Int.gcdA (u 0) (g : ℤ) : ℝ) +
      ((u 1 : ℝ) * (Int.gcdA (u 1) (u 2) : ℝ) + (u 2 : ℝ) * (Int.gcdB (u 1) (u 2) : ℝ)) *
        (Int.gcdB (u 0) (g : ℤ) : ℝ) := by exact_mod_cast h1_int
  refine ⟨m₀ * Int.gcdA (u 0) (g : ℤ) +
    (m₁ * Int.gcdA (u 1) (u 2) + m₂ * Int.gcdB (u 1) (u 2)) * Int.gcdB (u 0) (g : ℤ), ?_⟩
  push_cast
  calc
    q = q * ((u 0 : ℝ) * (Int.gcdA (u 0) (g : ℤ) : ℝ) +
        ((u 1 : ℝ) * (Int.gcdA (u 1) (u 2) : ℝ) + (u 2 : ℝ) * (Int.gcdB (u 1) (u 2) : ℝ)) *
          (Int.gcdB (u 0) (g : ℤ) : ℝ)) := by rw [← h1_real, mul_one]
    _ = (q * (u 0 : ℝ)) * (Int.gcdA (u 0) (g : ℤ) : ℝ) +
        ((q * (u 1 : ℝ)) * (Int.gcdA (u 1) (u 2) : ℝ) +
          (q * (u 2 : ℝ)) * (Int.gcdB (u 1) (u 2) : ℝ)) * (Int.gcdB (u 0) (g : ℤ) : ℝ) := by ring
    _ = (m₀ : ℝ) * (Int.gcdA (u 0) (g : ℤ) : ℝ) +
        ((m₁ : ℝ) * (Int.gcdA (u 1) (u 2) : ℝ) + (m₂ : ℝ) * (Int.gcdB (u 1) (u 2) : ℝ)) *
          (Int.gcdB (u 0) (g : ℤ) : ℝ) := by rw [hm₀, hm₁, hm₂]

/-- Pigeonhole box lemma in `(ZMod p)³`: if `16 * p ^ 2 ≤ N ^ 3`, every `u : Fin 3 → (ZMod p)ˣ`
admits a nonzero integer scalar representative in `[-N, N]³`. -/
private lemma exists_small_zmod_rep {N p : ℕ} [Fact p.Prime] (hpN : 16 * p ^ 2 ≤ N ^ 3)
    (u : Fin 3 → (ZMod p)ˣ) :
    ∃ v : Fin 3 → ℤ, v ≠ 0 ∧ (∀ i : Fin 3, (v i).natAbs ≤ N) ∧
      ∃ μ : (ZMod p)ˣ, ∀ i : Fin 3, (v i : ZMod p) = (μ : ZMod p) * (u i : ZMod p) := by
  classical
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hexk : ∃ k : ℕ, p ≤ (k + 1) ^ 3 := ⟨p, by nlinarith⟩
  let k : ℕ := Nat.find hexk
  have hk_le : p ≤ (k + 1) ^ 3 := Nat.find_spec hexk
  have hk_pos : 1 ≤ k := by
    by_contra hk0
    have hk_eq : k = 0 := by omega
    rw [hk_eq] at hk_le; omega
  have hk_lt : k ^ 3 < p := by
    have hmin := Nat.find_min hexk (m := k - 1) (by omega)
    rw [show k - 1 + 1 = k by omega] at hmin; omega
  have hp_le_8k3 : p ≤ 8 * k ^ 3 := by
    have hk2 : (k + 1) ^ 3 ≤ (2 * k) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    linarith [show (2 * k) ^ 3 = 8 * k ^ 3 by ring]
  have hp_lt_kN : p < k * N := by
    by_contra hge
    have hpow : (k * N) ^ 3 ≤ p ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have hmul : 16 * p ^ 3 ≤ 8 * (k * N) ^ 3 := by
      calc
        16 * p ^ 3 = p * (16 * p ^ 2) := by ring
        _ ≤ (8 * k ^ 3) * N ^ 3 := Nat.mul_le_mul hp_le_8k3 hpN
        _ = 8 * (k * N) ^ 3 := by ring
    have hp3_pos : 0 < p ^ 3 := by positivity
    omega
  let B : ℕ := (p + k - 1) / k
  have hB_pos : 0 < B := Nat.div_pos (by omega) hk_pos
  have hp_le_Bk : p ≤ B * k := by
    have hdiv := Nat.div_add_mod (p + k - 1) k
    have hmod := Nat.mod_lt (p + k - 1) hk_pos
    have hkB : p ≤ k * B := by dsimp only [B]; omega
    rwa [Nat.mul_comm] at hkB
  have hB_le_N : B - 1 ≤ N := by
    have hlt_mul : p + k - 1 < k * (N + 1) := by
      have hexp : k * (N + 1) = k * N + k := by ring
      omega
    have hBlt : B < N + 1 := Nat.div_lt_of_lt_mul hlt_mul
    omega
  let f : ZMod p → Fin 3 → Fin k := fun x i ↦
    ⟨(x * (u i : ZMod p)).val / B, Nat.div_lt_of_lt_mul ((ZMod.val_lt _).trans_le hp_le_Bk)⟩
  have hcard : Fintype.card (Fin 3 → Fin k) < Fintype.card (ZMod p) := by
    simpa [ZMod.card] using hk_lt
  obtain ⟨c₁, c₂, hc_ne, hf_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  let μ : (ZMod p)ˣ := Units.mk0 (c₁ - c₂) (sub_ne_zero.mpr hc_ne)
  let v : Fin 3 → ℤ := fun i ↦
    ((c₁ * (u i : ZMod p)).val : ℤ) - ((c₂ * (u i : ZMod p)).val : ℤ)
  have hv_mod : ∀ i : Fin 3, (v i : ZMod p) = (μ : ZMod p) * (u i : ZMod p) := fun i ↦ by
    simp [v, μ, sub_mul]
  have hv_ne : v ≠ 0 := fun hv0 ↦ by
    have h0 : (v 0 : ZMod p) = 0 := by simp [hv0]
    rw [hv_mod 0, ← Units.val_mul] at h0
    exact Units.ne_zero (μ * u 0) h0
  refine ⟨v, hv_ne, fun i ↦ ?_, μ, hv_mod⟩
  have hfi : (c₁ * (u i : ZMod p)).val / B = (c₂ * (u i : ZMod p)).val / B :=
    congrArg Fin.val (congrFun hf_eq i)
  set a : ℕ := (c₁ * (u i : ZMod p)).val
  set b : ℕ := (c₂ * (u i : ZMod p)).val
  have ha := Nat.div_add_mod a B
  have hb := Nat.div_add_mod b B
  have ham := Nat.mod_lt a hB_pos
  have hbm := Nat.mod_lt b hB_pos
  rw [hfi] at ha
  change ((a : ℤ) - (b : ℤ)).natAbs ≤ N
  omega

/-- Minimal-`L^∞` integer scalar representative in `[-N, N]³` of `u : Fin 3 → (ZMod p)ˣ` when
`N < p`: minimality forces `IsIndivisibleVec`. -/
private lemma exists_min_indivisible_zmod_rep {N p : ℕ} [Fact p.Prime] (hNp : N < p)
    (hpN : 16 * p ^ 2 ≤ N ^ 3) (u : Fin 3 → (ZMod p)ˣ) :
    ∃ v : Fin 3 → ℤ, IsIndivisibleVec v ∧
      (∀ i : Fin 3, 1 ≤ (v i).natAbs ∧ (v i).natAbs ≤ N) ∧
      ∃ μ : (ZMod p)ˣ, ∀ i : Fin 3, (v i : ZMod p) = (μ : ZMod p) * (u i : ZMod p) := by
  classical
  have hex : ∃ K : ℕ, ∃ v : Fin 3 → ℤ, v ≠ 0 ∧ (∀ i : Fin 3, (v i).natAbs ≤ K) ∧
      ∃ μ : (ZMod p)ˣ, ∀ i : Fin 3, (v i : ZMod p) = (μ : ZMod p) * (u i : ZMod p) :=
    ⟨N, exists_small_zmod_rep hpN u⟩
  let K : ℕ := Nat.find hex
  have hK_le : K ≤ N := Nat.find_min' hex (exists_small_zmod_rep hpN u)
  obtain ⟨v, hv_ne, hvK, μ, hv_mod⟩ := Nat.find_spec hex
  have hv_pos : ∀ i : Fin 3, 1 ≤ (v i).natAbs := fun i ↦ by
    by_contra h0
    have hvi0 : v i = 0 := Int.natAbs_eq_zero.mp (by omega)
    have hmod0 : (v i : ZMod p) = 0 := by simp [hvi0]
    rw [hv_mod i, ← Units.val_mul] at hmod0
    exact Units.ne_zero (μ * u i) hmod0
  have hK_pos : 1 ≤ K := (hv_pos 0).trans (hvK 0)
  have hv_indiv : IsIndivisibleVec v := by
    rw [isIndivisibleVec_iff]
    set d : ℕ := Nat.gcd (v 0).natAbs (Nat.gcd (v 1).natAbs (v 2).natAbs)
    have hd0 : d ∣ (v 0).natAbs := Nat.gcd_dvd_left _ _
    have hd1 : d ∣ (v 1).natAbs := (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _)
    have hd2 : d ∣ (v 2).natAbs := (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _)
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd0 (hv_pos 0)
    have hd_le_K : d ≤ K := (Nat.le_of_dvd (hv_pos 0) hd0).trans (hvK 0)
    by_contra hd_ne_one
    have hd2_le : 2 ≤ d := by omega
    have hd_dvd : ∀ i : Fin 3, (d : ℤ) ∣ v i := fun i ↦ by
      fin_cases i
      · exact Int.ofNat_dvd_left.mpr hd0
      · exact Int.ofNat_dvd_left.mpr hd1
      · exact Int.ofNat_dvd_left.mpr hd2
    let v' : Fin 3 → ℤ := fun i ↦ v i / (d : ℤ)
    have hv_eq : ∀ i : Fin 3, v i = (d : ℤ) * v' i := fun i ↦
      (Int.mul_ediv_cancel' (hd_dvd i)).symm
    have hv'_ne : v' ≠ 0 := fun hv'0 ↦ hv_ne (by ext i; simp [hv_eq i, hv'0])
    have hv'_abs : ∀ i : Fin 3, (v' i).natAbs ≤ K - 1 := fun i ↦ by
      have habs : (v i).natAbs = d * (v' i).natAbs := by
        rw [hv_eq i, Int.natAbs_mul, Int.natAbs_natCast]
      have hle : d * (v' i).natAbs ≤ K := habs ▸ hvK i
      have h2le : 2 * (v' i).natAbs ≤ d * (v' i).natAbs := Nat.mul_le_mul_right _ hd2_le
      omega
    have hd_lt_p : d < p := lt_of_le_of_lt (hd_le_K.trans hK_le) hNp
    have hd_zmod_ne : (d : ZMod p) ≠ 0 := fun hdz ↦ by
      have hp_le_d : p ≤ d := Nat.le_of_dvd hd_pos ((ZMod.natCast_eq_zero_iff d p).mp hdz)
      omega
    let δ : (ZMod p)ˣ := Units.mk0 (d : ZMod p) hd_zmod_ne
    have hv'_mod : ∀ i : Fin 3,
        (v' i : ZMod p) = ((δ⁻¹ * μ : (ZMod p)ˣ) : ZMod p) * (u i : ZMod p) := fun i ↦ by
      have h1 : (d : ZMod p) * (v' i : ZMod p) = (μ : ZMod p) * (u i : ZMod p) := by
        have := congrArg (Int.cast : ℤ → ZMod p) (hv_eq i)
        push_cast at this
        exact (hv_mod i ▸ this).symm
      rw [Units.val_mul, Units.val_inv_eq_inv_val]
      calc
        (v' i : ZMod p) = (d : ZMod p)⁻¹ * ((d : ZMod p) * (v' i : ZMod p)) :=
          (inv_mul_cancel_left₀ hd_zmod_ne _).symm
        _ = (δ : ZMod p)⁻¹ * (μ : ZMod p) * (u i : ZMod p) := by
          rw [h1, Units.val_mk0, mul_assoc]
    exact Nat.find_min hex (m := K - 1) (by omega) ⟨v', hv'_ne, hv'_abs, δ⁻¹ * μ, hv'_mod⟩
  exact ⟨v, hv_indiv, fun i ↦ ⟨hv_pos i, (hvK i).trans hK_le⟩, μ, hv_mod⟩

/-- Moment-curve vector `(w 0, w 1 * t, w 2 * t ^ 2)` in `((ZMod p)ˣ)³`. -/
private def momentCurveVec {p : ℕ} (w : Fin 3 → (ZMod p)ˣ) (t : (ZMod p)ˣ) :
    Fin 3 → (ZMod p)ˣ :=
  ![w 0, w 1 * t, w 2 * t ^ 2]

private lemma momentCurveVec_zero {p : ℕ} (w : Fin 3 → (ZMod p)ˣ) (t : (ZMod p)ˣ) :
    momentCurveVec w t 0 = w 0 := rfl

private lemma momentCurveVec_one {p : ℕ} (w : Fin 3 → (ZMod p)ˣ) (t : (ZMod p)ˣ) :
    momentCurveVec w t 1 = w 1 * t := rfl

private lemma momentCurveVec_two {p : ℕ} (w : Fin 3 → (ZMod p)ˣ) (t : (ZMod p)ˣ) :
    momentCurveVec w t 2 = w 2 * t ^ 2 := rfl

/-- A vector `u : Fin 3 → (ZMod p)ˣ` is *bad* relative to `(N, M)` if it admits an integer scalar
representative in `([-N, N] \ {0})³` having at least one coordinate of absolute value `≤ M`. -/
private def IsBadZModVec {p : ℕ} (N M : ℕ) (u : Fin 3 → (ZMod p)ˣ) : Prop :=
  ∃ r : Fin 3 → ℤ, (∀ i : Fin 3, 1 ≤ (r i).natAbs ∧ (r i).natAbs ≤ N) ∧
    (∃ i : Fin 3, (r i).natAbs ≤ M) ∧
    ∃ μ : (ZMod p)ˣ, ∀ i : Fin 3, (r i : ZMod p) = (μ : ZMod p) * (u i : ZMod p)

/-- Averaging over `w : Fin 3 → (ZMod p)ˣ` produces a moment curve on which more than half of all
`t : (ZMod p)ˣ` avoid `IsBadZModVec N (N / 4000)`. -/
private lemma exists_moment_curve_good {N p : ℕ} [Fact p.Prime] (hN : 100 ≤ N)
    (hmp : Nat.sqrt (N ^ 3) / 8 < p) :
    ∃ (w : Fin 3 → (ZMod p)ˣ) (Fgood : Finset (ZMod p)ˣ),
      p - 1 < 2 * Fgood.card ∧
        ∀ t ∈ Fgood, ¬ IsBadZModVec N (N / 4000) (momentCurveVec w t) := by
  classical
  set m : ℕ := Nat.sqrt (N ^ 3) / 8
  set M : ℕ := N / 4000
  have hm125 : 125 ≤ m := by
    have h1000 : 1000 ≤ Nat.sqrt (N ^ 3) :=
      Nat.le_sqrt.mpr (by have := Nat.pow_le_pow_left hN 3; omega)
    omega
  have hm_le_p1 : m ≤ p - 1 := by omega
  have hN3_lt : N ^ 3 < 81 * (p - 1) ^ 2 := by
    have hsq : N ^ 3 < (Nat.sqrt (N ^ 3) + 1) ^ 2 := by
      simpa [sq] using Nat.lt_succ_sqrt (N ^ 3)
    have h9p : Nat.sqrt (N ^ 3) + 1 ≤ 9 * (p - 1) := by omega
    have hpow : (Nat.sqrt (N ^ 3) + 1) ^ 2 ≤ (9 * (p - 1)) ^ 2 := Nat.pow_le_pow_left h9p 2
    linarith [show (9 * (p - 1)) ^ 2 = 81 * (p - 1) ^ 2 by ring]
  let A : Finset ℤ := Finset.Icc (-(N : ℤ)) (-1) ∪ Finset.Icc 1 (N : ℤ)
  let B : Finset ℤ := Finset.Icc (-(M : ℤ)) (-1) ∪ Finset.Icc 1 (M : ℤ)
  have hA_card : A.card = 2 * N := by
    have hdisj : Disjoint (Finset.Icc (-(N : ℤ)) (-1)) (Finset.Icc 1 (N : ℤ)) :=
      Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by simp only [Finset.mem_Icc] at hx1 hx2; omega
    rw [Finset.card_union_of_disjoint hdisj, Int.card_Icc, Int.card_Icc]; omega
  have hB_card : B.card = 2 * M := by
    have hdisj : Disjoint (Finset.Icc (-(M : ℤ)) (-1)) (Finset.Icc 1 (M : ℤ)) :=
      Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by simp only [Finset.mem_Icc] at hx1 hx2; omega
    rw [Finset.card_union_of_disjoint hdisj, Int.card_Icc, Int.card_Icc]; omega
  let R : Finset (Fin 3 → ℤ) :=
    Finset.univ.biUnion fun j : Fin 3 ↦ Fintype.piFinset fun i : Fin 3 ↦ if i = j then B else A
  have hR_card : R.card ≤ 24 * M * N ^ 2 := by
    refine Finset.card_biUnion_le.trans ?_
    have hterm : ∀ j : Fin 3,
        (Fintype.piFinset fun i : Fin 3 ↦ if i = j then B else A).card = 8 * M * N ^ 2 := fun j ↦ by
      rw [Fintype.card_piFinset, Fin.prod_univ_three]
      fin_cases j <;> simp [hA_card, hB_card] <;> ring
    rw [Fin.sum_univ_three, hterm 0, hterm 1, hterm 2]
    exact le_of_eq (by ring)
  let ι : (Fin 3 → (ZMod p)ˣ) → (Fin 3 → ZMod p) := fun u i ↦ (u i : ZMod p)
  have hι_inj : Function.Injective ι := fun u₁ u₂ h ↦ by funext i; exact Units.ext (congrFun h i)
  let badSet : Finset (Fin 3 → (ZMod p)ˣ) := Finset.univ.filter (IsBadZModVec N M)
  have hbad_card : badSet.card ≤ R.card * (p - 1) := by
    let g : (Fin 3 → ℤ) × (ZMod p)ˣ → (Fin 3 → ZMod p) :=
      fun rm i ↦ (rm.2 : ZMod p) * (rm.1 i : ZMod p)
    have hsub : badSet.image ι ⊆ (R ×ˢ (Finset.univ : Finset (ZMod p)ˣ)).image g := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
      rcases (Finset.mem_filter.mp hu).2 with ⟨r, hrN, ⟨j, hrM⟩, μ, hrmod⟩
      have hrR : r ∈ R := by
        refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Fintype.mem_piFinset.mpr fun i ↦ ?_⟩
        by_cases hij : i = j
        · subst hij; simp only [↓reduceIte, B, Finset.mem_union, Finset.mem_Icc]
          have := (hrN i).1; omega
        · simp only [hij, ↓reduceIte, A, Finset.mem_union, Finset.mem_Icc]
          have := (hrN i).1; have := (hrN i).2; omega
      refine Finset.mem_image.mpr ⟨(r, μ⁻¹), Finset.mem_product.mpr ⟨hrR, Finset.mem_univ _⟩, ?_⟩
      ext i
      dsimp only [g, ι]
      rw [hrmod i, Units.val_inv_eq_inv_val, inv_mul_cancel_left₀ (Units.ne_zero μ)]
    calc
      badSet.card = (badSet.image ι).card := (Finset.card_image_of_injective badSet hι_inj).symm
      _ ≤ ((R ×ˢ (Finset.univ : Finset (ZMod p)ˣ)).image g).card := Finset.card_le_card hsub
      _ ≤ (R ×ˢ (Finset.univ : Finset (ZMod p)ˣ)).card := Finset.card_image_le
      _ = R.card * (p - 1) := by
        rw [Finset.card_product, Finset.card_univ, ZMod.card_units_eq_totient,
          Nat.totient_prime Fact.out]
  have hbad_lt : 2 * badSet.card < (p - 1) ^ 3 := by
    have h4000M : 4000 * M ≤ N := Nat.mul_div_le N 4000
    have hR2 : 4000 * (2 * R.card) ≤ 48 * N ^ 3 := by
      calc
        4000 * (2 * R.card) ≤ 4000 * (2 * (24 * M * N ^ 2)) := by omega
        _ = 48 * (4000 * M) * N ^ 2 := by ring
        _ ≤ 48 * N * N ^ 2 := Nat.mul_le_mul_right (N ^ 2) (Nat.mul_le_mul_left 48 h4000M)
        _ = 48 * N ^ 3 := by ring
    have h2R_lt : 2 * R.card < (p - 1) ^ 2 := by nlinarith
    calc
      2 * badSet.card ≤ (2 * R.card) * (p - 1) := by nlinarith
      _ < (p - 1) ^ 2 * (p - 1) := Nat.mul_lt_mul_of_pos_right h2R_lt (by omega)
      _ = (p - 1) ^ 3 := by ring
  let goodSet : Finset (Fin 3 → (ZMod p)ˣ) := Finset.univ.filter fun u ↦ ¬ IsBadZModVec N M u
  have huniv_card : (Finset.univ : Finset (Fin 3 → (ZMod p)ˣ)).card = (p - 1) ^ 3 := by
    simp [ZMod.card_units_eq_totient, Nat.totient_prime (Fact.out : p.Prime)]
  have hpart : badSet.card + goodSet.card = (p - 1) ^ 3 := by
    simpa [badSet, goodSet, huniv_card] using
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 3 → (ZMod p)ˣ)))
        (IsBadZModVec N M)
  have hgood_gt : (p - 1) ^ 3 < 2 * goodSet.card := by omega
  have hbij_t : ∀ t : (ZMod p)ˣ,
      (Finset.univ.filter fun w : Fin 3 → (ZMod p)ˣ ↦
        ¬ IsBadZModVec N M (momentCurveVec w t)).card = goodSet.card := fun t ↦ by
    refine Finset.card_bij (fun w _ ↦ momentCurveVec w t)
      (fun w hw ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2⟩)
      (fun w₁ _ w₂ _ h ↦ ?_) (fun u hu ↦ ?_)
    · funext i
      have hi := congrFun h i
      fin_cases i
      · exact hi
      · exact mul_right_cancel hi
      · exact mul_right_cancel hi
    · have heq : momentCurveVec ![u 0, u 1 * t⁻¹, u 2 * (t ^ 2)⁻¹] t = u := by
        funext i; fin_cases i <;> simp [momentCurveVec]
      exact ⟨![u 0, u 1 * t⁻¹, u 2 * (t ^ 2)⁻¹],
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [heq]; exact (Finset.mem_filter.mp hu).2⟩,
        heq⟩
  have hsum_eq :
      (∑ w : Fin 3 → (ZMod p)ˣ,
        (Finset.univ.filter fun t : (ZMod p)ˣ ↦ ¬ IsBadZModVec N M (momentCurveVec w t)).card) =
        (p - 1) * goodSet.card := by
    calc
      (∑ w : Fin 3 → (ZMod p)ˣ,
          (Finset.univ.filter fun t : (ZMod p)ˣ ↦ ¬ IsBadZModVec N M (momentCurveVec w t)).card)
        = ∑ w : Fin 3 → (ZMod p)ˣ, ∑ t : (ZMod p)ˣ,
            if ¬ IsBadZModVec N M (momentCurveVec w t) then 1 else 0 := by
          simp_rw [Finset.card_filter]
      _ = ∑ t : (ZMod p)ˣ, ∑ w : Fin 3 → (ZMod p)ˣ,
            if ¬ IsBadZModVec N M (momentCurveVec w t) then 1 else 0 := Finset.sum_comm
      _ = ∑ t : (ZMod p)ˣ, goodSet.card :=
          Finset.sum_congr rfl fun t _ ↦ by rw [← Finset.card_filter, hbij_t t]
      _ = (p - 1) * goodSet.card := by
          simp [ZMod.card_units_eq_totient, Nat.totient_prime (Fact.out : p.Prime)]
  have hex_w : ∃ w : Fin 3 → (ZMod p)ˣ,
      p - 1 < 2 * (Finset.univ.filter fun t : (ZMod p)ˣ ↦
        ¬ IsBadZModVec N M (momentCurveVec w t)).card := by
    by_contra! hall
    have hsum_le :
        2 * (∑ w : Fin 3 → (ZMod p)ˣ,
          (Finset.univ.filter fun t : (ZMod p)ˣ ↦ ¬ IsBadZModVec N M (momentCurveVec w t)).card) ≤
          (p - 1) ^ 3 * (p - 1) := by
      rw [Finset.mul_sum]
      exact (Finset.sum_le_sum fun w _ ↦ hall w).trans_eq (by simp [huniv_card])
    rw [hsum_eq] at hsum_le
    nlinarith [show 0 < p - 1 by omega]
  obtain ⟨w, hw⟩ := hex_w
  exact ⟨w, Finset.univ.filter fun t : (ZMod p)ˣ ↦ ¬ IsBadZModVec N M (momentCurveVec w t),
    hw, fun t ht ↦ (Finset.mem_filter.mp ht).2⟩

/-- Three sign-flipped scalar representatives of distinct points on a moment curve over `ZMod p`
are `ℝ`-linearly independent. -/
private lemma linearIndependent_moment_reps {p : ℕ} [Fact p.Prime]
    (w : Fin 3 → (ZMod p)ˣ) {s : Fin 3 → ℤ} (hs : ∀ j : Fin 3, s j = 1 ∨ s j = -1)
    {t : Fin 3 → (ZMod p)ˣ} (ht : Function.Injective t)
    (μ : Fin 3 → (ZMod p)ˣ) (v : Fin 3 → Fin 3 → ℤ)
    (hv : ∀ i j : Fin 3,
      (v i j : ZMod p) = (s j : ZMod p) * ((μ i : ZMod p) * (momentCurveVec w (t i) j : ZMod p))) :
    LinearIndependent ℝ (fun (i : Fin 3) (j : Fin 3) ↦ (v i j : ℝ)) := by
  let B : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of v
  let Bzp : Matrix (Fin 3) (Fin 3) (ZMod p) := (Int.castRingHom (ZMod p)).mapMatrix B
  have hdet_zp : Bzp.det =
      (s 0 : ZMod p) * (s 1 : ZMod p) * (s 2 : ZMod p) *
      (μ 0 : ZMod p) * (μ 1 : ZMod p) * (μ 2 : ZMod p) *
      (w 0 : ZMod p) * (w 1 : ZMod p) * (w 2 : ZMod p) *
      ((t 1 : ZMod p) - (t 0 : ZMod p)) * ((t 2 : ZMod p) - (t 0 : ZMod p)) *
      ((t 2 : ZMod p) - (t 1 : ZMod p)) := by
    rw [Matrix.det_fin_three]
    simp only [Bzp, B, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
      Int.coe_castRingHom, hv, momentCurveVec_zero, momentCurveVec_one, momentCurveVec_two,
      Units.val_mul, Units.val_pow_eq_pow_val]
    ring
  have hs_ne : ∀ j : Fin 3, (s j : ZMod p) ≠ 0 := fun j ↦ by
    rcases hs j with h | h <;> simp [h]
  have ht_ne : ∀ {i j : Fin 3}, i ≠ j → (t i : ZMod p) - (t j : ZMod p) ≠ 0 :=
    fun hij hsub ↦ hij (ht (Units.ext (sub_eq_zero.mp hsub)))
  have hBzp_ne : Bzp.det ≠ 0 := by
    rw [hdet_zp]
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (hs_ne 0) (hs_ne 1)) (hs_ne 2)) (Units.ne_zero _)) (Units.ne_zero _)) (Units.ne_zero _))
        (Units.ne_zero _)) (Units.ne_zero _)) (Units.ne_zero _))
        (ht_ne (by decide))) (ht_ne (by decide))) (ht_ne (by decide))
  have hB_det_ne : B.det ≠ 0 := fun h0 ↦ hBzp_ne (by rw [← RingHom.map_det, h0, map_zero])
  let BR : Matrix (Fin 3) (Fin 3) ℝ := (Int.castRingHom ℝ).mapMatrix B
  have hBR_det : BR.det ≠ 0 := by
    rw [← RingHom.map_det, Int.coe_castRingHom]
    exact Int.cast_ne_zero.mpr hB_det_ne
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hvec : Matrix.vecMul g BR = 0 := by
    ext j; simpa [Matrix.vecMul, dotProduct, BR, B] using congrFun hg j
  have hadj : Matrix.vecMul g (BR * BR.adjugate) = 0 := by
    rw [← Matrix.vecMul_vecMul, hvec, Matrix.zero_vecMul]
  rw [Matrix.mul_adjugate] at hadj
  intro i
  have hi := congrFun hadj i
  simp only [Matrix.vecMul, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, dotProduct,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    Pi.zero_apply] at hi
  exact (mul_eq_zero.mp hi).resolve_right hBR_det

private lemma rpow_three_div_two_sq (N : ℕ) : (((N : ℝ) ^ ((3 : ℝ) / 2)) ^ 2) = (N : ℝ) ^ 3 := by
  have hnn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  rw [← Real.rpow_natCast ((N : ℝ) ^ ((3 : ℝ) / 2)) 2, ← Real.rpow_mul hnn]
  norm_num

private lemma exists_superset_card_three {α : Type*} {T S : Finset α}
    (hTS : T ⊆ S) (hT : T.card ≤ 3) (hS : 3 ≤ S.card) :
    ∃ T₃ : Finset α, T ⊆ T₃ ∧ T₃ ⊆ S ∧ T₃.card = 3 := by
  classical
  let Tsub : Finset S := S.attach.filter fun x ↦ (x : α) ∈ T
  have hmap : Tsub.map ⟨Subtype.val, Subtype.val_injective⟩ = T := by
    ext v
    simp only [Tsub, Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
      Function.Embedding.coeFn_mk, Subtype.exists]
    exact ⟨fun ⟨_, _, hv, rfl⟩ ↦ hv, fun hv ↦ ⟨v, hTS hv, hv, rfl⟩⟩
  have hcard : Tsub.card ≤ 3 := by
    have hc : Tsub.card = T.card := by rw [← hmap, Finset.card_map]
    omega
  obtain ⟨U, hTU, hU⟩ := Finset.exists_superset_card_eq hcard (by simpa using hS)
  refine ⟨U.map ⟨Subtype.val, Subtype.val_injective⟩, hmap ▸ Finset.map_subset_map.mpr hTU,
    fun v hv ↦ ?_, by rw [Finset.card_map, hU]⟩
  rcases Finset.mem_map.mp hv with ⟨x, _, rfl⟩; exact x.2

/-- Construction of `S` for `N ≥ 100` in `exists_indivisible_linearIndependent_vectors`. -/
private lemma exists_indivisible_linearIndependent_vectors_of_ge {N : ℕ} (hN100 : 100 ≤ N) :
    ∃ S : Finset (Fin 3 → ℤ),
      (∀ v ∈ S, ∀ i : Fin 3, Int.ceil ((1 / 4000 : ℝ) * (N : ℝ)) ≤ v i ∧ v i ≤ (N : ℤ)) ∧
      (1 / 1000 : ℝ) * (N : ℝ) ^ ((3 : ℝ) / 2) ≤ (S.card : ℝ) ∧
      (∀ v ∈ S, IsIndivisibleVec v) ∧
      ∀ ⦃T : Finset (Fin 3 → ℤ)⦄, T ⊆ S → T.card ≤ 3 →
        LinearIndependent ℝ (fun (v : T) (i : Fin 3) ↦ ((v : Fin 3 → ℤ) i : ℝ)) := by
  classical
  set m : ℕ := Nat.sqrt (N ^ 3) / 8
  have hm125 : 125 ≤ m := by
    have h1000 : 1000 ≤ Nat.sqrt (N ^ 3) :=
      Nat.le_sqrt.mpr (by have := Nat.pow_le_pow_left hN100 3; omega)
    omega
  have hNm : N ≤ m := by
    have h8N : 8 * N ≤ Nat.sqrt (N ^ 3) := Nat.le_sqrt.mpr (by nlinarith)
    omega
  obtain ⟨p, hp_prime, hmp, hp2m⟩ := Nat.exists_prime_lt_and_le_two_mul m (by omega)
  let _ : Fact p.Prime := ⟨hp_prime⟩
  have hNp : N < p := lt_of_le_of_lt hNm hmp
  have hpN : 16 * p ^ 2 ≤ N ^ 3 := by
    have hle : 8 * m ≤ Nat.sqrt (N ^ 3) := Nat.mul_div_le (Nat.sqrt (N ^ 3)) 8
    have hsqrt2 : (Nat.sqrt (N ^ 3)) ^ 2 ≤ N ^ 3 := by simpa [sq] using Nat.sqrt_le (N ^ 3)
    have h8m : (8 * m) ^ 2 ≤ N ^ 3 := (Nat.pow_le_pow_left hle 2).trans hsqrt2
    have hp_pow : p ^ 2 ≤ (2 * m) ^ 2 := Nat.pow_le_pow_left hp2m 2
    nlinarith
  obtain ⟨w, Fgood, hw_good, hFgood⟩ := exists_moment_curve_good hN100 hmp
  let rep : (ZMod p)ˣ → Fin 3 → ℤ := fun t ↦
    Classical.choose (exists_min_indivisible_zmod_rep hNp hpN (momentCurveVec w t))
  have hrep_spec : ∀ t : (ZMod p)ˣ,
      IsIndivisibleVec (rep t) ∧
        (∀ i : Fin 3, 1 ≤ (rep t i).natAbs ∧ (rep t i).natAbs ≤ N) ∧
        ∃ μ : (ZMod p)ˣ, ∀ i : Fin 3,
          (rep t i : ZMod p) = (μ : ZMod p) * (momentCurveVec w t i : ZMod p) :=
    fun t ↦ Classical.choose_spec (exists_min_indivisible_zmod_rep hNp hpN (momentCurveVec w t))
  have hrep_inj : Function.Injective rep := fun t₁ t₂ h ↦ by
    obtain ⟨_, _, μ₁, hμ₁⟩ := hrep_spec t₁
    obtain ⟨_, _, μ₂, hμ₂⟩ := hrep_spec t₂
    have h0 : (μ₁ : ZMod p) * (w 0 : ZMod p) = (μ₂ : ZMod p) * (w 0 : ZMod p) := by
      have hc := congrArg (fun f : Fin 3 → ℤ ↦ (f 0 : ZMod p)) h
      simpa [momentCurveVec] using (hμ₁ 0).symm.trans (hc.trans (hμ₂ 0))
    have hμ_eq : μ₁ = μ₂ := Units.ext (mul_right_cancel₀ (Units.ne_zero (w 0)) h0)
    have h1 : (μ₁ : ZMod p) * ((w 1 * t₁ : (ZMod p)ˣ) : ZMod p) =
        (μ₂ : ZMod p) * ((w 1 * t₂ : (ZMod p)ˣ) : ZMod p) := by
      have hc := congrArg (fun f : Fin 3 → ℤ ↦ (f 1 : ZMod p)) h
      simpa [momentCurveVec] using (hμ₁ 1).symm.trans (hc.trans (hμ₂ 1))
    rw [hμ_eq] at h1
    exact mul_left_cancel (Units.ext (mul_left_cancel₀ (Units.ne_zero μ₂) h1))
  have hrep_lower : ∀ t ∈ Fgood, ∀ i : Fin 3, N / 4000 + 1 ≤ (rep t i).natAbs := fun t ht i ↦ by
    by_contra hlt
    obtain ⟨_, hbounds, μ, hμ⟩ := hrep_spec t
    exact hFgood t ht ⟨rep t, hbounds, ⟨i, by omega⟩, μ, hμ⟩
  let signPat : (Fin 3 → ℤ) → (Fin 3 → Bool) := fun v i ↦ decide (0 ≤ v i)
  have hex_sign : ∃ b : Fin 3 → Bool,
      Fgood.card ≤ 8 * (Fgood.filter fun t ↦ signPat (rep t) = b).card := by
    have hpart_sign :
        Fgood.card = ∑ b : Fin 3 → Bool, (Fgood.filter fun t ↦ signPat (rep t) = b).card := by
      simpa using Finset.card_eq_sum_card_fiberwise
        (f := fun t ↦ signPat (rep t)) (s := Fgood) (t := Finset.univ)
        (fun t _ ↦ Finset.mem_univ _)
    by_contra! hall
    have hcard_bool : (Finset.univ : Finset (Fin 3 → Bool)).card = 8 := by decide
    have hsum_lt : 8 * Fgood.card < 8 * Fgood.card := by
      calc
        8 * Fgood.card
          = ∑ b : Fin 3 → Bool, 8 * (Fgood.filter fun t ↦ signPat (rep t) = b).card := by
            rw [hpart_sign, Finset.mul_sum]
        _ < ∑ _b : Fin 3 → Bool, Fgood.card :=
            Finset.sum_lt_sum_of_nonempty ⟨fun _ ↦ true, Finset.mem_univ _⟩ fun b _ ↦ hall b
        _ = 8 * Fgood.card := by simp [hcard_bool]
    exact lt_irrefl _ hsum_lt
  obtain ⟨b, hb_card⟩ := hex_sign
  let F₁ : Finset (ZMod p)ˣ := Fgood.filter fun t ↦ signPat (rep t) = b
  change Fgood.card ≤ 8 * F₁.card at hb_card
  let s : Fin 3 → ℤ := fun i ↦ if b i then 1 else -1
  have hs_pm : ∀ i : Fin 3, s i = 1 ∨ s i = -1 := fun i ↦ by cases b i <;> simp [s]
  let φ : (ZMod p)ˣ → Fin 3 → ℤ := fun t i ↦ s i * rep t i
  have hφ_inj : Function.Injective φ := fun t₁ t₂ h ↦ by
    apply hrep_inj; ext i
    have hi := congrFun h i
    rcases hs_pm i with hsi | hsi <;> simp [φ, hsi] at hi <;> omega
  let S : Finset (Fin 3 → ℤ) := F₁.image φ
  have hS_card_eq : S.card = F₁.card := Finset.card_image_of_injective F₁ hφ_inj
  have hS_ge8 : 8 ≤ S.card := by omega
  refine ⟨S, ?_, ?_, ?_, ?_⟩
  · intro v hv i
    rcases Finset.mem_image.mp hv with ⟨t, htF₁, rfl⟩
    have htFg : t ∈ Fgood := (Finset.mem_filter.mp htF₁).1
    have hbi : decide (0 ≤ rep t i) = b i := congrFun (Finset.mem_filter.mp htF₁).2 i
    have hlo_nat : N / 4000 + 1 ≤ (rep t i).natAbs := hrep_lower t htFg i
    have hhi_nat : (rep t i).natAbs ≤ N := ((hrep_spec t).2.1 i).2
    have hφ_eq_abs : φ t i = ((rep t i).natAbs : ℤ) := by
      cases h_b : b i
      · rw [h_b] at hbi
        have hneg : ¬ (0 ≤ rep t i) := of_decide_eq_false hbi
        simp only [φ, s, h_b, Bool.false_eq_true, ↓reduceIte]; omega
      · rw [h_b] at hbi
        have hpos : 0 ≤ rep t i := of_decide_eq_true hbi
        simp only [φ, s, h_b, ↓reduceIte]; omega
    rw [hφ_eq_abs]
    refine ⟨?_, by exact_mod_cast hhi_nat⟩
    have hceil_le : Int.ceil ((1 / 4000 : ℝ) * (N : ℝ)) ≤ ((N / 4000 + 1 : ℕ) : ℤ) := by
      refine Int.ceil_le.mpr ?_
      have hdiv_nat : N < (N / 4000 + 1) * 4000 := by
        have := Nat.div_add_mod N 4000
        have := Nat.mod_lt N (by omega : 0 < 4000)
        omega
      have hdiv_real : (N : ℝ) < ((N / 4000 + 1 : ℕ) : ℝ) * 4000 := by exact_mod_cast hdiv_nat
      have hcast_eq : (((N / 4000 + 1 : ℕ) : ℤ) : ℝ) = ((N / 4000 + 1 : ℕ) : ℝ) := by norm_cast
      rw [hcast_eq]; linarith
    exact hceil_le.trans (by exact_mod_cast hlo_nat)
  · have hrpow_nn : 0 ≤ (N : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_nonneg (Nat.cast_nonneg N) _
    have hN3_nat : N ^ 3 ≤ (128 * S.card) ^ 2 := by
      have hsq : N ^ 3 < (Nat.sqrt (N ^ 3) + 1) ^ 2 := by
        simpa [sq] using Nat.lt_succ_sqrt (N ^ 3)
      have hle128 : Nat.sqrt (N ^ 3) + 1 ≤ 128 * S.card := by omega
      exact hsq.le.trans (Nat.pow_le_pow_left hle128 2)
    have hN3_real : (N : ℝ) ^ 3 ≤ (128 * (S.card : ℝ)) ^ 2 := by exact_mod_cast hN3_nat
    have h128_nn : 0 ≤ 128 * (S.card : ℝ) := by positivity
    have hrpow_le : (N : ℝ) ^ ((3 : ℝ) / 2) ≤ 128 * (S.card : ℝ) := by
      nlinarith [rpow_three_div_two_sq N, hrpow_nn, h128_nn]
    linarith
  · intro v hv
    rcases Finset.mem_image.mp hv with ⟨t, _, rfl⟩
    exact (hrep_spec t).1.sign_mul hs_pm
  · intro T hTS hT_card
    obtain ⟨T₃, hTT₃, hT₃S, hT₃_card⟩ := exists_superset_card_three hTS hT_card (by omega)
    have hequiv : Fin 3 ≃ T₃ := (Fintype.equivFinOfCardEq (by simp [hT₃_card])).symm
    let t₃ : Fin 3 → (ZMod p)ˣ := fun j ↦
      Classical.choose (Finset.mem_image.mp (hT₃S (hequiv j).2))
    have ht₃_spec : ∀ j : Fin 3, t₃ j ∈ F₁ ∧ φ (t₃ j) = (hequiv j : Fin 3 → ℤ) :=
      fun j ↦ Classical.choose_spec (Finset.mem_image.mp (hT₃S (hequiv j).2))
    have ht₃_inj : Function.Injective t₃ := fun j₁ j₂ h ↦
      hequiv.injective (Subtype.ext (by rw [← (ht₃_spec j₁).2, ← (ht₃_spec j₂).2, h]))
    let μ₃ : Fin 3 → (ZMod p)ˣ := fun j ↦ Classical.choose (hrep_spec (t₃ j)).2.2
    have hμ₃ : ∀ j i : Fin 3,
        (rep (t₃ j) i : ZMod p) = (μ₃ j : ZMod p) * (momentCurveVec w (t₃ j) i : ZMod p) :=
      fun j ↦ Classical.choose_spec (hrep_spec (t₃ j)).2.2
    have hlin3 : LinearIndependent ℝ
        (fun (j : Fin 3) (i : Fin 3) ↦ (((hequiv j : T₃) : Fin 3 → ℤ) i : ℝ)) := by
      refine linearIndependent_moment_reps w hs_pm ht₃_inj μ₃
        (fun j ↦ ((hequiv j : T₃) : Fin 3 → ℤ)) fun j i ↦ ?_
      rw [← (ht₃_spec j).2]; simp only [φ, Int.cast_mul, hμ₃ j i]
    have hlin_T₃ : LinearIndependent ℝ
        (fun (v : T₃) (i : Fin 3) ↦ ((v : Fin 3 → ℤ) i : ℝ)) := by
      simpa [Function.comp_def] using hlin3.comp hequiv.symm hequiv.symm.injective
    exact hlin_T₃.comp (Set.inclusion hTT₃) (Set.inclusion_injective hTT₃)

/-- Existence of `Ω(N ^ (3 / 2))` indivisible integer vectors in `[⌈ε N⌉, N]³` every `≤ 3` of
which are `ℝ`-linearly independent. -/
theorem exists_indivisible_linearIndependent_vectors :
    ∃ c : ℝ, 0 < c ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ N : ℕ, 1 ≤ N →
      ∃ S : Finset (Fin 3 → ℤ),
        (∀ v ∈ S, ∀ i : Fin 3, Int.ceil (ε * (N : ℝ)) ≤ v i ∧ v i ≤ (N : ℤ)) ∧
        c * (N : ℝ) ^ ((3 : ℝ) / 2) ≤ (S.card : ℝ) ∧
        (∀ v ∈ S, IsIndivisibleVec v) ∧
        ∀ ⦃T : Finset (Fin 3 → ℤ)⦄, T ⊆ S → T.card ≤ 3 →
          LinearIndependent ℝ (fun (v : T) (i : Fin 3) ↦ ((v : Fin 3 → ℤ) i : ℝ)) := by
  classical
  refine ⟨1 / 1000, by norm_num, 1 / 4000, by norm_num, fun N hN1 ↦ ?_⟩
  by_cases hN100 : N < 100
  · refine ⟨{![1, 1, 1]}, ?_, ?_, ?_, ?_⟩
    · intro v hv i
      rw [Finset.mem_singleton.mp hv]
      have hv_one : (![1, 1, 1] : Fin 3 → ℤ) i = 1 := by fin_cases i <;> rfl
      have hceil : Int.ceil ((1 / 4000 : ℝ) * (N : ℝ)) ≤ 1 := by
        refine Int.ceil_le.mpr ?_
        have hNle : (N : ℝ) ≤ 100 := by exact_mod_cast hN100.le
        linarith
      rw [hv_one]
      exact ⟨hceil, by exact_mod_cast hN1⟩
    · simp only [Finset.card_singleton, Nat.cast_one]
      have hrpow_nn : 0 ≤ (N : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_nonneg (Nat.cast_nonneg N) _
      have hN3_nat : N ^ 3 ≤ 1000 ^ 2 := (Nat.pow_le_pow_left hN100.le 3).trans (by norm_num)
      have hN3_le : (N : ℝ) ^ 3 ≤ (1000 : ℝ) ^ 2 := by exact_mod_cast hN3_nat
      nlinarith [rpow_three_div_two_sq N]
    · intro v hv
      rw [Finset.mem_singleton.mp hv]
      simp [IsIndivisibleVec]
    · intro T hTS _
      rw [Fintype.linearIndependent_iff]
      intro g hg ⟨v, hvT⟩
      have hv1 : v = ![1, 1, 1] := Finset.mem_singleton.mp (hTS hvT)
      have hsub : Subsingleton T :=
        ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ Subtype.ext ((Finset.mem_singleton.mp (hTS ha)).trans
          (Finset.mem_singleton.mp (hTS hb)).symm)⟩
      have hg0 := congrFun hg 0
      rw [Finset.sum_apply, Fintype.sum_subsingleton _ ⟨v, hvT⟩] at hg0
      simpa [hv1] using hg0
  · push Not at hN100
    exact exists_indivisible_linearIndependent_vectors_of_ge hN100

/-- Three pairwise distinct vectors chosen from a family `S` whose `≤ 3`-element subsets are
`ℝ`-linearly independent form an `ℝ`-linearly independent triple. -/
theorem linearIndependent_three_of_mem {S : Finset (Fin 3 → ℤ)}
    (hlin : ∀ ⦃T : Finset (Fin 3 → ℤ)⦄, T ⊆ S → T.card ≤ 3 →
      LinearIndependent ℝ (fun (u : T) (i : Fin 3) ↦ ((u : Fin 3 → ℤ) i : ℝ)))
    {v : Fin 3 → Fin 3 → ℤ} (hvS : ∀ j : Fin 3, v j ∈ S) (hvinj : Function.Injective v) :
    LinearIndependent ℝ (fun (j : Fin 3) (i : Fin 3) ↦ (v j i : ℝ)) := by
  classical
  let T : Finset (Fin 3 → ℤ) := Finset.univ.image v
  have hTS : T ⊆ S := Finset.image_subset_iff.mpr fun j _ ↦ hvS j
  have hTcard : T.card ≤ 3 := Finset.card_image_le.trans (by simp)
  let f : Fin 3 → T := fun j ↦ ⟨v j, Finset.mem_image_of_mem v (Finset.mem_univ j)⟩
  have hf : Function.Injective f := fun j₁ j₂ h ↦ hvinj (congrArg Subtype.val h)
  exact (hlin hTS hTcard).comp f hf

end Papers.arxiv_2301_10129
