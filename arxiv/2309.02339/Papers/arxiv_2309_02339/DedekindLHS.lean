module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ulrike Bücking, Christian Haase, Karin Schaller, Jan-Hendrik de Wiljes,
"LDP Polygons and the Number 12 Revisited", arXiv:2309.02339,
https://arxiv.org/abs/2309.02339 (DOI: https://doi.org/10.37236/12783). Original paper copyright
(c) 2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.NumberTheory.GaussSum.DedekindSum
public import PaperLib.Geometry.Toric.SemiFanoBlowup

import PaperLib.Geometry.Toric.LatticeConeChain
import TauCeti.Data.ZMod.Count
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Sawtooth Function, Dedekind Sums, and Fundamental Parallelogram Lattice Points

This module formalizes Section 4.1 of Bücking--Haase--Schaller--de Wiljes (`arXiv:2309.02339`):

1. **Sawtooth function and Dedekind sums** (Definition `defnsawtooth`, Remark `rem1`, Lemma
   `lem12`):
   - `sawtooth x` (`((x))`), matching `Rat.periodicBernoulli 1 x` directly
     (`sawtooth_eq_periodicBernoulli`).
   - `dedekindSum h k`, matching `GaussSum.dedekindSum h k` directly (`dedekindSum_eq_gaussSum`),
     together with periodicity, oddness, the closed form `s(1, k) = (k - 1)(k - 2) / (12 k)`, and
     Dedekind reciprocity.
2. **Primitive 2D lattice cones and generating vector `w`** (Equation `eq:defiw`):
   - For primitive `u₁, u₂ : Fin 2 → ℤ` with `V = finTwoDet u₁ u₂ > 0`, existence and uniqueness of
     `a ∈ {0, ..., V - 1}` with `Nat.Coprime a V` such that `w = (1/V)(a u₁ + u₂) ∈ ℤ²` generates
     all lattice points in the fundamental parallelogram `Π(u₁, u₂)` via
     `⌊i w⌋ = (1/V)((i a mod V) u₁ + i u₂)`.
3. **Lemma `lemKappa` (Equation `eq:LHS`)**:
   - Exact formula expressing `12 ∑_{n ∈ ∇_σ^∘ ∩ ℤ²} (κ(n) + 1)²` in terms of `V` and `s(a, V)`:
     `12 ∑_{n ∈ ∇_σ^∘ ∩ ℤ²} (κ(n) + 1)² = (V - 1)(V - 2) / V + 12 s(a, V)`.
4. **Inductive LHS differences for Case I and Case II** (Equations `eq:diffLHS2`, `eq:diffLHS1`):
   - Case I (`V = V̂ + â`, `a = â`):
     `LHS - LHŜ = (â + 1)(1 - (â + 1) / (V̂(V̂ + â)))`.
   - Case II (`V = 2 V̂ - â`, `a = V̂`):
     `LHS - LHŜ = (V̂ - â - 1)(1 + (V̂ - â - 1) / (V̂(2 V̂ - â)))`.

## Main declarations

- `Papers.arxiv_2309_02339.sawtooth`, `Papers.arxiv_2309_02339.sawtooth_eq_periodicBernoulli`,
  `Papers.arxiv_2309_02339.sawtooth_add_int`, `Papers.arxiv_2309_02339.sawtooth_neg`.
- `Papers.arxiv_2309_02339.dedekindSum`, `Papers.arxiv_2309_02339.dedekindSum_eq_gaussSum`,
  `Papers.arxiv_2309_02339.dedekindSum_sub_mul`, `Papers.arxiv_2309_02339.dedekindSum_neg_left`,
  `Papers.arxiv_2309_02339.dedekindSum_one_left`,
  `Papers.arxiv_2309_02339.dedekindSum_reciprocity`.
- `Papers.arxiv_2309_02339.coneGenParam`, `Papers.arxiv_2309_02339.exists_coneGenVec`,
  `Papers.arxiv_2309_02339.coneParallelogramPt`,
  `Papers.arxiv_2309_02339.coneTriangleInteriorPts`,
  `Papers.arxiv_2309_02339.coneTriangleInteriorFinset`, `Papers.arxiv_2309_02339.coneKappa`,
  `Papers.arxiv_2309_02339.twelve_mul_sum_coneTriangleInterior_eq` (Lemma `lemKappa`).
- `Papers.arxiv_2309_02339.coneLHS`, `Papers.arxiv_2309_02339.coneLHS_sub_caseI`,
  `Papers.arxiv_2309_02339.coneLHS_sub_caseII`.

## Source correspondence

`main.tex`:
- , : `Papers.arxiv_2309_02339.sawtooth`,
  `Papers.arxiv_2309_02339.dedekindSum`.
- : `Papers.arxiv_2309_02339.sawtooth_neg`,
  `Papers.arxiv_2309_02339.dedekindSum_sub_mul`, `Papers.arxiv_2309_02339.dedekindSum_neg_left`.
- : `Papers.arxiv_2309_02339.dedekindSum_one_left`,
  `Papers.arxiv_2309_02339.dedekindSum_reciprocity`.
- : `Papers.arxiv_2309_02339.coneGenParam`,
  `Papers.arxiv_2309_02339.exists_coneGenVec`, `Papers.arxiv_2309_02339.coneParallelogramPt`.
- , :
  `Papers.arxiv_2309_02339.twelve_mul_sum_coneTriangleInterior_eq`.
- , : `Papers.arxiv_2309_02339.coneLHS_sub_caseI`,
  `Papers.arxiv_2309_02339.coneLHS_sub_caseII`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset TauCeti TauCeti.Toric

namespace Papers.arxiv_2309_02339

/-! ### 1. Sawtooth function and Dedekind sums -/

section SawtoothAndDedekind

/-- The sawtooth function `((x))` of period `1`: equals `x - ⌊x⌋ - 1/2` if `x ∉ ℤ` and `0` if
`x ∈ ℤ`. -/
def sawtooth (x : ℚ) : ℚ :=
  if Int.fract x = 0 then 0 else Int.fract x - 1 / 2

theorem sawtooth_def (x : ℚ) :
    sawtooth x = if Int.fract x = 0 then 0 else Int.fract x - 1 / 2 := rfl

/-- Exact agreement between `LdpPolygon.sawtooth` and `Rat.periodicBernoulli 1`. -/
@[simp, grind =] theorem sawtooth_eq_periodicBernoulli (x : ℚ) :
    sawtooth x = Rat.periodicBernoulli 1 x := by
  rw [sawtooth_def, Rat.periodicBernoulli_one]

/-- Integer-translation periodicity of the sawtooth function: `((x + m)) = ((x))`. -/
theorem sawtooth_add_int (x : ℚ) (m : ℤ) : sawtooth (x + (m : ℚ)) = sawtooth x := by
  simp only [sawtooth_eq_periodicBernoulli, Rat.periodicBernoulli_add_intCast]

/-- Oddness of the sawtooth function: `((-x)) = -((x))`. -/
theorem sawtooth_neg (x : ℚ) : sawtooth (-x) = -sawtooth x := by
  simp only [sawtooth_eq_periodicBernoulli, Rat.periodicBernoulli_neg]
  ring

/-- The sawtooth function vanishes on integers. -/
theorem sawtooth_int (m : ℤ) : sawtooth (m : ℚ) = 0 := by
  rw [sawtooth_def, Int.fract_intCast, ite_eq_left rfl]

/-- Classical Dedekind sum `s(h, k) = ∑_{i=1}^k ((h i / k)) ((i / k))` for `h : ℤ`, `k : ℕ`. -/
def dedekindSum (h : ℤ) (k : ℕ) : ℚ :=
  ∑ i ∈ Finset.Icc 1 k, sawtooth ((h : ℚ) * (i : ℚ) / (k : ℚ)) * sawtooth ((i : ℚ) / (k : ℚ))

theorem dedekindSum_def (h : ℤ) (k : ℕ) :
    dedekindSum h k =
      ∑ i ∈ Finset.Icc 1 k,
        sawtooth ((h : ℚ) * (i : ℚ) / (k : ℚ)) * sawtooth ((i : ℚ) / (k : ℚ)) := rfl

/-- Exact equality between the `1 .. k`-indexed Dedekind sum and `GaussSum.dedekindSum`. -/
theorem dedekindSum_eq_gaussSum (h : ℤ) (k : ℕ) :
    dedekindSum h k = GaussSum.dedekindSum h (k : ℤ) := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp [dedekindSum_def]
  have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
  rw [dedekindSum_def, GaussSum.dedekindSum_def, Int.natAbs_natCast]
  have h1 : Finset.Icc 1 k = insert k (Finset.Ico 1 k) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
  have h2 : Finset.range k = insert 0 (Finset.Ico 1 k) := by
    ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [h1, Finset.sum_insert (by simp), h2, Finset.sum_insert (by simp)]
  have hk_div : ((k : ℚ) / (k : ℚ)) = ((1 : ℤ) : ℚ) := by
    rw [div_self (Nat.cast_ne_zero.mpr hk0), Int.cast_one]
  have hterm_k : sawtooth ((h : ℚ) * (k : ℚ) / (k : ℚ)) * sawtooth ((k : ℚ) / (k : ℚ)) = 0 := by
    rw [hk_div, sawtooth_int, mul_zero]
  have hterm_0 : Rat.periodicBernoulli 1 ((0 : ℕ) / (k : ℚ)) *
      Rat.periodicBernoulli 1 ((h : ℚ) * (0 : ℕ) / (k : ℚ)) = 0 := by
    simp [Rat.periodicBernoulli_one_of_fract_eq_zero]
  rw [hterm_k, zero_add, hterm_0, zero_add]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sawtooth_eq_periodicBernoulli, sawtooth_eq_periodicBernoulli, mul_comm]

/-- Periodicity of the Dedekind sum: `s(h - m k, k) = s(h, k)`. -/
theorem dedekindSum_sub_mul (h m : ℤ) (k : ℕ) :
    dedekindSum (h - m * (k : ℤ)) k = dedekindSum h k := by
  rw [dedekindSum_eq_gaussSum, dedekindSum_eq_gaussSum,
    show h - m * (k : ℤ) = h + (-m) * (k : ℤ) by ring]
  exact GaussSum.dedekindSum_add_mul h (-m) (k : ℤ)

/-- Oddness of the Dedekind sum: `s(-h, k) = -s(h, k)`. -/
theorem dedekindSum_neg_left (h : ℤ) (k : ℕ) :
    dedekindSum (-h) k = -dedekindSum h k := by
  rw [dedekindSum_eq_gaussSum, dedekindSum_eq_gaussSum]
  exact GaussSum.dedekindSum_neg_left h (k : ℤ)

/-- Closed form `s(1, k) = -1/4 + 1/(6 k) + k/12 = (k - 1)(k - 2) / (12 k)` for `k ≥ 1`. -/
theorem dedekindSum_one_left {k : ℕ} (hk : 0 < k) :
    dedekindSum 1 k = ((k : ℚ) - 1) * ((k : ℚ) - 2) / (12 * (k : ℚ)) := by
  rw [dedekindSum_eq_gaussSum]
  exact GaussSum.dedekindSum_one_left hk

/-- Equivalent expanded form `s(1, k) = -1/4 + 1/(6 k) + k/12` for `k ≥ 1`. -/
theorem dedekindSum_one_left_expanded {k : ℕ} (hk : 0 < k) :
    dedekindSum 1 k = -1 / 4 + 1 / (6 * (k : ℚ)) + (k : ℚ) / 12 := by
  rw [dedekindSum_one_left hk]
  have hkQ : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  field_simp; ring

/-- Dedekind reciprocity law for positive coprime natural numbers `h, k`. -/
theorem dedekindSum_reciprocity {h k : ℕ} (hh : 0 < h) (hk : 0 < k) (hcop : Nat.Coprime h k) :
    dedekindSum (h : ℤ) k + dedekindSum (k : ℤ) h =
      -1 / 4 + 1 / 12 * ((h : ℚ) / (k : ℚ) + 1 / ((h : ℚ) * (k : ℚ)) + (k : ℚ) / (h : ℚ)) := by
  rw [dedekindSum_eq_gaussSum, dedekindSum_eq_gaussSum,
    GaussSum.dedekindSum_reciprocity hh hk hcop]
  have hhQ : (h : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hh.ne'
  have hkQ : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  field_simp; ring

end SawtoothAndDedekind

/-! ### 2. Fundamental parallelogram lattice points and Lemma `lemKappa` -/

section ConeKappaAndLHS

/-- Linear functional `κ` restricted to the cone `cone(u₁, u₂)` with `finTwoDet u₁ u₂ ≠ 0`, taking
value `-1` on `u₁` and `u₂`: explicitly `κ(x) = -(det(x, u₂) + det(u₁, x)) / det(u₁, u₂)`. -/
def coneKappa (u₁ u₂ : Fin 2 → ℤ) (n : Fin 2 → ℤ) : ℚ :=
  -((finTwoDet n u₂ + finTwoDet u₁ n : ℤ) : ℚ) / ((finTwoDet u₁ u₂ : ℤ) : ℚ)

theorem coneKappa_def (u₁ u₂ n : Fin 2 → ℤ) :
    coneKappa u₁ u₂ n =
      -((finTwoDet n u₂ + finTwoDet u₁ n : ℤ) : ℚ) / ((finTwoDet u₁ u₂ : ℤ) : ℚ) := rfl

/-- `coneKappa u₁ u₂` takes value `-1` on `u₁` when `finTwoDet u₁ u₂ ≠ 0`. -/
theorem coneKappa_left {u₁ u₂ : Fin 2 → ℤ} (hdet : finTwoDet u₁ u₂ ≠ 0) :
    coneKappa u₁ u₂ u₁ = -1 := by
  rw [coneKappa_def, finTwoDet_self, add_zero]
  have hQ : ((finTwoDet u₁ u₂ : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hdet
  field_simp

/-- `coneKappa u₁ u₂` takes value `-1` on `u₂` when `finTwoDet u₁ u₂ ≠ 0`. -/
theorem coneKappa_right {u₁ u₂ : Fin 2 → ℤ} (hdet : finTwoDet u₁ u₂ ≠ 0) :
    coneKappa u₁ u₂ u₂ = -1 := by
  rw [coneKappa_def, finTwoDet_self, zero_add]
  have hQ : ((finTwoDet u₁ u₂ : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hdet
  field_simp

/-- `coneKappa u₁ u₂` is additive on `ℤ²`. -/
theorem coneKappa_add (u₁ u₂ x y : Fin 2 → ℤ) :
    coneKappa u₁ u₂ (x + y) = coneKappa u₁ u₂ x + coneKappa u₁ u₂ y := by
  rw [coneKappa_def, coneKappa_def, coneKappa_def, finTwoDet_add_left, finTwoDet_add_right]
  push_cast; ring

/-- The set of lattice points in the relative interior `∇_σ^∘` of `conv(0, u₁, u₂)` for a positively
oriented cone (`finTwoDet u₁ u₂ > 0`): lattice points `n` with `0 < det(n, u₂)`, `0 < det(u₁, n)`,
and `det(n, u₂) + det(u₁, n) < det(u₁, u₂)`. -/
def IsInConeTriangleInterior (u₁ u₂ n : Fin 2 → ℤ) : Prop :=
  0 < finTwoDet n u₂ ∧ 0 < finTwoDet u₁ n ∧ finTwoDet n u₂ + finTwoDet u₁ n < finTwoDet u₁ u₂

@[simp, grind =] theorem isInConeTriangleInterior_iff (u₁ u₂ n : Fin 2 → ℤ) :
    IsInConeTriangleInterior u₁ u₂ n ↔
      0 < finTwoDet n u₂ ∧ 0 < finTwoDet u₁ n ∧
        finTwoDet n u₂ + finTwoDet u₁ n < finTwoDet u₁ u₂ := Iff.rfl

/-- The set of lattice points in the open fundamental parallelogram `Π^∘(u₁, u₂)` for a positively
oriented cone: `0 < det(n, u₂) < V` and `0 < det(u₁, n) < V`. -/
def IsInOpenParallelogram (u₁ u₂ n : Fin 2 → ℤ) : Prop :=
  0 < finTwoDet n u₂ ∧ finTwoDet n u₂ < finTwoDet u₁ u₂ ∧
    0 < finTwoDet u₁ n ∧ finTwoDet u₁ n < finTwoDet u₁ u₂

@[simp, grind =] theorem isInOpenParallelogram_iff (u₁ u₂ n : Fin 2 → ℤ) :
    IsInOpenParallelogram u₁ u₂ n ↔
      0 < finTwoDet n u₂ ∧ finTwoDet n u₂ < finTwoDet u₁ u₂ ∧
        0 < finTwoDet u₁ n ∧ finTwoDet u₁ n < finTwoDet u₁ u₂ := Iff.rfl

/-- For primitive `u₁` and `u₂` with `V = finTwoDet u₁ u₂ > 0`, there exists a unique `a < V` such
that `V ∣ (a u₁ + u₂)` (so `w = (1/V)(a u₁ + u₂) ∈ ℤ²` generates `Π(u₁, u₂) ∩ ℤ²`). -/
theorem existsUnique_coneGenParam {u₁ u₂ : Fin 2 → ℤ} (hu₁ : IsPrimitive u₁)
    (hV : 0 < finTwoDet u₁ u₂) :
    ∃! a : ℕ, a < (finTwoDet u₁ u₂).natAbs ∧
      ∃ w : Fin 2 → ℤ, (finTwoDet u₁ u₂) • w = (a : ℤ) • u₁ + u₂ := by
  set V : ℤ := finTwoDet u₁ u₂
  have hV_nat : ((V.natAbs : ℕ) : ℤ) = V := Int.natAbs_of_nonneg hV.le
  obtain ⟨f, hf⟩ := isPrimitive_def.1 hu₁
  let v : Fin 2 → ℤ := ![-f (Pi.single 1 1), f (Pi.single 0 1)]
  have hdet_u1v : finTwoDet u₁ v = 1 := by
    have hu1_eq : u₁ = u₁ 0 • Pi.single 0 1 + u₁ 1 • Pi.single 1 1 := by
      ext k; fin_cases k <;> simp
    have hf1 : u₁ 0 * f (Pi.single 0 1) + u₁ 1 * f (Pi.single 1 1) = 1 := by
      have := congrArg f hu1_eq
      rw [map_add, map_zsmul, map_zsmul, smul_eq_mul, smul_eq_mul, hf] at this
      exact this.symm
    rw [finTwoDet_apply]
    simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith
  have hu2_exp := finTwoDet_basis_eq hdet_u1v (w := u₂)
  set b : ℤ := finTwoDet u₂ v
  let aZ : ℤ := (-b) % V
  have haZ_nn : 0 ≤ aZ := Int.emod_nonneg (-b) hV.ne'
  have haZ_lt : aZ < V := Int.emod_lt_of_pos (-b) hV
  let a : ℕ := aZ.toNat
  have ha_cast : (a : ℤ) = aZ := Int.toNat_of_nonneg haZ_nn
  have ha_lt : a < V.natAbs := by omega
  have hdiv : V ∣ aZ + b := by
    have hmod := Int.emod_add_mul_ediv (-b) V
    exact ⟨-((-b) / V), by dsimp only [aZ]; linarith⟩
  obtain ⟨q, hq⟩ := hdiv
  refine ⟨a, ⟨ha_lt, q • u₁ + v, ?_⟩, ?_⟩
  · ext k
    have hk := congrFun hu2_exp k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hk ⊢
    have hV_eq : finTwoDet u₁ u₂ = V := rfl
    rw [hV_eq] at hk
    have hq' : (a : ℤ) + b = V * q := by rw [ha_cast]; linarith
    calc V * (q * u₁ k + v k)
        = (V * q) * u₁ k + V * v k := by ring
      _ = ((a : ℤ) + b) * u₁ k + V * v k := by rw [hq']
      _ = (a : ℤ) * u₁ k + (b * u₁ k + V * v k) := by ring
      _ = (a : ℤ) * u₁ k + u₂ k := by rw [← hk]
  · intro a' ⟨ha'_lt, w', hw'⟩
    have h1 : V • (w' - (q • u₁ + v)) = ((a' : ℤ) - (a : ℤ)) • u₁ := by
      have hw0 : V • (q • u₁ + v) = (a : ℤ) • u₁ + u₂ := by
        ext k
        have hk := congrFun hu2_exp k
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hk ⊢
        have hq' : (a : ℤ) + b = V * q := by rw [ha_cast]; linarith
        linear_combination u₁ k * hq'.symm - hk
      ext k
      have hk1 := congrFun hw' k
      have hk2 := congrFun hw0 k
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hk1 hk2 ⊢
      linarith
    have hdet1 := congrArg (fun z ↦ finTwoDet z v) h1
    rw [finTwoDet_smul_left, finTwoDet_smul_left, hdet_u1v, mul_one] at hdet1
    have hdvd : V ∣ (a' : ℤ) - (a : ℤ) := ⟨finTwoDet (w' - (q • u₁ + v)) v, hdet1.symm⟩
    obtain ⟨m, hm⟩ := hdvd
    have hm0 : m = 0 := by
      have ha'_Z : (a' : ℤ) < V := by omega
      nlinarith
    have hZeq : (a' : ℤ) = (a : ℤ) := by rw [hm0, mul_zero] at hm; linarith
    exact Int.ofNat.inj hZeq

/-- For primitive `u₂` with `V = finTwoDet u₁ u₂ > 0` and `V • w = a • u₁ + u₂`, we have
`Nat.Coprime a V.natAbs`. -/
theorem coprime_of_coneGen {u₁ u₂ w : Fin 2 → ℤ} (hu₂ : IsPrimitive u₂)
    (hV : 0 < finTwoDet u₁ u₂) {a : ℕ} (hw : finTwoDet u₁ u₂ • w = (a : ℤ) • u₁ + u₂) :
    Nat.Coprime a (finTwoDet u₁ u₂).natAbs := by
  set d := Nat.gcd a (finTwoDet u₁ u₂).natAbs
  have hd_a : (d : ℤ) ∣ (a : ℤ) := Int.ofNat_dvd.mpr (Nat.gcd_dvd_left _ _)
  have hd_V : (d : ℤ) ∣ finTwoDet u₁ u₂ := by
    rw [← Int.natAbs_of_nonneg hV.le]; exact Int.ofNat_dvd.mpr (Nat.gcd_dvd_right _ _)
  obtain ⟨ka, hka⟩ := hd_a
  obtain ⟨kV, hkV⟩ := hd_V
  have hu2_div : ∀ r : Fin 2, (d : ℤ) ∣ u₂ r := fun r ↦ by
    refine ⟨kV * w r - ka * u₁ r, ?_⟩
    have hr := congrFun hw r
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hr
    linear_combination -hr + w r * hkV - u₁ r * hka
  exact (isPrimitiveLatticeVector_iff_isPrimitive.mpr hu₂).2 d hu2_div

/-- The unique parameter `a ∈ {0, ..., V - 1}` for a positively oriented primitive cone
`cone(u₁, u₂)`. -/
noncomputable def coneGenParam {u₁ u₂ : Fin 2 → ℤ} (hu₁ : IsPrimitive u₁)
    (hV : 0 < finTwoDet u₁ u₂) : ℕ :=
  (existsUnique_coneGenParam hu₁ hV).choose

/-- Explicit integer bounding box containing `coneTriangleInteriorPts u₁ u₂`. -/
def coneTriangleBound (u₁ u₂ : Fin 2 → ℤ) : ℕ :=
  (u₁ 0).natAbs + (u₂ 0).natAbs + (u₁ 1).natAbs + (u₂ 1).natAbs

/-- The finite set of lattice points `∇_σ^∘ ∩ ℤ²`, defined purely from `(u₁, u₂)` without any
auxiliary generating-vector parameters. -/
noncomputable def coneTriangleInteriorPts (u₁ u₂ : Fin 2 → ℤ) : Finset (Fin 2 → ℤ) := by
  classical
  let B : ℤ := coneTriangleBound u₁ u₂
  exact ((Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B).image fun p : ℤ × ℤ ↦ ![p.1, p.2]).filter
    fun n ↦ IsInConeTriangleInterior u₁ u₂ n

theorem mem_coneTriangleInteriorPts_iff {u₁ u₂ : Fin 2 → ℤ}
    (hV : 0 < finTwoDet u₁ u₂) (n : Fin 2 → ℤ) :
    n ∈ coneTriangleInteriorPts u₁ u₂ ↔ IsInConeTriangleInterior u₁ u₂ n := by
  classical
  have hmem_Icc : ∀ {x y : ℤ} {a : Fin 2 → ℤ} (hk : Fin 2)
      (h1 : 0 < finTwoDet a u₂) (h2 : 0 < finTwoDet u₁ a)
      (hsum : finTwoDet a u₂ + finTwoDet u₁ a < finTwoDet u₁ u₂)
      (hcr : finTwoDet u₁ u₂ • a = finTwoDet a u₂ • u₁ + finTwoDet u₁ a • u₂),
      a ∈ Finset.image (fun p : ℤ × ℤ ↦ ![p.1, p.2])
        (Finset.Icc (-(coneTriangleBound u₁ u₂ : ℤ)) (coneTriangleBound u₁ u₂ : ℤ) ×ˢ
          Finset.Icc (-(coneTriangleBound u₁ u₂ : ℤ)) (coneTriangleBound u₁ u₂ : ℤ)) := by
    intro _ _ a _ h1 h2 hsum hcr
    have hbd : ∀ t : Fin 2, |a t| ≤ (coneTriangleBound u₁ u₂ : ℤ) := by
      intro t
      have ht := congrFun hcr t
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at ht
      have hmul : finTwoDet u₁ u₂ * |a t| ≤
          finTwoDet u₁ u₂ * ((u₁ t).natAbs + (u₂ t).natAbs : ℤ) := by
        have htri : |finTwoDet u₁ u₂ * a t| ≤
            finTwoDet a u₂ * |u₁ t| + finTwoDet u₁ a * |u₂ t| := by
          rw [ht]
          calc |finTwoDet a u₂ * u₁ t + finTwoDet u₁ a * u₂ t|
              ≤ |finTwoDet a u₂ * u₁ t| + |finTwoDet u₁ a * u₂ t| := abs_add_le _ _
            _ = finTwoDet a u₂ * |u₁ t| + finTwoDet u₁ a * |u₂ t| := by
              rw [abs_mul, abs_mul, abs_of_pos h1, abs_of_pos h2]
        rw [abs_mul, abs_of_pos hV] at htri
        have ha1 : |u₁ t| = ((u₁ t).natAbs : ℤ) := (Int.natCast_natAbs (u₁ t)).symm
        have ha2 : |u₂ t| = ((u₂ t).natAbs : ℤ) := (Int.natCast_natAbs (u₂ t)).symm
        nlinarith [Int.natCast_nonneg (u₁ t).natAbs, Int.natCast_nonneg (u₂ t).natAbs]
      have hle : |a t| ≤ ((u₁ t).natAbs : ℤ) + ((u₂ t).natAbs : ℤ) := by nlinarith
      have hmax : ((u₁ t).natAbs : ℤ) + ((u₂ t).natAbs : ℤ) ≤
          (coneTriangleBound u₁ u₂ : ℤ) := by
        rcases Fin.exists_fin_two.mp ⟨t, rfl⟩ with rfl | rfl <;>
          dsimp only [coneTriangleBound] <;> omega
      omega
    refine Finset.mem_image.mpr ⟨(a 0, a 1), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
    · rw [Finset.mem_Icc, ← abs_le]; exact hbd 0
    · rw [Finset.mem_Icc, ← abs_le]; exact hbd 1
    · ext t; fin_cases t <;> rfl
  simp only [coneTriangleInteriorPts, Finset.mem_filter, and_iff_right_iff_imp]
  intro h
  exact hmem_Icc (x := 0) (y := 0) 0 h.1 h.2.1 h.2.2 (finTwoDet_smul_eq u₁ u₂ n)

/-- Every parameter `a` in `existsUnique_coneGenParam` is strictly less than `V`. -/
theorem coneGenParam_lt {u₁ u₂ : Fin 2 → ℤ} (hu₁ : IsPrimitive u₁)
    (hV : 0 < finTwoDet u₁ u₂) :
    coneGenParam hu₁ hV < (finTwoDet u₁ u₂).natAbs :=
  (existsUnique_coneGenParam hu₁ hV).choose_spec.1.1

/-- Existence of the lattice vector `w ∈ ℤ²` satisfying `V • w = a • u₁ + u₂`. -/
theorem exists_coneGenVec {u₁ u₂ : Fin 2 → ℤ} (hu₁ : IsPrimitive u₁)
    (hV : 0 < finTwoDet u₁ u₂) :
    ∃ w : Fin 2 → ℤ, finTwoDet u₁ u₂ • w = (coneGenParam hu₁ hV : ℤ) • u₁ + u₂ :=
  (existsUnique_coneGenParam hu₁ hV).choose_spec.1.2

/-- Coprimality `Nat.Coprime (coneGenParam hu₁ hV) V` when `u₂` is also primitive. -/
theorem coneGenParam_coprime {u₁ u₂ : Fin 2 → ℤ} (hu₁ : IsPrimitive u₁) (hu₂ : IsPrimitive u₂)
    (hV : 0 < finTwoDet u₁ u₂) :
    Nat.Coprime (coneGenParam hu₁ hV) (finTwoDet u₁ u₂).natAbs := by
  obtain ⟨w, hw⟩ := exists_coneGenVec hu₁ hV
  exact coprime_of_coneGen hu₂ hV hw

/-- The lattice points `⌊i w⌋ = (1/V)((i a mod V) u₁ + i u₂)` in `Π(u₁, u₂)` for `i : ℕ`,
defined directly as integer vectors `i • w - ((i * a) / V : ℤ) • u₁`. -/
def coneParallelogramPt (u₁ w : Fin 2 → ℤ) (a V i : ℕ) : Fin 2 → ℤ :=
  (i : ℤ) • w - (((i * a) / V : ℕ) : ℤ) • u₁

/-- Characterization of `V • ⌊i w⌋` as `((i * a) % V) • u₁ + i • u₂`. -/
theorem coneParallelogramPt_spec {u₁ u₂ w : Fin 2 → ℤ} {a V : ℕ}
    (hw : (V : ℤ) • w = (a : ℤ) • u₁ + u₂) (i : ℕ) :
    (V : ℤ) • coneParallelogramPt u₁ w a V i =
      (((i * a) % V : ℕ) : ℤ) • u₁ + (i : ℤ) • u₂ := by
  have hdiv : (i * a) % V + V * ((i * a) / V) = i * a := Nat.mod_add_div (i * a) V
  have hdivZ : (((i * a) % V : ℕ) : ℤ) + (V : ℤ) * (((i * a) / V : ℕ) : ℤ) =
      (i : ℤ) * (a : ℤ) := by exact_mod_cast hdiv
  ext k
  have hwk := congrFun hw k
  simp only [coneParallelogramPt, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul] at hwk ⊢
  linear_combination (i : ℤ) * hwk - u₁ k * hdivZ

/-- Right determinant coordinate `det(⌊i w⌋, u₂) = (i * a) % V`. -/
theorem finTwoDet_coneParallelogramPt_right {u₁ u₂ w : Fin 2 → ℤ} {a V : ℕ}
    (hV : finTwoDet u₁ u₂ = (V : ℤ)) (hVpos : 0 < V)
    (hw : (V : ℤ) • w = (a : ℤ) • u₁ + u₂) (i : ℕ) :
    finTwoDet (coneParallelogramPt u₁ w a V i) u₂ = (((i * a) % V : ℕ) : ℤ) := by
  have hspec := coneParallelogramPt_spec hw i
  have hdet := congrArg (fun z ↦ finTwoDet z u₂) hspec
  rw [finTwoDet_smul_left, finTwoDet_add_left, finTwoDet_smul_left, finTwoDet_smul_left,
    finTwoDet_self, mul_zero, add_zero, hV] at hdet
  exact mul_left_cancel₀ (Int.natCast_ne_zero.mpr hVpos.ne') (by linarith)

/-- Left determinant coordinate `det(u₁, ⌊i w⌋) = i`. -/
theorem finTwoDet_left_coneParallelogramPt {u₁ u₂ w : Fin 2 → ℤ} {a V : ℕ}
    (hV : finTwoDet u₁ u₂ = (V : ℤ)) (hVpos : 0 < V)
    (hw : (V : ℤ) • w = (a : ℤ) • u₁ + u₂) (i : ℕ) :
    finTwoDet u₁ (coneParallelogramPt u₁ w a V i) = (i : ℤ) := by
  have hspec := coneParallelogramPt_spec hw i
  have hdet := congrArg (fun z ↦ finTwoDet u₁ z) hspec
  rw [finTwoDet_smul_right, finTwoDet_add_right, finTwoDet_smul_right, finTwoDet_smul_right,
    finTwoDet_self, mul_zero, zero_add, hV] at hdet
  exact mul_left_cancel₀ (Int.natCast_ne_zero.mpr hVpos.ne') (by linarith)

/-- Exact evaluation of `coneKappa u₁ u₂ (⌊i w⌋) + 1` in terms of the sawtooth function for
`1 ≤ i ≤ V - 1` when `Nat.Coprime a V`. -/
theorem coneKappa_coneParallelogramPt_add_one {u₁ u₂ w : Fin 2 → ℤ} {a V : ℕ}
    (hV : finTwoDet u₁ u₂ = (V : ℤ)) (hVpos : 0 < V) (hcop : Nat.Coprime a V)
    (hw : (V : ℤ) • w = (a : ℤ) • u₁ + u₂) {i : ℕ} (hi1 : 1 ≤ i) (hiV : i < V) :
    coneKappa u₁ u₂ (coneParallelogramPt u₁ w a V i) + 1 =
      -sawtooth ((a : ℚ) * (i : ℚ) / (V : ℚ)) + 1 / 2 - (i : ℚ) / (V : ℚ) := by
  have hVQ : (V : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hVpos.ne'
  have hd1 := finTwoDet_coneParallelogramPt_right hV hVpos hw i
  have hd2 := finTwoDet_left_coneParallelogramPt hV hVpos hw i
  rw [coneKappa_def, hd1, hd2, hV]
  have hnotdvd : ¬ (V ∣ i * a) := by
    intro hdvd
    have hV_dvd_i : V ∣ i := hcop.symm.dvd_of_dvd_mul_right hdvd
    exact absurd (Nat.le_of_dvd (by omega) hV_dvd_i) (by omega)
  have hmod_pos : 0 < (i * a) % V := Nat.pos_of_ne_zero fun h0 ↦ hnotdvd (Nat.dvd_of_mod_eq_zero h0)
  have hmod_lt : (i * a) % V < V := Nat.mod_lt _ hVpos
  have hdiv_nat : (i * a) % V + V * ((i * a) / V) = i * a := Nat.mod_add_div (i * a) V
  have hfract : Int.fract ((a : ℚ) * (i : ℚ) / (V : ℚ)) = (((i * a) % V : ℕ) : ℚ) / (V : ℚ) := by
    refine Int.fract_eq_iff.mpr ⟨by positivity,
      (div_lt_one (Nat.cast_pos.mpr hVpos)).mpr (Nat.cast_lt.mpr hmod_lt),
      ⟨(((i * a) / V : ℕ) : ℤ), ?_⟩⟩
    have hdivQ : (((i * a) % V : ℕ) : ℚ) + (V : ℚ) * (((i * a) / V : ℕ) : ℚ) =
        (i : ℚ) * (a : ℚ) := by exact_mod_cast hdiv_nat
    rw [Int.cast_natCast]
    field_simp
    linarith
  have hfract_ne : Int.fract ((a : ℚ) * (i : ℚ) / (V : ℚ)) ≠ 0 := by
    rw [hfract]
    exact div_ne_zero (Nat.cast_ne_zero.mpr hmod_pos.ne') hVQ
  rw [sawtooth_def, ite_eq_right hfract_ne, hfract, Int.cast_add, Int.cast_natCast,
    Int.cast_natCast, Int.cast_natCast]
  field_simp
  ring

/-- Every lattice point in the open fundamental parallelogram `Π^∘(u₁, u₂)` is of the form
`coneParallelogramPt u₁ w a V i` for a unique `i ∈ {1, ..., V - 1}`. -/
theorem isInOpenParallelogram_iff_exists_coneParallelogramPt {u₁ u₂ w : Fin 2 → ℤ} {a V : ℕ}
    (hu₁ : IsPrimitive u₁) (hV : finTwoDet u₁ u₂ = (V : ℤ)) (hVpos : 0 < V)
    (hcop : Nat.Coprime a V) (hw : (V : ℤ) • w = (a : ℤ) • u₁ + u₂) (n : Fin 2 → ℤ) :
    IsInOpenParallelogram u₁ u₂ n ↔
      ∃ i ∈ Finset.Ico 1 V, coneParallelogramPt u₁ w a V i = n := by
  constructor
  · intro ⟨h1, h2, h3, h4⟩
    rw [hV] at h2 h4
    set i : ℕ := (finTwoDet u₁ n).toNat
    have hi_cast : (i : ℤ) = finTwoDet u₁ n := Int.toNat_of_nonneg h3.le
    have hi1 : 1 ≤ i := by omega
    have hiV : i < V := by omega
    refine ⟨i, Finset.mem_Ico.mpr ⟨hi1, hiV⟩, ?_⟩
    set p := coneParallelogramPt u₁ w a V i
    have hdet2_p : finTwoDet u₁ p = (i : ℤ) := finTwoDet_left_coneParallelogramPt hV hVpos hw i
    have hdet1_p : finTwoDet p u₂ = (((i * a) % V : ℕ) : ℤ) :=
      finTwoDet_coneParallelogramPt_right hV hVpos hw i
    have hsub : (V : ℤ) • (p - n) = (finTwoDet p u₂ - finTwoDet n u₂) • u₁ := by
      have hp_cr := finTwoDet_smul_eq u₁ u₂ p
      have hn_cr := finTwoDet_smul_eq u₁ u₂ n
      rw [hV, hdet2_p] at hp_cr
      rw [hV, ← hi_cast] at hn_cr
      ext k
      have hpk := congrFun hp_cr k
      have hnk := congrFun hn_cr k
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hpk hnk ⊢
      linarith
    obtain ⟨f, hf⟩ := isPrimitive_def.1 hu₁
    have hf_sub := congrArg f hsub
    rw [map_zsmul, map_zsmul, hf, smul_eq_mul, smul_eq_mul, mul_one] at hf_sub
    have hdvd : (V : ℤ) ∣ finTwoDet p u₂ - finTwoDet n u₂ := ⟨f (p - n), hf_sub.symm⟩
    have hmod_lt : (i * a) % V < V := Nat.mod_lt _ hVpos
    have hp_bd : 0 ≤ finTwoDet p u₂ ∧ finTwoDet p u₂ < (V : ℤ) := by
      rw [hdet1_p]; exact ⟨by positivity, by exact_mod_cast hmod_lt⟩
    obtain ⟨m, hm⟩ := hdvd
    have hm0 : m = 0 := by nlinarith
    have hdet_eq : finTwoDet p u₂ = finTwoDet n u₂ := by rw [hm0, mul_zero] at hm; linarith
    rw [hdet_eq, sub_self, zero_smul] at hsub
    ext k
    have hk := congrFun hsub k
    simp only [Pi.smul_apply, Pi.sub_apply, Pi.zero_apply, smul_eq_mul] at hk
    have hVne : (V : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hVpos.ne'
    have h0 : p k - n k = 0 := (mul_eq_zero.mp hk).resolve_left hVne
    linarith
  · rintro ⟨i, hi, rfl⟩
    rw [Finset.mem_Ico] at hi
    have hd1 := finTwoDet_coneParallelogramPt_right hV hVpos hw i
    have hd2 := finTwoDet_left_coneParallelogramPt hV hVpos hw i
    have hnotdvd : ¬ (V ∣ i * a) := by
      intro hdvd
      have hV_dvd_i : V ∣ i := hcop.symm.dvd_of_dvd_mul_right hdvd
      exact absurd (Nat.le_of_dvd (by omega) hV_dvd_i) (by omega)
    have hmod_pos : 0 < (i * a) % V :=
      Nat.pos_of_ne_zero fun h0 ↦ hnotdvd (Nat.dvd_of_mod_eq_zero h0)
    have hmod_lt : (i * a) % V < V := Nat.mod_lt _ hVpos
    rw [isInOpenParallelogram_iff, hd1, hd2, hV]
    exact ⟨by exact_mod_cast hmod_pos, by exact_mod_cast hmod_lt,
      by exact_mod_cast (by omega : 0 < i), by exact_mod_cast hi.2⟩

/-- The finite set of lattice points in the open fundamental parallelogram `Π^∘(u₁, u₂)` is
`Finset.image (coneParallelogramPt u₁ w a V) (Finset.Ico 1 V)`. -/
def openParallelogramFinset (u₁ w : Fin 2 → ℤ) (a V : ℕ) : Finset (Fin 2 → ℤ) :=
  (Finset.Ico 1 V).image (coneParallelogramPt u₁ w a V)

theorem openParallelogramFinset_def (u₁ w : Fin 2 → ℤ) (a V : ℕ) :
    openParallelogramFinset u₁ w a V = (Finset.Ico 1 V).image (coneParallelogramPt u₁ w a V) := rfl

theorem mem_openParallelogramFinset_iff {u₁ u₂ w : Fin 2 → ℤ} {a V : ℕ}
    (hu₁ : IsPrimitive u₁) (hV : finTwoDet u₁ u₂ = (V : ℤ)) (hVpos : 0 < V)
    (hcop : Nat.Coprime a V) (hw : (V : ℤ) • w = (a : ℤ) • u₁ + u₂) (n : Fin 2 → ℤ) :
    n ∈ openParallelogramFinset u₁ w a V ↔ IsInOpenParallelogram u₁ u₂ n := by
  rw [openParallelogramFinset_def, Finset.mem_image,
    isInOpenParallelogram_iff_exists_coneParallelogramPt hu₁ hV hVpos hcop hw]

/-- The finite set of lattice points in `∇_σ^∘ ∩ ℤ²`, carved out from the open fundamental
parallelogram by `finTwoDet n u₂ + finTwoDet u₁ n < finTwoDet u₁ u₂`. -/
def coneTriangleInteriorFinset (u₁ u₂ w : Fin 2 → ℤ) (a V : ℕ) : Finset (Fin 2 → ℤ) :=
  (openParallelogramFinset u₁ w a V).filter
    fun n ↦ finTwoDet n u₂ + finTwoDet u₁ n < finTwoDet u₁ u₂

theorem mem_coneTriangleInteriorFinset_iff {u₁ u₂ w : Fin 2 → ℤ} {a V : ℕ}
    (hu₁ : IsPrimitive u₁) (hV : finTwoDet u₁ u₂ = (V : ℤ)) (hVpos : 0 < V)
    (hcop : Nat.Coprime a V) (hw : (V : ℤ) • w = (a : ℤ) • u₁ + u₂) (n : Fin 2 → ℤ) :
    n ∈ coneTriangleInteriorFinset u₁ u₂ w a V ↔ IsInConeTriangleInterior u₁ u₂ n := by
  rw [coneTriangleInteriorFinset, Finset.mem_filter,
    mem_openParallelogramFinset_iff hu₁ hV hVpos hcop hw, isInOpenParallelogram_iff,
    isInConeTriangleInterior_iff]
  constructor
  · rintro ⟨⟨h1, _, h3, _⟩, hsum⟩; exact ⟨h1, h3, hsum⟩
  · rintro ⟨h1, h3, hsum⟩; exact ⟨⟨h1, by linarith, h3, by linarith⟩, hsum⟩

theorem coneTriangleInteriorPts_eq_coneTriangleInteriorFinset {u₁ u₂ w : Fin 2 → ℤ} {a V : ℕ}
    (hu₁ : IsPrimitive u₁) (hV : finTwoDet u₁ u₂ = (V : ℤ)) (hVpos : 0 < V)
    (hcop : Nat.Coprime a V) (hw : (V : ℤ) • w = (a : ℤ) • u₁ + u₂) :
    coneTriangleInteriorPts u₁ u₂ = coneTriangleInteriorFinset u₁ u₂ w a V := by
  ext n
  rw [mem_coneTriangleInteriorPts_iff (by omega),
    mem_coneTriangleInteriorFinset_iff hu₁ hV hVpos hcop hw]

/-- Symmetry of `(κ(n) + 1)²` on the open fundamental parallelogram `Π^∘(u₁, u₂)` under the
involution `n ↦ u₁ + u₂ - n`: twice the sum over `∇_σ^∘ ∩ ℤ²` equals the sum over
`Π^∘(u₁, u₂) ∩ ℤ²`. -/
theorem two_mul_sum_coneTriangleInterior_eq_sum_openParallelogram {u₁ u₂ w : Fin 2 → ℤ} {a V : ℕ}
    (hu₁ : IsPrimitive u₁) (hV : finTwoDet u₁ u₂ = (V : ℤ)) (hVpos : 0 < V)
    (hcop : Nat.Coprime a V) (hw : (V : ℤ) • w = (a : ℤ) • u₁ + u₂) :
    2 * ∑ n ∈ coneTriangleInteriorFinset u₁ u₂ w a V, (coneKappa u₁ u₂ n + 1) ^ 2 =
      ∑ i ∈ Finset.Ico 1 V, (coneKappa u₁ u₂ (coneParallelogramPt u₁ w a V i) + 1) ^ 2 := by
  have hVQ : (V : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hVpos.ne'
  set S := openParallelogramFinset u₁ w a V
  set A := coneTriangleInteriorFinset u₁ u₂ w a V
  set B := S.filter fun n ↦ finTwoDet u₁ u₂ < finTwoDet n u₂ + finTwoDet u₁ n
  have hinv_mem : ∀ n ∈ A, u₁ + u₂ - n ∈ B := by
    intro n hn
    rw [mem_coneTriangleInteriorFinset_iff hu₁ hV hVpos hcop hw] at hn
    rcases hn with ⟨h1, h2, hsum⟩
    have hd1 : finTwoDet (u₁ + u₂ - n) u₂ = finTwoDet u₁ u₂ - finTwoDet n u₂ := by
      rw [show u₁ + u₂ - n = u₁ + u₂ + (-1 : ℤ) • n by ext k; simp; ring,
        finTwoDet_add_left, finTwoDet_add_left, finTwoDet_self, add_zero, finTwoDet_smul_left]
      ring
    have hd2 : finTwoDet u₁ (u₁ + u₂ - n) = finTwoDet u₁ u₂ - finTwoDet u₁ n := by
      rw [show u₁ + u₂ - n = u₁ + u₂ + (-1 : ℤ) • n by ext k; simp; ring,
        finTwoDet_add_right, finTwoDet_add_right, finTwoDet_self, zero_add, finTwoDet_smul_right]
      ring
    refine Finset.mem_filter.mpr
      ⟨(mem_openParallelogramFinset_iff hu₁ hV hVpos hcop hw _).mpr ?_, ?_⟩
    · rw [isInOpenParallelogram_iff, hd1, hd2]
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · rw [hd1, hd2]; linarith
  have hinv_val : ∀ n, (coneKappa u₁ u₂ (u₁ + u₂ - n) + 1) ^ 2 = (coneKappa u₁ u₂ n + 1) ^ 2 := by
    intro n
    have hd1 : finTwoDet (u₁ + u₂ - n) u₂ = finTwoDet u₁ u₂ - finTwoDet n u₂ := by
      rw [show u₁ + u₂ - n = u₁ + u₂ + (-1 : ℤ) • n by ext k; simp; ring,
        finTwoDet_add_left, finTwoDet_add_left, finTwoDet_self, add_zero, finTwoDet_smul_left]
      ring
    have hd2 : finTwoDet u₁ (u₁ + u₂ - n) = finTwoDet u₁ u₂ - finTwoDet u₁ n := by
      rw [show u₁ + u₂ - n = u₁ + u₂ + (-1 : ℤ) • n by ext k; simp; ring,
        finTwoDet_add_right, finTwoDet_add_right, finTwoDet_self, zero_add, finTwoDet_smul_right]
      ring
    rw [coneKappa_def, coneKappa_def, hd1, hd2, hV]
    push_cast
    field_simp
    ring
  have hsumB : ∑ n ∈ B, (coneKappa u₁ u₂ n + 1) ^ 2 = ∑ n ∈ A, (coneKappa u₁ u₂ n + 1) ^ 2 := by
    symm
    refine Finset.sum_bij (fun n _ ↦ u₁ + u₂ - n) hinv_mem
      (fun x _ y _ hxy ↦ by
        ext k; have hk := congrFun hxy k; simp at hk; linarith)
      (fun m hm ↦ ?_)
      (fun n _ ↦ (hinv_val n).symm)
    refine ⟨u₁ + u₂ - m, ?_, by ext k; simp⟩
    rw [Finset.mem_filter, mem_openParallelogramFinset_iff hu₁ hV hVpos hcop hw] at hm
    rcases hm with ⟨⟨h1, h2, h3, h4⟩, hgt⟩
    rw [mem_coneTriangleInteriorFinset_iff hu₁ hV hVpos hcop hw, isInConeTriangleInterior_iff]
    have hd1 : finTwoDet (u₁ + u₂ - m) u₂ = finTwoDet u₁ u₂ - finTwoDet m u₂ := by
      rw [show u₁ + u₂ - m = u₁ + u₂ + (-1 : ℤ) • m by ext k; simp; ring,
        finTwoDet_add_left, finTwoDet_add_left, finTwoDet_self, add_zero, finTwoDet_smul_left]
      ring
    have hd2 : finTwoDet u₁ (u₁ + u₂ - m) = finTwoDet u₁ u₂ - finTwoDet u₁ m := by
      rw [show u₁ + u₂ - m = u₁ + u₂ + (-1 : ℤ) • m by ext k; simp; ring,
        finTwoDet_add_right, finTwoDet_add_right, finTwoDet_self, zero_add, finTwoDet_smul_right]
      ring
    rw [hd1, hd2]
    exact ⟨by linarith, by linarith, by linarith⟩
  have hsumS : ∑ n ∈ S, (coneKappa u₁ u₂ n + 1) ^ 2 =
      (∑ n ∈ A, (coneKappa u₁ u₂ n + 1) ^ 2) + (∑ n ∈ B, (coneKappa u₁ u₂ n + 1) ^ 2) := by
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro n hnA hnB
      have h1 := (Finset.mem_filter.mp hnA).2
      have h2 := (Finset.mem_filter.mp hnB).2
      omega
    rw [← Finset.sum_union hdisj]
    refine (Finset.sum_subset (Finset.union_subset (Finset.filter_subset _ _)
      (Finset.filter_subset _ _)) ?_).symm
    intro n hnS hnAB
    rw [Finset.mem_union, not_or] at hnAB
    have hnotA : ¬ (finTwoDet n u₂ + finTwoDet u₁ n < finTwoDet u₁ u₂) :=
      fun hlt ↦ hnAB.1 (Finset.mem_filter.mpr ⟨hnS, hlt⟩)
    have hnotB : ¬ (finTwoDet u₁ u₂ < finTwoDet n u₂ + finTwoDet u₁ n) :=
      fun hgt ↦ hnAB.2 (Finset.mem_filter.mpr ⟨hnS, hgt⟩)
    have heq : finTwoDet n u₂ + finTwoDet u₁ n = finTwoDet u₁ u₂ := by omega
    rw [coneKappa_def, heq, hV]
    push_cast; field_simp; ring
  have hsum_img : ∑ n ∈ S, (coneKappa u₁ u₂ n + 1) ^ 2 =
      ∑ i ∈ Finset.Ico 1 V, (coneKappa u₁ u₂ (coneParallelogramPt u₁ w a V i) + 1) ^ 2 := by
    dsimp only [S]
    rw [openParallelogramFinset_def, Finset.sum_image]
    intro i _ j _ hij
    have hd := congrArg (finTwoDet u₁) hij
    rw [finTwoDet_left_coneParallelogramPt hV hVpos hw i,
      finTwoDet_left_coneParallelogramPt hV hVpos hw j] at hd
    exact Int.ofNat.inj hd
  rw [← hsum_img, hsumS, hsumB]; ring

private lemma sum_Ico_nat_cast_rat (V : ℕ) (hV : 0 < V) :
    ∑ i ∈ Finset.Ico 1 V, (i : ℚ) = (V : ℚ) * ((V : ℚ) - 1) / 2 := by
  have h1 : Finset.range V = insert 0 (Finset.Ico 1 V) := by
    ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  have hrange : ∀ n : ℕ, ∑ i ∈ Finset.range n, (i : ℚ) = (n : ℚ) * ((n : ℚ) - 1) / 2 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  have hsum := hrange V
  rw [h1, Finset.sum_insert (by simp)] at hsum
  simpa using hsum

private lemma sum_Ico_sq_nat_cast_rat (V : ℕ) (hV : 0 < V) :
    ∑ i ∈ Finset.Ico 1 V, (i : ℚ) ^ 2 = (V : ℚ) * ((V : ℚ) - 1) * (2 * (V : ℚ) - 1) / 6 := by
  have h1 : Finset.range V = insert 0 (Finset.Ico 1 V) := by
    ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  have hrange : ∀ n : ℕ, ∑ i ∈ Finset.range n, (i : ℚ) ^ 2 =
      (n : ℚ) * ((n : ℚ) - 1) * (2 * (n : ℚ) - 1) / 6 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  have hsum := hrange V
  rw [h1, Finset.sum_insert (by simp)] at hsum
  simpa using hsum

private lemma sum_Ico_sawtooth_eq_zero {a V : ℕ} (hV : 0 < V) :
    ∑ i ∈ Finset.Ico 1 V, sawtooth ((a : ℚ) * (i : ℚ) / (V : ℚ)) = 0 := by
  have hVQ : (V : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hV.ne'
  have hpair : ∑ i ∈ Finset.Ico 1 V, sawtooth ((a : ℚ) * (i : ℚ) / (V : ℚ)) =
      ∑ i ∈ Finset.Ico 1 V, -sawtooth ((a : ℚ) * (i : ℚ) / (V : ℚ)) := by
    refine Finset.sum_bij (fun i _ ↦ V - i)
      (fun i hi ↦ Finset.mem_Ico.mpr (by have := Finset.mem_Ico.mp hi; omega))
      (fun i hi j hj hij ↦ by
        have := Finset.mem_Ico.mp hi; have := Finset.mem_Ico.mp hj; omega)
      (fun j hj ↦ ⟨V - j, Finset.mem_Ico.mpr (by have := Finset.mem_Ico.mp hj; omega),
        by have := Finset.mem_Ico.mp hj; omega⟩)
      (fun i hi ↦ ?_)
    have hi' := Finset.mem_Ico.mp hi
    have hcast : ((V - i : ℕ) : ℚ) = (V : ℚ) - (i : ℚ) := Nat.cast_sub hi'.2.le
    rw [hcast, show (a : ℚ) * ((V : ℚ) - (i : ℚ)) / (V : ℚ) =
        -((a : ℚ) * (i : ℚ) / (V : ℚ)) + ((a : ℤ) : ℚ) by push_cast; field_simp; ring,
      sawtooth_add_int, sawtooth_neg, neg_neg]
  rw [Finset.sum_neg_distrib] at hpair
  linarith

private lemma sum_Ico_sawtooth_sq_eq {a V : ℕ} (hV : 0 < V) (hcop : Nat.Coprime a V) :
    ∑ i ∈ Finset.Ico 1 V, sawtooth ((a : ℚ) * (i : ℚ) / (V : ℚ)) ^ 2 =
      ((V : ℚ) - 1) * ((V : ℚ) - 2) / (12 * (V : ℚ)) := by
  have hVQ : (V : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hV.ne'
  have h_bij : ∑ i ∈ Finset.Ico 1 V, sawtooth ((a : ℚ) * (i : ℚ) / (V : ℚ)) ^ 2 =
      ∑ j ∈ Finset.Ico 1 V, sawtooth ((j : ℚ) / (V : ℚ)) ^ 2 := by
    have : NeZero V := ⟨hV.ne'⟩
    have hunit : IsUnit (a : ZMod V) := (ZMod.isUnit_iff_coprime a V).mpr hcop
    let e : ZMod V ≃ ZMod V := hunit.unit.mulLeft
    have h1 : Finset.range V = insert 0 (Finset.Ico 1 V) := by
      ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    have hzero_a : sawtooth ((a : ℚ) * ((0 : ℕ) : ℚ) / (V : ℚ)) ^ 2 = 0 := by
      have h0 : sawtooth (0 : ℚ) = 0 := by simp
      rw [Nat.cast_zero, mul_zero, zero_div, h0, zero_pow (by decide)]
    have hzero_1 : sawtooth (((0 : ℕ) : ℚ) / (V : ℚ)) ^ 2 = 0 := by
      have h0 : sawtooth (0 : ℚ) = 0 := by simp
      rw [Nat.cast_zero, zero_div, h0, zero_pow (by decide)]
    have hrange_a : ∑ i ∈ Finset.range V, sawtooth ((a : ℚ) * (i : ℚ) / (V : ℚ)) ^ 2 =
        ∑ i ∈ Finset.Ico 1 V, sawtooth ((a : ℚ) * (i : ℚ) / (V : ℚ)) ^ 2 := by
      rw [h1, Finset.sum_insert (by simp), hzero_a, zero_add]
    have hrange_1 : ∑ j ∈ Finset.range V, sawtooth ((j : ℚ) / (V : ℚ)) ^ 2 =
        ∑ j ∈ Finset.Ico 1 V, sawtooth ((j : ℚ) / (V : ℚ)) ^ 2 := by
      rw [h1, Finset.sum_insert (by simp), hzero_1, zero_add]
    rw [← hrange_a, ← hrange_1, ← ZMod.sum_val_eq_sum_range, ← ZMod.sum_val_eq_sum_range,
      ← Equiv.sum_comp e (fun x : ZMod V ↦ sawtooth ((x.val : ℚ) / (V : ℚ)) ^ 2)]
    refine Fintype.sum_congr _ _ fun x ↦ ?_
    have he_val : ((e x).val : ℤ) ≡ (a : ℤ) * (x.val : ℤ) [ZMOD (V : ℤ)] := by
      rw [← ZMod.intCast_eq_intCast_iff, Int.cast_natCast, ZMod.natCast_zmod_val,
        Int.cast_mul, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val]
      rfl
    obtain ⟨q, hq⟩ := he_val.symm.dvd
    have hZ : ((e x).val : ℤ) = (a : ℤ) * (x.val : ℤ) + (V : ℤ) * q := by linarith
    have hQ : ((e x).val : ℚ) = (a : ℚ) * (x.val : ℚ) + (V : ℚ) * (q : ℚ) := by exact_mod_cast hZ
    have hdiv : ((e x).val : ℚ) / (V : ℚ) = (a : ℚ) * (x.val : ℚ) / (V : ℚ) + (q : ℚ) := by
      rw [hQ]; field_simp
    symm
    rw [hdiv, sawtooth_add_int]
  rw [h_bij, ← dedekindSum_one_left hV, dedekindSum_def]
  have h1 : Finset.Icc 1 V = insert V (Finset.Ico 1 V) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [h1, Finset.sum_insert (by simp)]
  have hV_term : sawtooth ((1 : ℤ) * (V : ℚ) / (V : ℚ)) * sawtooth ((V : ℚ) / (V : ℚ)) = 0 := by
    rw [div_self hVQ, show (1 : ℚ) = ((1 : ℤ) : ℚ) from rfl, sawtooth_int, mul_zero]
  rw [hV_term, zero_add]
  refine Finset.sum_congr rfl fun j _ ↦ by simp [sq]

private lemma sum_Ico_div_mul_sawtooth_eq {a V : ℕ} (hV : 0 < V) :
    ∑ i ∈ Finset.Ico 1 V, ((i : ℚ) / (V : ℚ)) * sawtooth ((a : ℚ) * (i : ℚ) / (V : ℚ)) =
      dedekindSum (a : ℤ) V := by
  have hVQ : (V : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hV.ne'
  rw [dedekindSum_def]
  have h1 : Finset.Icc 1 V = insert V (Finset.Ico 1 V) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [h1, Finset.sum_insert (by simp)]
  have hV_term : sawtooth (((a : ℤ) : ℚ) * (V : ℚ) / (V : ℚ)) *
      sawtooth ((V : ℚ) / (V : ℚ)) = 0 := by
    rw [div_self hVQ, show (1 : ℚ) = ((1 : ℤ) : ℚ) from rfl, sawtooth_int, mul_zero]
  rw [hV_term, zero_add]
  have hterm : ∀ i ∈ Finset.Ico 1 V,
      ((i : ℚ) / (V : ℚ)) * sawtooth ((a : ℚ) * (i : ℚ) / (V : ℚ)) =
        sawtooth (((a : ℤ) : ℚ) * (i : ℚ) / (V : ℚ)) * sawtooth ((i : ℚ) / (V : ℚ)) +
        (1 / 2 : ℚ) * sawtooth ((a : ℚ) * (i : ℚ) / (V : ℚ)) := by
    intro i hi
    have hi' := Finset.mem_Ico.mp hi
    have hpos : (0 : ℚ) < (i : ℚ) / (V : ℚ) :=
      div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr hV)
    have hlt : (i : ℚ) / (V : ℚ) < 1 :=
      (div_lt_one (Nat.cast_pos.mpr hV)).mpr (Nat.cast_lt.mpr hi'.2)
    have hfr : Int.fract ((i : ℚ) / (V : ℚ)) = (i : ℚ) / (V : ℚ) :=
      Int.fract_eq_self.mpr ⟨hpos.le, hlt⟩
    have hne : Int.fract ((i : ℚ) / (V : ℚ)) ≠ 0 := by rw [hfr]; exact hpos.ne'
    rw [sawtooth_def ((i : ℚ) / (V : ℚ)), ite_eq_right hne, hfr]
    push_cast; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_Ico_sawtooth_eq_zero hV, mul_zero, add_zero]

/-- **Lemma `lemKappa` (Equation `eq:LHS`)**: for every positively oriented 2D lattice cone with
primitive ray generators `u₁, u₂`, volume `V = finTwoDet u₁ u₂`, and generating vector
`w = (1/V)(a u₁ + u₂)` (`Nat.Coprime a V`),
`12 ∑_{n ∈ ∇_σ^∘ ∩ ℤ²} (κ(n) + 1)² = (V - 1)(V - 2) / V + 12 s(a, V)`. -/
theorem twelve_mul_sum_coneTriangleInterior_eq {u₁ u₂ w : Fin 2 → ℤ} {a V : ℕ}
    (hu₁ : IsPrimitive u₁) (hV : finTwoDet u₁ u₂ = (V : ℤ)) (hVpos : 0 < V)
    (hcop : Nat.Coprime a V) (hw : (V : ℤ) • w = (a : ℤ) • u₁ + u₂) :
    12 * ∑ n ∈ coneTriangleInteriorFinset u₁ u₂ w a V, (coneKappa u₁ u₂ n + 1) ^ 2 =
      ((V : ℚ) - 1) * ((V : ℚ) - 2) / (V : ℚ) + 12 * dedekindSum (a : ℤ) V := by
  have hVQ : (V : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hVpos.ne'
  have hsym := two_mul_sum_coneTriangleInterior_eq_sum_openParallelogram hu₁ hV hVpos hcop hw
  have hterm : ∀ i ∈ Finset.Ico 1 V,
      (coneKappa u₁ u₂ (coneParallelogramPt u₁ w a V i) + 1) ^ 2 =
        sawtooth ((a : ℚ) * (i : ℚ) / (V : ℚ)) ^ 2 -
        sawtooth ((a : ℚ) * (i : ℚ) / (V : ℚ)) +
        2 * (((i : ℚ) / (V : ℚ)) * sawtooth ((a : ℚ) * (i : ℚ) / (V : ℚ))) -
        (1 / (V : ℚ)) * (i : ℚ) + 1 / 4 + (1 / (V : ℚ) ^ 2) * (i : ℚ) ^ 2 := by
    intro i hi
    have hi' := Finset.mem_Ico.mp hi
    rw [coneKappa_coneParallelogramPt_add_one hV hVpos hcop hw hi'.1 hi'.2]
    ring
  have hsum_Ico :
      ∑ i ∈ Finset.Ico 1 V, (coneKappa u₁ u₂ (coneParallelogramPt u₁ w a V i) + 1) ^ 2 =
        ((V : ℚ) - 1) * ((V : ℚ) - 2) / (6 * (V : ℚ)) + 2 * dedekindSum (a : ℤ) V := by
    rw [Finset.sum_congr rfl hterm]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    rw [sum_Ico_sawtooth_sq_eq hVpos hcop, sum_Ico_sawtooth_eq_zero hVpos,
      sum_Ico_div_mul_sawtooth_eq hVpos, sum_Ico_nat_cast_rat V hVpos,
      sum_Ico_sq_nat_cast_rat V hVpos, Nat.cast_sub hVpos, Nat.cast_one]
    field_simp; ring
  have h12 : 12 * ∑ n ∈ coneTriangleInteriorFinset u₁ u₂ w a V, (coneKappa u₁ u₂ n + 1) ^ 2 =
      6 * (2 * ∑ n ∈ coneTriangleInteriorFinset u₁ u₂ w a V, (coneKappa u₁ u₂ n + 1) ^ 2) := by
    ring
  rw [h12, hsym, hsum_Ico]
  field_simp; ring

/-- For primitive `u₁, u₂` with `V = finTwoDet u₁ u₂ > 0`,
`12 ∑_{n ∈ ∇_σ^∘ ∩ ℤ²} (κ(n) + 1)² = (V - 1)(V - 2) / V + 12 s(a, V)`. -/
theorem twelve_mul_sum_coneTriangleInteriorPts_eq {u₁ u₂ : Fin 2 → ℤ}
    (hu₁ : IsPrimitive u₁) (hu₂ : IsPrimitive u₂) (hV : 0 < finTwoDet u₁ u₂) :
    12 * ∑ n ∈ coneTriangleInteriorPts u₁ u₂, (coneKappa u₁ u₂ n + 1) ^ 2 =
      (((finTwoDet u₁ u₂ : ℤ) : ℚ) - 1) * (((finTwoDet u₁ u₂ : ℤ) : ℚ) - 2) /
        ((finTwoDet u₁ u₂ : ℤ) : ℚ) +
      12 * dedekindSum (coneGenParam hu₁ hV : ℤ) (finTwoDet u₁ u₂).natAbs := by
  set V : ℕ := (finTwoDet u₁ u₂).natAbs
  have hV_eq : finTwoDet u₁ u₂ = (V : ℤ) := (Int.natAbs_of_nonneg hV.le).symm
  have hVpos : 0 < V := by omega
  have hcop := coneGenParam_coprime hu₁ hu₂ hV
  obtain ⟨w, hw⟩ := exists_coneGenVec hu₁ hV
  have hw' : (V : ℤ) • w = (coneGenParam hu₁ hV : ℤ) • u₁ + u₂ := by rwa [← hV_eq]
  rw [coneTriangleInteriorPts_eq_coneTriangleInteriorFinset hu₁ hV_eq hVpos hcop hw']
  have h := twelve_mul_sum_coneTriangleInterior_eq hu₁ hV_eq hVpos hcop hw'
  have hVQ : ((finTwoDet u₁ u₂ : ℤ) : ℚ) = (V : ℚ) := by
    rw [hV_eq, Int.cast_natCast]
  rw [← hVQ] at h
  exact h

/-- The algebraic LHS quantity `(V - 1)(V - 2) / V + 12 s(a, V)`. -/
def coneLHS (a V : ℕ) : ℚ :=
  ((V : ℚ) - 1) * ((V : ℚ) - 2) / (V : ℚ) + 12 * dedekindSum (a : ℤ) V

theorem coneLHS_def (a V : ℕ) :
    coneLHS a V = ((V : ℚ) - 1) * ((V : ℚ) - 2) / (V : ℚ) + 12 * dedekindSum (a : ℤ) V := rfl

/-- At `V = 1` (unimodular cone), `coneLHS a 1 = 0`. -/
@[simp] theorem coneLHS_one (a : ℕ) : coneLHS a 1 = 0 := by
  rw [coneLHS_def, dedekindSum_eq_gaussSum]
  simp

/-- **Case I LHS difference (Equation `eq:diffLHS2`)**: for `V̂ ≥ 1`, `â ≥ 1`, `Nat.Coprime â V̂`,
`coneLHS â (V̂ + â) - coneLHS â V̂ = (â + 1) * (1 - (â + 1) / (V̂ * (V̂ + â)))`. -/
theorem coneLHS_sub_caseI {a V : ℕ} (ha : 0 < a) (hV : 0 < V) (hcop : Nat.Coprime a V) :
    coneLHS a (V + a) - coneLHS a V =
      ((a : ℚ) + 1) * (1 - ((a : ℚ) + 1) / ((V : ℚ) * ((V : ℚ) + (a : ℚ)))) := by
  have haQ : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  have hVQ : (V : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hV.ne'
  have hVa_pos : 0 < V + a := Nat.add_pos_left hV a
  have hVaQ : ((V + a : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hVa_pos.ne'
  have hcop_Va : Nat.Coprime a (V + a) := by
    rw [Nat.coprime_add_self_right]; exact hcop
  have hrec1 := dedekindSum_reciprocity ha hVa_pos hcop_Va
  have hrec2 := dedekindSum_reciprocity ha hV hcop
  have hper : dedekindSum ((V + a : ℕ) : ℤ) a = dedekindSum (V : ℤ) a := by
    have h := dedekindSum_sub_mul ((V + a : ℕ) : ℤ) 1 a
    rw [show ((V + a : ℕ) : ℤ) - 1 * (a : ℤ) = (V : ℤ) by push_cast; ring] at h
    exact h.symm
  rw [coneLHS_def, coneLHS_def]
  have hded_diff : 12 * dedekindSum (a : ℤ) (V + a) - 12 * dedekindSum (a : ℤ) V =
      (-((a : ℚ) ^ 2) + (a : ℚ) * (V : ℚ) + (V : ℚ) ^ 2 - 1) /
        ((V : ℚ) * ((V : ℚ) + (a : ℚ))) := by
    have hsum : dedekindSum (a : ℤ) (V + a) - dedekindSum (a : ℤ) V =
        1 / 12 * ((a : ℚ) / ((V + a : ℕ) : ℚ) + 1 / ((a : ℚ) * ((V + a : ℕ) : ℚ)) +
          ((V + a : ℕ) : ℚ) / (a : ℚ) -
          ((a : ℚ) / (V : ℚ) + 1 / ((a : ℚ) * (V : ℚ)) + (V : ℚ) / (a : ℚ))) := by
      linarith [hrec1, hrec2, hper]
    rw [show 12 * dedekindSum (a : ℤ) (V + a) - 12 * dedekindSum (a : ℤ) V =
        12 * (dedekindSum (a : ℤ) (V + a) - dedekindSum (a : ℤ) V) by ring, hsum]
    push_cast at hVaQ ⊢
    field_simp
    ring
  have hrat_diff :
      (((V + a : ℕ) : ℚ) - 1) * (((V + a : ℕ) : ℚ) - 2) / ((V + a : ℕ) : ℚ) -
        ((V : ℚ) - 1) * ((V : ℚ) - 2) / (V : ℚ) =
      (a : ℚ) * ((a : ℚ) * (V : ℚ) + (V : ℚ) ^ 2 - 2) / ((V : ℚ) * ((V : ℚ) + (a : ℚ))) := by
    push_cast at hVaQ ⊢
    field_simp; ring
  have hcombine :
      coneLHS a (V + a) - coneLHS a V =
        ((((V + a : ℕ) : ℚ) - 1) * (((V + a : ℕ) : ℚ) - 2) / ((V + a : ℕ) : ℚ) -
          ((V : ℚ) - 1) * ((V : ℚ) - 2) / (V : ℚ)) +
        (12 * dedekindSum (a : ℤ) (V + a) - 12 * dedekindSum (a : ℤ) V) := by
    rw [coneLHS_def, coneLHS_def]; ring
  rw [← coneLHS_def, ← coneLHS_def, hcombine, hrat_diff, hded_diff]
  push_cast at hVaQ ⊢
  field_simp; ring

/-- **Case II LHS difference (Equation `eq:diffLHS1`)**: for `1 ≤ â < V̂` with `Nat.Coprime â V̂`,
`coneLHS V̂ (2 V̂ - â) - coneLHS â V̂ = (V̂ - â - 1) * (1 + (V̂ - â - 1) / (V̂ * (2 V̂ - â)))`. -/
theorem coneLHS_sub_caseII {a V : ℕ} (ha : 0 < a) (haV : a < V) (hcop : Nat.Coprime a V) :
    coneLHS V (2 * V - a) - coneLHS a V =
      ((V : ℚ) - (a : ℚ) - 1) *
        (1 + ((V : ℚ) - (a : ℚ) - 1) / ((V : ℚ) * (2 * (V : ℚ) - (a : ℚ)))) := by
  have hV : 0 < V := lt_trans ha haV
  have h2Va_pos : 0 < 2 * V - a := by omega
  have hVQ : (V : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hV.ne'
  have h2VaQ : ((2 * V - a : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr h2Va_pos.ne'
  have h2Va_cast : ((2 * V - a : ℕ) : ℚ) = 2 * (V : ℚ) - (a : ℚ) := by
    rw [Nat.cast_sub (by omega : a ≤ 2 * V)]; push_cast; ring
  have hcop_2Va : Nat.Coprime V (2 * V - a) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have hd1 : Nat.gcd V (2 * V - a) ∣ V := Nat.gcd_dvd_left _ _
    have hd2 : Nat.gcd V (2 * V - a) ∣ 2 * V - a := Nat.gcd_dvd_right _ _
    have hd_a : Nat.gcd V (2 * V - a) ∣ a := by
      set g := Nat.gcd V (2 * V - a)
      have h2V : g ∣ 2 * V := dvd_mul_of_dvd_right hd1 2
      have hsub : 2 * V - (2 * V - a) = a := by omega
      rw [← hsub]
      exact Nat.dvd_sub h2V hd2
    exact Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd hd_a hd1)
  have hrec := dedekindSum_reciprocity hV h2Va_pos hcop_2Va
  have hper_neg : dedekindSum ((2 * V - a : ℕ) : ℤ) V = -dedekindSum (a : ℤ) V := by
    have h1 := dedekindSum_sub_mul ((2 * V - a : ℕ) : ℤ) 2 V
    rw [show ((2 * V - a : ℕ) : ℤ) - 2 * (V : ℤ) = -(a : ℤ) by omega,
      dedekindSum_neg_left] at h1
    exact h1.symm
  have hded_diff : 12 * dedekindSum (V : ℤ) (2 * V - a) - 12 * dedekindSum (a : ℤ) V =
      -3 + ((V : ℚ) ^ 2 + (2 * (V : ℚ) - (a : ℚ)) ^ 2 + 1) /
        ((V : ℚ) * (2 * (V : ℚ) - (a : ℚ))) := by
    have hsum : dedekindSum (V : ℤ) (2 * V - a) - dedekindSum (a : ℤ) V =
        -1 / 4 + 1 / 12 * ((V : ℚ) / ((2 * V - a : ℕ) : ℚ) +
          1 / ((V : ℚ) * ((2 * V - a : ℕ) : ℚ)) + ((2 * V - a : ℕ) : ℚ) / (V : ℚ)) := by
      linarith [hrec, hper_neg]
    rw [show 12 * dedekindSum (V : ℤ) (2 * V - a) - 12 * dedekindSum (a : ℤ) V =
        12 * (dedekindSum (V : ℤ) (2 * V - a) - dedekindSum (a : ℤ) V) by ring, hsum,
      h2Va_cast]
    rw [h2Va_cast] at h2VaQ
    field_simp; ring
  have hcombine :
      coneLHS V (2 * V - a) - coneLHS a V =
        ((((2 * V - a : ℕ) : ℚ) - 1) * (((2 * V - a : ℕ) : ℚ) - 2) / ((2 * V - a : ℕ) : ℚ) -
          ((V : ℚ) - 1) * ((V : ℚ) - 2) / (V : ℚ)) +
        (12 * dedekindSum (V : ℤ) (2 * V - a) - 12 * dedekindSum (a : ℤ) V) := by
    rw [coneLHS_def, coneLHS_def]; ring
  rw [hcombine, hded_diff, h2Va_cast]
  rw [h2Va_cast] at h2VaQ
  field_simp; ring

end ConeKappaAndLHS

end Papers.arxiv_2309_02339
