module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valentin Ovsienko, Emmanuel Pedon,
   "Continued fractions for $q$-deformed real numbers, $\{-1,0,1\}$-Hankel determinants, and
   Somos-Gale-Robinson sequences", arXiv:2312.17009, https://arxiv.org/abs/2312.17009, DOI:
   https://doi.org/10.1016/j.aam.2024.102788. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_17009.BronzeRatio
public import Papers.arxiv_2312_17009.GoldenRatio
public import Papers.arxiv_2312_17009.PlatinumRatio
public import Papers.arxiv_2312_17009.SilverRatio

/-!
# Catalan/Motzkin Background, Somos-4 Integrable Map, and the Metallic Gale-Robinson Conjecture

Formalization of the remaining structural results and Conjecture 1.9 of Valentin Ovsienko and
Emmanuel Pedon, *Continued fractions for $q$-deformed real numbers, $\{-1,0,1\}$-Hankel
determinants, and Somos-Gale-Robinson sequences* (`main.tex`, Subsections 1.1, 1.3, and 1.4):

1. **Catalan continued fractions & Aigner Hankel characterization** (Subsections 1.1 & 1.3):
   shifted Catalan J-fraction `(C(X) - 1) / X = genJFraction (fun _ ↦ 1) (fun _ ↦ 2) (fun _ ↦ -2)`,
   complete Catalan Hankel evaluations $\Delta_n(C) = \Delta_n^{(1)}(C) = 1$ and
   $\Delta_n^{(2)}(C) = n + 1$ (bridging `PaperLib.RingTheory.PowerSeries.HankelFraction`), and
   Hankel uniqueness characterization of `PowerSeries.catalanSeries` from $\Delta_n = \Delta_n^{(1)}
   = 1$.
2. **Motzkin continued fractions & Hankel determinants** (Subsections 1.1, 1.3, & 1.4):
   `1, 1, 2`-periodic C-fraction representation of `PowerSeries.motzkinSeries` (matching the display
   in Subsection 1.1), its regular J-fraction `(fun _ ↦ 1, fun _ ↦ 2, fun _ ↦ -1)`, the
   `3`-antiperiodic $\{-1, 0, 1\}$-sequence $\Delta_n^{(1)}(M)$, its quadratic recurrence
   $\Delta_{n + 2}^{(1)}(M) \Delta_n^{(1)}(M) = (\Delta_{n + 1}^{(1)}(M))^2 - 1$, and the exact
   period-`3`-step sequence $\Delta_n^{(2)}(M) = 1, 2, 2, 3, 4, 4, 5, 6, 6, \dots$.
3. **General Somos-4 recurrence and integrable Somos-4 birational map** (Subsection 1.4):
   parameterized recurrence `IsSomos4Rec α β a`, cluster-style Somos-4 birational step map
   `somos4Map (x, y, z, t) = (y, z, t, (y * t - z ^ 2) / x)` on fields, its birational inverse
   `somos4MapInv` and iterate-orbit correspondence when denominators do not vanish, and `8`-periodic
   Somos-4 trajectory verification for $\Delta_n(G)$, $\Delta_n^{(1)}(G)$, and $\Delta_n^{(2)}(G)$
   despite the zero entry $\Delta_3(G) = 0$.
4. **Conjecture 1.9**:
   clean `Prop` definitions `IsThreeTermGaleRobinson`, `MetallicGaleRobinsonConjectureFor k`, and
   `MetallicGaleRobinsonConjecture` (strictly under standard Lean axioms), together with the
   unconditional verification of `MetallicGaleRobinsonConjectureFor k` for `k ∈ {1, 2, 3, 4}` via
   `GoldenRatio`, `SilverRatio`, `BronzeRatio`, and `PlatinumRatio`.

## Main declarations

- `Papers.arxiv_2312_17009.catalanShift_eq_catalanSeries_sq`,
  `Papers.arxiv_2312_17009.catalanShift_eq_jFraction`,
  `Papers.arxiv_2312_17009.hankelDet_catalanSeries_zero_one_two`,
  `Papers.arxiv_2312_17009.eq_catalanSeries_map_iff_hankelDet`: shifted Catalan J-fraction,
  three Catalan Hankel rows, and uniqueness characterization of `catalanSeries`.
- `Papers.arxiv_2312_17009.motzkinCFracB`, `Papers.arxiv_2312_17009.motzkinCFracP`,
  `Papers.arxiv_2312_17009.motzkinSeries_eq_cFraction`,
  `Papers.arxiv_2312_17009.motzkinSeries_eq_regular_jFraction`,
  `Papers.arxiv_2312_17009.hankelDet_motzkinSeries_one_mod_six`,
  `Papers.arxiv_2312_17009.hankelDet_motzkinSeries_one_add_six`,
  `Papers.arxiv_2312_17009.hankelDet_motzkinSeries_one_mem`,
  `Papers.arxiv_2312_17009.hankelDet_motzkinSeries_one_rec`,
  `Papers.arxiv_2312_17009.hankelDet_motzkinSeries_two`: Motzkin C-fraction & J-fraction,
  shifted quadratic recurrence, and exact evaluation of $\Delta_n^{(1)}(M)$ and $\Delta_n^{(2)}(M)$.
- `Papers.arxiv_2312_17009.IsSomos4Rec`, `Papers.arxiv_2312_17009.somos4Map`,
  `Papers.arxiv_2312_17009.somos4MapInv`,
  `Papers.arxiv_2312_17009.somos4Map_left_inv`,
  `Papers.arxiv_2312_17009.somos4Map_right_inv`,
  `Papers.arxiv_2312_17009.somos4Map_iterate_eq_of_nonzero`,
  `Papers.arxiv_2312_17009.hankelDet_goldenQSeries_somos4_orbit`: general `(\alpha, \beta)`
  Somos-4 recurrence, integrable Somos-4 map and birational inverse, and periodic golden-ratio
  Hankel trajectories.
- `Papers.arxiv_2312_17009.IsThreeTermGaleRobinson`,
  `Papers.arxiv_2312_17009.MetallicGaleRobinsonConjectureFor`,
  `Papers.arxiv_2312_17009.MetallicGaleRobinsonConjecture`,
  `Papers.arxiv_2312_17009.metallicGaleRobinsonConjectureFor_one`,
  `Papers.arxiv_2312_17009.metallicGaleRobinsonConjectureFor_two`,
  `Papers.arxiv_2312_17009.metallicGaleRobinsonConjectureFor_three`,
  `Papers.arxiv_2312_17009.metallicGaleRobinsonConjectureFor_four`: formal statement of
  Conjecture 1.9 and unconditional verification for `k = 1, 2, 3, 4`.

## Source correspondence

- `main.tex`:
  - Subsection 1.1 (`L211–258`) and Subsection 1.3 (`L492–519, L585–588`):
    `Papers.arxiv_2312_17009.catalanShift_eq_catalanSeries_sq`,
    `Papers.arxiv_2312_17009.catalanShift_eq_jFraction`,
    `Papers.arxiv_2312_17009.hankelDet_catalanSeries_zero_one_two`,
    `Papers.arxiv_2312_17009.eq_catalanSeries_map_iff_hankelDet`,
    `Papers.arxiv_2312_17009.motzkinSeries_eq_cFraction`,
    `Papers.arxiv_2312_17009.motzkinSeries_eq_regular_jFraction`,
    `Papers.arxiv_2312_17009.hankelDet_motzkinSeries_one_mod_six`,
    `Papers.arxiv_2312_17009.hankelDet_motzkinSeries_one_add_six`,
    `Papers.arxiv_2312_17009.hankelDet_motzkinSeries_one_mem`,
    `Papers.arxiv_2312_17009.hankelDet_motzkinSeries_two`.
  - Subsection 1.4 (`L657–694`):
    `Papers.arxiv_2312_17009.hankelDet_motzkinSeries_one_rec`,
    `Papers.arxiv_2312_17009.IsSomos4Rec`,
    `Papers.arxiv_2312_17009.somos4Map`,
    `Papers.arxiv_2312_17009.somos4MapInv`,
    `Papers.arxiv_2312_17009.somos4Map_left_inv`,
    `Papers.arxiv_2312_17009.somos4Map_right_inv`,
    `Papers.arxiv_2312_17009.somos4Map_iterate_eq_of_nonzero`,
    `Papers.arxiv_2312_17009.hankelDet_goldenQSeries_somos4_orbit`.
  - Conjecture 1.9 (`\label{MainCon}`, `L709–745`):
    `Papers.arxiv_2312_17009.IsThreeTermGaleRobinson`,
    `Papers.arxiv_2312_17009.MetallicGaleRobinsonConjectureFor`,
    `Papers.arxiv_2312_17009.MetallicGaleRobinsonConjecture`,
    `Papers.arxiv_2312_17009.metallicGaleRobinsonConjectureFor_one`,
    `Papers.arxiv_2312_17009.metallicGaleRobinsonConjectureFor_two`,
    `Papers.arxiv_2312_17009.metallicGaleRobinsonConjectureFor_three`,
    `Papers.arxiv_2312_17009.metallicGaleRobinsonConjectureFor_four`.

## Formalization Notes

None.
-/

public section

open scoped Polynomial PowerSeries

namespace Papers.arxiv_2312_17009

open PowerSeries (X C hankelDet cFraction genJFraction cfLimit)

private lemma eq_of_X_pow_mul_eq_grc {R : Type*} [Semiring R] {k : ℕ} {f g : R⟦X⟧}
    (h : X ^ k * f = X ^ k * g) : f = g := by
  ext i; simpa only [PowerSeries.coeff_X_pow_mul] using congrArg (PowerSeries.coeff (i + k)) h

private lemma eq_ringInv_of_mul_one_grc {R : Type*} [CommRing R] {u v : R⟦X⟧}
    (h : u * v = 1) : u = Ring.inverse v := by
  have hv := (Units.mkOfMulEqOne v u (mul_comm u v ▸ h)).isUnit
  calc u = u * (v * Ring.inverse v) := by rw [Ring.mul_inverse_cancel v hv, mul_one]
    _ = Ring.inverse v := by rw [← mul_assoc, h, one_mul]

private lemma cc_X_pow_grc {R : Type*} [Semiring R] {n : ℕ} (hn : 1 ≤ n) :
    PowerSeries.constantCoeff ((X : R⟦X⟧) ^ n) = 0 := by
  rw [map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega)]

/-! ### 1. Catalan Continued Fractions and Hankel Characterization -/

/-- The shifted Catalan generating series `seriesShift (catalanSeries.map (Nat.castRingHom R)) 1`
equals `(C_R(X) - 1) / X`, i.e. `C_R(X)^2`, in `R⟦X⟧`. -/
theorem catalanShift_eq_catalanSeries_sq (R : Type*) [CommRing R] :
    seriesShift (PowerSeries.catalanSeries.map (Nat.castRingHom R)) 1 =
      (PowerSeries.catalanSeries.map (Nat.castRingHom R)) ^ 2 := by
  let CR : R⟦X⟧ := PowerSeries.catalanSeries.map (Nat.castRingHom R)
  have hcat : CR ^ 2 * X + 1 = CR := by
    simpa [CR] using
      congrArg (PowerSeries.map (Nat.castRingHom R)) PowerSeries.catalanSeries_sq_mul_X_add_one
  have hc0 : PowerSeries.coeff 0 CR = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,
      show CR = PowerSeries.catalanSeries.map (Nat.castRingHom R) from rfl,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.catalanSeries_constantCoeff,
      map_one]
  refine eq_of_X_pow_mul_eq_grc (k := 1) ?_
  have hs := eq_sum_range_add_pow_mul_seriesShift CR 1
  simp only [Finset.sum_range_one, pow_zero, mul_one, pow_one, hc0, map_one] at hs
  rw [pow_one]
  linear_combination -hs - hcat

/-- Shifted Catalan regular J-fraction expansion over any commutative ring `R`:
`(C_R(X) - 1) / X = 1 / (1 - 2 X - X^2 / (1 - 2 X - X^2 / ...))`. -/
theorem catalanShift_eq_jFraction (R : Type*) [CommRing R] :
    seriesShift (PowerSeries.catalanSeries.map (Nat.castRingHom R)) 1 =
      genJFraction (fun _ ↦ (1 : R)) (fun _ ↦ 2) (fun _ ↦ (-2 : R[X])) := by
  rw [catalanShift_eq_catalanSeries_sq R, PowerSeries.catalanSeries_map_sq_eq_hFraction R,
    PowerSeries.hFraction_def, PowerSeries.superDeltaFraction_const_zero]

/-- Regular S-fraction admissibility and summary of the three classical Catalan Hankel rows
$\Delta_n(C) = 1$, $\Delta_n^{(1)}(C) = 1$, and $\Delta_n^{(2)}(C) = n + 1$. -/
theorem hankelDet_catalanSeries_zero_one_two (R : Type*) [CommRing R] (n : ℕ) :
    hankelDet (PowerSeries.catalanSeries.map (Nat.castRingHom R)) n 0 = 1 ∧
      hankelDet (PowerSeries.catalanSeries.map (Nat.castRingHom R)) n 1 = 1 ∧
      hankelDet (PowerSeries.catalanSeries.map (Nat.castRingHom R)) n 2 = (n : R) + 1 :=
  ⟨PowerSeries.hankelDet_catalanSeries_zero R n, PowerSeries.hankelDet_catalanSeries_one R n,
    PowerSeries.hankelDet_catalanSeries_two R n⟩

/-- **Aigner's Hankel uniqueness characterization of the Catalan series**: over any commutative
ring `R`, `f : R⟦X⟧` equals `catalanSeries.map (Nat.castRingHom R)` if and only if
`hankelDet f n 0 = 1` and `hankelDet f n 1 = 1` for all `n : ℕ`. -/
theorem eq_catalanSeries_map_iff_hankelDet {R : Type*} [CommRing R] (f : R⟦X⟧) :
    f = PowerSeries.catalanSeries.map (Nat.castRingHom R) ↔
      (∀ n : ℕ, hankelDet f n 0 = 1) ∧ (∀ n : ℕ, hankelDet f n 1 = 1) := by
  let g : R⟦X⟧ := PowerSeries.catalanSeries.map (Nat.castRingHom R)
  refine ⟨fun hf ↦ ⟨fun n ↦ hf ▸ PowerSeries.hankelDet_catalanSeries_zero R n,
      fun n ↦ hf ▸ PowerSeries.hankelDet_catalanSeries_one R n⟩, fun ⟨h0, h1⟩ ↦ ?_⟩
  refine PowerSeries.eq_of_forall_isUnit_hankelDet_minor (f := g) (g := f) fun m ↦ ?_
  rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · refine ⟨k + 1, 0, by omega, by omega, ?_, ?_⟩
    · simp [g, PowerSeries.hankelDet_catalanSeries_zero]
    · rw [h0 (k + 1), PowerSeries.hankelDet_catalanSeries_zero R (k + 1)]
  · refine ⟨k + 1, 1, by omega, by omega, ?_, ?_⟩
    · simp [g, PowerSeries.hankelDet_catalanSeries_one]
    · rw [h1 (k + 1), PowerSeries.hankelDet_catalanSeries_one R (k + 1)]

/-! ### 2. Motzkin Continued Fractions and Hankel Determinants -/

/-- Numerator scalar sequence `b_i ≡ 1` of the `3`-periodic Motzkin C-fraction. -/
def motzkinCFracB (R : Type*) [One R] (_ : ℕ) : R := 1

/-- Definitional unfolding of `motzkinCFracB`. -/
theorem motzkinCFracB_def (R : Type*) [One R] (i : ℕ) : motzkinCFracB R i = 1 := by rfl

/-- Exponent sequence `1, 1, 2, 1, 1, 2, ...` of the Motzkin C-fraction in Subsection 1.1. -/
def motzkinCFracP (i : ℕ) : ℕ := if i % 3 = 2 then 2 else 1

/-- Definitional unfolding of `motzkinCFracP`. -/
theorem motzkinCFracP_def (i : ℕ) : motzkinCFracP i = if i % 3 = 2 then 2 else 1 := by rfl

@[simp, grind =]
theorem motzkinCFracP_add_three (i : ℕ) : motzkinCFracP (i + 3) = motzkinCFracP i := by
  simp [motzkinCFracP_def, Nat.add_mod_right]

/-- `3`-periodic C-fraction expansion of `PowerSeries.motzkinSeries R` over any commutative ring `R`
(`1 / (1 - X / (1 - X / (1 - X^2 / (1 - X / ...))))`). -/
theorem motzkinSeries_eq_cFraction (R : Type*) [CommRing R] :
    PowerSeries.motzkinSeries R = cFraction (motzkinCFracB R) motzkinCFracP := by
  let MR : R⟦X⟧ := PowerSeries.motzkinSeries R
  have hM_eq : X ^ 2 * MR ^ 2 + X * MR + 1 = MR := PowerSeries.motzkinSeries_eq R
  let D₃ : R⟦X⟧ := 1 - X ^ 2 * MR
  let g₁ : R⟦X⟧ := 1 - X - X ^ 2 * MR
  let g₂ : R⟦X⟧ := 1 - X * Ring.inverse D₃
  have hg₁_mul : MR * g₁ = 1 := by dsimp [g₁]; linear_combination -hM_eq
  have hMR_eq : MR = Ring.inverse g₁ := eq_ringInv_of_mul_one_grc hg₁_mul
  have hg₂_mul : (1 + X * MR) * g₂ = 1 := by
    have huD : IsUnit D₃ := by
      rw [PowerSeries.isUnit_iff_constantCoeff]
      simp [D₃, cc_X_pow_grc (by omega : 1 ≤ 2)]
    have hm : (1 + X * MR) * g₁ = D₃ := by dsimp [g₁, D₃]; linear_combination -X * hM_eq
    have hD_sub : D₃ - X = g₁ := by dsimp [D₃, g₁]; ring
    calc (1 + X * MR) * g₂
        = (1 + X * MR) * (g₁ * Ring.inverse D₃) := by
          dsimp [g₂]; rw [← hD_sub]
          have h1 := Ring.mul_inverse_cancel D₃ huD
          congr 1; linear_combination -h1
      _ = ((1 + X * MR) * g₁) * Ring.inverse D₃ := by ring
      _ = 1 := by rw [hm, Ring.mul_inverse_cancel D₃ huD]
  have h1XMR : 1 + X * MR = Ring.inverse g₂ := eq_ringInv_of_mul_one_grc hg₂_mul
  let a : ℕ → R⟦X⟧ := fun i ↦ if i = 0 then 0 else 1
  let β : ℕ → R⟦X⟧ := fun i ↦
    if i = 0 then C (motzkinCFracB R 0) else -C (motzkinCFracB R i) * X ^ motzkinCFracP (i - 1)
  let g : ℕ → R⟦X⟧ := fun j ↦
    if j = 0 then MR else if j = 1 ∨ j = 4 then g₁ else if j = 2 then g₂ else D₃
  have hp_pos : ∀ i, 1 ≤ motzkinCFracP i := fun i ↦ by
    rw [motzkinCFracP_def]; split_ifs <;> omega
  rw [PowerSeries.cFraction_def]; change g 0 = cfLimit a β
  refine PowerSeries.eq_cfLimit_of_periodic_shift_succ (p := 3) (by omega)
    (fun _ ↦ by simp [a])
    (fun k ↦ by simp [β, cc_X_pow_grc (hp_pos k)])
    (fun _ ↦ rfl)
    (fun k ↦ by
      simp [β, motzkinCFracB_def, show k + 1 + 3 - 1 = k + 3 by omega])
    (fun j hj ↦ ?_)
    (by simp [g])
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
  · simp [g, a, β, motzkinCFracB_def, hMR_eq]
  · simp [g, a, β, motzkinCFracB_def, motzkinCFracP_def, g₁, ← h1XMR]; ring
  · simp [g, a, β, motzkinCFracB_def, motzkinCFracP_def, g₂, D₃]; ring
  · simp [g, a, β, motzkinCFracB_def, motzkinCFracP_def, D₃, hMR_eq]; ring

/-- Regular J-fraction expansion of `PowerSeries.motzkinSeries R` over any commutative ring `R`:
`M_R(X) = 1 / (1 - X - X^2 / (1 - X - X^2 / ...))`. -/
theorem motzkinSeries_eq_regular_jFraction (R : Type*) [CommRing R] :
    PowerSeries.motzkinSeries R =
      genJFraction (fun _ ↦ (1 : R)) (fun _ ↦ 2) (fun _ ↦ (-1 : R[X])) := by
  rw [PowerSeries.motzkinSeries_eq_hFraction R, PowerSeries.hFraction_def,
    PowerSeries.superDeltaFraction_const_zero]

private lemma mod_six_add_three_mem_grc (r : Fin 6) :
    (![1, 1, 0, -1, -1, 0] : Fin 6 → ℤ) ⟨(r.1 + 3) % 6, Nat.mod_lt _ (by omega)⟩ =
      -(![1, 1, 0, -1, -1, 0] : Fin 6 → ℤ) r := by
  fin_cases r <;> decide

/-- Explicit `6`-periodic (`3`-antiperiodic) $\{-1, 0, 1\}$-evaluation of the shifted Motzkin
Hankel determinants $\Delta_n^{(1)}(M)$ over any commutative ring `R`:
`1, 1, 0, -1, -1, 0, ...`. -/
theorem hankelDet_motzkinSeries_one_mod_six (R : Type*) [CommRing R] (n : ℕ) :
    hankelDet (PowerSeries.motzkinSeries R) n 1 =
      ((![1, 1, 0, -1, -1, 0] : Fin 6 → ℤ) ⟨n % 6, Nat.mod_lt n (by omega)⟩ : R) := by
  induction n using Nat.strongRecOn with
  | ind m ih =>
    rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ 3 ≤ m) with rfl | rfl | rfl | hm3
    · simp
    · simp
    · simp [PowerSeries.hankelDet_motzkinSeries_two_one]
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
      rw [PowerSeries.hankelDet_motzkinSeries_add_three_one R k, ih k (by omega)]
      have hs := congrArg (Int.cast (R := R))
        (mod_six_add_three_mem_grc ⟨k % 6, Nat.mod_lt k (by omega)⟩)
      rw [Int.cast_neg] at hs
      have hidx : (⟨(k + 3) % 6, Nat.mod_lt _ (by omega)⟩ : Fin 6) =
          ⟨(k % 6 + 3) % 6, Nat.mod_lt _ (by omega)⟩ := by ext; dsimp; omega
      rw [hidx, hs]

/-- `6`-periodicity $\Delta_{n + 6}^{(1)}(M) = \Delta_n^{(1)}(M)$ of shifted Motzkin Hankel
determinants over any commutative ring `R`. -/
theorem hankelDet_motzkinSeries_one_add_six (R : Type*) [CommRing R] (n : ℕ) :
    hankelDet (PowerSeries.motzkinSeries R) (n + 6) 1 =
      hankelDet (PowerSeries.motzkinSeries R) n 1 := by
  rw [show n + 6 = (n + 3) + 3 by omega, PowerSeries.hankelDet_motzkinSeries_add_three_one,
    PowerSeries.hankelDet_motzkinSeries_add_three_one, neg_neg]

/-- Every shifted Motzkin Hankel determinant $\Delta_n^{(1)}(M)$ lies in `{-1, 0, 1}` over `ℤ`. -/
theorem hankelDet_motzkinSeries_one_mem (n : ℕ) :
    hankelDet (PowerSeries.motzkinSeries ℤ) n 1 ∈ ({-1, 0, 1} : Set ℤ) := by
  rw [hankelDet_motzkinSeries_one_mod_six]
  exact (by decide : ∀ r : Fin 6,
    ((![1, 1, 0, -1, -1, 0] : Fin 6 → ℤ) r : ℤ) ∈ ({-1, 0, 1} : Set ℤ))
    ⟨n % 6, Nat.mod_lt n (by omega)⟩

/-- Quadratic recurrence
$\Delta_{n + 2}^{(1)}(M) \Delta_n^{(1)}(M) = (\Delta_{n + 1}^{(1)}(M))^2 - 1$
from Subsection 1.4 (`L657–661`) over any commutative ring `R`. -/
theorem hankelDet_motzkinSeries_one_rec (R : Type*) [CommRing R] (n : ℕ) :
    hankelDet (PowerSeries.motzkinSeries R) (n + 2) 1 *
        hankelDet (PowerSeries.motzkinSeries R) n 1 =
      hankelDet (PowerSeries.motzkinSeries R) (n + 1) 1 ^ 2 - 1 := by
  rw [hankelDet_motzkinSeries_one_mod_six, hankelDet_motzkinSeries_one_mod_six,
    hankelDet_motzkinSeries_one_mod_six]
  have hcheck : ∀ r : Fin 6,
      (![1, 1, 0, -1, -1, 0] : Fin 6 → ℤ) ⟨(r.1 + 2) % 6, Nat.mod_lt _ (by omega)⟩ *
          (![1, 1, 0, -1, -1, 0] : Fin 6 → ℤ) r =
        (![1, 1, 0, -1, -1, 0] : Fin 6 → ℤ) ⟨(r.1 + 1) % 6, Nat.mod_lt _ (by omega)⟩ ^ 2 - 1 := by
    decide
  have hcast := congrArg (Int.cast (R := R)) (hcheck ⟨n % 6, Nat.mod_lt n (by omega)⟩)
  push_cast at hcast
  simpa only [Nat.add_mod n _ 6] using hcast

private lemma hankelDet_motzkinSeries_two_blocks (R : Type*) [CommRing R] (q : ℕ) :
    hankelDet (PowerSeries.motzkinSeries R) (3 * q) 2 = 2 * (q : R) + 1 ∧
      hankelDet (PowerSeries.motzkinSeries R) (3 * q + 1) 2 = 2 * (q : R) + 2 ∧
      hankelDet (PowerSeries.motzkinSeries R) (3 * q + 2) 2 = 2 * (q : R) + 2 := by
  have hone (m : ℕ) : hankelDet (PowerSeries.motzkinSeries R) m 1 =
      ((![1, 1, 0, -1, -1, 0] : Fin 6 → ℤ) ⟨m % 6, Nat.mod_lt m (by omega)⟩ : R) :=
    hankelDet_motzkinSeries_one_mod_six R m
  have hone_step : ∀ k : ℕ,
      (hankelDet (PowerSeries.motzkinSeries R) (3 * k) 1 = (-1 : R) ^ k ∧
        hankelDet (PowerSeries.motzkinSeries R) (3 * k + 1) 1 = (-1 : R) ^ k ∧
        hankelDet (PowerSeries.motzkinSeries R) (3 * k + 2) 1 = 0) := fun k ↦ by
    have hp : ∀ r : ℕ, ((-1 : R) ^ r) = ((-1 : R) ^ (r % 2)) := fun r ↦ by
      conv_lhs => rw [← Nat.mod_add_div r 2]
      rw [pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
    have h6 : (3 * k) % 6 = 3 * (k % 2) := by omega
    have h61 : (3 * k + 1) % 6 = 3 * (k % 2) + 1 := by omega
    have h62 : (3 * k + 2) % 6 = 3 * (k % 2) + 2 := by omega
    rw [hone, hone, hone, hp k]
    rcases (by omega : k % 2 = 0 ∨ k % 2 = 1) with hk | hk <;>
      simp [h6, h61, h62, hk]
  have hstep : ∀ k : ℕ,
      hankelDet (PowerSeries.motzkinSeries R) (3 * k) 2 = 2 * (k : R) + 1 →
      hankelDet (PowerSeries.motzkinSeries R) (3 * k + 1) 2 = 2 * (k : R) + 2 ∧
        hankelDet (PowerSeries.motzkinSeries R) (3 * k + 2) 2 = 2 * (k : R) + 2 ∧
        hankelDet (PowerSeries.motzkinSeries R) (3 * (k + 1)) 2 = 2 * ((k + 1 : ℕ) : R) + 1 := by
    intro k hk0
    obtain ⟨h10, h11, h12⟩ := hone_step k
    obtain ⟨h13, _, _⟩ := hone_step (k + 1)
    have hdj0 := PowerSeries.hankelDet_add_two_mul_hankelDet (PowerSeries.motzkinSeries R) (3 * k) 0
    rw [zero_add, zero_add, PowerSeries.hankelDet_motzkinSeries_zero R,
      PowerSeries.hankelDet_motzkinSeries_zero R, hk0, h11] at hdj0
    have hk1 : hankelDet (PowerSeries.motzkinSeries R) (3 * k + 1) 2 = 2 * (k : R) + 2 := by
      have hs2 : ((-1 : R) ^ k) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
      linear_combination -hdj0 + hs2
    have hdj1 :=
      PowerSeries.hankelDet_add_two_mul_hankelDet (PowerSeries.motzkinSeries R) (3 * k + 1) 0
    rw [zero_add, zero_add, show 3 * k + 1 + 1 = 3 * k + 2 by omega,
      PowerSeries.hankelDet_motzkinSeries_zero R, PowerSeries.hankelDet_motzkinSeries_zero R,
      hk1, h12] at hdj1
    have hk2 : hankelDet (PowerSeries.motzkinSeries R) (3 * k + 2) 2 = 2 * (k : R) + 2 := by
      linear_combination -hdj1
    have hdj2 :=
      PowerSeries.hankelDet_add_two_mul_hankelDet (PowerSeries.motzkinSeries R) (3 * k + 2) 0
    rw [zero_add, zero_add, show 3 * k + 2 + 1 = 3 * (k + 1) by omega,
      PowerSeries.hankelDet_motzkinSeries_zero R, PowerSeries.hankelDet_motzkinSeries_zero R,
      hk2, h13] at hdj2
    have hk3 : hankelDet (PowerSeries.motzkinSeries R) (3 * (k + 1)) 2 =
        2 * ((k + 1 : ℕ) : R) + 1 := by
      have hs2 : ((-1 : R) ^ (k + 1)) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
      push_cast; linear_combination -hdj2 + hs2
    exact ⟨hk1, hk2, hk3⟩
  have hbase : ∀ k : ℕ, hankelDet (PowerSeries.motzkinSeries R) (3 * k) 2 = 2 * (k : R) + 1 := by
    intro k; induction k with
    | zero => simp
    | succ k ih => exact (hstep k ih).2.2
  have hs := hstep q (hbase q)
  exact ⟨hbase q, hs.1, hs.2.1⟩

/-- Exact evaluation of the third shifted Motzkin Hankel sequence
$\Delta_n^{(2)}(M) = 1, 2, 2, 3, 4, 4, 5, 6, 6, \dots$ over any commutative ring `R`. -/
theorem hankelDet_motzkinSeries_two (R : Type*) [CommRing R] (n : ℕ) :
    hankelDet (PowerSeries.motzkinSeries R) n 2 =
      ((2 * (n / 3) + if n % 3 = 0 then 1 else 2 : ℕ) : R) := by
  obtain ⟨h0, h1, h2⟩ := hankelDet_motzkinSeries_two_blocks R (n / 3)
  rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with hr | hr | hr
  · conv_lhs => rw [show n = 3 * (n / 3) by omega]
    rw [h0, ite_eq_left hr]; push_cast; ring
  · conv_lhs => rw [show n = 3 * (n / 3) + 1 by omega]
    rw [h1, ite_eq_right (by omega)]; push_cast; ring
  · conv_lhs => rw [show n = 3 * (n / 3) + 2 by omega]
    rw [h2, ite_eq_right (by omega)]; push_cast; ring

/-! ### 3. General Somos-4 Recurrence and Integrable Birational Map -/

/-- General parameterized **Somos-`4` recurrence**
$a_{n+4} a_n = \alpha a_{n+3} a_{n+1} - \beta a_{n+2}^2$ over a ring `R`. -/
def IsSomos4Rec {R : Type*} [Ring R] (α β : R) (a : ℕ → R) : Prop :=
  ∀ n : ℕ, a (n + 4) * a n = α * a (n + 3) * a (n + 1) - β * a (n + 2) ^ 2

/-- Definitional characterization of `IsSomos4Rec`. -/
@[simp, grind =]
theorem isSomos4Rec_iff {R : Type*} [Ring R] (α β : R) (a : ℕ → R) :
    IsSomos4Rec α β a ↔
      ∀ n : ℕ, a (n + 4) * a n = α * a (n + 3) * a (n + 1) - β * a (n + 2) ^ 2 :=
  Iff.rfl

/-- The golden-ratio Hankel sequences $\Delta_n^{(\ell)}(G)$ (`ℓ < 3`) satisfy `IsSomos4Rec 1 1`. -/
theorem isSomos4Rec_hankelDet_goldenQSeries {ℓ : ℕ} (hℓ : ℓ < 3) :
    IsSomos4Rec (1 : ℤ) 1 (fun n ↦ hankelDet goldenQSeries n ℓ) := by
  rw [isSomos4Rec_iff]; intro n; simpa [one_mul] using hankelDet_goldenQSeries_somos4 hℓ n

/-- Cluster-style integrable **Somos-`4` birational map**
$(x, y, z, t) \mapsto (y, z, t, (y t - z^2) / x)$ over any field `K`. -/
def somos4Map {K : Type*} [Field K] (p : K × K × K × K) : K × K × K × K :=
  (p.2.1, p.2.2.1, p.2.2.2, (p.2.1 * p.2.2.2 - p.2.2.1 ^ 2) / p.1)

/-- Definitional unfolding of `somos4Map`. -/
theorem somos4Map_def {K : Type*} [Field K] (p : K × K × K × K) :
    somos4Map p = (p.2.1, p.2.2.1, p.2.2.2, (p.2.1 * p.2.2.2 - p.2.2.1 ^ 2) / p.1) := by rfl

/-- Evaluation of `somos4Map` on explicit coordinates. -/
@[simp, grind =]
theorem somos4Map_apply {K : Type*} [Field K] (x y z t : K) :
    somos4Map (x, y, z, t) = (y, z, t, (y * t - z ^ 2) / x) := by rfl

/-- Birational inverse $(u, v, w, r) \mapsto ((u w - v^2) / r, u, v, w)$ of `somos4Map` over `K`. -/
def somos4MapInv {K : Type*} [Field K] (q : K × K × K × K) : K × K × K × K :=
  ((q.1 * q.2.2.1 - q.2.1 ^ 2) / q.2.2.2, q.1, q.2.1, q.2.2.1)

/-- Definitional unfolding of `somos4MapInv`. -/
theorem somos4MapInv_def {K : Type*} [Field K] (q : K × K × K × K) :
    somos4MapInv q = ((q.1 * q.2.2.1 - q.2.1 ^ 2) / q.2.2.2, q.1, q.2.1, q.2.2.1) := by rfl

/-- Evaluation of `somos4MapInv` on explicit coordinates. -/
@[simp, grind =]
theorem somos4MapInv_apply {K : Type*} [Field K] (u v w r : K) :
    somos4MapInv (u, v, w, r) = ((u * w - v ^ 2) / r, u, v, w) := by rfl

/-- Left inverse identity `somos4MapInv (somos4Map p) = p` on the locus `p.1 ≠ 0` and
`(somos4Map p).2.2.2 ≠ 0` (i.e. `y * t - z ^ 2 ≠ 0`). -/
theorem somos4Map_left_inv {K : Type*} [Field K] {p : K × K × K × K}
    (hx : p.1 ≠ 0) (hnum : p.2.1 * p.2.2.2 - p.2.2.1 ^ 2 ≠ 0) :
    somos4MapInv (somos4Map p) = p := by
  rcases p with ⟨x, y, z, t⟩; dsimp only at hx hnum
  have hdiv : (y * t - z ^ 2) / x ≠ 0 := div_ne_zero hnum hx
  simp only [somos4Map_apply, somos4MapInv_apply, Prod.mk.injEq, and_true]
  field_simp [hx, hdiv]

/-- Right inverse identity `somos4Map (somos4MapInv q) = q` on the locus `q.2.2.2 ≠ 0` and
`q.1 * q.2.2.1 - q.2.1 ^ 2 ≠ 0`. -/
theorem somos4Map_right_inv {K : Type*} [Field K] {q : K × K × K × K}
    (hr : q.2.2.2 ≠ 0) (hnum : q.1 * q.2.2.1 - q.2.1 ^ 2 ≠ 0) :
    somos4Map (somos4MapInv q) = q := by
  rcases q with ⟨u, v, w, r⟩; dsimp only at hr hnum
  have hdiv : (u * w - v ^ 2) / r ≠ 0 := div_ne_zero hnum hr
  simp only [somos4MapInv_apply, somos4Map_apply, Prod.mk.injEq, true_and]
  field_simp [hr, hdiv]

/-- Orbit correspondence: if `a : ℕ → K` satisfies `IsSomos4Rec 1 1 a` and `a m ≠ 0` for all
`m < n`, then the `n`-th iterate of `somos4Map` on `(a 0, a 1, a 2, a 3)` equals
`(a n, a (n + 1), a (n + 2), a (n + 3))`. -/
theorem somos4Map_iterate_eq_of_nonzero {K : Type*} [Field K] {a : ℕ → K}
    (hsomos : IsSomos4Rec (1 : K) 1 a) (n : ℕ) (hnz : ∀ m < n, a m ≠ 0) :
    somos4Map^[n] (a 0, a 1, a 2, a 3) = (a n, a (n + 1), a (n + 2), a (n + 3)) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih fun m hm ↦ hnz m (by omega), somos4Map_apply]
    have hrec := (isSomos4Rec_iff (1 : K) 1 a).mp hsomos k
    rw [one_mul, one_mul] at hrec
    have hak : a k ≠ 0 := hnz k (by omega)
    have hstep : (a (k + 1) * a (k + 3) - a (k + 2) ^ 2) / a k = a (k + 4) := by
      rw [mul_comm (a (k + 1)) (a (k + 3)), ← hrec, mul_div_cancel_right₀ _ hak]
    rw [hstep, show k + 1 + 1 = k + 2 by omega, show k + 1 + 2 = k + 3 by omega,
      show k + 1 + 3 = k + 4 by omega]

/-- Periodic trajectory behavior of the first three golden-ratio Hankel sequences
$\Delta_n^{(\ell)}(G)$ (`ℓ < 3`) under `somos4Map` over any field `K`:
despite the zero denominators ($\Delta_3(G) = \Delta_7(G) = 0$ for `ℓ = 0, 2` and
$\Delta_1(G) = \Delta_5(G) = 0$ for `ℓ = 1`), every non-singular step along the `8`-periodic orbit
maps consecutive `4`-tuples forward and returns periodically every `8` indices. -/
theorem hankelDet_goldenQSeries_somos4_orbit (K : Type*) [Field K]
    {ℓ : ℕ} (hℓ : ℓ < 3) (n : ℕ) :
    let d : ℕ → K := fun m ↦ ((hankelDet (goldenQSeries : ℤ⟦X⟧) m ℓ : ℤ) : K)
    (d n ≠ 0 → somos4Map (d n, d (n + 1), d (n + 2), d (n + 3)) =
      (d (n + 1), d (n + 2), d (n + 3), d (n + 4))) ∧
      (d (n + 8), d (n + 9), d (n + 10), d (n + 11)) =
        (d n, d (n + 1), d (n + 2), d (n + 3)) := by
  intro d
  have hper : ∀ m, d (m + 8) = d m := fun m ↦ by
    dsimp [d]; rw [hankelDet_goldenQSeries_add_eight (by omega) m]
  refine ⟨fun hnz ↦ ?_, by simp only [hper, show n + 9 = (n + 1) + 8 by omega,
      show n + 10 = (n + 2) + 8 by omega, show n + 11 = (n + 3) + 8 by omega]⟩
  have hrec : d (n + 4) * d n = d (n + 3) * d (n + 1) - d (n + 2) ^ 2 := by
    have hcast := congrArg (Int.cast (R := K)) (hankelDet_goldenQSeries_somos4 hℓ n)
    simp only [Int.cast_mul, Int.cast_sub, Int.cast_pow] at hcast
    exact hcast
  rw [somos4Map_apply, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq]
  refine ⟨rfl, rfl, rfl, ?_⟩
  rw [show d (n + 1) * d (n + 3) - d (n + 2) ^ 2 = d (n + 4) * d n by linear_combination -hrec,
    mul_div_cancel_right₀ _ hnz]

/-! ### 4. Conjecture 1.9 and Cases `k = 1, 2, 3, 4` -/

/-- The **three-term Gale-Robinson recurrence** of order `2k + 2` from Eq. `(\ref{GRk})`:
$a_{n + 2k + 2} a_n = a_{n + 2k + 1} a_{n + 1} - a_{n + k + 1}^2$ for all `n : ℕ`. -/
def IsThreeTermGaleRobinson {R : Type*} [Ring R] (k : ℕ) (a : ℕ → R) : Prop :=
  ∀ n : ℕ, a (n + (2 * k + 2)) * a n =
    a (n + (2 * k + 1)) * a (n + 1) - a (n + (k + 1)) ^ 2

/-- Definitional characterization of `IsThreeTermGaleRobinson`. -/
@[simp, grind =]
theorem isThreeTermGaleRobinson_iff {R : Type*} [Ring R] (k : ℕ) (a : ℕ → R) :
    IsThreeTermGaleRobinson k a ↔
      ∀ n : ℕ, a (n + (2 * k + 2)) * a n =
        a (n + (2 * k + 1)) * a (n + 1) - a (n + (k + 1)) ^ 2 :=
  Iff.rfl

/-- Fixed-`k` statement of Conjecture 1.9 for the $q$-deformed metallic series
`metallicQSeries k = [y_k]_q`. -/
def MetallicGaleRobinsonConjectureFor (k : ℕ) : Prop :=
  (∀ ℓ < k + 2, ∀ n : ℕ, hankelDet (metallicQSeries k) n ℓ ∈ ({-1, 0, 1} : Set ℤ)) ∧
    (∀ ℓ < k + 2, ∀ n : ℕ,
      hankelDet (metallicQSeries k) (n + 2 * k * (k + 1)) ℓ =
        (-1 : ℤ) ^ k * hankelDet (metallicQSeries k) n ℓ) ∧
    (∀ ℓ < k + 2, IsThreeTermGaleRobinson k (fun n ↦ hankelDet (metallicQSeries k) n ℓ)) ∧
    (∀ ℓ, 1 ≤ ℓ → ℓ ≤ k + 1 → ∀ n : ℕ,
      hankelDet (metallicQSeries k) n ℓ =
        (-1 : ℤ) ^ (n + k * (k + 2 * ℓ + 1) / 2) *
          hankelDet (metallicQSeries k) (n + (k + 1)) (ℓ - 1))

/-- Definitional characterization of `MetallicGaleRobinsonConjectureFor`. -/
@[simp, grind =]
theorem metallicGaleRobinsonConjectureFor_iff (k : ℕ) :
    MetallicGaleRobinsonConjectureFor k ↔
      (∀ ℓ < k + 2, ∀ n : ℕ, hankelDet (metallicQSeries k) n ℓ ∈ ({-1, 0, 1} : Set ℤ)) ∧
        (∀ ℓ < k + 2, ∀ n : ℕ,
          hankelDet (metallicQSeries k) (n + 2 * k * (k + 1)) ℓ =
            (-1 : ℤ) ^ k * hankelDet (metallicQSeries k) n ℓ) ∧
        (∀ ℓ < k + 2, IsThreeTermGaleRobinson k (fun n ↦ hankelDet (metallicQSeries k) n ℓ)) ∧
        (∀ ℓ, 1 ≤ ℓ → ℓ ≤ k + 1 → ∀ n : ℕ,
          hankelDet (metallicQSeries k) n ℓ =
            (-1 : ℤ) ^ (n + k * (k + 2 * ℓ + 1) / 2) *
              hankelDet (metallicQSeries k) (n + (k + 1)) (ℓ - 1)) :=
  Iff.rfl

/-- Full **Metallic Gale-Robinson Conjecture** (Conjecture 1.9):
`MetallicGaleRobinsonConjectureFor k` holds for every positive integer `k ≥ 1`. -/
def MetallicGaleRobinsonConjecture : Prop :=
  ∀ k : ℕ, 1 ≤ k → MetallicGaleRobinsonConjectureFor k

/-- Definitional characterization of `MetallicGaleRobinsonConjecture`. -/
@[simp, grind =]
theorem metallicGaleRobinsonConjecture_iff :
    MetallicGaleRobinsonConjecture ↔ ∀ k : ℕ, 1 ≤ k → MetallicGaleRobinsonConjectureFor k :=
  Iff.rfl

/-- Unconditional verification of Conjecture 1.9 at `k = 1` (golden ratio
$G(q) = [y_1]_q$). -/
theorem metallicGaleRobinsonConjectureFor_one : MetallicGaleRobinsonConjectureFor 1 := by
  refine ⟨fun ℓ hℓ n ↦ ?_, fun ℓ hℓ n ↦ ?_, fun ℓ hℓ n ↦ ?_, fun ℓ hℓ1 hℓ2 n ↦ ?_⟩
  · simpa [← goldenQSeries_def] using hankelDet_goldenQSeries_mem (by omega : ℓ < 4) n
  · simpa [← goldenQSeries_def] using hankelDet_goldenQSeries_add_four (by omega : ℓ < 4) n
  · simpa [← goldenQSeries_def] using hankelDet_goldenQSeries_somos4 (by omega : ℓ < 3) n
  · simpa [← goldenQSeries_def] using hankelDet_goldenQSeries_contiguity hℓ1 (by omega : ℓ ≤ 2) n

/-- Unconditional verification of Conjecture 1.9 at `k = 2` (silver ratio
$S(q) = [y_2]_q$). -/
theorem metallicGaleRobinsonConjectureFor_two : MetallicGaleRobinsonConjectureFor 2 := by
  refine ⟨fun ℓ hℓ n ↦ ?_, fun ℓ hℓ n ↦ ?_, fun ℓ hℓ n ↦ ?_, fun ℓ hℓ1 hℓ2 n ↦ ?_⟩
  · simpa [← silverQSeries_def] using hankelDet_silverQSeries_mem (by omega : ℓ < 4) n
  · simpa [← silverQSeries_def, show 2 * 2 * (2 + 1) = 12 from rfl,
      show (-1 : ℤ) ^ 2 = 1 by norm_num, one_mul] using
        hankelDet_silverQSeries_add_twelve (by omega : ℓ < 4) n
  · simpa [← silverQSeries_def] using hankelDet_silverQSeries_somos6 (by omega : ℓ < 4) n
  · have h := hankelDet_silverQSeries_succ_shift (ℓ := ℓ - 1) (by omega : ℓ - 1 < 3) n
    rw [Nat.sub_add_cancel hℓ1] at h
    rw [← silverQSeries_def, h]
    have hpow : (-1 : ℤ) ^ (n + 2 * (2 + 2 * ℓ + 1) / 2) = (-1 : ℤ) ^ (n + 1) := by
      rcases (by omega : ℓ = 1 ∨ ℓ = 2 ∨ ℓ = 3) with rfl | rfl | rfl <;>
        [rw [show n + 2 * (2 + 2 * 1 + 1) / 2 = (n + 1) + 2 * 2 by omega];
         rw [show n + 2 * (2 + 2 * 2 + 1) / 2 = (n + 1) + 2 * 3 by omega];
         rw [show n + 2 * (2 + 2 * 3 + 1) / 2 = (n + 1) + 2 * 4 by omega]] <;>
        rw [pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
    rw [hpow]

/-- Unconditional verification of Conjecture 1.9 at `k = 3` (bronze ratio
$B(q) = [y_3]_q$). -/
theorem metallicGaleRobinsonConjectureFor_three : MetallicGaleRobinsonConjectureFor 3 := by
  refine ⟨fun ℓ hℓ n ↦ ?_, fun ℓ hℓ n ↦ ?_, fun ℓ hℓ n ↦ ?_, fun ℓ hℓ1 hℓ2 n ↦ ?_⟩
  · simpa [← bronzeQSeries_def] using hankelDet_bronzeQSeries_mem (by omega : ℓ < 5) n
  · simpa [← bronzeQSeries_def, show 2 * 3 * (3 + 1) = 24 from rfl,
      show (-1 : ℤ) ^ 3 = -1 by norm_num, neg_one_mul] using
        hankelDet_bronzeQSeries_add_twenty_four (by omega : ℓ < 5) n
  · simpa [← bronzeQSeries_def] using hankelDet_bronzeQSeries_galeRobinson (by omega : ℓ < 5) n
  · simpa [← bronzeQSeries_def] using hankelDet_bronzeQSeries_contiguity hℓ1 (by omega : ℓ ≤ 4) n

/-- Unconditional verification of Conjecture 1.9 at `k = 4` (platinum ratio
$P(q) = [y_4]_q$). -/
theorem metallicGaleRobinsonConjectureFor_four : MetallicGaleRobinsonConjectureFor 4 := by
  refine ⟨fun ℓ hℓ n ↦ ?_, fun ℓ hℓ n ↦ ?_, fun ℓ hℓ n ↦ ?_, fun ℓ hℓ1 hℓ2 n ↦ ?_⟩
  · simpa [← platinumQSeries_def] using hankelDet_platinumQSeries_mem (by omega : ℓ < 6) n
  · simpa [← platinumQSeries_def, show 2 * 4 * (4 + 1) = 40 from rfl,
      show (-1 : ℤ) ^ 4 = 1 by norm_num, one_mul] using
        hankelDet_platinumQSeries_add_forty (by omega : ℓ < 6) n
  · simpa [← platinumQSeries_def] using hankelDet_platinumQSeries_galeRobinson (by omega : ℓ < 6) n
  · simpa [← platinumQSeries_def] using
      hankelDet_platinumQSeries_contiguity hℓ1 (by omega : ℓ ≤ 5) n

end Papers.arxiv_2312_17009
