module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mike Day, "Generalising the Fast Reciprocal Square Root Algorithm", arXiv:2307.15600 (v1),
https://arxiv.org/abs/2307.15600v1. Original paper copyright (c) 2023 Mike Day, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Mathlib.Order.Filter.Extr
public import Papers.arxiv_2307_15600.AuxFunctions
public import Papers.arxiv_2307_15600.Pseudolog

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Order.Compact

/-!
# Candidate Extremum Sets $H$, $V$, $D$ and Residue Characterizations

Formalizes the first half of Section 4.3 (*Finding the extrema of $z(x)$*) of Mike Day,
*Generalising the Fast Reciprocal Square Root Algorithm* (`arXiv:2307.15600v1`): differentiability
of $z(X)$ away from integer grid lines, the diagonal stationary-point locus $X - Y \in \mathbb{Z}$,
reduction of local and global extrema to $H \cup V \cup D$, and exact $\zeta_{r,k}(c)$ residue
bijections when $\gcd(a, b) = 1$.

## Main declarations

- `Papers.arxiv_2307_15600.hasDerivAt_pseudologY`,
  `Papers.arxiv_2307_15600.hasDerivAt_auxZOfX_of_not_int`,
  `Papers.arxiv_2307_15600.fract_eq_fract_iff`,
  `Papers.arxiv_2307_15600.deriv_auxZOfX_eq_zero_iff`,
  `Papers.arxiv_2307_15600.deriv_auxZOfX_eq_zero_iff_exists_int`: smoothness and diagonal
  stationary-point characterization of `auxZOfX` away from integer grid lines.
- `Papers.arxiv_2307_15600.candH`, `Papers.arxiv_2307_15600.candV`,
  `Papers.arxiv_2307_15600.candD`, `Papers.arxiv_2307_15600.auxZOfX_int_X`,
  `Papers.arxiv_2307_15600.auxZOfX_int_Y`,
  `Papers.arxiv_2307_15600.auxZOfX_int_diag`: candidate extremum sets $H$, $V$, $D$ and their
  exact $\zeta_{r,k}(c)$ residue evaluations.
- `Papers.arxiv_2307_15600.auxZOfX_mem_cand_of_isLocalExtr`,
  `Papers.arxiv_2307_15600.auxZOfX_mem_cand_of_isLocalMin`,
  `Papers.arxiv_2307_15600.auxZOfX_mem_cand_of_isLocalMax`,
  `Papers.arxiv_2307_15600.mem_cand_of_isLeast_range_auxZOfX`,
  `Papers.arxiv_2307_15600.mem_cand_of_isGreatest_range_auxZOfX`,
  `Papers.arxiv_2307_15600.exists_isLeast_range_auxZOfX`,
  `Papers.arxiv_2307_15600.exists_isGreatest_range_auxZOfX`: reduction of local and global
  extrema of `auxZOfX` to $H \cup V \cup D$.
- `Papers.arxiv_2307_15600.candH_subset_image_zeta`,
  `Papers.arxiv_2307_15600.candV_subset_image_zeta`,
  `Papers.arxiv_2307_15600.candD_subset_image_zeta`,
  `Papers.arxiv_2307_15600.candH_eq_image_zeta`, `Papers.arxiv_2307_15600.candV_eq_image_zeta`,
  `Papers.arxiv_2307_15600.candD_eq_image_zeta`: exact residue-set characterizations of $H$, $V$,
  and $D$ when $\gcd(a, b) = 1$.

## Source correspondence

- Section 4.3 (`finding_extrema.tex`, lines 20–28): `hasDerivAt_pseudologY`,
  `hasDerivAt_auxZOfX_of_not_int`, `fract_eq_fract_iff`, `deriv_auxZOfX_eq_zero_iff`,
  `deriv_auxZOfX_eq_zero_iff_exists_int`.
- Section 4.3 (`finding_extrema.tex`, Eqs. `\eqref{eq:HVD1}`, `\eqref{eq:s-t}`–`\eqref{eq:HVD2}`):
  `candH`, `candV`, `candD`, `auxZOfX_int_X`, `auxZOfX_int_Y`, `auxZOfX_int_diag`,
  `auxZOfX_mem_cand_of_isLocalExtr`, `exists_isLeast_range_auxZOfX`,
  `exists_isGreatest_range_auxZOfX`, `candH_eq_image_zeta`, `candV_eq_image_zeta`,
  `candD_eq_image_zeta`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2307_15600

@[expose] public section

/-! ### Smoothness and stationary points on open grid squares -/

/-- The affine pseudolog relation $Y(X) = (c - a X) / b$ has derivative $-a / b$ everywhere. -/
theorem hasDerivAt_pseudologY (a b : ℕ) (c X : ℝ) :
    HasDerivAt (pseudologY a b c) (-((a : ℝ) / (b : ℝ))) X := by
  have heq : pseudologY a b c = fun t ↦ (c - (a : ℝ) * t) / (b : ℝ) := by
    ext t
    exact pseudologY_def a b c t
  rw [heq]
  have hd : HasDerivAt (fun t : ℝ ↦ c - (a : ℝ) * t) (-(a : ℝ)) X := by
    have h2 : HasDerivAt (fun t : ℝ ↦ (a : ℝ) * t) (a : ℝ) X := by
      simpa using (hasDerivAt_id X).const_mul (a : ℝ)
    simpa using h2.const_sub c
  simpa [neg_div] using hd.div_const (b : ℝ)

/-- Away from integer values of $X$ and $Y(X)$, `auxZOfX a b c` is differentiable at $X$ with
derivative $2^{a \lfloor X \rfloor + b \lfloor Y \rfloor} a (1 + \{X\})^{a - 1}
(1 + \{Y\})^{b - 1} (\{Y\} - \{X\})$. -/
theorem hasDerivAt_auxZOfX_of_not_int {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {c X : ℝ}
    (hX : ∀ k : ℤ, X ≠ k) (hY : ∀ k : ℤ, pseudologY a b c X ≠ k) :
    HasDerivAt (auxZOfX a b c)
      ((2 : ℝ) ^ ((a : ℤ) * ⌊X⌋ + (b : ℤ) * ⌊pseudologY a b c X⌋) * (a : ℝ) *
        (1 + Int.fract X) ^ (a - 1) * (1 + Int.fract (pseudologY a b c X)) ^ (b - 1) *
        (Int.fract (pseudologY a b c X) - Int.fract X)) X := by
  set Y : ℝ := pseudologY a b c X
  have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have heq : auxZOfX a b c =
      fun t ↦ (pseudologInv t) ^ a * (pseudologInv (pseudologY a b c t)) ^ b := by
    ext t
    exact auxZOfX_def a b c t
  rw [heq]
  have hdX : HasDerivAt (fun t ↦ (pseudologInv t) ^ a)
      ((a : ℝ) * (pseudologInv X) ^ (a - 1) * (2 : ℝ) ^ (⌊X⌋ : ℤ)) X :=
    (hasDerivAt_pseudologInv_of_not_int hX).pow a
  have hdY_inner : HasDerivAt (fun t ↦ pseudologInv (pseudologY a b c t))
      ((2 : ℝ) ^ (⌊Y⌋ : ℤ) * (-((a : ℝ) / (b : ℝ)))) X :=
    HasDerivAt.comp X (hasDerivAt_pseudologInv_of_not_int hY) (hasDerivAt_pseudologY a b c X)
  have hdY : HasDerivAt (fun t ↦ (pseudologInv (pseudologY a b c t)) ^ b)
      ((b : ℝ) * (pseudologInv Y) ^ (b - 1) *
        ((2 : ℝ) ^ (⌊Y⌋ : ℤ) * (-((a : ℝ) / (b : ℝ))))) X :=
    hdY_inner.pow b
  refine (hdX.mul hdY).congr_deriv ?_
  have ha_sub : a - 1 + 1 = a := Nat.sub_add_cancel ha
  have hb_sub : b - 1 + 1 = b := Nat.sub_add_cancel hb
  have hpowX : (pseudologInv X) ^ a = (pseudologInv X) ^ (a - 1) * pseudologInv X := by
    rw [← pow_succ, ha_sub]
  have hpowY : (pseudologInv Y) ^ b = (pseudologInv Y) ^ (b - 1) * pseudologInv Y := by
    rw [← pow_succ, hb_sub]
  have hb_cancel : (b : ℝ) * (-((a : ℝ) / (b : ℝ))) = -(a : ℝ) := by
    field_simp [hb_ne]
  rw [hpowX, hpowY, pseudologInv_def X, pseudologInv_def Y, mul_pow, mul_pow]
  have hzX : ((2 : ℝ) ^ (⌊X⌋ : ℤ)) ^ (a - 1) * (2 : ℝ) ^ (⌊X⌋ : ℤ) =
      (2 : ℝ) ^ ((a : ℤ) * ⌊X⌋) := by
    rw [← pow_succ, ha_sub, ← zpow_natCast, ← zpow_mul, mul_comm ⌊X⌋ (a : ℤ)]
  have hzY : ((2 : ℝ) ^ (⌊Y⌋ : ℤ)) ^ (b - 1) * (2 : ℝ) ^ (⌊Y⌋ : ℤ) =
      (2 : ℝ) ^ ((b : ℤ) * ⌊Y⌋) := by
    rw [← pow_succ, hb_sub, ← zpow_natCast, ← zpow_mul, mul_comm ⌊Y⌋ (b : ℤ)]
  have hsum :
      (a : ℝ) * (((2 : ℝ) ^ (⌊X⌋ : ℤ)) ^ (a - 1) * (1 + Int.fract X) ^ (a - 1)) *
          (2 : ℝ) ^ (⌊X⌋ : ℤ) *
          (((2 : ℝ) ^ (⌊Y⌋ : ℤ)) ^ (b - 1) * (1 + Int.fract Y) ^ (b - 1) *
            ((2 : ℝ) ^ (⌊Y⌋ : ℤ) * (1 + Int.fract Y))) +
        ((2 : ℝ) ^ (⌊X⌋ : ℤ)) ^ (a - 1) * (1 + Int.fract X) ^ (a - 1) *
          ((2 : ℝ) ^ (⌊X⌋ : ℤ) * (1 + Int.fract X)) *
          ((b : ℝ) * (((2 : ℝ) ^ (⌊Y⌋ : ℤ)) ^ (b - 1) * (1 + Int.fract Y) ^ (b - 1)) *
            ((2 : ℝ) ^ (⌊Y⌋ : ℤ) * -((a : ℝ) / (b : ℝ)))) =
      (((2 : ℝ) ^ (⌊X⌋ : ℤ)) ^ (a - 1) * (2 : ℝ) ^ (⌊X⌋ : ℤ)) *
        (((2 : ℝ) ^ (⌊Y⌋ : ℤ)) ^ (b - 1) * (2 : ℝ) ^ (⌊Y⌋ : ℤ)) *
        (a : ℝ) * (1 + Int.fract X) ^ (a - 1) * (1 + Int.fract Y) ^ (b - 1) *
        (Int.fract Y - Int.fract X) := by
    have hmul_b :
        (b : ℝ) * (((2 : ℝ) ^ (⌊Y⌋ : ℤ)) ^ (b - 1) * (1 + Int.fract Y) ^ (b - 1)) *
          ((2 : ℝ) ^ (⌊Y⌋ : ℤ) * -((a : ℝ) / (b : ℝ))) =
        (((2 : ℝ) ^ (⌊Y⌋ : ℤ)) ^ (b - 1) * (1 + Int.fract Y) ^ (b - 1)) *
          (2 : ℝ) ^ (⌊Y⌋ : ℤ) * ((b : ℝ) * -((a : ℝ) / (b : ℝ))) := by
      ring
    rw [hmul_b, hb_cancel]
    ring
  rw [hsum, hzX, hzY, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]

/-- Two real numbers have equal fractional parts if and only if their difference is an integer. -/
theorem fract_eq_fract_iff (X Y : ℝ) :
    Int.fract X = Int.fract Y ↔ ∃ w : ℤ, X - Y = w := by
  constructor
  · intro hfr
    refine ⟨⌊X⌋ - ⌊Y⌋, ?_⟩
    have hX := Int.floor_add_fract X
    have hY := Int.floor_add_fract Y
    push_cast
    linarith
  · rintro ⟨w, hw⟩
    have hX : X = Y + (w : ℝ) := by linarith
    rw [hX, Int.fract_add_intCast]

/-- On any open integer grid square where neither $X$ nor $Y(X)$ is an integer, the derivative of
`auxZOfX a b c` vanishes if and only if $\{X\} = \{Y(X)\}$. -/
theorem deriv_auxZOfX_eq_zero_iff {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {c X : ℝ}
    (hX : ∀ k : ℤ, X ≠ k) (hY : ∀ k : ℤ, pseudologY a b c X ≠ k) :
    deriv (auxZOfX a b c) X = 0 ↔ Int.fract X = Int.fract (pseudologY a b c X) := by
  rw [(hasDerivAt_auxZOfX_of_not_int ha hb hX hY).deriv]
  set Y : ℝ := pseudologY a b c X
  have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  have h1X : 0 < 1 + Int.fract X := by linarith [Int.fract_nonneg X]
  have h1Y : 0 < 1 + Int.fract Y := by linarith [Int.fract_nonneg Y]
  have hpref_pos :
      0 < (2 : ℝ) ^ ((a : ℤ) * ⌊X⌋ + (b : ℤ) * ⌊Y⌋) * (a : ℝ) *
        (1 + Int.fract X) ^ (a - 1) * (1 + Int.fract Y) ^ (b - 1) := by
    positivity
  rw [mul_eq_zero, or_iff_right hpref_pos.ne', sub_eq_zero, eq_comm]

/-- On any open integer grid square where neither $X$ nor $Y(X)$ is an integer, `auxZOfX a b c`
is stationary at $X$ if and only if $X - Y(X) \in \mathbb{Z}$. -/
theorem deriv_auxZOfX_eq_zero_iff_exists_int {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {c X : ℝ}
    (hX : ∀ k : ℤ, X ≠ k) (hY : ∀ k : ℤ, pseudologY a b c X ≠ k) :
    deriv (auxZOfX a b c) X = 0 ↔ ∃ w : ℤ, X - pseudologY a b c X = w :=
  (deriv_auxZOfX_eq_zero_iff ha hb hX hY).trans (fract_eq_fract_iff X (pseudologY a b c X))

/-! ### Candidate sets $H$, $V$, $D$ and residue evaluations -/

/-- The horizontal grid-crossing candidate set
$H = \{z(X) : X \in [0, b),\; X \in \mathbb{Z}\}$. -/
def candH (a b : ℕ) (c : ℝ) : Set ℝ :=
  {z | ∃ X ∈ Set.Ico (0 : ℝ) b, (∃ k : ℤ, X = k) ∧ z = auxZOfX a b c X}

/-- The vertical grid-crossing candidate set
$V = \{z(X) : X \in [0, b),\; Y(X) \in \mathbb{Z}\}$. -/
def candV (a b : ℕ) (c : ℝ) : Set ℝ :=
  {z | ∃ X ∈ Set.Ico (0 : ℝ) b, (∃ k : ℤ, pseudologY a b c X = k) ∧ z = auxZOfX a b c X}

/-- The diagonal stationary-point candidate set
$D = \{z(X) : X \in [0, b),\; X - Y(X) \in \mathbb{Z}\}$. -/
def candD (a b : ℕ) (c : ℝ) : Set ℝ :=
  {z | ∃ X ∈ Set.Ico (0 : ℝ) b, (∃ k : ℤ, X - pseudologY a b c X = k) ∧ z = auxZOfX a b c X}

lemma candH_def (a b : ℕ) (c : ℝ) :
    candH a b c = {z | ∃ X ∈ Set.Ico (0 : ℝ) b, (∃ k : ℤ, X = k) ∧ z = auxZOfX a b c X} :=
  rfl

lemma candV_def (a b : ℕ) (c : ℝ) :
    candV a b c =
      {z | ∃ X ∈ Set.Ico (0 : ℝ) b, (∃ k : ℤ, pseudologY a b c X = k) ∧ z = auxZOfX a b c X} :=
  rfl

lemma candD_def (a b : ℕ) (c : ℝ) :
    candD a b c =
      {z | ∃ X ∈ Set.Ico (0 : ℝ) b,
        (∃ k : ℤ, X - pseudologY a b c X = k) ∧ z = auxZOfX a b c X} :=
  rfl

@[simp, grind =]
theorem mem_candH_iff {a b : ℕ} {c z : ℝ} :
    z ∈ candH a b c ↔ ∃ X ∈ Set.Ico (0 : ℝ) b, (∃ k : ℤ, X = k) ∧ z = auxZOfX a b c X :=
  Iff.rfl

@[simp, grind =]
theorem mem_candV_iff {a b : ℕ} {c z : ℝ} :
    z ∈ candV a b c ↔
      ∃ X ∈ Set.Ico (0 : ℝ) b, (∃ k : ℤ, pseudologY a b c X = k) ∧ z = auxZOfX a b c X :=
  Iff.rfl

@[simp, grind =]
theorem mem_candD_iff {a b : ℕ} {c z : ℝ} :
    z ∈ candD a b c ↔
      ∃ X ∈ Set.Ico (0 : ℝ) b, (∃ k : ℤ, X - pseudologY a b c X = k) ∧ z = auxZOfX a b c X :=
  Iff.rfl

private lemma floor_and_fract_add_div {q : ℤ} {r m : ℕ} (hm : 0 < m) (hr : r < m) (c : ℝ) :
    ⌊(q : ℝ) + ((r : ℝ) + Int.fract c) / (m : ℝ)⌋ = q ∧
      Int.fract ((q : ℝ) + ((r : ℝ) + Int.fract c) / (m : ℝ)) =
        ((r : ℝ) + Int.fract c) / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hfr0 : 0 ≤ Int.fract c := Int.fract_nonneg c
  have hfr1 : Int.fract c < 1 := Int.fract_lt_one c
  have hr_le : (r : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hr
  have hdiv_nonneg : 0 ≤ ((r : ℝ) + Int.fract c) / (m : ℝ) := by positivity
  have hdiv_lt_one : ((r : ℝ) + Int.fract c) / (m : ℝ) < 1 :=
    (div_lt_one hm_pos).mpr (by linarith)
  have hfl : ⌊(q : ℝ) + ((r : ℝ) + Int.fract c) / (m : ℝ)⌋ = q :=
    Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
  refine ⟨hfl, ?_⟩
  rw [Int.fract, hfl, add_sub_cancel_left]

private lemma emod_toNat_lt_and_cast (n : ℤ) {m : ℕ} (hm : 0 < m) :
    (n.emod m).toNat < m ∧ ((n.emod m).toNat : ℤ) = n.emod m := by
  have hm_z : (0 : ℤ) < m := Nat.cast_pos.mpr hm
  have hnonneg : 0 ≤ n.emod m := Int.emod_nonneg n hm_z.ne'
  have hlt : n.emod m < m := Int.emod_lt_of_pos n hm_z
  have hcast : ((n.emod m).toNat : ℤ) = n.emod m := Int.toNat_of_nonneg hnonneg
  refine ⟨?_, hcast⟩
  exact_mod_cast hcast.trans_lt hlt

/-- At any integer coordinate $X = k \in \mathbb{Z}$, `auxZOfX a b c k` evaluates to
$\zeta_{r_b, b}(c)$ where $r_b = (\lfloor c \rfloor - a k) \bmod b$. -/
theorem auxZOfX_int_X {a b : ℕ} (hb : 0 < b) (c : ℝ) (k : ℤ) :
    auxZOfX a b c (k : ℝ) = zeta ((⌊c⌋ - (a : ℤ) * k).emod b).toNat b c := by
  set n : ℤ := ⌊c⌋ - (a : ℤ) * k
  set q : ℤ := n.ediv b
  set r : ℕ := (n.emod b).toNat
  obtain ⟨hr_lt, hr_cast⟩ := emod_toNat_lt_and_cast n hb
  have hdiv : (b : ℤ) * q + (r : ℤ) = ⌊c⌋ - (a : ℤ) * k := by
    rw [hr_cast]
    exact Int.mul_ediv_add_emod n b
  have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have hc_decomp : c = (⌊c⌋ : ℝ) + Int.fract c := (Int.floor_add_fract c).symm
  have hY_eq : pseudologY a b c (k : ℝ) = (q : ℝ) + ((r : ℝ) + Int.fract c) / (b : ℝ) := by
    have hdiv_r : (⌊c⌋ : ℝ) - (a : ℝ) * (k : ℝ) = (b : ℝ) * (q : ℝ) + (r : ℝ) := by
      exact_mod_cast hdiv.symm
    rw [pseudologY_def]
    conv_lhs => rw [hc_decomp]
    field_simp [hb_ne]
    linarith
  obtain ⟨hY_fl, hY_fr⟩ := floor_and_fract_add_div (q := q) hb hr_lt c
  rw [auxZOfX_eq_zpow_mantissa, Int.floor_intCast, Int.fract_intCast, add_zero, one_pow, mul_one,
    hY_eq, hY_fl, hY_fr, zeta_def]
  have hexp : (a : ℤ) * k + (b : ℤ) * q = ⌊c⌋ - (r : ℤ) := by omega
  rw [hexp]

/-- At any point $X$ where $Y(X) = k \in \mathbb{Z}$, `auxZOfX a b c X` evaluates to
$\zeta_{r_a, a}(c)$ where $r_a = (\lfloor c \rfloor - b k) \bmod a$. -/
theorem auxZOfX_int_Y {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (c X : ℝ) {k : ℤ}
    (hY : pseudologY a b c X = k) :
    auxZOfX a b c X = zeta ((⌊c⌋ - (b : ℤ) * k).emod a).toNat a c := by
  have ha_ne : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  have hline : (a : ℝ) * X + (b : ℝ) * pseudologY a b c X = c := line_XY hb.ne' c X
  rw [hY] at hline
  have hX_eq : X = pseudologY b a c (k : ℝ) := by
    rw [pseudologY_def]
    field_simp [ha_ne]
    linarith
  have hsymm : auxZOfX a b c X = auxZOfX b a c (k : ℝ) := by
    rw [auxZOfX_def, auxZOfX_def, hY, hX_eq, mul_comm]
  rw [hsymm]
  exact auxZOfX_int_X ha c k

/-- At any diagonal point $X$ where $X - Y(X) = w \in \mathbb{Z}$, `auxZOfX a b c X` evaluates to
$\zeta_{r_\gamma, a + b}(c)$ where $r_\gamma = (\lfloor c \rfloor - a w) \bmod (a + b)$. -/
theorem auxZOfX_int_diag {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (c X : ℝ) {w : ℤ}
    (hW : X - pseudologY a b c X = w) :
    auxZOfX a b c X = zeta ((⌊c⌋ - (a : ℤ) * w).emod (a + b)).toNat (a + b) c := by
  set γ : ℕ := a + b
  have hγ : 0 < γ := add_pos ha hb
  have hγ_ne : (γ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hγ.ne'
  set n : ℤ := ⌊c⌋ - (a : ℤ) * w
  set q : ℤ := n.ediv (a + b : ℤ)
  set r : ℕ := (n.emod (a + b : ℤ)).toNat
  have hγ_cast : (γ : ℤ) = (a : ℤ) + (b : ℤ) := by omega
  obtain ⟨hr_lt, hr_cast⟩ := emod_toNat_lt_and_cast n hγ
  have hdiv : ((a : ℤ) + (b : ℤ)) * q + (r : ℤ) = ⌊c⌋ - (a : ℤ) * w := by
    have hed : ((a : ℤ) + (b : ℤ)) * q + n.emod (a + b : ℤ) = n :=
      Int.mul_ediv_add_emod n (a + b : ℤ)
    have hr' : (r : ℤ) = n.emod (a + b : ℤ) := hr_cast
    linarith
  have hline : (a : ℝ) * X + (b : ℝ) * pseudologY a b c X = c := line_XY hb.ne' c X
  have hX_Y : X = pseudologY a b c X + (w : ℝ) := by linarith
  have hY_line : ((a : ℝ) + (b : ℝ)) * pseudologY a b c X = c - (a : ℝ) * (w : ℝ) := by
    have hline' : (a : ℝ) * (pseudologY a b c X + (w : ℝ)) + (b : ℝ) * pseudologY a b c X = c := by
      rw [← hX_Y]; exact hline
    linarith
  have hc_decomp : c = (⌊c⌋ : ℝ) + Int.fract c := (Int.floor_add_fract c).symm
  have hY_eq : pseudologY a b c X = (q : ℝ) + ((r : ℝ) + Int.fract c) / (γ : ℝ) := by
    have hdiv_r : (⌊c⌋ : ℝ) - (a : ℝ) * (w : ℝ) = ((a : ℝ) + (b : ℝ)) * (q : ℝ) + (r : ℝ) := by
      exact_mod_cast hdiv.symm
    have hγ_r : (γ : ℝ) = (a : ℝ) + (b : ℝ) := by push_cast [γ]; ring
    have hmul : pseudologY a b c X * (γ : ℝ) = (q : ℝ) * (γ : ℝ) + ((r : ℝ) + Int.fract c) := by
      calc pseudologY a b c X * (γ : ℝ)
          = ((a : ℝ) + (b : ℝ)) * pseudologY a b c X := by rw [hγ_r]; ring
        _ = c - (a : ℝ) * (w : ℝ) := hY_line
        _ = (⌊c⌋ : ℝ) + Int.fract c - (a : ℝ) * (w : ℝ) := by conv_lhs => rw [hc_decomp]
        _ = (q : ℝ) * ((a : ℝ) + (b : ℝ)) + ((r : ℝ) + Int.fract c) := by linarith
        _ = (q : ℝ) * (γ : ℝ) + ((r : ℝ) + Int.fract c) := by rw [hγ_r]
    have hmul2 : (pseudologY a b c X - (q : ℝ)) * (γ : ℝ) = (r : ℝ) + Int.fract c := by
      linarith
    have hsub : pseudologY a b c X - (q : ℝ) = ((r : ℝ) + Int.fract c) / (γ : ℝ) :=
      (eq_div_iff hγ_ne).mpr hmul2
    linarith
  obtain ⟨hY_fl, hY_fr⟩ := floor_and_fract_add_div (q := q) hγ (by simpa [γ] using hr_lt) c
  have hX_fl : ⌊X⌋ = q + w := by
    rw [hX_Y, Int.floor_add_intCast, hY_eq, hY_fl]
  have hX_fr : Int.fract X = ((r : ℝ) + Int.fract c) / (γ : ℝ) := by
    rw [hX_Y, Int.fract_add_intCast, hY_eq, hY_fr]
  rw [auxZOfX_eq_zpow_mantissa, hX_fl, hX_fr, hY_eq, hY_fl, hY_fr]
  have hr_eq : r = ((⌊c⌋ - (a : ℤ) * w).emod (a + b)).toNat := rfl
  rw [← hr_eq, zeta_def]
  have hexp : (a : ℤ) * (q + w) + (b : ℤ) * q = ⌊c⌋ - (r : ℤ) := by linarith
  rw [hexp, mul_assoc, ← pow_add]

/-! ### Reduction of local and global extrema to $H \cup V \cup D$ -/

private lemma auxZOfX_b_eq_zero {a b : ℕ} (hb : 0 < b) (c : ℝ) :
    auxZOfX a b c (b : ℝ) = auxZOfX a b c 0 := by
  simpa using auxZOfX_periodic hb.ne' c 0

private lemma isLocalExtr_shift_int_mul {a b : ℕ} (hb : 0 < b) {c X : ℝ} (q : ℤ)
    (hextr : IsLocalExtr (auxZOfX a b c) X) :
    IsLocalExtr (auxZOfX a b c) (X - (q : ℝ) * (b : ℝ)) := by
  have hshift_cont : ContinuousAt (fun t : ℝ ↦ t + (q : ℝ) * (b : ℝ))
      (X - (q : ℝ) * (b : ℝ)) :=
    (continuous_id.add continuous_const).continuousAt
  have hpt : (X - (q : ℝ) * (b : ℝ)) + (q : ℝ) * (b : ℝ) = X := sub_add_cancel X _
  have hcomp : IsLocalExtr (fun t : ℝ ↦ auxZOfX a b c (t + (q : ℝ) * (b : ℝ)))
      (X - (q : ℝ) * (b : ℝ)) := by
    rcases hextr with hmin | hmax
    · refine Or.inl ?_
      change ∀ᶠ t in nhds (X - (q : ℝ) * (b : ℝ)),
        auxZOfX a b c ((X - (q : ℝ) * (b : ℝ)) + (q : ℝ) * (b : ℝ)) ≤
          auxZOfX a b c (t + (q : ℝ) * (b : ℝ))
      have hmin0 : ∀ᶠ y in nhds ((X - (q : ℝ) * (b : ℝ)) + (q : ℝ) * (b : ℝ)),
          auxZOfX a b c ((X - (q : ℝ) * (b : ℝ)) + (q : ℝ) * (b : ℝ)) ≤ auxZOfX a b c y := by
        rw [hpt]
        exact hmin
      exact hshift_cont.eventually hmin0
    · refine Or.inr ?_
      change ∀ᶠ t in nhds (X - (q : ℝ) * (b : ℝ)),
        auxZOfX a b c (t + (q : ℝ) * (b : ℝ)) ≤
          auxZOfX a b c ((X - (q : ℝ) * (b : ℝ)) + (q : ℝ) * (b : ℝ))
      have hmax0 : ∀ᶠ y in nhds ((X - (q : ℝ) * (b : ℝ)) + (q : ℝ) * (b : ℝ)),
          auxZOfX a b c y ≤ auxZOfX a b c ((X - (q : ℝ) * (b : ℝ)) + (q : ℝ) * (b : ℝ)) := by
        rw [hpt]
        exact hmax
      exact hshift_cont.eventually hmax0
  have hfun : (fun t : ℝ ↦ auxZOfX a b c (t + (q : ℝ) * (b : ℝ))) = auxZOfX a b c := by
    ext t
    exact auxZOfX_add_int_mul hb.ne' c t q
  rwa [hfun] at hcomp

private lemma mem_cand_of_mem_Ico_isLocalExtr {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {c X₀ : ℝ}
    (hX₀_mem : X₀ ∈ Set.Ico (0 : ℝ) b) (hextr : IsLocalExtr (auxZOfX a b c) X₀) :
    auxZOfX a b c X₀ ∈ candH a b c ∪ candV a b c ∪ candD a b c := by
  by_cases hX_int : ∃ k : ℤ, X₀ = k
  · exact Or.inl (Or.inl ⟨X₀, hX₀_mem, hX_int, rfl⟩)
  · by_cases hY_int : ∃ k : ℤ, pseudologY a b c X₀ = k
    · exact Or.inl (Or.inr ⟨X₀, hX₀_mem, hY_int, rfl⟩)
    · push Not at hX_int hY_int
      have hderiv : deriv (auxZOfX a b c) X₀ = 0 := hextr.deriv_eq_zero
      have hdiag : ∃ w : ℤ, X₀ - pseudologY a b c X₀ = w :=
        (deriv_auxZOfX_eq_zero_iff_exists_int ha hb hX_int hY_int).mp hderiv
      exact Or.inr ⟨X₀, hX₀_mem, hdiag, rfl⟩

/-- Every local extremum value of `auxZOfX a b c` belongs to $H \cup V \cup D$. -/
theorem auxZOfX_mem_cand_of_isLocalExtr {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {c X : ℝ}
    (hextr : IsLocalExtr (auxZOfX a b c) X) :
    auxZOfX a b c X ∈ candH a b c ∪ candV a b c ∪ candD a b c := by
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  set q : ℤ := ⌊X / (b : ℝ)⌋
  set X₀ : ℝ := X - (q : ℝ) * (b : ℝ)
  have hX₀_lo : 0 ≤ X₀ := by
    have hq : (q : ℝ) ≤ X / (b : ℝ) := Int.floor_le (X / (b : ℝ))
    have hmul : (q : ℝ) * (b : ℝ) ≤ X := (le_div_iff₀ hb_pos).mp hq
    linarith
  have hX₀_hi : X₀ < (b : ℝ) := by
    have hq : X / (b : ℝ) < (q : ℝ) + 1 := Int.lt_floor_add_one (X / (b : ℝ))
    have hmul : X < ((q : ℝ) + 1) * (b : ℝ) := (div_lt_iff₀ hb_pos).mp hq
    linarith
  have hval : auxZOfX a b c X = auxZOfX a b c X₀ := by
    have hX : X = X₀ + (q : ℝ) * (b : ℝ) := by simp [X₀]
    rw [hX, auxZOfX_add_int_mul hb.ne']
  rw [hval]
  exact mem_cand_of_mem_Ico_isLocalExtr ha hb ⟨hX₀_lo, hX₀_hi⟩
    (isLocalExtr_shift_int_mul hb q hextr)

/-- Every local minimum value of `auxZOfX a b c` belongs to $H \cup V \cup D$. -/
theorem auxZOfX_mem_cand_of_isLocalMin {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {c X : ℝ}
    (hmin : IsLocalMin (auxZOfX a b c) X) :
    auxZOfX a b c X ∈ candH a b c ∪ candV a b c ∪ candD a b c :=
  auxZOfX_mem_cand_of_isLocalExtr ha hb (Or.inl hmin)

/-- Every local maximum value of `auxZOfX a b c` belongs to $H \cup V \cup D$. -/
theorem auxZOfX_mem_cand_of_isLocalMax {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {c X : ℝ}
    (hmax : IsLocalMax (auxZOfX a b c) X) :
    auxZOfX a b c X ∈ candH a b c ∪ candV a b c ∪ candD a b c :=
  auxZOfX_mem_cand_of_isLocalExtr ha hb (Or.inr hmax)

/-- Every global minimum of `auxZOfX a b c` belongs to $H \cup V \cup D$. -/
theorem mem_cand_of_isLeast_range_auxZOfX {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {c z : ℝ}
    (hz : IsLeast (Set.range (auxZOfX a b c)) z) :
    z ∈ candH a b c ∪ candV a b c ∪ candD a b c := by
  rcases hz.1 with ⟨X, rfl⟩
  have hloc : IsLocalMin (auxZOfX a b c) X :=
    Filter.Eventually.of_forall fun Y ↦ hz.2 ⟨Y, rfl⟩
  exact auxZOfX_mem_cand_of_isLocalMin ha hb hloc

/-- Every global maximum of `auxZOfX a b c` belongs to $H \cup V \cup D$. -/
theorem mem_cand_of_isGreatest_range_auxZOfX {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {c z : ℝ}
    (hz : IsGreatest (Set.range (auxZOfX a b c)) z) :
    z ∈ candH a b c ∪ candV a b c ∪ candD a b c := by
  rcases hz.1 with ⟨X, rfl⟩
  have hloc : IsLocalMax (auxZOfX a b c) X :=
    Filter.Eventually.of_forall fun Y ↦ hz.2 ⟨Y, rfl⟩
  exact auxZOfX_mem_cand_of_isLocalMax ha hb hloc

/-- By compactness of $[0, b]$, $b$-periodicity, and Fermat's theorem, `auxZOfX a b c` attains a
global minimum belonging to $H \cup V \cup D$. -/
theorem exists_isLeast_range_auxZOfX {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (c : ℝ) :
    ∃ z ∈ candH a b c ∪ candV a b c ∪ candD a b c,
      IsLeast (Set.range (auxZOfX a b c)) z := by
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hne : (Set.Icc (0 : ℝ) b).Nonempty := ⟨0, le_rfl, hb_pos.le⟩
  obtain ⟨X₀, hX₀_mem, hX₀_min⟩ :=
    isCompact_Icc.exists_isMinOn hne (continuous_auxZOfX a b c).continuousOn
  set X₁ : ℝ := if X₀ = (b : ℝ) then 0 else X₀
  have hX₁_Ico : X₁ ∈ Set.Ico (0 : ℝ) b := by
    by_cases hEq : X₀ = (b : ℝ)
    · simp [X₁, hEq, hb_pos]
    · exact ⟨by simp [X₁, hEq, hX₀_mem.1],
        lt_of_le_of_ne (by simp [X₁, hEq, hX₀_mem.2]) (by simp [X₁, hEq])⟩
  have hval : auxZOfX a b c X₁ = auxZOfX a b c X₀ := by
    by_cases hEq : X₀ = (b : ℝ)
    · simp [X₁, hEq, auxZOfX_b_eq_zero hb c]
    · simp [X₁, hEq]
  have hleast : IsLeast (Set.range (auxZOfX a b c)) (auxZOfX a b c X₁) := by
    refine ⟨⟨X₁, rfl⟩, ?_⟩
    intro z hz
    rw [range_auxZOfX_eq_image_Icc hb c] at hz
    rcases hz with ⟨Y, hY, rfl⟩
    rw [hval]
    exact hX₀_min hY
  have hloc : IsLocalMin (auxZOfX a b c) X₁ :=
    Filter.Eventually.of_forall fun Y ↦ hleast.2 ⟨Y, rfl⟩
  exact ⟨auxZOfX a b c X₁,
    mem_cand_of_mem_Ico_isLocalExtr ha hb hX₁_Ico (Or.inl hloc), hleast⟩

/-- By compactness of $[0, b]$, $b$-periodicity, and Fermat's theorem, `auxZOfX a b c` attains a
global maximum belonging to $H \cup V \cup D$. -/
theorem exists_isGreatest_range_auxZOfX {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (c : ℝ) :
    ∃ z ∈ candH a b c ∪ candV a b c ∪ candD a b c,
      IsGreatest (Set.range (auxZOfX a b c)) z := by
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hne : (Set.Icc (0 : ℝ) b).Nonempty := ⟨0, le_rfl, hb_pos.le⟩
  obtain ⟨X₀, hX₀_mem, hX₀_max⟩ :=
    isCompact_Icc.exists_isMaxOn hne (continuous_auxZOfX a b c).continuousOn
  set X₁ : ℝ := if X₀ = (b : ℝ) then 0 else X₀
  have hX₁_Ico : X₁ ∈ Set.Ico (0 : ℝ) b := by
    by_cases hEq : X₀ = (b : ℝ)
    · simp [X₁, hEq, hb_pos]
    · exact ⟨by simp [X₁, hEq, hX₀_mem.1],
        lt_of_le_of_ne (by simp [X₁, hEq, hX₀_mem.2]) (by simp [X₁, hEq])⟩
  have hval : auxZOfX a b c X₁ = auxZOfX a b c X₀ := by
    by_cases hEq : X₀ = (b : ℝ)
    · simp [X₁, hEq, auxZOfX_b_eq_zero hb c]
    · simp [X₁, hEq]
  have hgreatest : IsGreatest (Set.range (auxZOfX a b c)) (auxZOfX a b c X₁) := by
    refine ⟨⟨X₁, rfl⟩, ?_⟩
    intro z hz
    rw [range_auxZOfX_eq_image_Icc hb c] at hz
    rcases hz with ⟨Y, hY, rfl⟩
    rw [hval]
    exact hX₀_max hY
  have hloc : IsLocalMax (auxZOfX a b c) X₁ :=
    Filter.Eventually.of_forall fun Y ↦ hgreatest.2 ⟨Y, rfl⟩
  exact ⟨auxZOfX a b c X₁,
    mem_cand_of_mem_Ico_isLocalExtr ha hb hX₁_Ico (Or.inr hloc), hgreatest⟩

/-! ### Set inclusions and coprime residue bijections for $H$, $V$, and $D$ -/

/-- Every element of $H$ has the form $\zeta_{r, b}(c)$ with $r < b$. -/
theorem candH_subset_image_zeta {a b : ℕ} (hb : 0 < b) (c : ℝ) :
    candH a b c ⊆ (fun r ↦ zeta r b c) '' {r | r < b} := by
  rintro z ⟨X, _, ⟨k, rfl⟩, rfl⟩
  refine ⟨((⌊c⌋ - (a : ℤ) * k).emod b).toNat, ?_, (auxZOfX_int_X hb c k).symm⟩
  exact (emod_toNat_lt_and_cast (⌊c⌋ - (a : ℤ) * k) hb).1

/-- Every element of $V$ has the form $\zeta_{r, a}(c)$ with $r < a$. -/
theorem candV_subset_image_zeta {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (c : ℝ) :
    candV a b c ⊆ (fun r ↦ zeta r a c) '' {r | r < a} := by
  rintro z ⟨X, _, ⟨k, hY⟩, rfl⟩
  refine ⟨((⌊c⌋ - (b : ℤ) * k).emod a).toNat, ?_, (auxZOfX_int_Y ha hb c X hY).symm⟩
  exact (emod_toNat_lt_and_cast (⌊c⌋ - (b : ℤ) * k) ha).1

/-- Every element of $D$ has the form $\zeta_{r, a + b}(c)$ with $r < a + b$. -/
theorem candD_subset_image_zeta {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (c : ℝ) :
    candD a b c ⊆ (fun r ↦ zeta r (a + b) c) '' {r | r < a + b} := by
  rintro z ⟨X, _, ⟨w, hW⟩, rfl⟩
  have hγ : 0 < a + b := add_pos ha hb
  refine ⟨((⌊c⌋ - (a : ℤ) * w).emod (a + b)).toNat, ?_, (auxZOfX_int_diag ha hb c X hW).symm⟩
  have hlt := (emod_toNat_lt_and_cast (⌊c⌋ - (a : ℤ) * w) hγ).1
  simpa [Nat.cast_add] using hlt

private lemma exists_mem_Ico_emod_eq {n m : ℕ} (hm : 0 < m) (hcop : Nat.Coprime n m)
    (s k₀ : ℤ) {r : ℕ} (hr : r < m) :
    ∃ k : ℤ, k₀ ≤ k ∧ k < k₀ + (m : ℤ) ∧ ((s - (n : ℤ) * k).emod (m : ℤ)).toNat = r := by
  have hm_z : (0 : ℤ) < m := Nat.cast_pos.mpr hm
  have hbezout : (n : ℤ) * Int.gcdA (n : ℤ) (m : ℤ) + (m : ℤ) * Int.gcdB (n : ℤ) (m : ℤ) = 1 := by
    have hgcd_z : (Int.gcd (n : ℤ) (m : ℤ) : ℤ) = 1 := by
      rw [Int.gcd_natCast_natCast]
      exact_mod_cast hcop.gcd_eq_one
    linarith [Int.gcd_eq_gcd_ab (n : ℤ) (m : ℤ)]
  set u : ℤ := Int.gcdA (n : ℤ) (m : ℤ)
  set v : ℤ := Int.gcdB (n : ℤ) (m : ℤ)
  set t : ℤ := ((s - (r : ℤ)) * u - k₀).emod (m : ℤ)
  set d : ℤ := ((s - (r : ℤ)) * u - k₀).ediv (m : ℤ)
  have ht_lo : 0 ≤ t := Int.emod_nonneg _ hm_z.ne'
  have ht_hi : t < (m : ℤ) := Int.emod_lt_of_pos _ hm_z
  have htd : (m : ℤ) * d + t = (s - (r : ℤ)) * u - k₀ := Int.mul_ediv_add_emod _ (m : ℤ)
  refine ⟨k₀ + t, by omega, by omega, ?_⟩
  have hk_eq : k₀ + t = (s - (r : ℤ)) * u - (m : ℤ) * d := by linarith
  have hnu : (n : ℤ) * u = 1 - (m : ℤ) * v := by linarith
  have hcong : s - (n : ℤ) * (k₀ + t) = (r : ℤ) + ((s - (r : ℤ)) * v + (n : ℤ) * d) * (m : ℤ) := by
    calc s - (n : ℤ) * (k₀ + t)
        = s - (n : ℤ) * ((s - (r : ℤ)) * u - (m : ℤ) * d) := by rw [hk_eq]
      _ = s - (s - (r : ℤ)) * ((n : ℤ) * u) + (n : ℤ) * (m : ℤ) * d := by ring
      _ = s - (s - (r : ℤ)) * (1 - (m : ℤ) * v) + (n : ℤ) * (m : ℤ) * d := by rw [hnu]
      _ = (r : ℤ) + ((s - (r : ℤ)) * v + (n : ℤ) * d) * (m : ℤ) := by ring
  have hr_z_lt : (r : ℤ) < (m : ℤ) := by exact_mod_cast hr
  rw [hcong]
  change (((r : ℤ) + ((s - (r : ℤ)) * v + (n : ℤ) * d) * (m : ℤ)) % (m : ℤ)).toNat = r
  rw [Int.add_mul_emod_self_right, Int.emod_eq_of_lt (Nat.cast_nonneg r) hr_z_lt,
    Int.toNat_natCast]

/-- When $\gcd(a, b) = 1$ and $b > 0$, the horizontal candidate set $H$ equals
$\{\zeta_{r, b}(c) : 0 \le r < b\}$. -/
theorem candH_eq_image_zeta {a b : ℕ} (hb : 0 < b) (hcop : Nat.Coprime a b) (c : ℝ) :
    candH a b c = (fun r ↦ zeta r b c) '' {r | r < b} := by
  apply Set.Subset.antisymm (candH_subset_image_zeta hb c)
  rintro _ ⟨r, hr, rfl⟩
  obtain ⟨k, hk0, hkb, hmod⟩ := exists_mem_Ico_emod_eq hb hcop ⌊c⌋ 0 hr
  refine ⟨(k : ℝ), ⟨?_, ?_⟩, ⟨k, rfl⟩, ?_⟩
  · exact_mod_cast hk0
  · exact_mod_cast (by simpa using hkb : k < (b : ℤ))
  · rw [auxZOfX_int_X hb c k, hmod]

/-- When $\gcd(a, b) = 1$ and $a, b > 0$, the vertical candidate set $V$ equals
$\{\zeta_{r, a}(c) : 0 \le r < a\}$. -/
theorem candV_eq_image_zeta {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hcop : Nat.Coprime a b) (c : ℝ) :
    candV a b c = (fun r ↦ zeta r a c) '' {r | r < a} := by
  apply Set.Subset.antisymm (candV_subset_image_zeta ha hb c)
  rintro _ ⟨r, hr, rfl⟩
  have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  set k₀ : ℤ := ⌊c / (b : ℝ)⌋ - (a : ℤ) + 1
  obtain ⟨k, hk_lo, hk_hi, hmod⟩ := exists_mem_Ico_emod_eq ha hcop.symm ⌊c⌋ k₀ hr
  have hk_le_fl : k ≤ ⌊c / (b : ℝ)⌋ := by omega
  have hk_gt_fl : ⌊c / (b : ℝ)⌋ - (a : ℤ) < k := by omega
  have hk_le_div : (k : ℝ) ≤ c / (b : ℝ) :=
    le_trans (by exact_mod_cast hk_le_fl) (Int.floor_le (c / (b : ℝ)))
  have hk_gt_div : c / (b : ℝ) - (a : ℝ) < (k : ℝ) := by
    have hfl_lt : c / (b : ℝ) < (⌊c / (b : ℝ)⌋ : ℝ) + 1 := Int.lt_floor_add_one (c / (b : ℝ))
    have hk_ge_r : (⌊c / (b : ℝ)⌋ : ℝ) - (a : ℝ) + 1 ≤ (k : ℝ) := by
      exact_mod_cast (by omega : ⌊c / (b : ℝ)⌋ - (a : ℤ) + 1 ≤ k)
    linarith
  set X : ℝ := (c - (b : ℝ) * (k : ℝ)) / (a : ℝ)
  have hX_lo : 0 ≤ X := by
    have hbk : (b : ℝ) * (k : ℝ) ≤ c := by
      have h1 := (le_div_iff₀ hb_pos).mp hk_le_div
      linarith
    exact div_nonneg (by linarith) ha_pos.le
  have hX_hi : X < (b : ℝ) := by
    have hbk : c - (a : ℝ) * (b : ℝ) < (b : ℝ) * (k : ℝ) := by
      have h1 : c - (a : ℝ) * (b : ℝ) = (c / (b : ℝ) - (a : ℝ)) * (b : ℝ) := by
        field_simp [hb_pos.ne']
      nlinarith [mul_lt_mul_of_pos_right hk_gt_div hb_pos]
    exact (div_lt_iff₀ ha_pos).mpr (by linarith)
  have hY : pseudologY a b c X = k := by
    rw [pseudologY_def]
    have hXa : (a : ℝ) * X = c - (b : ℝ) * (k : ℝ) := by
      dsimp only [X]
      field_simp [ha_pos.ne']
    field_simp [hb_pos.ne']
    linarith
  refine ⟨X, ⟨hX_lo, hX_hi⟩, ⟨k, hY⟩, ?_⟩
  rw [auxZOfX_int_Y ha hb c X hY, hmod]

/-- When $\gcd(a, b) = 1$ and $a, b > 0$, the diagonal candidate set $D$ equals
$\{\zeta_{r, a + b}(c) : 0 \le r < a + b\}$. -/
theorem candD_eq_image_zeta {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hcop : Nat.Coprime a b) (c : ℝ) :
    candD a b c = (fun r ↦ zeta r (a + b) c) '' {r | r < a + b} := by
  apply Set.Subset.antisymm (candD_subset_image_zeta ha hb c)
  rintro _ ⟨r, hr, rfl⟩
  have hγ : 0 < a + b := add_pos ha hb
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hγ_pos : (0 : ℝ) < (a : ℝ) + (b : ℝ) := by positivity
  have hcop_γ : Nat.Coprime a (a + b) := Nat.coprime_self_add_right.mpr hcop
  set w₀ : ℤ := ⌈-c / (b : ℝ)⌉
  obtain ⟨w, hw_lo, hw_hi, hmod⟩ := exists_mem_Ico_emod_eq hγ hcop_γ ⌊c⌋ w₀ hr
  have hw_ge_div : -c / (b : ℝ) ≤ (w : ℝ) :=
    le_trans (Int.le_ceil (-c / (b : ℝ))) (by exact_mod_cast hw_lo)
  have hw_lt_div : (w : ℝ) < -c / (b : ℝ) + ((a : ℝ) + (b : ℝ)) := by
    have hceil : (w₀ : ℝ) < -c / (b : ℝ) + 1 := Int.ceil_lt_add_one (-c / (b : ℝ))
    have hw_le : (w : ℝ) + 1 ≤ (w₀ : ℝ) + ((a : ℝ) + (b : ℝ)) := by
      exact_mod_cast (by omega : w + 1 ≤ w₀ + (a + b : ℕ))
    linarith
  set X : ℝ := ((b : ℝ) * (w : ℝ) + c) / ((a : ℝ) + (b : ℝ))
  have hX_lo : 0 ≤ X := by
    have hbw : -c ≤ (b : ℝ) * (w : ℝ) := by
      have h1 := (div_le_iff₀ hb_pos).mp hw_ge_div
      linarith
    exact div_nonneg (by linarith) hγ_pos.le
  have hX_hi : X < (b : ℝ) := by
    have hbw : (b : ℝ) * (w : ℝ) + c < (b : ℝ) * ((a : ℝ) + (b : ℝ)) := by
      have h1 : (-c / (b : ℝ) + ((a : ℝ) + (b : ℝ))) * (b : ℝ) =
          -c + (b : ℝ) * ((a : ℝ) + (b : ℝ)) := by
        field_simp [hb_pos.ne']
      nlinarith [mul_lt_mul_of_pos_right hw_lt_div hb_pos]
    exact (div_lt_iff₀ hγ_pos).mpr (by linarith)
  have hW : X - pseudologY a b c X = w := by
    rw [pseudologY_def]
    have hXγ : ((a : ℝ) + (b : ℝ)) * X = (b : ℝ) * (w : ℝ) + c := by
      dsimp only [X]
      field_simp [hγ_pos.ne']
    field_simp [hb_pos.ne']
    linarith
  refine ⟨X, ⟨hX_lo, hX_hi⟩, ⟨w, hW⟩, ?_⟩
  have hmod' : ((⌊c⌋ - (a : ℤ) * w).emod (a + b)).toNat = r := by
    simpa [Nat.cast_add] using hmod
  rw [auxZOfX_int_diag ha hb c X hW, hmod']

end

end Papers.arxiv_2307_15600
