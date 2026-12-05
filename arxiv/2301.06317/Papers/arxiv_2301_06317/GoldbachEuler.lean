module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Necdet Batir, Junesang Choi, "Four types of
   variant Euler harmonic sums", arXiv:2301.06317, https://arxiv.org/abs/2301.06317. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Diophantine.PerfectPowers
public import Papers.arxiv_2301_06317.ExamplesZeta
import PaperLib.NumberTheory.Harmonic.OddHarmonic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Goldbach–Euler Theorem (`\eqref{GB-Th}`) and Zeta Equivalence

Formalizes the Goldbach–Euler theorem (`\eqref{GB-Th}`) and its Shallit–Zikan reduction to
`\eqref{ER-ex3-eq5}` from Section 4 of Batir and Choi, *Four types of variant Euler harmonic sums*
(`arXiv:2301.06317v1`) inside `namespace Papers.arxiv_2301_06317`.

## Main declarations

* `Papers.arxiv_2301_06317.perfectPowers`: the set $E = \{n^k \mid n, k \ge 2\}$ of integer
  perfect powers, built on `PaperLib`'s `_root_.perfectPowers ℕ`.
* `Papers.arxiv_2301_06317.primitiveBases`: integers $m \ge 2$ that are not perfect powers.
* `Papers.arxiv_2301_06317.powEquivGeTwo`: unique representation bijection
  `↥primitiveBases × ℕ ≃ {a : ℕ // 2 ≤ a}` via `(m, j) ↦ m ^ (j + 1)`.
* `Papers.arxiv_2301_06317.powEquivPerfectPowers`: unique representation bijection
  `↥primitiveBases × ℕ ≃ ↥perfectPowers` via `(m, j) ↦ m ^ (j + 2)`.
* `Papers.arxiv_2301_06317.hasSum_goldbach_euler_real`,
  `Papers.arxiv_2301_06317.hasSum_goldbach_euler`,
  `Papers.arxiv_2301_06317.tsum_goldbach_euler`,
  `Papers.arxiv_2301_06317.tsum_goldbach_euler_indicator`: Goldbach's theorem
  `\eqref{GB-Th}`, $\sum_{\eta \in E} (\eta - 1)^{-1} = 1$.
* `Papers.arxiv_2301_06317.tsum_goldbach_euler_eq_tsum_zeta_sub_one`: equivalence between
  `\eqref{GB-Th}` and `\eqref{ER-ex3-eq5}`,
  $\sum_{\eta \in E} (\eta - 1)^{-1} = \sum_{j = 2}^\infty (\zeta(j) - 1)$.

## Source correspondence

* `main.tex` (`arXiv:2301.06317v1`):
  - Section 4 (`\label{PR}`, L1246–1253): `\eqref{GB-Th}` and Shallit–Zikan equivalence with
    `\eqref{ER-ex3-eq5}`.

## Formalization notes

None for `\eqref{GB-Th}` or `\eqref{ER-ex3-eq5}`.
-/

public section

namespace Papers.arxiv_2301_06317

noncomputable section

open Complex Filter Set Topology
open scoped Nat BigOperators

/-- The set $E := \{n^k \mid n, k \in \mathbb{Z}_{\ge 2}\}$ of integer perfect powers
(`\eqref{GB-Th}`), defined via the canonical `PaperLib` `perfectPowers ℕ` intersected with
`Set.Ici 2` (since $0 = 0^2$ and $1 = 1^2$ belong to `_root_.perfectPowers ℕ` but are excluded
from $E$). -/
def perfectPowers : Set ℕ :=
  _root_.perfectPowers ℕ ∩ Set.Ici 2

/-- Integers $m \ge 2$ that are not perfect powers (primitive bases for unique power
representation). -/
def primitiveBases : Set ℕ :=
  {m : ℕ | 2 ≤ m ∧ m ∉ perfectPowers}

theorem mem_perfectPowers_iff {a : ℕ} :
    a ∈ perfectPowers ↔ ∃ n k : ℕ, 2 ≤ n ∧ 2 ≤ k ∧ a = n ^ k := by
  simp only [perfectPowers, Set.mem_inter_iff, _root_.mem_perfectPowers_iff,
    _root_.isPerfectPower_iff, Set.mem_Ici]
  constructor
  · rintro ⟨⟨n, k, hk, rfl⟩, ha⟩
    refine ⟨n, k, ?_, hk, rfl⟩
    by_contra hlt
    have hcases : n = 0 ∨ n = 1 := by omega
    rcases hcases with rfl | rfl
    · rw [Nat.zero_pow (by omega)] at ha
      omega
    · rw [one_pow] at ha
      omega
  · rintro ⟨n, k, hn, hk, rfl⟩
    refine ⟨⟨n, k, hk, rfl⟩, ?_⟩
    calc 2 ≤ 2 ^ 2 := by norm_num
      _ ≤ n ^ 2 := Nat.pow_le_pow_left hn 2
      _ ≤ n ^ k := Nat.pow_le_pow_right (by omega) hk

theorem mem_primitiveBases_iff {m : ℕ} :
    m ∈ primitiveBases ↔ 2 ≤ m ∧ m ∉ perfectPowers :=
  Iff.rfl

theorem two_le_of_mem_perfectPowers {a : ℕ} (ha : a ∈ perfectPowers) : 2 ≤ a :=
  ha.2

private def expGcd (a : ℕ) : ℕ :=
  a.factorization.support.gcd a.factorization

private def primPart (a : ℕ) : ℕ :=
  a.factorization.prod fun p e ↦ p ^ (e / expGcd a)

private theorem expGcd_pos {a : ℕ} (ha : 2 ≤ a) : 1 ≤ expGcd a := by
  have ha1 : a ≠ 1 := by omega
  have ha0 : a ≠ 0 := by omega
  have hp : a.minFac ∈ a.factorization.support := by
    rw [Nat.support_factorization, Nat.mem_primeFactors]
    exact ⟨Nat.minFac_prime ha1, Nat.minFac_dvd a, ha0⟩
  have hne : a.factorization a.minFac ≠ 0 := Finsupp.mem_support_iff.mp hp
  have hdvd : expGcd a ∣ a.factorization a.minFac := Finset.gcd_dvd hp
  by_contra hlt
  have h0 : expGcd a = 0 := by omega
  rw [h0, zero_dvd_iff] at hdvd
  exact hne hdvd

private theorem primPart_pow_expGcd {a : ℕ} (ha : 2 ≤ a) : primPart a ^ expGcd a = a := by
  have hprod : primPart a ^ expGcd a =
      ∏ p ∈ a.factorization.support, p ^ a.factorization p := by
    dsimp [primPart, Finsupp.prod]
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hp_supp : p ∈ a.factorization.support := by simpa [Nat.support_factorization] using hp
    have hdvd : expGcd a ∣ a.factorization p := Finset.gcd_dvd hp_supp
    rw [← pow_mul, Nat.div_mul_cancel hdvd]
  rw [hprod]
  exact Nat.prod_factorization_pow_eq_self (by omega)

private theorem two_le_primPart {a : ℕ} (ha : 2 ≤ a) : 2 ≤ primPart a := by
  by_contra hlt
  have hcases : primPart a = 0 ∨ primPart a = 1 := by omega
  rcases hcases with h0 | h1
  · have hpow := primPart_pow_expGcd ha
    rw [h0, Nat.zero_pow (expGcd_pos ha)] at hpow
    omega
  · have hpow := primPart_pow_expGcd ha
    rw [h1, one_pow] at hpow
    omega

private theorem primPart_not_mem_perfectPowers {a : ℕ} (ha : 2 ≤ a) :
    primPart a ∉ perfectPowers := by
  intro h
  obtain ⟨n, k, hn, hk, heq⟩ := mem_perfectPowers_iff.mp h
  have ha_pow : a = n ^ (k * expGcd a) := by
    calc a = primPart a ^ expGcd a := (primPart_pow_expGcd ha).symm
      _ = (n ^ k) ^ expGcd a := by rw [heq]
      _ = n ^ (k * expGcd a) := by rw [← pow_mul]
  have hdvd : k * expGcd a ∣ expGcd a := by
    dsimp [expGcd]
    refine Finset.dvd_gcd fun p _ ↦ ?_
    have hfac : a.factorization p = (k * expGcd a) * n.factorization p := by
      conv_lhs => rw [ha_pow]
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    rw [hfac]
    exact dvd_mul_right _ _
  have hle : k * expGcd a ≤ expGcd a := Nat.le_of_dvd (expGcd_pos ha) hdvd
  have hg : 1 ≤ expGcd a := expGcd_pos ha
  nlinarith

private theorem expGcd_pow_of_primitive {m e : ℕ} (hm : m ∈ primitiveBases) (he : 1 ≤ e) :
    expGcd (m ^ e) = e := by
  have hm2 : 2 ≤ m := hm.1
  have ha : 2 ≤ m ^ e := by
    calc 2 ≤ m ^ 1 := by simpa using hm2
      _ ≤ m ^ e := Nat.pow_le_pow_right (by omega) he
  have hdvd : e ∣ expGcd (m ^ e) := by
    dsimp [expGcd]
    refine Finset.dvd_gcd fun p _ ↦ ?_
    rw [Nat.factorization_pow]
    exact dvd_mul_right _ _
  obtain ⟨k, hk_mul⟩ := hdvd
  have hk_ne : k ≠ 0 := by
    intro hk0
    rw [hk0, mul_zero] at hk_mul
    have hg := expGcd_pos ha
    omega
  have hpow : (primPart (m ^ e) ^ k) ^ e = m ^ e := by
    rw [← pow_mul, mul_comm, ← hk_mul, primPart_pow_expGcd ha]
  have hmeq : m = primPart (m ^ e) ^ k :=
    (Nat.pow_left_injective (by omega : e ≠ 0) hpow).symm
  have hk1 : k = 1 := by
    by_contra hne
    have hk2 : 2 ≤ k := by omega
    exact hm.2 (mem_perfectPowers_iff.mpr ⟨primPart (m ^ e), k, two_le_primPart ha, hk2, hmeq⟩)
  rw [hk_mul, hk1, mul_one]

private theorem primPart_pow_of_primitive {m e : ℕ} (hm : m ∈ primitiveBases) (he : 1 ≤ e) :
    primPart (m ^ e) = m := by
  have hm2 : 2 ≤ m := hm.1
  have ha : 2 ≤ m ^ e := by
    calc 2 ≤ m ^ 1 := by simpa using hm2
      _ ≤ m ^ e := Nat.pow_le_pow_right (by omega) he
  have hpow : primPart (m ^ e) ^ e = m ^ e := by
    conv_lhs => arg 2; rw [← expGcd_pow_of_primitive hm he]
    exact primPart_pow_expGcd ha
  exact Nat.pow_left_injective (by omega : e ≠ 0) hpow

private theorem two_le_expGcd_of_perfectPowers {a : ℕ} (ha : a ∈ perfectPowers) :
    2 ≤ expGcd a := by
  have ha2 := two_le_of_mem_perfectPowers ha
  obtain ⟨n, k, _, hk, rfl⟩ := mem_perfectPowers_iff.mp ha
  have hdvd : k ∣ expGcd (n ^ k) := by
    dsimp [expGcd]
    refine Finset.dvd_gcd fun p _ ↦ ?_
    rw [Nat.factorization_pow]
    exact dvd_mul_right _ _
  exact hk.trans (Nat.le_of_dvd (expGcd_pos ha2) hdvd)

/-- Unique representation of every integer $a \ge 2$ as $m^{j + 1}$ with
$m \in \text{primitiveBases}$ and $j \ge 0$. -/
def powEquivGeTwo : (↥primitiveBases × ℕ) ≃ {a : ℕ // 2 ≤ a} where
  toFun p := ⟨(p.1 : ℕ) ^ (p.2 + 1), by
    have hp2 : 2 ≤ (p.1 : ℕ) := p.1.2.1
    calc 2 ≤ (p.1 : ℕ) ^ 1 := by simpa using hp2
      _ ≤ (p.1 : ℕ) ^ (p.2 + 1) := Nat.pow_le_pow_right (by omega) (by omega)⟩
  invFun a := (⟨primPart a.1, two_le_primPart a.2, primPart_not_mem_perfectPowers a.2⟩,
    expGcd a.1 - 1)
  left_inv p := by
    refine Prod.ext (Subtype.ext ?_) ?_
    · exact primPart_pow_of_primitive p.1.2 (by omega)
    · dsimp
      rw [expGcd_pow_of_primitive p.1.2 (by omega)]
      omega
  right_inv a := by
    ext
    dsimp
    rw [Nat.sub_add_cancel (expGcd_pos a.2)]
    exact primPart_pow_expGcd a.2

/-- Unique representation of every perfect power $\eta \in E$ as $m^{j + 2}$ with
$m \in \text{primitiveBases}$ and $j \ge 0$. -/
def powEquivPerfectPowers : (↥primitiveBases × ℕ) ≃ ↥perfectPowers where
  toFun p := ⟨(p.1 : ℕ) ^ (p.2 + 2),
    mem_perfectPowers_iff.mpr ⟨p.1, p.2 + 2, p.1.2.1, by omega, rfl⟩⟩
  invFun a :=
    (⟨primPart a.1, two_le_primPart (two_le_of_mem_perfectPowers a.2),
      primPart_not_mem_perfectPowers (two_le_of_mem_perfectPowers a.2)⟩,
      expGcd a.1 - 2)
  left_inv p := by
    refine Prod.ext (Subtype.ext ?_) ?_
    · exact primPart_pow_of_primitive p.1.2 (by omega)
    · dsimp
      rw [expGcd_pow_of_primitive p.1.2 (by omega)]
      omega
  right_inv a := by
    ext
    dsimp
    rw [Nat.sub_add_cancel (two_le_expGcd_of_perfectPowers a.2)]
    exact primPart_pow_expGcd (two_le_of_mem_perfectPowers a.2)

private def geTwoEquivNat : {a : ℕ // 2 ≤ a} ≃ ℕ where
  toFun a := a.1 - 2
  invFun n := ⟨n + 2, by omega⟩
  left_inv a := by ext; dsimp; omega
  right_inv n := by dsimp; omega

private theorem hasSum_geTwo_inv_pow (a : {a : ℕ // 2 ≤ a}) :
    HasSum (fun j : ℕ ↦ (((a : ℕ) : ℝ) ^ (j + 2))⁻¹) (1 / (((a : ℕ) : ℝ) * ((a : ℕ) - 1))) := by
  have ha2 : (2 : ℝ) ≤ (a : ℕ) := by exact_mod_cast a.2
  have ha0 : ((a : ℕ) : ℝ) ≠ 0 := by linarith
  have ha1 : ((a : ℕ) : ℝ) - 1 ≠ 0 := by linarith
  have hinv_nonneg : 0 ≤ (((a : ℕ) : ℝ))⁻¹ := by positivity
  have hinv_lt : (((a : ℕ) : ℝ))⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hgeom := (hasSum_geometric_of_lt_one hinv_nonneg hinv_lt).mul_left
    ((((a : ℕ) : ℝ) ^ 2)⁻¹)
  have hrhs : (((a : ℕ) : ℝ) ^ 2)⁻¹ * (1 - (((a : ℕ) : ℝ))⁻¹)⁻¹ =
      1 / (((a : ℕ) : ℝ) * ((a : ℕ) - 1)) := by
    field_simp [ha0, ha1]
  rw [hrhs] at hgeom
  refine hgeom.congr_fun fun j ↦ ?_
  rw [pow_add, mul_inv, inv_pow, mul_comm]

private theorem hasSum_geTwo_row_sum :
    HasSum (fun a : {a : ℕ // 2 ≤ a} ↦ ∑' j : ℕ, (((a : ℕ) : ℝ) ^ (j + 2))⁻¹) 1 := by
  have htel := Harmonic.hasSum_one_div_nat_add_one_mul_add (m := 1) le_rfl
  rw [Harmonic.genHarmonic_one_left, Nat.cast_one, div_one] at htel
  have hnat : HasSum (fun n : ℕ ↦
      ∑' j : ℕ, ((((geTwoEquivNat.symm n : {a : ℕ // 2 ≤ a}) : ℕ) : ℝ) ^ (j + 2))⁻¹) 1 := by
    refine htel.congr_fun fun n ↦ ?_
    have hrow := (hasSum_geTwo_inv_pow (geTwoEquivNat.symm n)).tsum_eq
    rw [hrow]
    dsimp [geTwoEquivNat]
    push_cast
    ring
  exact (geTwoEquivNat.symm.hasSum_iff).mp hnat

private theorem summable_geTwo_double :
    Summable (fun x : {a : ℕ // 2 ≤ a} × ℕ ↦ (((x.1 : ℕ) : ℝ) ^ (x.2 + 2))⁻¹) := by
  refine (summable_prod_of_nonneg (fun _ ↦ by positivity)).mpr ⟨fun a ↦ ?_, ?_⟩
  · exact (hasSum_geTwo_inv_pow a).summable
  · exact hasSum_geTwo_row_sum.summable

private theorem hasSum_geTwo_double :
    HasSum (fun x : {a : ℕ // 2 ≤ a} × ℕ ↦ (((x.1 : ℕ) : ℝ) ^ (x.2 + 2))⁻¹) 1 := by
  have hs := summable_geTwo_double
  have hprod : HasSum (fun a : {a : ℕ // 2 ≤ a} ↦ ∑' j : ℕ, (((a : ℕ) : ℝ) ^ (j + 2))⁻¹)
      (∑' x : {a : ℕ // 2 ≤ a} × ℕ, (((x.1 : ℕ) : ℝ) ^ (x.2 + 2))⁻¹) := by
    rw [hs.tsum_prod]
    exact hs.prod.hasSum
  have htsum : (∑' x : {a : ℕ // 2 ≤ a} × ℕ, (((x.1 : ℕ) : ℝ) ^ (x.2 + 2))⁻¹) = 1 :=
    hprod.unique hasSum_geTwo_row_sum
  rw [← htsum]
  exact hs.hasSum

private def triplePowerEquiv : (↥primitiveBases × ℕ) × ℕ ≃ {a : ℕ // 2 ≤ a} × ℕ where
  toFun x := (powEquivGeTwo (x.1.1, x.2), x.1.2)
  invFun y := (((powEquivGeTwo.symm y.1).1, y.2), (powEquivGeTwo.symm y.1).2)
  left_inv x := by
    rcases x with ⟨⟨m, j⟩, r⟩
    dsimp only
    rw [powEquivGeTwo.symm_apply_apply]
  right_inv y := by
    rcases y with ⟨a, j⟩
    dsimp only
    rw [powEquivGeTwo.apply_symm_apply]

private theorem hasSum_primitiveBase_geom (m : ↥primitiveBases) (j : ℕ) :
    HasSum (fun r : ℕ ↦ ((((m : ℕ) : ℝ) ^ (r + 1)) ^ (j + 2))⁻¹)
      ((((m : ℕ) : ℝ) ^ (j + 2) - 1)⁻¹) := by
  have hm2 : (2 : ℝ) ≤ (m : ℕ) := by exact_mod_cast m.2.1
  have hm1 : (1 : ℝ) < (m : ℕ) := by linarith
  have hpow_gt : (1 : ℝ) < ((m : ℕ) : ℝ) ^ (j + 2) := one_lt_pow₀ hm1 (by omega)
  have hq_nonneg : 0 ≤ (((m : ℕ) : ℝ) ^ (j + 2))⁻¹ := by positivity
  have hq_lt : (((m : ℕ) : ℝ) ^ (j + 2))⁻¹ < 1 := inv_lt_one_of_one_lt₀ hpow_gt
  have hgeom := (hasSum_geometric_of_lt_one hq_nonneg hq_lt).mul_left
    ((((m : ℕ) : ℝ) ^ (j + 2))⁻¹)
  have hpow_ne : ((m : ℕ) : ℝ) ^ (j + 2) ≠ 0 := by linarith
  have hsub_ne : ((m : ℕ) : ℝ) ^ (j + 2) - 1 ≠ 0 := by linarith
  have hrhs : (((m : ℕ) : ℝ) ^ (j + 2))⁻¹ * (1 - (((m : ℕ) : ℝ) ^ (j + 2))⁻¹)⁻¹ =
      (((m : ℕ) : ℝ) ^ (j + 2) - 1)⁻¹ := by
    field_simp [hpow_ne, hsub_ne]
  rw [hrhs] at hgeom
  refine hgeom.congr_fun fun r ↦ ?_
  rw [← pow_mul, mul_comm (r + 1) (j + 2), pow_mul, pow_succ', inv_pow, mul_inv]

/-- **Goldbach–Euler theorem** (real `HasSum` form):
$\sum_{\eta \in E} (\eta - 1)^{-1} = 1$, where $E = \{n^k \mid n, k \ge 2\}$. -/
theorem hasSum_goldbach_euler_real :
    HasSum (fun η : ↥perfectPowers ↦ (((η : ℕ) : ℝ) - 1)⁻¹) 1 := by
  have htriple : HasSum
      (fun x : (↥primitiveBases × ℕ) × ℕ ↦ ((((x.1.1 : ℕ) : ℝ) ^ (x.2 + 1)) ^ (x.1.2 + 2))⁻¹)
      1 := by
    have h := (triplePowerEquiv.hasSum_iff).mpr hasSum_geTwo_double
    refine h.congr_fun fun x ↦ ?_
    simp [triplePowerEquiv, powEquivGeTwo]
  have hsum_mj : HasSum
      (fun p : ↥primitiveBases × ℕ ↦ (((p.1 : ℕ) : ℝ) ^ (p.2 + 2) - 1)⁻¹) 1 := by
    have htsum : (∑' x : (↥primitiveBases × ℕ) × ℕ,
        ((((x.1.1 : ℕ) : ℝ) ^ (x.2 + 1)) ^ (x.1.2 + 2))⁻¹) = 1 := htriple.tsum_eq
    have hprod : HasSum
        (fun p : ↥primitiveBases × ℕ ↦
          ∑' r : ℕ, ((((p.1 : ℕ) : ℝ) ^ (r + 1)) ^ (p.2 + 2))⁻¹) 1 := by
      rw [← htsum, htriple.summable.tsum_prod]
      exact htriple.summable.prod.hasSum
    refine hprod.congr_fun fun p ↦ ?_
    exact (hasSum_primitiveBase_geom p.1 p.2).tsum_eq.symm
  have hcomp : HasSum
      ((fun η : ↥perfectPowers ↦ (((η : ℕ) : ℝ) - 1)⁻¹) ∘ powEquivPerfectPowers) 1 := by
    refine hsum_mj.congr_fun fun p ↦ ?_
    simp [powEquivPerfectPowers]
  exact (powEquivPerfectPowers.hasSum_iff).mp hcomp

/-- **Goldbach–Euler theorem** (complex `HasSum` form):
$\sum_{\eta \in E} (\eta - 1)^{-1} = 1$. -/
theorem hasSum_goldbach_euler :
    HasSum (fun η : ↥perfectPowers ↦ (((η : ℕ) : ℂ) - 1)⁻¹) 1 := by
  have hc := Complex.ofRealCLM.hasSum hasSum_goldbach_euler_real
  simp only [Complex.ofRealCLM_apply, Complex.ofReal_one] at hc
  refine hc.congr_fun fun η ↦ ?_
  push_cast
  rfl

/-- **Goldbach–Euler theorem** (complex `tsum` form). -/
theorem tsum_goldbach_euler :
    (∑' η : ↥perfectPowers, (((η : ℕ) : ℂ) - 1)⁻¹) = 1 :=
  hasSum_goldbach_euler.tsum_eq

/-- **Goldbach–Euler theorem** (indicator `tsum` over `ℕ`). -/
theorem tsum_goldbach_euler_indicator :
    (∑' η : ℕ, perfectPowers.indicator (fun η : ℕ ↦ (((η : ℕ) : ℂ) - 1)⁻¹) η) = 1 := by
  rw [← tsum_subtype perfectPowers fun η : ℕ ↦ (((η : ℕ) : ℂ) - 1)⁻¹]
  exact tsum_goldbach_euler

/-- **Shallit–Zikan equivalence**:
$\sum_{\eta \in E} (\eta - 1)^{-1} = \sum_{j = 2}^\infty (\zeta(j) - 1) = 1$. -/
theorem tsum_goldbach_euler_eq_tsum_zeta_sub_one :
    (∑' η : ↥perfectPowers, (((η : ℕ) : ℂ) - 1)⁻¹) =
      ∑' j : ℕ, (riemannZeta ((j + 2 : ℕ) : ℂ) - 1) :=
  tsum_goldbach_euler.trans tsum_zeta_sub_one_eq_one.symm

end

end Papers.arxiv_2301_06317
