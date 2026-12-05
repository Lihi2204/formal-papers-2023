module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ying Feng, David P. Woodruff, "Improved
   Algorithms for White-Box Adversarial Streams", arXiv:2307.03529,
   https://arxiv.org/abs/2307.03529. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import Papers.arxiv_2307_03529.SISHardnessVecMat

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryLog
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Log
import CslibFrontier.Probability.PMF.Bind
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# White-Box Streaming SIS Reduction Harness

This module provides the shared white-box streaming SIS collision-avoidance reduction used by
Sections 3 and 4 of Ying Feng and David P. Woodruff, *"Improved Algorithms for White-Box
Adversarial Streams"* (`arXiv:2307.03529`):

- `uniform_matrix_restrict_cols`: restricting a uniformly random `r × M` matrix over `ZMod q` to
  its first `n ≤ M` columns preserves the exact uniform distribution.
- `vecSISParams`, `vecSketchRows`, `sisVecUpdate`, `sisVecUpdate_foldl_eq`: SIS sketch primitives.
- `exists_poly_inv_of_rpow_div_log`: polynomial inverse bound `n ≤ C * (r(n) + 1)^E` for any
  `k(n) ≥ a * n^c / log n`.
- `whiteBox_no_kSparse_collision`: master white-box `k`-sparse SIS collision-avoidance reduction
  from `Assumption2_3` and `lem_vec` (Lemma 2.4) via `sampleDyadicIndex` and zero-padding.
-/

open Filter Topology
open scoped NNReal BigOperators
open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

namespace Papers.arxiv_2307_03529

public section

/-! ### Part 1: Shared SIS Streaming Harness and Column-Restriction Uniformity -/

section Harness

/-- Encode a turnstile update `(idx, delta)` as `(idx.val, delta)`. -/
@[expose] def encodeTurnstileUpdate {n : ℕ} (u : TurnstileUpdate n) : ℕ × ℤ :=
  (u.idx.val, u.delta)

theorem encodeTurnstileUpdate_apply {n : ℕ} (u : TurnstileUpdate n) :
    encodeTurnstileUpdate u = (u.idx.val, u.delta) := rfl

/-- Encoding of the vector-streaming SIS oracle `(n, A)` with `A ∈ ℤ_{q n}^{r n × n}`. -/
@[expose] def encStreamSISOracle (r q : ℕ → ℕ) [∀ n, NeZero (q n)] :
    (Σ n : ℕ, Matrix (Fin (r n)) (Fin n) (ZMod (q n))) ↪ List Bool where
  toFun p := encPair encUnary encBits (p.1, SIS.encodeMatrix p.2)
  inj' p₁ p₂ h := by
    have hpair := (encPair encUnary encBits).injective h
    have hn : p₁.1 = p₂.1 := congrArg Prod.fst hpair
    cases p₁ with
    | mk n₁ A₁ =>
      cases p₂ with
      | mk n₂ A₂ =>
        dsimp only at hn
        subst hn
        have hmat : SIS.encodeMatrix A₁ = SIS.encodeMatrix A₂ := congrArg Prod.snd hpair
        have hA : A₁ = A₂ := SIS.encodeMatrix_injective hmat
        subst hA
        rfl

/-- Number of SIS sketch rows `r(n) = (k(n) + 1) * ⌈log₂(n + 2)⌉² ∈ ω(k(n)) · log n ∩ Õ(k(n))`. -/
@[expose] def vecSketchRows (k : ℕ → ℕ) (n : ℕ) : ℕ :=
  (k n + 1) * (Nat.clog 2 (n + 2)) ^ 2

theorem vecSketchRows_eq_mul_sq (k : ℕ → ℕ) (n : ℕ) :
    vecSketchRows k n = (k n + 1) * (Nat.clog 2 (n + 2)) ^ 2 := rfl

/-- SIS parameter family indexed by row count `κ`, with `m(κ) = B(κ)`,
`β(κ) = 2 (B(κ) + 1)(β_cap(κ) + 1)`, and `q(κ) = (κ + 1) β(κ) + 1`. -/
@[expose] def vecSISParams (B β_cap : ℕ → ℕ) : SISParams where
  n κ := κ
  m κ := B κ
  β κ := 2 * (B κ + 1) * (β_cap κ + 1)
  q κ := (κ + 1) * (2 * (B κ + 1) * (β_cap κ + 1)) + 1
  hq _ := ⟨Nat.succ_ne_zero _⟩

theorem isPolySISParams_vecSISParams {B β_cap : ℕ → ℕ}
    (hB : PolynomiallyBounded B) (hβ : PolynomiallyBounded β_cap) :
    IsPolySISParams (vecSISParams B β_cap) where
  n_eq _ := rfl
  m_poly := hB
  β_poly := ((PolynomiallyBounded.const 2).mul (hB.add (.const 1))).mul (hβ.add (.const 1))
  q_poly :=
    ((PolynomiallyBounded.id.add (.const 1)).mul
      (((PolynomiallyBounded.const 2).mul (hB.add (.const 1))).mul (hβ.add (.const 1)))).add
      (.const 1)
  q_ge κ := by
    dsimp only [vecSISParams]
    nlinarith

theorem vecSISParams_norm_le (B β_cap : ℕ → ℕ) (κ : ℕ) :
    4 * (vecSISParams B β_cap).m κ * (β_cap κ) ^ 2 ≤ ((vecSISParams B β_cap).β κ) ^ 2 := by
  dsimp only [vecSISParams]
  have h1 : B κ ≤ (B κ + 1) ^ 2 := by nlinarith
  have h2 : (β_cap κ) ^ 2 ≤ (β_cap κ + 1) ^ 2 := Nat.pow_le_pow_left (Nat.le_succ _) 2
  calc 4 * B κ * (β_cap κ) ^ 2
      ≤ 4 * (B κ + 1) ^ 2 * (β_cap κ + 1) ^ 2 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 4 h1) h2
    _ = (2 * (B κ + 1) * (β_cap κ + 1)) ^ 2 := by ring

theorem two_mul_lt_vecSISParams_q (B β_cap : ℕ → ℕ) (κ : ℕ) :
    2 * β_cap κ < (vecSISParams B β_cap).q κ := by
  dsimp only [vecSISParams]
  have h1 : 1 ≤ κ + 1 := Nat.succ_pos κ
  have h2 : 1 ≤ B κ + 1 := Nat.succ_pos (B κ)
  have h3 : 2 * (β_cap κ + 1) ≤ 2 * (B κ + 1) * (β_cap κ + 1) := by nlinarith
  have h4 : 2 * (B κ + 1) * (β_cap κ + 1) ≤ (κ + 1) * (2 * (B κ + 1) * (β_cap κ + 1)) :=
    Nat.le_mul_of_pos_left _ h1
  omega

/-- Elementary helper: `PolynomiallyBounded` transfers downward along pointwise `≤`. -/
theorem polynomiallyBounded_of_le {f g : ℕ → ℕ} (hg : PolynomiallyBounded g) (h : ∀ n, f n ≤ g n) :
    PolynomiallyBounded f := by
  obtain ⟨C, d, hC⟩ := polynomiallyBounded_iff_le.mp hg
  exact polynomiallyBounded_iff_le.mpr ⟨C, d, fun n ↦ (h n).trans (hC n)⟩

/-- Elementary bound `Nat.clog 2 (n + 2) ≤ 2 * (Nat.log2 n + 1)` for all `n`. -/
theorem clog_two_add_two_le (n : ℕ) : Nat.clog 2 (n + 2) ≤ 2 * (Nat.log2 n + 1) := by
  rw [Nat.clog_le_iff_le_pow one_lt_two]
  by_cases hn : n = 0
  · subst hn; decide
  · have hlt : n < 2 ^ (Nat.log2 n + 1) := (Nat.log2_lt hn).mp (Nat.lt_succ_self _)
    have hpow2 : 2 ≤ 2 ^ (Nat.log2 n + 1) := by
      calc 2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ (Nat.log2 n + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.succ_pos _)
    have hadd : n + 2 ≤ 2 ^ (Nat.log2 n + 1) + 2 ^ (Nat.log2 n + 1) := by omega
    calc n + 2 ≤ 2 * 2 ^ (Nat.log2 n + 1) := by omega
      _ = 2 ^ (Nat.log2 n + 2) := by ring
      _ ≤ 2 ^ (2 * (Nat.log2 n + 1)) := Nat.pow_le_pow_right (by norm_num) (by omega)

/-- Elementary logarithmic bound on a polynomially bounded function:
`Nat.clog 2 (g n) ≤ C * (Nat.log2 n + 1)`. -/
theorem exists_clog_le_mul_log2 {g : ℕ → ℕ} (hg : PolynomiallyBounded g) :
    ∃ C : ℕ, ∀ n, Nat.clog 2 (g n) ≤ C * (Nat.log2 n + 1) := by
  obtain ⟨K, d, hK⟩ := polynomiallyBounded_iff_le.mp hg
  refine ⟨Nat.clog 2 (K + 1) + 2 * d + 2, fun n ↦ ?_⟩
  rw [Nat.clog_le_iff_le_pow one_lt_two]
  have h1 : g n ≤ (K + 1) * (n + 2) ^ d :=
    (hK n).trans (Nat.mul_le_mul (Nat.le_succ K) (Nat.pow_le_pow_left (Nat.le_succ _) d))
  have hK2 : K + 1 ≤ 2 ^ Nat.clog 2 (K + 1) := Nat.le_pow_clog one_lt_two (K + 1)
  have hn2 : n + 2 ≤ 2 ^ (2 * (Nat.log2 n + 1)) :=
    (Nat.le_pow_clog one_lt_two (n + 2)).trans
      (Nat.pow_le_pow_right (by norm_num) (clog_two_add_two_le n))
  have hpow : (n + 2) ^ d ≤ 2 ^ (2 * d * (Nat.log2 n + 1)) := by
    calc (n + 2) ^ d ≤ (2 ^ (2 * (Nat.log2 n + 1))) ^ d := Nat.pow_le_pow_left hn2 d
      _ = 2 ^ (2 * d * (Nat.log2 n + 1)) := by rw [← pow_mul]; congr 1; ring
  calc g n ≤ 2 ^ Nat.clog 2 (K + 1) * 2 ^ (2 * d * (Nat.log2 n + 1)) :=
        h1.trans (Nat.mul_le_mul hK2 hpow)
    _ = 2 ^ (Nat.clog 2 (K + 1) + 2 * d * (Nat.log2 n + 1)) := (pow_add 2 _ _).symm
    _ ≤ 2 ^ ((Nat.clog 2 (K + 1) + 2 * d + 2) * (Nat.log2 n + 1)) := by
        refine Nat.pow_le_pow_right (by norm_num) ?_
        have hpos : 1 ≤ Nat.log2 n + 1 := Nat.succ_pos _
        nlinarith

/-- Two integer vectors bounded by `β` agree modulo `q` iff they are equal whenever `2β < q`. -/
theorem intCast_eq_iff_of_two_mul_lt {n β q : ℕ} (h2β : 2 * β < q)
    {x y : Fin n → ℤ} (hx : InEntryBound β x) (hy : InEntryBound β y) :
    (Int.cast ∘ x : Fin n → ZMod q) = Int.cast ∘ y ↔ x = y := by
  constructor
  · intro h
    funext i
    have hi : ((x i - y i : ℤ) : ZMod q) = 0 := by
      have hci := congrFun h i
      simp only [Function.comp_apply] at hci
      rw [Int.cast_sub, hci, sub_self]
    have hdvd : (q : ℤ) ∣ x i - y i := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hi
    have habs : |x i - y i| < (q : ℤ) := by
      have h1 := hx i
      have h2 := hy i
      have h3 : (2 * β : ℤ) < (q : ℤ) := by exact_mod_cast h2β
      have htri : |x i - y i| ≤ |x i| + |y i| := abs_sub (x i) (y i)
      linarith
    rcases hdvd with ⟨t, ht⟩
    have ht0 : t = 0 := by
      by_contra hne
      have habs_t : 1 ≤ |t| := Int.one_le_abs hne
      have hq_nn : (0 : ℤ) ≤ q := Int.natCast_nonneg q
      have hge : (q : ℤ) ≤ |x i - y i| := by
        rw [ht, abs_mul, abs_of_nonneg hq_nn]
        nlinarith
      linarith
    rw [ht0, mul_zero] at ht
    exact sub_eq_zero.mp ht
  · intro h
    rw [h]

/-- Restricting a uniformly random `r × M` matrix over `ZMod q` to its first `n ≤ M` columns
preserves the exact uniform distribution on `Matrix (Fin r) (Fin n) (ZMod q)`. -/
theorem uniform_matrix_restrict_cols {r n M q : ℕ} [NeZero q] (h : n ≤ M) :
    (PMF.uniformOfFintype (Matrix (Fin r) (Fin M) (ZMod q))).map
        (fun A (i : Fin r) (j : Fin n) ↦ A i ⟨j.val, lt_of_lt_of_le j.isLt h⟩) =
      PMF.uniformOfFintype (Matrix (Fin r) (Fin n) (ZMod q)) := by
  classical
  let restrict : Matrix (Fin r) (Fin M) (ZMod q) → Matrix (Fin r) (Fin n) (ZMod q) :=
    fun A i j ↦ A i ⟨j.val, lt_of_lt_of_le j.isLt h⟩
  change (PMF.uniformOfFintype (Matrix (Fin r) (Fin M) (ZMod q))).map restrict =
    PMF.uniformOfFintype (Matrix (Fin r) (Fin n) (ZMod q))
  ext A_sub
  rw [PMF.map_apply, PMF.uniformOfFintype_apply]
  simp_rw [PMF.uniformOfFintype_apply]
  rw [tsum_fintype]
  have hsum :
      ∑ A : Matrix (Fin r) (Fin M) (ZMod q),
          (if A_sub = restrict A then (Fintype.card (Matrix (Fin r) (Fin M) (ZMod q)) : ENNReal)⁻¹
            else 0) =
        (Fintype.card { A : Matrix (Fin r) (Fin M) (ZMod q) // restrict A = A_sub } : ENNReal) *
          (Fintype.card (Matrix (Fin r) (Fin M) (ZMod q)) : ENNReal)⁻¹ := by
    have hfilt :
        ∑ A : Matrix (Fin r) (Fin M) (ZMod q),
            (if A_sub = restrict A then
                (Fintype.card (Matrix (Fin r) (Fin M) (ZMod q)) : ENNReal)⁻¹
              else 0) =
          ∑ _A ∈ Finset.univ.filter (fun A : Matrix (Fin r) (Fin M) (ZMod q) ↦
              restrict A = A_sub),
            (Fintype.card (Matrix (Fin r) (Fin M) (ZMod q)) : ENNReal)⁻¹ := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun A _ ↦ ?_
      simp only [eq_comm]
    rw [hfilt, Finset.sum_const, nsmul_eq_mul, Fintype.card_subtype]
  rw [hsum]
  let e : { A : Matrix (Fin r) (Fin M) (ZMod q) // restrict A = A_sub } ≃
      Matrix (Fin r) (Fin (M - n)) (ZMod q) :=
    { toFun := fun ⟨A, _⟩ i t ↦ A i ⟨n + t.val, by omega⟩
      invFun := fun B ↦
        ⟨fun i j ↦ if hj : j.val < n then A_sub i ⟨j.val, hj⟩ else B i ⟨j.val - n, by omega⟩, by
          ext i j
          simp [restrict, j.isLt]⟩
      left_inv := by
        rintro ⟨A, hA⟩
        apply Subtype.ext
        ext i j
        by_cases hj : j.val < n
        · simp only [hj, ↓reduceDIte]
          have hAj := congrFun (congrFun hA i) ⟨j.val, hj⟩
          exact hAj.symm
        · simp only [hj, ↓reduceDIte]
          congr 1
          ext
          dsimp only
          omega
      right_inv := by
        intro B
        ext i t
        have hnot : ¬ (n + t.val < n) := by omega
        simp only [hnot, ↓reduceDIte]
        congr 1
        ext
        dsimp only
        omega }
  rw [Fintype.card_congr e]
  have hcard : ∀ c : ℕ, Fintype.card (Matrix (Fin r) (Fin c) (ZMod q)) = q ^ (r * c) := by
    intro c
    change Fintype.card (Fin r → Fin c → ZMod q) = q ^ (r * c)
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ZMod.card,
      ← pow_mul, Nat.mul_comm]
  rw [hcard (M - n), hcard M, hcard n]
  have hM : r * M = r * n + r * (M - n) := by rw [← Nat.mul_add, Nat.add_sub_of_le h]
  have hne0_n : ((q ^ (r * n) : ℕ) : ENNReal) ≠ 0 := by
    exact_mod_cast pow_ne_zero (r * n) (NeZero.ne q)
  have hne0 : ((q ^ (r * (M - n)) : ℕ) : ENNReal) ≠ 0 := by
    exact_mod_cast pow_ne_zero (r * (M - n)) (NeZero.ne q)
  have htop : ((q ^ (r * (M - n)) : ℕ) : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [hM, pow_add, Nat.cast_mul, ENNReal.mul_inv (Or.inl hne0_n)
    (Or.inl (ENNReal.natCast_ne_top _)), ← mul_assoc,
    mul_comm ((q ^ (r * (M - n)) : ℕ) : ENNReal), mul_assoc,
    ENNReal.mul_inv_cancel hne0 htop, mul_one]

/-- One-step SIS sketch update `v ↦ v + u.delta · A_{·, u.idx}` in `Fin r → ZMod q`. -/
@[expose] def sisVecUpdate {r n q : ℕ} (A : Matrix (Fin r) (Fin n) (ZMod q))
    (v : Fin r → ZMod q) (u : TurnstileUpdate n) : Fin r → ZMod q :=
  fun row ↦ v row + (u.delta : ZMod q) * A row u.idx

theorem sisVecUpdate_foldl_eq {r n q : ℕ} (A : Matrix (Fin r) (Fin n) (ZMod q))
    (s : List (TurnstileUpdate n)) :
    s.foldl (sisVecUpdate A) 0 = ajtaiHash A (streamVec s) := by
  induction s using List.reverseRecOn with
  | nil =>
    funext row
    simp [ajtaiHash, Matrix.mulVec, dotProduct, streamVec_nil]
  | append_singleton s u ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
    funext row
    simp only [sisVecUpdate, ajtaiHash, Matrix.mulVec, dotProduct, Function.comp_apply,
      streamVec_concat_apply, Int.cast_add, mul_add, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single u.idx]
    · simp [mul_comm]
    · intro j _ hne
      simp [hne]
    · intro h
      exact absurd (Finset.mem_univ u.idx) h

/-- The bad SIS collision event at vector `x`: existence of a distinct `k`-sparse `β`-bounded
vector `y` with the same Ajtai hash `A y = A x (mod q)`. -/
@[expose] def HasKSparseCollision {r n q : ℕ} (A : Matrix (Fin r) (Fin n) (ZMod q))
    (β k : ℕ) (x : Fin n → ℤ) : Prop :=
  ∃ y : Fin n → ℤ, InEntryBound β y ∧ IsKSparse k y ∧ y ≠ x ∧ ajtaiHash A x = ajtaiHash A y

/-- Polynomial inverse bound `n ≤ C * (vecSketchRows k n + 1)^E` for any `k(n) ≥ a * n^c / log n`
with constants `c > 0` and `a > 0` (matching Theorems 1.2, 3.1, 3.3, and 3.4). -/
theorem exists_poly_inv_of_rpow_div_log {k : ℕ → ℕ}
    {c a : ℝ} (hc : 0 < c) (ha : 0 < a)
    (hk : ∀ᶠ (n : ℕ) in atTop, a * (n : ℝ) ^ c / Real.log n ≤ (k n : ℝ)) :
    ∃ C E : ℕ, ∀ n : ℕ, n ≤ C * (vecSketchRows k n + 1) ^ E := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    (hk.and (eventually_ge_atTop (3 : ℕ)))
  let E : ℕ := Nat.ceil (1 / c) + 1
  have hEc : (1 : ℝ) ≤ (E : ℝ) * c := by
    have h1 : 1 / c ≤ (Nat.ceil (1 / c) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (1 / c) : ℝ) ≤ (E : ℝ) := by exact_mod_cast Nat.le_succ _
    have := mul_le_mul_of_nonneg_right (h1.trans h2) hc.le
    rwa [one_div_mul_cancel hc.ne'] at this
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  let D : ℝ := max 1 ((Real.log 2 / a) ^ E)
  let C : ℕ := max N₀ (Nat.ceil D + 1)
  refine ⟨C, E, fun n ↦ ?_⟩
  by_cases hn : n < N₀
  · have hpos : 1 ≤ (vecSketchRows k n + 1) ^ E := Nat.one_le_pow E _ (Nat.succ_pos _)
    have hleC : n ≤ C := le_trans (Nat.le_of_lt hn) (le_max_left _ _)
    calc n ≤ C := hleC
      _ = C * 1 := (Nat.mul_one C).symm
      _ ≤ C * (vecSketchRows k n + 1) ^ E := Nat.mul_le_mul_left C hpos
  · push Not at hn
    obtain ⟨hkn, hn3⟩ := hN₀ n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hlogn_pos : (0 : ℝ) < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    have hclog_ge : Real.log n / Real.log 2 ≤ (Nat.clog 2 (n + 2) : ℝ) := by
      have hpow : (n : ℝ) ≤ (2 : ℝ) ^ (Nat.clog 2 (n + 2)) := by
        exact_mod_cast (show n ≤ 2 ^ Nat.clog 2 (n + 2) by
          exact le_trans (Nat.le_add_right n 2) (Nat.le_pow_clog one_lt_two (n + 2)))
      have hlog := Real.log_le_log hn_pos hpow
      rw [Real.log_pow] at hlog
      exact (div_le_iff₀ hlog2).mpr hlog
    have hclog_ge1 : (1 : ℝ) ≤ (Nat.clog 2 (n + 2) : ℝ) := by
      exact_mod_cast (show 1 ≤ Nat.clog 2 (n + 2) from Nat.clog_pos one_lt_two (by omega))
    have hr_ge : (a / Real.log 2) * (n : ℝ) ^ c ≤ (vecSketchRows k n + 1 : ℝ) := by
      have h1 : (a / Real.log 2) * (n : ℝ) ^ c =
          (a * (n : ℝ) ^ c / Real.log n) * (Real.log n / Real.log 2) := by
        field_simp [hlogn_pos.ne', hlog2.ne']
      rw [h1]
      have h2 : (a * (n : ℝ) ^ c / Real.log n) * (Real.log n / Real.log 2) ≤
          (k n : ℝ) * (Nat.clog 2 (n + 2) : ℝ) :=
        mul_le_mul hkn hclog_ge (by positivity) (Nat.cast_nonneg _)
      have h3 : (k n : ℝ) * (Nat.clog 2 (n + 2) : ℝ) ≤
          ((k n + 1 : ℕ) : ℝ) * ((Nat.clog 2 (n + 2) : ℝ) ^ 2) := by
        have hk1 : (k n : ℝ) ≤ ((k n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ (k n)
        have hsq : (Nat.clog 2 (n + 2) : ℝ) ≤ (Nat.clog 2 (n + 2) : ℝ) ^ 2 := by nlinarith
        exact mul_le_mul hk1 hsq (by positivity) (by positivity)
      have h4 : ((k n + 1 : ℕ) : ℝ) * ((Nat.clog 2 (n + 2) : ℝ) ^ 2) ≤
          (vecSketchRows k n + 1 : ℝ) := by
        dsimp only [vecSketchRows]
        push_cast
        linarith
      exact h2.trans (h3.trans h4)
    have hpowE : ((a / Real.log 2) * (n : ℝ) ^ c) ^ E ≤ ((vecSketchRows k n + 1 : ℝ)) ^ E :=
      pow_le_pow_left₀ (by positivity) hr_ge E
    rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ c), ← Real.rpow_mul hn_pos.le] at hpowE
    have hncE : (n : ℝ) ≤ (n : ℝ) ^ (c * (E : ℝ)) := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
      calc (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (n : ℝ) ^ (c * (E : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hn1 (by rw [mul_comm]; exact hEc)
    have hinv : (a / Real.log 2) ^ E * (Real.log 2 / a) ^ E = 1 := by
      rw [← mul_pow]
      have : a / Real.log 2 * (Real.log 2 / a) = 1 := by field_simp [ha.ne', hlog2.ne']
      rw [this, one_pow]
    have hn_le_R : (n : ℝ) ≤ (C : ℝ) * ((vecSketchRows k n + 1 : ℝ)) ^ E := by
      have hD_le : (Real.log 2 / a) ^ E ≤ (C : ℝ) := by
        have h1 : (Real.log 2 / a) ^ E ≤ D := le_max_right _ _
        have h2 : D ≤ (Nat.ceil D : ℝ) := Nat.le_ceil D
        have h3 : (Nat.ceil D : ℝ) ≤ (C : ℝ) := by
          exact_mod_cast le_trans (Nat.le_succ _) (le_max_right _ _)
        exact h1.trans (h2.trans h3)
      have hstep : (n : ℝ) ≤ (Real.log 2 / a) ^ E * ((vecSketchRows k n + 1 : ℝ)) ^ E := by
        calc (n : ℝ)
            = (Real.log 2 / a) ^ E * ((a / Real.log 2) ^ E * (n : ℝ)) := by
                rw [← mul_assoc, mul_comm ((Real.log 2 / a) ^ E), hinv, one_mul]
          _ ≤ (Real.log 2 / a) ^ E * ((a / Real.log 2) ^ E * (n : ℝ) ^ (c * (E : ℝ))) := by
                gcongr
          _ ≤ (Real.log 2 / a) ^ E * ((vecSketchRows k n + 1 : ℝ)) ^ E := by
                gcongr
      exact hstep.trans (mul_le_mul_of_nonneg_right hD_le (by positivity))
    exact_mod_cast hn_le_R

end Harness

/-! ### Part 2: Master White-Box Sparse Collision-Avoidance Reduction -/

section WhiteBoxReduction

private def kCap (κ : ℕ) : ℕ :=
  16 * κ / (Nat.clog 2 (κ + 2)) ^ 2

private theorem k_le_kCap {k : ℕ → ℕ} (hk_le : ∀ n, k n ≤ n) (n : ℕ) :
    k n ≤ kCap (vecSketchRows k n) := by
  let L := Nat.clog 2 (n + 2)
  let κ := vecSketchRows k n
  have hL1 : 1 ≤ L := Nat.clog_pos one_lt_two (by omega)
  have hn2 : n + 2 ≤ 2 ^ L := Nat.le_pow_clog one_lt_two (n + 2)
  have hk1 : k n + 1 ≤ 2 ^ L := by have := hk_le n; omega
  have hL_pow : L ≤ 2 ^ L := Nat.le_of_lt Nat.lt_two_pow_self
  have hκ_le : κ ≤ 2 ^ (3 * L) := by
    calc κ = (k n + 1) * L ^ 2 := rfl
      _ ≤ 2 ^ L * (2 ^ L) ^ 2 := Nat.mul_le_mul hk1 (Nat.pow_le_pow_left hL_pow 2)
      _ = 2 ^ (3 * L) := by rw [← pow_mul, ← pow_add]; congr 1; omega
  have h2_le : 2 ≤ 2 ^ (3 * L) := by
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ (3 * L) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hκ2_le : κ + 2 ≤ 2 ^ (4 * L) := by
    calc κ + 2 ≤ 2 ^ (3 * L) + 2 ^ (3 * L) := Nat.add_le_add hκ_le h2_le
      _ = 2 ^ (3 * L + 1) := by rw [pow_succ]; ring
      _ ≤ 2 ^ (4 * L) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hclog_κ : Nat.clog 2 (κ + 2) ≤ 4 * L :=
    (Nat.clog_le_iff_le_pow one_lt_two).mpr hκ2_le
  have hsq : (Nat.clog 2 (κ + 2)) ^ 2 ≤ 16 * L ^ 2 := by
    calc (Nat.clog 2 (κ + 2)) ^ 2
        ≤ (4 * L) ^ 2 := Nat.pow_le_pow_left hclog_κ 2
      _ = 16 * L ^ 2 := by ring
  have hpos : 0 < (Nat.clog 2 (κ + 2)) ^ 2 := by
    have : 1 ≤ Nat.clog 2 (κ + 2) := Nat.clog_pos one_lt_two (by omega)
    positivity
  unfold kCap
  rw [Nat.le_div_iff_mul_le hpos]
  calc k n * (Nat.clog 2 (κ + 2)) ^ 2
      ≤ k n * (16 * L ^ 2) := Nat.mul_le_mul_left (k n) hsq
    _ = 16 * (k n * L ^ 2) := by ring
    _ ≤ 16 * ((k n + 1) * L ^ 2) := Nat.mul_le_mul_left 16 (Nat.mul_le_mul_right _ (Nat.le_succ _))

private theorem kCap_mul_log_o :
    ∀ c : ℝ, 0 < c → ∀ᶠ κ in atTop, (kCap κ : ℝ) * Real.log κ ≤ c * (κ : ℝ) := by
  intro c hc
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  let M : ℝ := 16 * (Real.log 2) ^ 2 / c + 2
  have htend : Tendsto (fun κ : ℕ ↦ Real.log (κ : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 3, htend.eventually_ge_atTop M] with κ hκ3 hlogM
  have hκ_pos : (0 : ℝ) < (κ : ℝ) := by exact_mod_cast (show 0 < κ by omega)
  have hlogκ_pos : (0 : ℝ) < Real.log κ := Real.log_pos (by exact_mod_cast (show 1 < κ by omega))
  have hclog_ge : Real.log κ / Real.log 2 ≤ (Nat.clog 2 (κ + 2) : ℝ) := by
    have hpow : (κ : ℝ) ≤ (2 : ℝ) ^ (Nat.clog 2 (κ + 2)) := by
      exact_mod_cast le_trans (Nat.le_add_right κ 2) (Nat.le_pow_clog one_lt_two (κ + 2))
    have hlog := Real.log_le_log hκ_pos hpow
    rw [Real.log_pow] at hlog
    exact (div_le_iff₀ hlog2).mpr hlog
  have hdiv_le : (kCap κ : ℝ) ≤ 16 * (κ : ℝ) / ((Nat.clog 2 (κ + 2) : ℝ) ^ 2) := by
    have hpos : (0 : ℝ) < ((Nat.clog 2 (κ + 2) : ℝ) ^ 2) := by
      have : (1 : ℝ) ≤ (Nat.clog 2 (κ + 2) : ℝ) := by
        exact_mod_cast Nat.clog_pos one_lt_two (by omega)
      positivity
    rw [le_div_iff₀ hpos]
    exact_mod_cast Nat.div_mul_le_self (16 * κ) ((Nat.clog 2 (κ + 2)) ^ 2)
  have hsq_ge : (Real.log κ / Real.log 2) ^ 2 ≤ (Nat.clog 2 (κ + 2) : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hclog_ge 2
  have h1 : (kCap κ : ℝ) ≤ 16 * (κ : ℝ) / ((Real.log κ / Real.log 2) ^ 2) :=
    hdiv_le.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hsq_ge)
  have h2 : (kCap κ : ℝ) * Real.log κ ≤ (16 * (Real.log 2) ^ 2 / Real.log κ) * (κ : ℝ) := by
    calc (kCap κ : ℝ) * Real.log κ
        ≤ (16 * (κ : ℝ) / ((Real.log κ / Real.log 2) ^ 2)) * Real.log κ :=
          mul_le_mul_of_nonneg_right h1 hlogκ_pos.le
      _ = (16 * (Real.log 2) ^ 2 / Real.log κ) * (κ : ℝ) := by
          field_simp [hlogκ_pos.ne', hlog2.ne']
  have h3 : 16 * (Real.log 2) ^ 2 / Real.log κ ≤ c := by
    rw [div_le_iff₀ hlogκ_pos]
    have hge : 16 * (Real.log 2) ^ 2 / c ≤ Real.log κ := by
      dsimp only [M] at hlogM; linarith
    have hmul := mul_le_mul_of_nonneg_left hge hc.le
    rw [mul_div_cancel₀ _ hc.ne'] at hmul
    linarith
  exact h2.trans (mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg κ))

private theorem computableInPolyTime_kCap :
    ComputableInPolyTime kCap encUnary encUnary := by
  have hid := ComputableInPolyTime.id' (encIn := encUnary)
  have h16 := ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 16) hid
  have hκ2 := ComputableInPolyTime.unary_to_binary.comp
    (ComputableInPolyTime.unary_add' hid (ComputableInPolyTime.const 2))
  have hclog := ComputableInPolyTime.binary_clog_two.comp hκ2
  have hsq := ComputableInPolyTime.unary_mul' hclog hclog
  exact (ComputableInPolyTime.unary_div' h16 hsq).of_enc_eq fun κ ↦ by
    congr 1; simp [kCap, sq]

private theorem streamVec_eq_sum_map {n : ℕ} (s : List (TurnstileUpdate n)) (j : Fin n) :
    streamVec s j =
      ((s.map encodeTurnstileUpdate).map fun u ↦ if u.1 = j.val then u.2 else 0).sum := by
  induction s using List.reverseRecOn with
  | nil => simp [streamVec_nil]
  | append_singleton s u ih =>
    rw [streamVec_concat_apply, ih]
    simp only [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
      encodeTurnstileUpdate]
    congr 1
    by_cases h : j = u.idx
    · subst h; simp
    · have hv : u.idx.val ≠ j.val := fun hv ↦ h (Fin.ext hv.symm)
      simp [h, hv]

private theorem length_encList_le {α : Type} (enc : α ↪ List Bool) (B : ℕ) (l : List α)
    (hl : ∀ a ∈ l, (enc a).length ≤ B) :
    (encList enc l).length ≤ l.length * (2 * B + 2) := by
  rw [length_encList]
  induction l with
  | nil => simp
  | cons a as ih =>
    have ha := hl a (by simp)
    have has := ih fun b hb ↦ hl b (by simp [hb])
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    nlinarith

private theorem encList_turnstile_length_le {n B β : ℕ} {s : List (TurnstileUpdate n)}
    (hn : n ≤ B) (hupd : ∀ u ∈ s, |u.delta| ≤ (β : ℤ)) :
    (encList (encPair encUnary encIntBin) (s.map encodeTurnstileUpdate)).length ≤
      s.length * (4 * B + 2 * (β + 4) + 12) + 2 := by
  have helem : ∀ p ∈ s.map encodeTurnstileUpdate,
      (encPair encUnary encIntBin p).length ≤ 2 * B + (β + 4) + 2 := by
    intro p hp
    rcases List.mem_map.mp hp with ⟨u, hu, rfl⟩
    rw [encPair_apply, List.length_append, length_frame, encodeTurnstileUpdate]
    have h1 : (encUnary u.idx.val).length ≤ B := by
      simp only [encUnary_apply, List.length_replicate]
      exact le_trans (Nat.le_of_lt u.idx.isLt) hn
    have h2 : (encIntBin u.delta).length ≤ β + 4 := by
      have habs : u.delta.natAbs ≤ β :=
        Int.ofNat_le.mp (by simpa [Int.natCast_natAbs] using hupd u hu)
      have hsz : u.delta.natAbs.size ≤ u.delta.natAbs := Nat.size_le_self _
      have hlen : (encIntBin u.delta).length = u.delta.natAbs.size + 1 := by
        simp [encIntBin, encNat_apply, Nat.size_eq_bits_len]
      omega
    dsimp only; omega
  have hle := length_encList_le (encPair encUnary encIntBin) (2 * B + (β + 4) + 2)
    (s.map encodeTurnstileUpdate) helem
  rw [List.length_map] at hle
  calc _ ≤ s.length * (2 * (2 * B + (β + 4) + 2) + 2) := hle
    _ ≤ s.length * (4 * B + 2 * (β + 4) + 12) + 2 := by
        have : 2 * (2 * B + (β + 4) + 2) + 2 ≤ 4 * B + 2 * (β + 4) + 12 := by omega
        exact (Nat.mul_le_mul_left s.length this).trans (Nat.le_add_right _ 2)

/-- **Master white-box `k`-sparse SIS collision-avoidance reduction**:
Under Assumption 2.3 (`Assumption2_3`), for any polytime sparsity schedule `k(n) ≤ n` whose
sketch row count `r(n) = (k(n) + 1) ⌈log₂(n + 2)⌉²` admits a polynomial upper bound `n ≤ B(r(n))`,
and any `o(n^{k(n)})`-time white-box adversary producing valid turnstile updates in
`[-β_in(n), β_in(n)]`, the sum over all `rounds(n)` rounds of the probability that the prefix
vector has a `k(n)`-sparse SIS hash collision under `O ∈ ℤ_{q(n)}^{r(n) × n}` is negligible. -/
theorem whiteBox_no_kSparse_collision
    (hAsm : Assumption2_3)
    {k β_in rounds B β_cap : ℕ → ℕ}
    (hk_le : ∀ n, k n ≤ n)
    (hk_comp : ComputableInPolyTime k encUnary encUnary)
    (hB_poly : PolynomiallyBounded B)
    (hB_comp : ComputableInPolyTime B encUnary encUnary)
    (hB_ge : ∀ n, n ≤ B (vecSketchRows k n))
    (hβ_in_comp : ComputableInPolyTime β_in encUnary encNat)
    (hβ_cap_poly : PolynomiallyBounded β_cap)
    (hβ_cap_comp : ComputableInPolyTime β_cap encUnary encNat)
    (hβ_le : ∀ κ n, n ≤ B κ → β_in n ≤ β_cap κ)
    (hrounds_poly : PolynomiallyBounded rounds)
    (hrounds_comp : ComputableInPolyTime rounds encUnary encUnary)
    {State Output : ℕ → Type}
    (A : WhiteBoxStreamingAlg
      (fun n ↦ Matrix (Fin (vecSketchRows k n)) (Fin n)
        (ZMod ((vecSISParams B β_cap).q (vecSketchRows k n))))
      State (fun _ ↦ PUnit) TurnstileUpdate Output)
    (Adv : WhiteBoxAdversary
      (fun n ↦ Matrix (Fin (vecSketchRows k n)) (Fin n)
        (ZMod ((vecSISParams B β_cap).q (vecSketchRows k n))))
      State (fun _ ↦ PUnit) TurnstileUpdate Output)
    (hAdv_upd : ∀ n O hist u, u ∈ (ProbComp.eval (Adv n O hist)).support →
      |u.delta| ≤ (β_in n : ℤ))
    {t_adv : ℕ → ℕ}
    (ht_adv : ∀ c : ℝ, 0 < c → ∀ᶠ (n : ℕ) in atTop, (t_adv n : ℝ) ≤ c * (n : ℝ) ^ (k n))
    (hAdv_time : ComputesInTimeOn
      (encStreamSISOracle (vecSketchRows k)
        (fun n ↦ (vecSISParams B β_cap).q (vecSketchRows k n)))
      (encList (encPair encUnary encIntBin))
      (fun p ↦ t_adv p.1)
      (fun p ↦ (List.map encodeTurnstileUpdate) <$> whiteBoxStreamGen A Adv rounds p.1 p.2)) :
    Negligible fun n ↦
      ∑ i ∈ Finset.range (rounds n),
        Game.succProbability (ProbComp.eval do
          let O ← ProbComp.uniform (Matrix (Fin (vecSketchRows k n)) (Fin n)
            (ZMod ((vecSISParams B β_cap).q (vecSketchRows k n))))
          let s ← whiteBoxStreamGen A Adv rounds n O
          return @decide (StreamInEntryBound (β_in n) s ∧
            HasKSparseCollision O (β_in n) (k n) (streamVec (s.take (i + 1))))
            (Classical.propDecidable _)) := by
  classical
  let P := vecSISParams B β_cap
  let r := vecSketchRows k
  let q : ℕ → ℕ := fun n ↦ P.q (r n)
  have hP : IsPolySISParams P := isPolySISParams_vecSISParams hB_poly hβ_cap_poly
  have hSIS : ExponentialSISHardness P := hAsm P hP
  obtain ⟨Cm, Em, hCm⟩ := polynomiallyBounded_iff_le.mp hrounds_poly
  let roundsCap : ℕ → ℕ := fun κ ↦ Cm * (B κ + 1) ^ Em
  have hroundsCap_le : ∀ κ n, n ≤ B κ → rounds n ≤ roundsCap κ := fun κ n hn ↦
    (hCm n).trans (Nat.mul_le_mul_left Cm (Nat.pow_le_pow_left (by omega) Em))
  have hroundsCap_comp : ComputableInPolyTime roundsCap encUnary encUnary := by
    have hB1 := ComputableInPolyTime.unary_add' hB_comp (ComputableInPolyTime.const 1)
    have hpow := (ComputableInPolyTime.unary_pow Em).comp hB1
    exact ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const Cm) hpow
  have hroundsCap_poly : PolynomiallyBounded roundsCap :=
    (PolynomiallyBounded.const Cm).mul ((hB_poly.add (.const 1)).pow Em)
  have hr_comp : ComputableInPolyTime r encUnary encUnary := by
    have hid := ComputableInPolyTime.id' (encIn := encUnary)
    have hk1 := ComputableInPolyTime.unary_add' hk_comp (ComputableInPolyTime.const 1)
    have hn2 := ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_add' hid (ComputableInPolyTime.const 2))
    have hclog := ComputableInPolyTime.binary_clog_two.comp hn2
    have hsq := ComputableInPolyTime.unary_mul' hclog hclog
    exact (ComputableInPolyTime.unary_mul' hk1 hsq).of_enc_eq fun n ↦ by
      congr 1; simp [r, vecSketchRows, sq]
  have hPm_comp : ComputableInPolyTime P.m encUnary encUnary := hB_comp
  have hPβ_comp : ComputableInPolyTime P.β encUnary encNat := by
    have hB1 := ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_add' hB_comp (ComputableInPolyTime.const 1))
    have hβ1 := ComputableInPolyTime.binary_add' hβ_cap_comp (ComputableInPolyTime.const 1)
    have h2B := ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2) hB1
    exact ComputableInPolyTime.binary_mul' h2B hβ1
  have hPq_comp : ComputableInPolyTime P.q encUnary encNat := by
    have hid := ComputableInPolyTime.id' (encIn := encUnary)
    have hκ1 := ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_add' hid (ComputableInPolyTime.const 1))
    exact ComputableInPolyTime.binary_add'
      (ComputableInPolyTime.binary_mul' hκ1 hPβ_comp) (ComputableInPolyTime.const 1)
  -- Helper `prepare` restricting `A_full ∈ ℤ_{P.q κ}^{κ × B κ}` to `r(n_idx) × n_idx` or `r 0 × 0`.
  let prepare : P.Input × (ℕ × ℕ) → Σ n : ℕ, Matrix (Fin (r n)) (Fin n) (ZMod (q n)) :=
    fun inp ↦
      let x := inp.1
      let n_idx := inp.2.1
      if h : n_idx ≤ B x.secParam ∧ r n_idx = x.secParam then
        ⟨n_idx, fun row col ↦
          ZMod.castHom (dvd_of_eq (congrArg P.q h.2)) (ZMod (q n_idx))
            (x.matrix (Fin.cast h.2 row) ⟨col.val, lt_of_lt_of_le col.isLt h.1⟩)⟩
      else
        ⟨0, fun _ col ↦ Fin.elim0 col⟩
  -- Helper `postList` extracting the zero-padded `B κ`-length integer vector at round `round_idx`.
  let postList : (P.Input × (ℕ × ℕ)) × List (ℕ × ℤ) → List ℤ := fun ctx ↦
    let x := ctx.1.1
    let κ := x.secParam
    let n_idx := ctx.1.2.1
    let round_idx := ctx.1.2.2
    let sList := ctx.2
    if n_idx ≤ B κ ∧ r n_idx = κ ∧ round_idx < rounds n_idx then
      let pref := (List.range (min (round_idx + 1) sList.length)).map fun t ↦ sList.getD t (0, 0)
      let xVec := (List.range (B κ)).map fun j ↦
        if j < n_idx then
          (pref.map fun u ↦ if u.1 = j then u.2 else 0).sum
        else 0
      if xVec.all fun v ↦ decide (-(β_in n_idx : ℤ) ≤ v ∧ v ≤ (β_in n_idx : ℤ)) then
        xVec
      else List.replicate (B κ) 0
    else List.replicate (B κ) 0
  have hpostList_len : ∀ ctx, (postList ctx).length = B ctx.1.1.secParam := by
    intro ctx
    dsimp only [postList]
    split_ifs <;> simp
  have hpostList_bound : ∀ ctx (j : Fin (B ctx.1.1.secParam)),
      |(postList ctx).getD j.val 0| ≤ (β_cap ctx.1.1.secParam : ℤ) := by
    intro ctx j
    dsimp only [postList]
    let xVec : List ℤ := (List.range (B ctx.1.1.secParam)).map fun m ↦
      if m < ctx.1.2.1 then
        (((List.range (min (ctx.1.2.2 + 1) ctx.2.length)).map
            fun t ↦ ctx.2.getD t (0, 0)).map
          fun u ↦ if u.1 = m then u.2 else 0).sum
      else 0
    change |(if ctx.1.2.1 ≤ B ctx.1.1.secParam ∧ r ctx.1.2.1 = ctx.1.1.secParam ∧
          ctx.1.2.2 < rounds ctx.1.2.1 then
        if xVec.all fun v ↦ decide (-(β_in ctx.1.2.1 : ℤ) ≤ v ∧ v ≤ (β_in ctx.1.2.1 : ℤ)) then
          xVec
        else List.replicate (B ctx.1.1.secParam) 0
      else List.replicate (B ctx.1.1.secParam) 0).getD j.val 0| ≤ (β_cap ctx.1.1.secParam : ℤ)
    split_ifs with hcond hall
    · have hj_lt : j.val < xVec.length := by simp [xVec, j.isLt]
      have hmem : xVec.getD j.val 0 ∈ xVec := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_lt, Option.getD_some]
        exact List.getElem_mem hj_lt
      have hv := List.all_eq_true.mp hall _ hmem
      simp only [decide_eq_true_eq] at hv
      have hle : (β_in ctx.1.2.1 : ℤ) ≤ (β_cap ctx.1.1.secParam : ℤ) :=
        Int.ofNat_le.mpr (hβ_le ctx.1.1.secParam ctx.1.2.1 hcond.1)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · simp [List.getD_eq_getElem?_getD, j.isLt]
    · simp [List.getD_eq_getElem?_getD, j.isLt]
  -- Define `GenP` for `lem_vec`.
  let GenP : (κ : ℕ) → Matrix (Fin (P.n κ)) (Fin (P.m κ)) (ZMod (P.q κ)) →
      ProbComp (Fin (P.m κ) → ℤ) := fun κ A_full ↦ do
    let n_idx ← ProbComp.sampleDyadicIndex (B κ)
    let round_idx ← ProbComp.sampleDyadicIndex (roundsCap κ)
    let p := prepare (⟨κ, A_full⟩, (n_idx, round_idx))
    let s ← whiteBoxStreamGen A Adv rounds p.1 p.2
    let xList := postList ((⟨κ, A_full⟩, (n_idx, round_idx)), s.map encodeTurnstileUpdate)
    return fun j ↦ xList.getD j.val 0
  have hGenP_bound : ∀ κ A_full x, x ∈ (ProbComp.eval (GenP κ A_full)).support →
      InEntryBound (β_cap κ) x := by
    intro κ A_full x hx j
    simp only [GenP, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
      PMF.mem_support_pure_iff] at hx
    rcases hx with ⟨n_idx, _, round_idx, _, s, _, rfl⟩
    exact hpostList_bound ((⟨κ, A_full⟩, (n_idx, round_idx)), s.map encodeTurnstileUpdate) j
  -- Prove `ComputableInPolyTime` for `prepare` and `postList`.
  let encCtx := encPair P.encInput (encPair encUnary encUnary)
  have hmatRows : ComputableInPolyTime
      (fun x : P.Input ↦ List.ofFn fun i ↦ List.ofFn fun j ↦ (x.matrix i j).val)
      P.encInput (encList (encList encNat)) := by
    refine (ComputableInPolyTime.snd encUnary (encList (encList encNat))).comp
      (ComputableInPolyTime.of_eq
        (f := fun x : P.Input ↦
          (x.secParam, List.ofFn fun i ↦ List.ofFn fun j ↦ (x.matrix i j).val))
        (encIn := P.encInput) (encOut := encPair encUnary (encList (encList encNat))) fun x ↦ ?_)
    simp [SISParams.encInput, SISParams.Input.words, SIS.encodeMatrix, encPair, encBits]
  have hprepare_comp : ComputableInPolyTime prepare encCtx (encStreamSISOracle r q) := by
    have hc := ComputableInPolyTime.id' (encIn := encCtx)
    have hsec := SISParams.computableInPolyTime_secParam.comp hc.fst'
    have hrows := hmatRows.comp hc.fst'
    have hn := hc.snd'.fst'
    have hcond1 := ComputableInPolyTime.unary_le' hn (hB_comp.comp hsec)
    have hcond2 := ComputableInPolyTime.unary_eq' (hr_comp.comp hn) hsec
    have hcond := ComputableInPolyTime.bool_and' hcond1 hcond2
    let takeRow : (P.Input × (ℕ × ℕ)) → List ℕ → List ℕ := fun ctx row ↦
      (List.range ctx.2.1).map fun j ↦ row.getD j 0
    have htakeRow : ComputableInPolyTime
        (fun a : (P.Input × (ℕ × ℕ)) × List ℕ ↦ takeRow a.1 a.2)
        (encPair encCtx (encList encNat)) (encList encNat) := by
      have ha := ComputableInPolyTime.id' (encIn := encPair encCtx (encList encNat))
      have hcell : ComputableInPolyTime
          (fun b : ((P.Input × (ℕ × ℕ)) × List ℕ) × ℕ ↦ b.1.2.getD b.2 0)
          (encPair (encPair encCtx (encList encNat)) encUnary) encNat := by
        have hb := ComputableInPolyTime.id'
          (encIn := encPair (encPair encCtx (encList encNat)) encUnary)
        exact ComputableInPolyTime.listGetDWithInput hb.fst'.snd' hb.snd' 0
      exact ComputableInPolyTime.mapWithInput (f := fun a j ↦ a.2.getD j 0)
        (ComputableInPolyTime.range.comp (hn.comp ha.fst')) hcell
    have hsubRows := ComputableInPolyTime.mapWithInput (f := takeRow) hrows htakeRow
    have hsubBits : ComputableInPolyTime
        (fun ctx : P.Input × (ℕ × ℕ) ↦
          encPair encUnary (encList (encList encNat))
            (ctx.2.1, (List.ofFn fun i ↦ List.ofFn fun j ↦ (ctx.1.matrix i j).val).map
              (takeRow ctx)))
        encCtx encBits :=
      (ComputableInPolyTime.of_eq (f := fun p ↦ encPair encUnary (encList (encList encNat)) p)
        (encIn := encPair encUnary (encList (encList encNat))) (encOut := encBits)
        (fun _ ↦ rfl)).comp (hn.prod hsubRows)
    let emptyBits : List Bool :=
      encPair encUnary (encList (encList encNat)) (0, List.replicate (r 0) [])
    have hbranch := ComputableInPolyTime.ite hcond hsubBits
      (ComputableInPolyTime.const (encOut := encBits) emptyBits)
    have henc_eq : ∀ ctx, encStreamSISOracle r q (prepare ctx) =
        if decide (ctx.2.1 ≤ B ctx.1.secParam) && decide (r ctx.2.1 = ctx.1.secParam) then
          encPair encUnary (encList (encList encNat))
            (ctx.2.1, (List.ofFn fun i ↦ List.ofFn fun j ↦ (ctx.1.matrix i j).val).map
              (takeRow ctx))
        else emptyBits := by
      intro ctx
      dsimp only [prepare, encStreamSISOracle, Function.Embedding.coeFn_mk]
      by_cases h : ctx.2.1 ≤ B ctx.1.secParam ∧ r ctx.2.1 = ctx.1.secParam
      · rw [dite_eq_left h, ite_eq_left (by simp [h.1, h.2])]
        simp only [encPair_apply, encBits, Function.Embedding.coeFn_mk, SIS.encodeMatrix]
        refine congrArg (frame (encUnary ctx.2.1) ++ ·) (congrArg (encList (encList encNat)) ?_)
        apply List.ext_getElem (by simp [P, vecSISParams, h.2])
        intro i hi₁ _
        have hir : i < r ctx.2.1 := by simpa using hi₁
        simp only [List.getElem_ofFn, List.getElem_map, takeRow]
        apply List.ext_getElem (by simp)
        intro j hj₁ _
        have hjn : j < ctx.2.1 := by simpa using hj₁
        have hjB : j < P.m ctx.1.secParam := lt_of_lt_of_le hjn h.1
        simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range]
        rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left hjB, Option.getD_some]
        have hcast_val : ∀ {a b : ℕ} [NeZero a] [NeZero b] (hab : a = b) (z : ZMod b),
            (ZMod.castHom (dvd_of_eq hab) (ZMod a) z).val = z.val := by
          intro a b _ _ hab z; subst hab; simp
        exact hcast_val (congrArg P.q h.2) _
      · have hfalse : (decide (ctx.2.1 ≤ B ctx.1.secParam) &&
            decide (r ctx.2.1 = ctx.1.secParam)) = false := by
          simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
          by_cases h1 : ctx.2.1 ≤ B ctx.1.secParam
          · exact Or.inr fun h2 ↦ h ⟨h1, h2⟩
          · exact Or.inl h1
        rw [dite_eq_right h, hfalse]
        simp only [Bool.false_eq_true, ↓reduceIte, emptyBits, encPair_apply, encBits,
          Function.Embedding.coeFn_mk, SIS.encodeMatrix]
        refine congrArg (frame (encUnary 0) ++ ·) (congrArg (encList (encList encNat)) ?_)
        apply List.ext_getElem (by simp)
        intro i _ _
        simp only [List.getElem_ofFn, List.getElem_replicate]
        rfl
    exact hbranch.of_enc_eq fun ctx ↦ by
      dsimp only [encBits, Function.Embedding.refl_apply, Function.comp_apply]
      exact henc_eq ctx
  let encPost := encPair encCtx (encList (encPair encUnary encIntBin))
  have hpostList_comp : ComputableInPolyTime postList encPost (encList encIntBin) := by
    have hp := ComputableInPolyTime.id' (encIn := encPost)
    have hsec := SISParams.computableInPolyTime_secParam.comp hp.fst'.fst'
    have hn := hp.fst'.snd'.fst'
    have hround := hp.fst'.snd'.snd'
    have hsList := hp.snd'
    have hB := hB_comp.comp hsec
    have hzero := ComputableInPolyTime.replicate hB
      (ComputableInPolyTime.const (encOut := encIntBin) (0 : ℤ))
    have hc1 := ComputableInPolyTime.unary_le' hn hB
    have hc2 := ComputableInPolyTime.unary_eq' (hr_comp.comp hn) hsec
    have hc3 := ComputableInPolyTime.unary_lt' hround (hrounds_comp.comp hn)
    have hcond := ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' hc1 hc2) hc3
    have hprefLen := ComputableInPolyTime.unary_min.comp
      ((ComputableInPolyTime.unary_add' hround (ComputableInPolyTime.const 1)).prod
        ((ComputableInPolyTime.length_list (encPair encUnary encIntBin)).comp hsList))
    let getEntry : ((P.Input × (ℕ × ℕ)) × List (ℕ × ℤ)) → ℕ → ℕ × ℤ := fun a t ↦
      a.2.getD t (0, 0)
    have hgetEntry : ComputableInPolyTime
        (fun b : (((P.Input × (ℕ × ℕ)) × List (ℕ × ℤ)) × ℕ) ↦ getEntry b.1 b.2)
        (encPair encPost encUnary) (encPair encUnary encIntBin) := by
      have hb := ComputableInPolyTime.id' (encIn := encPair encPost encUnary)
      exact ComputableInPolyTime.listGetDWithInput (hsList.comp hb.fst') hb.snd' (0, 0)
    have hpref := ComputableInPolyTime.mapWithInput (f := getEntry)
      (ComputableInPolyTime.range.comp hprefLen) hgetEntry
    let coordFn : ((P.Input × (ℕ × ℕ)) × List (ℕ × ℤ)) → ℕ → ℤ := fun a j ↦
      let pref := (List.range (min (a.1.2.2 + 1) a.2.length)).map fun t ↦ a.2.getD t (0, 0)
      if j < a.1.2.1 then (pref.map fun u ↦ if u.1 = j then u.2 else 0).sum else 0
    have hcoord : ComputableInPolyTime
        (fun b : (((P.Input × (ℕ × ℕ)) × List (ℕ × ℤ)) × ℕ) ↦ coordFn b.1 b.2)
        (encPair encPost encUnary) encIntBin := by
      let encB := encPair encPost encUnary
      have hb := ComputableInPolyTime.id' (encIn := encB)
      have hlt := ComputableInPolyTime.unary_lt' hb.snd' (hn.comp hb.fst')
      have hterm : ComputableInPolyTime
          (fun c : ((((P.Input × (ℕ × ℕ)) × List (ℕ × ℤ)) × ℕ) × (ℕ × ℤ)) ↦
            if c.2.1 = c.1.2 then c.2.2 else 0)
          (encPair encB (encPair encUnary encIntBin)) encIntBin := by
        have hc := ComputableInPolyTime.id' (encIn := encPair encB (encPair encUnary encIntBin))
        have heq := ComputableInPolyTime.unary_eq' hc.snd'.fst' (hb.snd'.comp hc.fst')
        exact (heq.ite_decide hc.snd'.snd' (ComputableInPolyTime.const (0 : ℤ))).of_enc_eq
          fun _ ↦ rfl
      have hmapped := ComputableInPolyTime.mapWithInput
        (f := fun (b : ((P.Input × (ℕ × ℕ)) × List (ℕ × ℤ)) × ℕ) (u : ℕ × ℤ) ↦
          if u.1 = b.2 then u.2 else 0)
        (hpref.comp hb.fst') hterm
      have hsum := ComputableInPolyTime.intBin_sum.comp hmapped
      exact (hlt.ite_decide hsum (ComputableInPolyTime.const (0 : ℤ))).of_enc_eq fun _ ↦ rfl
    have hxVec := ComputableInPolyTime.mapWithInput (f := coordFn)
      (ComputableInPolyTime.range.comp hB) hcoord
    let boundTest : ((P.Input × (ℕ × ℕ)) × List (ℕ × ℤ)) → ℤ → Bool := fun a v ↦
      decide (-(β_in a.1.2.1 : ℤ) ≤ v ∧ v ≤ (β_in a.1.2.1 : ℤ))
    have hboundTest : ComputableInPolyTime
        (fun b : (((P.Input × (ℕ × ℕ)) × List (ℕ × ℤ)) × ℤ) ↦ boundTest b.1 b.2)
        (encPair encPost encIntBin) encBool := by
      have hb := ComputableInPolyTime.id' (encIn := encPair encPost encIntBin)
      have hβz := ComputableInPolyTime.intBin_natCast.comp (hβ_in_comp.comp (hn.comp hb.fst'))
      have hneg := ComputableInPolyTime.intBin_neg.comp hβz
      have h1 := ComputableInPolyTime.intBin_le' hneg hb.snd'
      have h2 := ComputableInPolyTime.intBin_le' hb.snd' hβz
      exact (ComputableInPolyTime.bool_and' h1 h2).of_enc_eq fun _ ↦ by
        simp [boundTest]
    have hall := ComputableInPolyTime.allWithInput (test := boundTest) hxVec hboundTest
    have hinner := ComputableInPolyTime.ite hall hxVec hzero
    refine (ComputableInPolyTime.ite hcond hinner hzero).of_enc_eq fun ctx ↦ ?_
    congr 1
    dsimp only [postList, coordFn, getEntry, boundTest, Function.comp_apply]
    by_cases h1 : ctx.1.2.1 ≤ B ctx.1.1.secParam ∧ r ctx.1.2.1 = ctx.1.1.secParam ∧
        ctx.1.2.2 < rounds ctx.1.2.1
    · simp only [h1, decide_true, Bool.and_self, ↓reduceIte]
      rfl
    · have hb0 : (decide (ctx.1.2.1 ≤ B ctx.1.1.secParam) &&
          decide (r ctx.1.2.1 = ctx.1.1.secParam) &&
          decide (ctx.1.2.2 < rounds ctx.1.2.1)) = false := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
        by_cases ha : ctx.1.2.1 ≤ B ctx.1.1.secParam
        · by_cases hb : r ctx.1.2.1 = ctx.1.1.secParam
          · exact Or.inr fun hc ↦ h1 ⟨ha, hb, hc⟩
          · exact Or.inl (Or.inr hb)
        · exact Or.inl (Or.inl ha)
      simp only [h1, hb0, Bool.false_eq_true, ↓reduceIte]
  -- Step 1: PPT sampling of `(x, (n_idx, round_idx))`.
  let step1 : P.Input → ProbComp (P.Input × (ℕ × ℕ)) := fun x ↦ do
    let n_idx ← ProbComp.sampleDyadicIndex (B x.secParam)
    let round_idx ← ProbComp.sampleDyadicIndex (roundsCap x.secParam)
    return (x, (n_idx, round_idx))
  have hstep1_ppt : IsPPTOn P.encInput encCtx step1 := by
    have hn_ppt : IsPPTOn P.encInput encUnary (fun x ↦ ProbComp.sampleDyadicIndex (B x.secParam)) :=
      isPPTOn_sampleDyadicIndex (hB_comp.comp SISParams.computableInPolyTime_secParam)
    have hpair1 := hn_ppt.keep_input
    have hr_ppt : IsPPTOn (encPair P.encInput encUnary) encUnary
        (fun a : P.Input × ℕ ↦ ProbComp.sampleDyadicIndex (roundsCap a.1.secParam)) :=
      isPPTOn_sampleDyadicIndex (hroundsCap_comp.comp
        (SISParams.computableInPolyTime_secParam.comp (ComputableInPolyTime.fst _ _)))
    have hpair2 := hpair1.bind hr_ppt.keep_input
    have hreassoc : ComputableInPolyTime
        (fun a : (P.Input × ℕ) × ℕ ↦ (a.1.1, (a.1.2, a.2)))
        (encPair (encPair P.encInput encUnary) encUnary) encCtx := by
      have ha := ComputableInPolyTime.id' (encIn := encPair (encPair P.encInput encUnary) encUnary)
      exact ha.fst'.fst'.prod (ha.fst'.snd'.prod ha.snd')
    refine (hpair2.map hreassoc).congr fun x ↦ ?_
    simp [step1]
  obtain ⟨t1, ht1_poly, ht1_comp⟩ := isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp hstep1_ppt
  -- Bound input length `(P.encInput x).length ≤ B_in x.secParam`.
  let B_in : ℕ → ℕ := fun κ ↦
    2 * κ + 2 + P.n κ * (2 * (P.m κ * (2 * (P.q κ + 1) + 2)) + 2) + 4
  have hB_in_poly : PolynomiallyBounded B_in := by
    have hq1 : PolynomiallyBounded (fun κ ↦ 2 * (P.q κ + 1) + 2) :=
      ((PolynomiallyBounded.const 2).mul (hP.q_poly.add (.const 1))).add (.const 2)
    have hrow : PolynomiallyBounded (fun κ ↦ 2 * (P.m κ * (2 * (P.q κ + 1) + 2)) + 2) :=
      ((PolynomiallyBounded.const 2).mul (hP.m_poly.mul hq1)).add (.const 2)
    exact ((((PolynomiallyBounded.const 2).mul PolynomiallyBounded.id).add (.const 2)).add
      (PolynomiallyBounded.id.mul hrow)).add (.const 4)
  have hB_in : ∀ x : P.Input, (P.encInput x).length ≤ B_in x.secParam := by
    intro x
    have hrow_len : ∀ i : Fin (P.n x.secParam),
        (encList encNat (List.ofFn fun j ↦ (x.matrix i j).val)).length ≤
          P.m x.secParam * (2 * (P.q x.secParam + 1) + 2) := fun i ↦ by
      simpa only [List.length_ofFn] using
        length_encList_le encNat (P.q x.secParam + 1) (List.ofFn fun j ↦ (x.matrix i j).val)
          fun v hv ↦ by
            rcases List.mem_ofFn.mp hv with ⟨j, rfl⟩
            have hlt : (x.matrix i j).val < P.q x.secParam := ZMod.val_lt _
            have hsz := Nat.size_le_self (x.matrix i j).val
            simp only [encNat_apply, Nat.size_eq_bits_len] at hsz ⊢; omega
    have hmat_len : (SIS.encodeMatrix x.matrix).length ≤
        P.n x.secParam * (2 * (P.m x.secParam * (2 * (P.q x.secParam + 1) + 2)) + 2) := by
      unfold SIS.encodeMatrix
      simpa only [List.length_ofFn] using
        length_encList_le (encList encNat) (P.m x.secParam * (2 * (P.q x.secParam + 1) + 2))
          (List.ofFn fun i ↦ List.ofFn fun j ↦ (x.matrix i j).val) fun row hr ↦ by
            rcases List.mem_ofFn.mp hr with ⟨i, rfl⟩; exact hrow_len i
    rw [SISParams.encInput_apply, List.length_append, length_frame, encUnary_apply,
      List.length_replicate]
    dsimp only [B_in]; omega
  -- Step 2 & Step 3 time bounds via `exists_computableInO`.
  obtain ⟨Tprep, Sprep, hTprep, _, hprepO⟩ := hprepare_comp.exists_computableInO
  obtain ⟨c_prep, hprep_ts, _⟩ := hprepO
  have hstep2_raw := hAdv_time.preprocess hprep_ts
  obtain ⟨ck, dk, hstep2_keep⟩ := computesInTimeOn_keep_input hstep2_raw
  obtain ⟨Tpost, Spost, hTpost, _, hpostO⟩ := hpostList_comp.exists_computableInO
  obtain ⟨c_post, hpost_ts, _⟩ := hpostO
  have hctx_len : ∀ (x : P.Input) (n_idx round_idx : ℕ),
      n_idx < dyadicSize (B x.secParam) → round_idx < dyadicSize (roundsCap x.secParam) →
      (encCtx (x, (n_idx, round_idx))).length ≤
        2 * B_in x.secParam + 2 + 2 * (2 * (B x.secParam + 1)) + 2 +
          2 * (roundsCap x.secParam + 1) := by
    intro x n_idx round_idx hn_lt hr_lt
    simp only [encCtx, encPair_apply, List.length_append, length_frame, encUnary_apply,
      List.length_replicate]
    have h1 := hB_in x
    have h2 : n_idx ≤ 2 * (B x.secParam + 1) := le_trans (Nat.le_of_lt hn_lt) (dyadicSize_le _)
    have h3 : round_idx ≤ 2 * (roundsCap x.secParam + 1) :=
      le_trans (Nat.le_of_lt hr_lt) (dyadicSize_le _)
    omega
  let B_ctx : ℕ → ℕ := fun κ ↦
    2 * B_in κ + 2 + 2 * (2 * (B κ + 1)) + 2 + 2 * (roundsCap κ + 1)
  have hB_ctx_poly : PolynomiallyBounded B_ctx :=
    (((((PolynomiallyBounded.const 2).mul hB_in_poly).add (.const 2)).add
      ((PolynomiallyBounded.const 2).mul
        ((PolynomiallyBounded.const 2).mul (hB_poly.add (.const 1))))).add (.const 2)).add
      ((PolynomiallyBounded.const 2).mul (hroundsCap_poly.add (.const 1)))
  let B_str : ℕ → ℕ := fun κ ↦
    roundsCap κ * (4 * B κ + 2 * (β_cap κ + 4) + 12) + 2
  have hB_str_poly : PolynomiallyBounded B_str :=
    (hroundsCap_poly.mul
      ((((PolynomiallyBounded.const 4).mul hB_poly).add
        ((PolynomiallyBounded.const 2).mul (hβ_cap_poly.add (.const 4)))).add (.const 12))).add
      (.const 2)
  let B_post : ℕ → ℕ := fun κ ↦ 2 * B_ctx κ + 2 + B_str κ
  have hB_post_poly : PolynomiallyBounded B_post :=
    (((PolynomiallyBounded.const 2).mul hB_ctx_poly).add (.const 2)).add hB_str_poly
  obtain ⟨c1, d1, ht1_le⟩ := ht1_poly.exists_le
  obtain ⟨c2, d2, hprep_le⟩ := hTprep.exists_le
  obtain ⟨c3, d3, hpost_le⟩ := hTpost.exists_le
  -- Define the `o(2^κ)` adversary-time wrapper `T_wrap κ`.
  let T_wrap : ℕ → ℕ := fun κ ↦
    t_adv 0 + ((List.range (B κ + 1)).map fun n ↦ if r n = κ then t_adv n else 0).foldl max 0
  have hT_wrap_ge : ∀ ctx : P.Input × (ℕ × ℕ), t_adv (prepare ctx).1 ≤ T_wrap ctx.1.secParam := by
    intro ctx
    dsimp only [prepare, T_wrap]
    split_ifs with h
    · have hmem : t_adv ctx.2.1 ∈
          ((List.range (B ctx.1.secParam + 1)).map fun n ↦
            if r n = ctx.1.secParam then t_adv n else 0) :=
        List.mem_map.mpr ⟨ctx.2.1, List.mem_range.mpr (by omega), by simp [h.2]⟩
      have hfold : ∀ (l : List ℕ) (acc v : ℕ), v ∈ l → v ≤ l.foldl max acc := by
        intro l
        induction l with
        | nil => intro _ _ hv; simp at hv
        | cons a as ih =>
          intro acc v hv
          simp only [List.foldl_cons]
          rcases List.mem_cons.mp hv with rfl | hvas
          · have hmono : ∀ (m : List ℕ) (x : ℕ), x ≤ m.foldl max x := by
              intro m
              induction m with
              | nil => intro _; exact le_rfl
              | cons b bs ihb => intro x; exact le_trans (le_max_left x b) (ihb (max x b))
            exact le_trans (le_max_right acc v) (hmono as (max acc v))
          · exact ih (max acc a) v hvas
      exact le_trans (hfold _ 0 _ hmem) (Nat.le_add_left _ _)
    · exact Nat.le_add_right _ _
  have hT_wrap_subexp : IsSubexpStep T_wrap := by
    intro ε hε
    have hε2 : 0 < ε / 2 := half_pos hε
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (ht_adv (ε / 2) hε2)
    let N₁ := max N₀ 1
    let K₀ := (N₁ + 1) * (Nat.clog 2 (N₁ + 2)) ^ 2 + 1
    have h2tend : Tendsto (fun κ : ℕ ↦ ((2 ^ κ : ℕ) : ℝ)) atTop atTop := by
      simpa using tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 2 by norm_num)
    filter_upwards [eventually_ge_atTop K₀,
      h2tend.eventually_ge_atTop ((t_adv 0 : ℝ) / (ε / 2))] with κ hκK hκ0
    have hfold_le : ∀ (l : List ℕ) (acc : ℕ) (M : ℝ),
        (acc : ℝ) ≤ M → (∀ v ∈ l, (v : ℝ) ≤ M) → ((l.foldl max acc : ℕ) : ℝ) ≤ M := by
      intro l
      induction l with
      | nil => intro acc M hacc _; exact hacc
      | cons a as ih =>
        intro acc M hacc hl
        simpa only [List.foldl_cons] using ih (max acc a) M
          (by rw [Nat.cast_max]; exact max_le hacc (hl a (by simp)))
          (fun v hv ↦ hl v (by simp [hv]))
    have hmax_le :
        ((((List.range (B κ + 1)).map fun n ↦ if r n = κ then t_adv n else 0).foldl max 0 : ℕ) :
          ℝ) ≤ (ε / 2) * ((2 ^ κ : ℕ) : ℝ) := by
      refine hfold_le _ 0 _ (by simp only [Nat.cast_zero]; positivity) fun v hv ↦ ?_
      rcases List.mem_map.mp hv with ⟨n, _, rfl⟩
      split_ifs with hrn
      · have hn_ge : N₁ ≤ n := by
          by_contra hlt
          push Not at hlt
          have hkn : k n + 1 ≤ N₁ := by have := hk_le n; omega
          have hclog : Nat.clog 2 (n + 2) ≤ Nat.clog 2 (N₁ + 2) :=
            Nat.clog_mono_right 2 (by omega)
          have hr_small : r n ≤ (N₁ + 1) * (Nat.clog 2 (N₁ + 2)) ^ 2 :=
            Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hclog 2)
          omega
        have h1 := hN₀ n (le_trans (le_max_left _ _) hn_ge)
        have hnk : (n : ℝ) ^ (k n) ≤ ((2 ^ κ : ℕ) : ℝ) := by
          have hnat : n ^ k n ≤ 2 ^ κ := by
            have hle2 : n ≤ 2 ^ Nat.clog 2 (n + 2) :=
              le_trans (Nat.le_add_right n 2) (Nat.le_pow_clog one_lt_two (n + 2))
            have hpow : n ^ k n ≤ 2 ^ (Nat.clog 2 (n + 2) * k n) := by
              rw [pow_mul]; exact Nat.pow_le_pow_left hle2 (k n)
            have hexp : Nat.clog 2 (n + 2) * k n ≤ r n := by
              have hL2 : Nat.clog 2 (n + 2) ≤ (Nat.clog 2 (n + 2)) ^ 2 := by
                rw [sq]; exact Nat.le_mul_self _
              calc Nat.clog 2 (n + 2) * k n = k n * Nat.clog 2 (n + 2) := Nat.mul_comm _ _
                _ ≤ (k n + 1) * (Nat.clog 2 (n + 2)) ^ 2 := Nat.mul_le_mul (Nat.le_succ _) hL2
            rw [← hrn]; exact hpow.trans (Nat.pow_le_pow_right (by norm_num) hexp)
          exact_mod_cast hnat
        exact h1.trans (mul_le_mul_of_nonneg_left hnk hε2.le)
      · simp only [Nat.cast_zero]; positivity
    have ht0_le : (t_adv 0 : ℝ) ≤ (ε / 2) * ((2 ^ κ : ℕ) : ℝ) := by
      have := mul_le_mul_of_nonneg_left hκ0 hε2.le
      rwa [mul_div_cancel₀ _ hε2.ne'] at this
    dsimp only [T_wrap]
    rw [Nat.cast_add]
    linarith
  let poly_s2 : ℕ → ℕ := fun κ ↦
    ck * (B_ctx κ + 1) ^ dk + (2 * (c_prep * (c2 * (B_ctx κ + 1) ^ d2 + 1)) + 4)
  let poly_s3 : ℕ → ℕ := fun κ ↦ c_post * (c3 * (B_post κ + 1) ^ d3 + 1)
  let poly_s1 : ℕ → ℕ := fun κ ↦ c1 * (B_in κ + 1) ^ d1
  let t_gen : ℕ → ℕ := fun κ ↦
    2 * poly_s1 κ + (2 * (poly_s2 κ + T_wrap κ) + poly_s3 κ + 4) + 4
  have ht_gen_subexp : IsSubexpStep t_gen := by
    have hpoly_part :
        PolynomiallyBounded (fun κ ↦ 2 * poly_s1 κ + 2 * poly_s2 κ + poly_s3 κ + 8) := by
      have hp1 : PolynomiallyBounded poly_s1 :=
        (PolynomiallyBounded.const c1).mul ((hB_in_poly.add (.const 1)).pow d1)
      have hp2 : PolynomiallyBounded poly_s2 :=
        ((PolynomiallyBounded.const ck).mul ((hB_ctx_poly.add (.const 1)).pow dk)).add
          (((PolynomiallyBounded.const 2).mul ((PolynomiallyBounded.const c_prep).mul
            (((PolynomiallyBounded.const c2).mul ((hB_ctx_poly.add (.const 1)).pow d2)).add
              (.const 1)))).add (.const 4))
      have hp3 : PolynomiallyBounded poly_s3 :=
        (PolynomiallyBounded.const c_post).mul
          (((PolynomiallyBounded.const c3).mul ((hB_post_poly.add (.const 1)).pow d3)).add
            (.const 1))
      exact ((((PolynomiallyBounded.const 2).mul hp1).add
        ((PolynomiallyBounded.const 2).mul hp2)).add hp3).add (.const 8)
    have hpoly_sub : IsSubexpStep (fun κ ↦ 2 * poly_s1 κ + 2 * poly_s2 κ + poly_s3 κ + 8) := by
      have h0 : IsLittleOOf (fun _ ↦ 0) id := fun c hc ↦
        Eventually.of_forall fun n ↦ by simp only [CharP.cast_eq_zero]; positivity
      refine isLittleOOf_mono (Eventually.of_forall fun κ ↦ ?_)
        (isSubexpStep_two_pow_mul_poly h0 hpoly_part)
      simp
    have hsum := isLittleOOf_add hpoly_sub (isLittleOOf_const_mul 2 hT_wrap_subexp)
    refine isLittleOOf_mono (Eventually.of_forall fun κ ↦ ?_) hsum
    dsimp only [t_gen]
    omega
  have hstep23 : ComputesInTimeOn encCtx (encList encIntBin)
      (fun ctx ↦ 2 * (ck * ((encCtx ctx).length + 1) ^ dk +
        (2 * (c_prep * (Tprep ctx + 1)) + t_adv (prepare ctx).1 + 4)) +
        c_post * (c3 * (2 * (encCtx ctx).length + 2 + B_str ctx.1.secParam + 1) ^ d3 + 1) + 4)
      (fun ctx ↦ postList <$> (fun sList ↦ (ctx, sList)) <$>
        (List.map encodeTurnstileUpdate) <$>
          whiteBoxStreamGen A Adv rounds (prepare ctx).1 (prepare ctx).2) := by
    refine hstep2_keep.map hpost_ts
      (tf' := fun ctx ↦
        c_post * (c3 * (2 * (encCtx ctx).length + 2 + B_str ctx.1.secParam + 1) ^ d3 + 1))
      fun ctx b hb ↦ ?_
    rw [ProbComp.eval_map, PMF.mem_support_map_iff] at hb
    rcases hb with ⟨sList, hsList, rfl⟩
    rw [ProbComp.eval_map, PMF.mem_support_map_iff] at hsList
    rcases hsList with ⟨s, hs, rfl⟩
    have hplen : (prepare ctx).1 ≤ B ctx.1.secParam := by
      dsimp only [prepare]
      split_ifs with h
      · exact h.1
      · exact Nat.zero_le _
    obtain ⟨hslen, hsupd⟩ := whiteBoxStreamGen_length_and_mem A Adv rounds
      (fun n u ↦ |u.delta| ≤ (β_in n : ℤ)) hAdv_upd (prepare ctx).1 (prepare ctx).2 s hs
    have hsupd_cap : ∀ u ∈ s, |u.delta| ≤ (β_cap ctx.1.secParam : ℤ) :=
      fun u hu ↦ (hsupd u hu).trans (Int.ofNat_le.mpr (hβ_le _ _ hplen))
    have hstr_len : (encList (encPair encUnary encIntBin)
        (s.map encodeTurnstileUpdate)).length ≤ B_str ctx.1.secParam := by
      have h1 := encList_turnstile_length_le hplen hsupd_cap
      rw [hslen] at h1
      have hrm : rounds (prepare ctx).1 ≤ roundsCap ctx.1.secParam := hroundsCap_le _ _ hplen
      exact h1.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hrm) 2)
    have hpost_in_le : (encPost (ctx, s.map encodeTurnstileUpdate)).length ≤
        2 * (encCtx ctx).length + 2 + B_str ctx.1.secParam := by
      simp only [encPost, encPair_apply, List.length_append, length_frame]
      omega
    have hTle : Tpost (ctx, s.map encodeTurnstileUpdate) ≤
        c3 * (2 * (encCtx ctx).length + 2 + B_str ctx.1.secParam + 1) ^ d3 :=
      (hpost_le _).trans (Nat.mul_le_mul_left c3 (Nat.pow_le_pow_left (by omega) d3))
    exact Nat.mul_le_mul_left c_post (Nat.add_le_add_right hTle 1)
  have hbind := ht1_comp.bind hstep23
    (t₂' := fun x ↦ 2 * (poly_s2 x.secParam + T_wrap x.secParam) + poly_s3 x.secParam + 4)
    (fun x ctx hctx ↦ by
      simp only [step1, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
        PMF.mem_support_pure_iff, ProbComp.eval_sampleDyadicIndex, PMF.mem_support_map_iff] at hctx
      rcases hctx with ⟨n_idx, ⟨ni, _, rfl⟩, round_idx, ⟨ri, _, rfl⟩, rfl⟩
      have hcl : (encCtx (x, (ni.val, ri.val))).length ≤ B_ctx x.secParam :=
        hctx_len x ni.val ri.val ni.isLt ri.isLt
      have h1 : ck * ((encCtx (x, (ni.val, ri.val))).length + 1) ^ dk ≤
          ck * (B_ctx x.secParam + 1) ^ dk :=
        Nat.mul_le_mul_left ck (Nat.pow_le_pow_left (by omega) dk)
      have h2 : c_prep * (Tprep (x, (ni.val, ri.val)) + 1) ≤
          c_prep * (c2 * (B_ctx x.secParam + 1) ^ d2 + 1) :=
        Nat.mul_le_mul_left c_prep (Nat.add_le_add_right
          ((hprep_le _).trans (Nat.mul_le_mul_left c2 (Nat.pow_le_pow_left (by omega) d2))) 1)
      have h3 : t_adv (prepare (x, (ni.val, ri.val))).1 ≤ T_wrap x.secParam :=
        hT_wrap_ge (x, (ni.val, ri.val))
      have h4 : c_post * (c3 * (2 * (encCtx (x, (ni.val, ri.val))).length + 2 +
            B_str x.secParam + 1) ^ d3 + 1) ≤ poly_s3 x.secParam :=
        Nat.mul_le_mul_left c_post (Nat.add_le_add_right
          (Nat.mul_le_mul_left c3 (Nat.pow_le_pow_left (by dsimp only [B_post]; omega) d3)) 1)
      dsimp only [poly_s2]; omega)
  have hGenP_time : ComputesInTimeOn P.encInput encBits (fun x ↦ t_gen x.secParam)
      (fun x ↦ SIS.encodeVec <$> GenP x.secParam x.matrix) := by
    have hmono : ComputesInTimeOn P.encInput (encList encIntBin) (fun x ↦ t_gen x.secParam)
        (fun x ↦ do
          let ctx ← step1 x
          postList <$> (fun sList ↦ (ctx, sList)) <$>
            (List.map encodeTurnstileUpdate) <$>
              whiteBoxStreamGen A Adv rounds (prepare ctx).1 (prepare ctx).2) :=
      hbind.mono fun x ↦ by
        have h1 : t1 x ≤ poly_s1 x.secParam :=
          (ht1_le x).trans
            (Nat.mul_le_mul_left c1 (Nat.pow_le_pow_left (by have := hB_in x; omega) d1))
        dsimp only [t_gen]; omega
    rw [computesInTimeOn_iff_encoded] at hmono
    refine hmono.congr fun x ↦ ?_
    cases x with
    | mk κ A_full =>
      simp only [GenP, step1, bind_assoc, ProbComp.eval_bind, ProbComp.eval_map,
        ProbComp.eval_pure, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
      congr 1; funext n_idx; congr 1; funext round_idx; congr 1; funext s
      refine congrArg PMF.pure (congrArg (encList encIntBin) ?_)
      have hlen := hpostList_len ((⟨κ, A_full⟩, (n_idx, round_idx)), s.map encodeTurnstileUpdate)
      apply List.ext_getElem (by rw [List.length_ofFn, hlen]; rfl)
      intro j hj₁ _
      simp only [List.getElem_ofFn]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj₁]
      rfl
  -- Apply `lem_vec` (Lemma 2.4) on `P` and `GenP`.
  have hlem := lem_vec P hP hSIS hPm_comp hPq_comp hPβ_comp hβ_cap_poly hβ_cap_comp
    computableInPolyTime_kCap kCap_mul_log_o (vecSISParams_norm_le B β_cap)
    GenP hGenP_bound ht_gen_subexp hGenP_time
  let evSIS : ℕ → PMF Bool := fun κ ↦ ProbComp.eval do
    let A_full ← ProbComp.uniform (Matrix (Fin (P.n κ)) (Fin (P.m κ)) (ZMod (P.q κ)))
    let x ← GenP κ A_full
    return @decide (∃ y : Fin (P.m κ) → ℤ,
      InEntryBound (β_cap κ) y ∧ IsKSparse (kCap κ) y ∧
      (Int.cast ∘ x : Fin (P.m κ) → ZMod (P.q κ)) ≠ Int.cast ∘ y ∧
      ajtaiHash A_full x = ajtaiHash A_full y) (Classical.propDecidable _)
  let evStream : (n i : ℕ) → PMF Bool := fun n i ↦ ProbComp.eval do
    let O ← ProbComp.uniform (Matrix (Fin (r n)) (Fin n) (ZMod (q n)))
    let s ← whiteBoxStreamGen A Adv rounds n O
    return @decide (StreamInEntryBound (β_in n) s ∧
      HasKSparseCollision O (β_in n) (k n) (streamVec (s.take (i + 1))))
      (Classical.propDecidable _)
  have hbound_n : ∀ n : ℕ,
      (∑ i ∈ Finset.range (rounds n), Game.succProbability (evStream n i)) ≤
        ((dyadicSize (B (r n)) * dyadicSize (roundsCap (r n)) : ℕ) : ℝ≥0) *
          Game.succProbability (evSIS (r n)) := by
    intro n
    let κ := r n
    have hnB : n ≤ B κ := hB_ge n
    have hn_dy : n < dyadicSize (B κ) := lt_of_le_of_lt hnB (lt_dyadicSize (B κ))
    have hrm_le : rounds n ≤ roundsCap κ := hroundsCap_le κ n hnB
    have hdyB_ne0 : (dyadicSize (B κ) : ENNReal) ≠ 0 := by exact_mod_cast (dyadicSize_pos _).ne'
    have hdyB_top : (dyadicSize (B κ) : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
    have hdyR_ne0 : (dyadicSize (roundsCap κ) : ENNReal) ≠ 0 := by
      exact_mod_cast (dyadicSize_pos _).ne'
    have hdyR_top : (dyadicSize (roundsCap κ) : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
    have hsample_eq : ∀ {M m : ℕ} (hm : m < dyadicSize M),
        ProbComp.eval (ProbComp.sampleDyadicIndex M) m = (dyadicSize M : ENNReal)⁻¹ := by
      intro M m hm
      rw [ProbComp.eval_sampleDyadicIndex, PMF.map_apply,
        tsum_eq_single (⟨m, hm⟩ : Fin (dyadicSize M))]
      · simp [PMF.uniformOfFintype_apply]
      · intro j hj; simp [show m ≠ j.val from fun heq ↦ hj (Fin.ext heq.symm)]
    let restrict : Matrix (Fin (P.n κ)) (Fin (P.m κ)) (ZMod (P.q κ)) →
        Matrix (Fin (r n)) (Fin n) (ZMod (q n)) :=
      fun A_full row col ↦ A_full row ⟨col.val, lt_of_lt_of_le col.isLt hnB⟩
    have henn :
        ((dyadicSize (B κ) : ENNReal)⁻¹ * (dyadicSize (roundsCap κ) : ENNReal)⁻¹) *
          (∑ i ∈ Finset.range (rounds n), evStream n i true) ≤ evSIS κ true := by
      have hLHS_eq : ∀ i ∈ Finset.range (rounds n),
          evStream n i true =
            ∑' A_full : Matrix (Fin (P.n κ)) (Fin (P.m κ)) (ZMod (P.q κ)),
              PMF.uniformOfFintype (Matrix (Fin (P.n κ)) (Fin (P.m κ)) (ZMod (P.q κ))) A_full *
                ∑' s : List (TurnstileUpdate n),
                  ProbComp.eval (whiteBoxStreamGen A Adv rounds n (restrict A_full)) s *
                    (if StreamInEntryBound (β_in n) s ∧
                        HasKSparseCollision (restrict A_full) (β_in n) (k n)
                          (streamVec (s.take (i + 1))) then 1 else 0) := by
        intro i _
        have hunif : ProbComp.eval (ProbComp.uniform (Matrix (Fin (r n)) (Fin n) (ZMod (q n)))) =
            (PMF.uniformOfFintype (Matrix (Fin (P.n κ)) (Fin (P.m κ)) (ZMod (P.q κ)))).map
              restrict := by
          rw [ProbComp.eval_uniform]
          exact (uniform_matrix_restrict_cols (r := r n) (q := q n) hnB).symm
        simp only [evStream, ProbComp.eval_bind, ProbComp.eval_pure, hunif, PMF.bind_map,
          PMF.bind_apply, PMF.pure_apply, Function.comp_apply]
        refine tsum_congr fun A_full ↦ congrArg _ (tsum_congr fun s ↦ congrArg _ ?_)
        by_cases hcond : StreamInEntryBound (β_in n) s ∧
            HasKSparseCollision (restrict A_full) (β_in n) (k n) (streamVec (s.take (i + 1))) <;>
          simp [hcond]
      calc ((dyadicSize (B κ) : ENNReal)⁻¹ * (dyadicSize (roundsCap κ) : ENNReal)⁻¹) *
            ∑ i ∈ Finset.range (rounds n), evStream n i true
          = ∑' A_full : Matrix (Fin (P.n κ)) (Fin (P.m κ)) (ZMod (P.q κ)),
              PMF.uniformOfFintype (Matrix (Fin (P.n κ)) (Fin (P.m κ)) (ZMod (P.q κ))) A_full *
                ((dyadicSize (B κ) : ENNReal)⁻¹ *
                  ∑ i ∈ Finset.range (rounds n),
                    (dyadicSize (roundsCap κ) : ENNReal)⁻¹ *
                      ∑' s : List (TurnstileUpdate n),
                        ProbComp.eval (whiteBoxStreamGen A Adv rounds n (restrict A_full)) s *
                          (if StreamInEntryBound (β_in n) s ∧
                              HasKSparseCollision (restrict A_full) (β_in n) (k n)
                                (streamVec (s.take (i + 1))) then 1 else 0)) := by
            rw [Finset.sum_congr rfl hLHS_eq, ← Summable.tsum_finsetSum
              (fun _ _ ↦ CompleteLattice.summable), ← ENNReal.tsum_mul_left]
            refine tsum_congr fun A_full ↦ ?_
            rw [← Finset.mul_sum, ← Finset.mul_sum]
            ring
        _ ≤ evSIS κ true := by
            simp only [evSIS, GenP, bind_assoc, ProbComp.eval_bind, ProbComp.eval_pure,
              PMF.bind_apply, PMF.pure_apply, ProbComp.eval_uniform]
            refine tsum_le_tsum fun A_full ↦ mul_le_mul_right ?_ _
            refine le_trans ?_ (le_tsum _ n)
            rw [hsample_eq hn_dy]
            refine mul_le_mul_right ?_ _
            refine le_trans ?_ (sum_le_tsum (Finset.range (rounds n)))
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have hi_lt : i < rounds n := Finset.mem_range.mp hi
            have hi_dy : i < dyadicSize (roundsCap κ) :=
              lt_of_lt_of_le (lt_of_lt_of_le hi_lt hrm_le) (Nat.le_of_lt (lt_dyadicSize _))
            rw [hsample_eq hi_dy]
            refine mul_le_mul_right ?_ _
            have hprep_eq : prepare (⟨κ, A_full⟩, (n, i)) = ⟨n, restrict A_full⟩ := by
              dsimp only [prepare]
              rw [dite_eq_left ⟨hnB, rfl⟩]
              refine Sigma.ext rfl (heq_of_eq ?_)
              ext row col
              change (ZMod.castHom (dvd_of_eq rfl) (ZMod (q n)))
                (A_full row ⟨col.val, lt_of_lt_of_le col.isLt hnB⟩) =
                A_full row ⟨col.val, lt_of_lt_of_le col.isLt hnB⟩
              simp [ZMod.castHom_apply]
            generalize hp : prepare (⟨κ, A_full⟩, (n, i)) = p_eq
            have hp' : p_eq = ⟨n, restrict A_full⟩ := hp.symm.trans hprep_eq
            subst hp'
            refine tsum_le_tsum fun s ↦ ?_
            by_cases hs_supp : s ∈ (whiteBoxStreamGen A Adv rounds n (restrict A_full)).eval.support
            · refine mul_le_mul_right ?_ _
              obtain ⟨hslen, _⟩ := whiteBoxStreamGen_length_and_mem A Adv rounds
                (fun n u ↦ |u.delta| ≤ (β_in n : ℤ)) hAdv_upd n (restrict A_full) s hs_supp
              by_cases hgood : StreamInEntryBound (β_in n) s ∧
                  HasKSparseCollision (restrict A_full) (β_in n) (k n)
                    (streamVec (s.take (i + 1)))
              · rw [ite_eq_left hgood]
                obtain ⟨hvalid, y, hyb, hys, hyne, hyhash⟩ := hgood
                let x := streamVec (s.take (i + 1))
                have hxb : InEntryBound (β_in n) x := hvalid (i + 1) (by omega)
                have hx_eq : ∀ j : Fin (P.m κ),
                    (postList ((⟨κ, A_full⟩, (n, i)), s.map encodeTurnstileUpdate)).getD j.val 0 =
                      if hj : j.val < n then x ⟨j.val, hj⟩ else 0 := by
                  intro j
                  have hpref_eq :
                      ((List.range (min (i + 1) (s.map encodeTurnstileUpdate).length)).map fun t ↦
                        (s.map encodeTurnstileUpdate).getD t (0, 0)) =
                      (s.take (i + 1)).map encodeTurnstileUpdate := by
                    apply List.ext_getElem (by simp)
                    intro t ht₁ _
                    have ht_min : t < min (i + 1) s.length := by simpa using ht₁
                    simp only [List.getElem_map, List.getElem_range, List.getElem_take]
                    rw [List.getD_eq_getElem?_getD,
                      List.getElem?_eq_getElem (by simp; omega), Option.getD_some, List.getElem_map]
                  have hxVec_eq : ∀ m < B κ,
                      (if m < n then
                        (((List.range (min (i + 1) (s.map encodeTurnstileUpdate).length)).map
                          fun t ↦ (s.map encodeTurnstileUpdate).getD t (0, 0)).map
                          fun u ↦ if u.1 = m then u.2 else 0).sum
                      else 0) = if hm : m < n then x ⟨m, hm⟩ else 0 := by
                    intro m _; rw [hpref_eq]
                    by_cases hm : m < n
                    · simp only [hm, ↓reduceIte, ↓reduceDIte]
                      exact (streamVec_eq_sum_map (s.take (i + 1)) ⟨m, hm⟩).symm
                    · simp [hm]
                  have hall_true :
                      (((List.range (B κ)).map fun m ↦
                        if m < n then
                          (((List.range (min (i + 1) (s.map encodeTurnstileUpdate).length)).map
                            fun t ↦ (s.map encodeTurnstileUpdate).getD t (0, 0)).map
                            fun u ↦ if u.1 = m then u.2 else 0).sum
                        else 0).all fun v ↦
                          decide (-(β_in n : ℤ) ≤ v ∧ v ≤ (β_in n : ℤ))) = true := by
                    rw [List.all_eq_true]
                    intro v hv
                    rcases List.mem_map.mp hv with ⟨m, hm, rfl⟩
                    rw [hxVec_eq m (List.mem_range.mp hm)]
                    simp only [decide_eq_true_eq]
                    by_cases hmn : m < n
                    · simp only [hmn, ↓reduceDIte]; exact abs_le.mp (hxb ⟨m, hmn⟩)
                    · simp [hmn]
                  dsimp only [postList]
                  have hjB : j.val < B κ := j.isLt
                  rw [ite_eq_left ⟨hnB, rfl, hi_lt⟩, ite_eq_left hall_true,
                    List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hjB]
                  simp only [Option.map_some, Option.getD_some]
                  exact hxVec_eq j.val hjB
                let x_pad : Fin (P.m κ) → ℤ := fun j ↦
                  (postList ((⟨κ, A_full⟩, (n, i)), s.map encodeTurnstileUpdate)).getD j.val 0
                let y_pad : Fin (P.m κ) → ℤ := fun j ↦ if hj : j.val < n then y ⟨j.val, hj⟩ else 0
                have hx_pad_b : InEntryBound (β_cap κ) x_pad := fun j ↦ by
                  dsimp only [x_pad]; rw [hx_eq j]; split_ifs with hj
                  · exact (hxb ⟨j.val, hj⟩).trans (Int.ofNat_le.mpr (hβ_le κ n hnB))
                  · simp
                have hy_pad_b : InEntryBound (β_cap κ) y_pad := fun j ↦ by
                  dsimp only [y_pad]; split_ifs with hj
                  · exact (hyb ⟨j.val, hj⟩).trans (Int.ofNat_le.mpr (hβ_le κ n hnB))
                  · simp
                have hy_pad_s : IsKSparse (kCap κ) y_pad := by
                  have hsub : vecSupport y_pad ⊆
                      (vecSupport y).image (fun j : Fin n ↦
                        (⟨j.val, lt_of_lt_of_le j.isLt hnB⟩ : Fin (P.m κ))) := by
                    intro j hj
                    have hne : y_pad j ≠ 0 := (Finset.mem_filter.mp hj).2
                    have hj_lt : j.val < n := by
                      by_contra hge; exact hne (by simp [y_pad, hge])
                    exact Finset.mem_image.mpr ⟨⟨j.val, hj_lt⟩,
                      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [y_pad, hj_lt] using hne⟩,
                      rfl⟩
                  have hcard : (vecSupport y_pad).card ≤ (vecSupport y).card :=
                    (Finset.card_le_card hsub).trans Finset.card_image_le
                  exact le_trans hcard (le_trans hys (k_le_kCap hk_le n))
                have hne_pad : x_pad ≠ y_pad := fun heq ↦ hyne <| funext fun j ↦ by
                  let j' : Fin (P.m κ) := ⟨j.val, lt_of_lt_of_le j.isLt hnB⟩
                  have hjj := congrFun heq j'
                  dsimp only [x_pad] at hjj; rw [hx_eq j'] at hjj
                  simpa [j', y_pad, j.isLt] using hjj.symm
                have hne_mod :
                    (Int.cast ∘ x_pad : Fin (P.m κ) → ZMod (P.q κ)) ≠ Int.cast ∘ y_pad :=
                  fun hmod ↦ hne_pad ((intCast_eq_iff_of_two_mul_lt
                    (two_mul_lt_vecSISParams_q B β_cap κ) hx_pad_b hy_pad_b).mp hmod)
                have hhash_pad : ajtaiHash A_full x_pad = ajtaiHash A_full y_pad := by
                  have hrestrict_sum : ∀ (z : Fin n → ℤ) (z_pad : Fin (P.m κ) → ℤ),
                      (∀ j : Fin (P.m κ),
                        z_pad j = if hj : j.val < n then z ⟨j.val, hj⟩ else 0) →
                      ajtaiHash A_full z_pad = ajtaiHash (restrict A_full) z := by
                    intro z z_pad hz
                    funext row
                    simp only [ajtaiHash, Matrix.mulVec, dotProduct, Function.comp_apply]
                    have hsub : ∑ j : Fin (P.m κ), A_full row j * (z_pad j : ZMod (P.q κ)) =
                        ∑ j ∈ Finset.univ.filter (fun j : Fin (P.m κ) ↦ j.val < n),
                          A_full row j * (z_pad j : ZMod (P.q κ)) := by
                      symm
                      refine Finset.sum_subset (Finset.subset_univ _) fun j _ hnot ↦ ?_
                      have hge : ¬ j.val < n := by simpa using hnot
                      rw [hz j, dite_eq_right hge, Int.cast_zero, mul_zero]
                    rw [hsub]
                    refine Finset.sum_bij (fun j hj ↦ ⟨j.val, (Finset.mem_filter.mp hj).2⟩)
                      (fun _ _ ↦ Finset.mem_univ _)
                      (fun a _ b _ h ↦ Fin.ext (congrArg (Fin.val : Fin n → ℕ) h))
                      (fun j _ ↦ ⟨⟨j.val, lt_of_lt_of_le j.isLt hnB⟩,
                        Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩) fun j hj ↦ ?_
                    rw [hz j, dite_eq_left (Finset.mem_filter.mp hj).2]
                  rw [hrestrict_sum x x_pad hx_eq, hrestrict_sum y y_pad (fun _ ↦ rfl), hyhash]
                have hex : ∃ y : Fin (P.m κ) → ℤ,
                    InEntryBound (β_cap κ) y ∧ IsKSparse (kCap κ) y ∧
                    (Int.cast ∘ x_pad : Fin (P.m κ) → ZMod (P.q κ)) ≠ Int.cast ∘ y ∧
                    ajtaiHash A_full x_pad = ajtaiHash A_full y :=
                  ⟨y_pad, hy_pad_b, hy_pad_s, hne_mod, hhash_pad⟩
                refine le_trans ?_ (le_tsum _ x_pad)
                have hdec : (true = @decide (∃ y : Fin (P.m κ) → ℤ,
                    InEntryBound (β_cap κ) y ∧ IsKSparse (kCap κ) y ∧
                    (Int.cast ∘ x_pad : Fin (P.m κ) → ZMod (P.q κ)) ≠ Int.cast ∘ y ∧
                    ajtaiHash A_full x_pad = ajtaiHash A_full y) (Classical.propDecidable _)) := by
                  rw [eq_comm, decide_eq_true_eq]; exact hex
                have hself : x_pad = fun j : Fin (P.m κ) ↦
                    (postList ((⟨κ, A_full⟩, (n, i)), s.map encodeTurnstileUpdate)).getD j.val 0 :=
                  rfl
                rw [ite_eq_left hself, ite_eq_left hdec, mul_one]
              · rw [ite_eq_right hgood]; exact zero_le
            · have h0 : (whiteBoxStreamGen A Adv rounds n (restrict A_full)).eval s = 0 := by
                by_contra hne
                exact hs_supp ((PMF.mem_support_iff _ _).mpr hne)
              rw [h0, zero_mul, zero_mul]
    have hmul_enn :
        (∑ i ∈ Finset.range (rounds n), evStream n i true) ≤
        ((dyadicSize (B κ) * dyadicSize (roundsCap κ) : ℕ) : ENNReal) * evSIS κ true := by
      have h1 := mul_le_mul_right henn ((dyadicSize (B κ) * dyadicSize (roundsCap κ) : ℕ) : ENNReal)
      have hcancel :
          ((dyadicSize (B κ) * dyadicSize (roundsCap κ) : ℕ) : ENNReal) *
            ((dyadicSize (B κ) : ENNReal)⁻¹ * (dyadicSize (roundsCap κ) : ENNReal)⁻¹) = 1 := by
        rw [Nat.cast_mul, mul_assoc, ← mul_assoc (dyadicSize (roundsCap κ) : ENNReal),
          mul_comm (dyadicSize (roundsCap κ) : ENNReal) (dyadicSize (B κ) : ENNReal)⁻¹,
          mul_assoc, ENNReal.mul_inv_cancel hdyR_ne0 hdyR_top, mul_one,
          ENNReal.mul_inv_cancel hdyB_ne0 hdyB_top]
      rwa [← mul_assoc, hcancel, one_mul] at h1
    have hnn := ENNReal.toNNReal_mono
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (PMF.apply_ne_top _ _)) hmul_enn
    rw [ENNReal.toNNReal_sum (fun _ _ ↦ PMF.apply_ne_top _ _), ENNReal.toNNReal_mul,
      ENNReal.toNNReal_natCast] at hnn
    exact hnn
  have hr_tend : Tendsto r atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    obtain ⟨CB, EB, hCB⟩ := polynomiallyBounded_iff_le.mp hB_poly
    refine ⟨CB * (b + 1) ^ EB + 1, fun n hn ↦ ?_⟩
    by_contra hlt; push Not at hlt
    have h1 : n ≤ B (r n) := hB_ge n
    have h2 : B (r n) ≤ CB * (b + 1) ^ EB :=
      (hCB (r n)).trans (Nat.mul_le_mul_left CB (Nat.pow_le_pow_left (by omega) EB))
    omega
  have hcoll_r : Negligible fun n ↦ Game.succProbability (evSIS (r n)) :=
    hlem.comp_of_polynomial_bound hr_tend hB_poly (Eventually.of_forall hB_ge)
  have hr_poly : PolynomiallyBounded r := by
    have hclog_le : ∀ n, Nat.clog 2 (n + 2) ≤ n + 2 := fun n ↦
      (Nat.clog_le_iff_le_pow one_lt_two).mpr (Nat.le_of_lt Nat.lt_two_pow_self)
    refine polynomiallyBounded_of_le
      ((PolynomiallyBounded.id.add (.const 1)).mul ((PolynomiallyBounded.id.add (.const 2)).pow 2))
      fun n ↦ Nat.mul_le_mul (Nat.add_le_add_right (hk_le n) 1)
        (Nat.pow_le_pow_left (hclog_le n) 2)
  have hfac_poly :
      PolynomiallyBounded fun n ↦ dyadicSize (B (r n)) * dyadicSize (roundsCap (r n)) :=
    (dyadicSize_polynomiallyBounded.comp (hB_poly.comp hr_poly)).mul
      (dyadicSize_polynomiallyBounded.comp (hroundsCap_poly.comp hr_poly))
  exact negligible_of_le (hcoll_r.polynomiallyBounded_mul hfac_poly) hbound_n

end WhiteBoxReduction

end

end Papers.arxiv_2307_03529
