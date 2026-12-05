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

public import CslibFrontier.Computability.Probabilistic.Time
public import CslibFrontier.Computability.Streaming.Basic
public import CslibFrontier.Crypto.Computational.PseudorandomFunction
public import CslibFrontier.Crypto.Computational.SIS.Ajtai
public import CslibFrontier.Crypto.Computational.SIS.Ell2
public import CslibFrontier.Crypto.Negligible.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Holor
public import Mathlib.LinearAlgebra.Matrix.Rank

import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Probability.PMF.Bind
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for "Improved Algorithms for White-Box Adversarial Streams"

This module defines the turnstile streaming model, the white-box adversarial streaming model in
the random oracle model, asymptotic notation, and the Short Integer Solution (SIS) hardness
assumption from Ying Feng and David P. Woodruff, *"Improved Algorithms for White-Box Adversarial
Streams"* (`arXiv:2307.03529`).

Upstream declarations from `CslibFrontier` and `Mathlib` are reused directly:
- `Cslib.Streaming.Algorithm` and `Cslib.Streaming.Algorithm.SpaceLE` for one-pass streaming
  algorithms and bit-space complexity;
- `Cslib.Crypto.PseudorandomFunctionOver` and `Cslib.Crypto.PseudorandomFunction` for
  Definition (`def: prf`);
- `Cslib.Crypto.SIS.IsEll2Solution`, `Cslib.Crypto.sisEll2Experiment`,
  `Cslib.Crypto.sisEll2Advantage`, and `Cslib.Crypto.SISParams` for the SIS problem (Section 2.1);
- `Cslib.Crypto.Negligible` and `Cslib.PolynomiallyBounded` for asymptotic security;
- `Cslib.Probability.ComputesInTimeOn` for explicit-time multi-tape probabilistic Turing machine
  realizations;
- `Holor` and `Holor.CPRankMax` for tensor CP-rank (Definition 4.12).

## Main definitions

- `TurnstileUpdate`, `streamVec`, `InEntryBound`, `vecSupport`, `vecL0`, `IsKSparse`: turnstile
  vector streams, entry bounds, and sparsity.
- `matToVec`, `vecToMat`, `matNnz`, `matRank`, `IsRPCADecomp`, `IsCPRankLe`: matrix vectorization,
  exact integer-matrix rank, RPCA decomposition (Definition 4.8), and CP-rank (Definition 4.12).
- `WhiteBoxStreamingAlg`, `WhiteBoxAdversary`, `whiteBoxGame`, `whiteBoxWinProb`,
  `IsWhiteBoxRobust`: the interactive white-box adversarial streaming model (Section 1.1) in the
  random oracle model (Section 1.2).
- `IsPolySISParams`, `SISSubexpSolver`, `ExponentialSISHardness`, `Assumption2_3`: the
  exponential SIS hardness assumption (`asm:strong`, Section 2.2).
-/

public section

namespace Papers.arxiv_2307_03529

open Cslib Cslib.Crypto Cslib.Probability Cslib.Streaming
open Filter
open scoped NNReal

/-! ### Asymptotic Notation -/

/-- A function `f : ℕ → ℝ` is in `ω(g)` if for every `c > 0`, eventually `c * g k < f k`
(Section 3.1, Notation). -/
@[expose] def IsLittleOmega (f g : ℕ → ℝ) : Prop :=
  ∀ c : ℝ, 0 < c → ∀ᶠ k in atTop, c * g k < f k

/-- A step-count schedule `t : ℕ → ℕ` is `o(T)` if for every `c > 0`, eventually
`(t n : ℝ) ≤ c * (T n : ℝ)`. -/
@[expose] def IsLittleOOf (t T : ℕ → ℕ) : Prop :=
  ∀ c : ℝ, 0 < c → ∀ᶠ n in atTop, (t n : ℝ) ≤ c * (T n : ℝ)

/-- A step-count schedule `t : ℕ → ℕ` is `o(2^n)` (`IsLittleOOf t (2 ^ ·)`), matching the
adversary time bound in Assumption 2.3 (`asm:strong`). -/
abbrev IsSubexpStep (t : ℕ → ℕ) : Prop :=
  IsLittleOOf t (fun n ↦ 2 ^ n)

/-- `f(n) ∈ Õ(g(n))` (`f(n) ≤ C * g(n) * (log₂ n + 1)^d + C`), matching the footnote to
Theorem 1.2 (`thm:k-rec-1`). -/
@[expose] def IsTildeO (f g : ℕ → ℕ) : Prop :=
  ∃ C d : ℕ, ∀ n, f n ≤ C * g n * (Nat.log2 n + 1) ^ d + C

theorem isLittleOOf_add {t₁ t₂ T : ℕ → ℕ} (h₁ : IsLittleOOf t₁ T) (h₂ : IsLittleOOf t₂ T) :
    IsLittleOOf (fun n ↦ t₁ n + t₂ n) T := by
  intro c hc
  filter_upwards [h₁ (c / 2) (half_pos hc), h₂ (c / 2) (half_pos hc)] with n hn₁ hn₂
  push_cast
  linarith

theorem isLittleOOf_const_mul {t T : ℕ → ℕ} (k : ℕ) (h : IsLittleOOf t T) :
    IsLittleOOf (fun n ↦ k * t n) T := by
  intro c hc
  by_cases hk : k = 0
  · subst hk
    exact Eventually.of_forall fun n ↦ by
      simp only [zero_mul, CharP.cast_eq_zero]
      positivity
  · have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
    filter_upwards [h (c / k) (div_pos hc hkpos)] with n hn
    push_cast
    have hmul := mul_le_mul_of_nonneg_left hn hkpos.le
    have hcancel : (k : ℝ) * (c / (k : ℝ) * (T n : ℝ)) = c * (T n : ℝ) := by
      field_simp [hkpos.ne']
    linarith

theorem isLittleOOf_const_add {t T : ℕ → ℕ} (k : ℕ) (hT : Tendsto (fun n ↦ (T n : ℝ)) atTop atTop)
    (h : IsLittleOOf t T) :
    IsLittleOOf (fun n ↦ t n + k) T := by
  refine isLittleOOf_add h ?_
  intro c hc
  have hge := hT.eventually_ge_atTop ((k : ℝ) / c)
  filter_upwards [hge] with n hn
  have hmul := mul_le_mul_of_nonneg_left hn hc.le
  have hcancel : c * ((k : ℝ) / c) = (k : ℝ) := mul_div_cancel₀ _ hc.ne'
  linarith

theorem isLittleOOf_mono {t₁ t₂ T : ℕ → ℕ} (hle : ∀ᶠ n in atTop, t₁ n ≤ t₂ n)
    (h₂ : IsLittleOOf t₂ T) : IsLittleOOf t₁ T := by
  intro c hc
  filter_upwards [hle, h₂ c hc] with n hn₁ hn₂
  exact (Nat.cast_le.mpr hn₁).trans hn₂

theorem isLittleOOf_trans_le {t T₁ T₂ : ℕ → ℕ} (hle : ∀ᶠ n in atTop, T₁ n ≤ T₂ n)
    (h₁ : IsLittleOOf t T₁) : IsLittleOOf t T₂ := by
  intro c hc
  filter_upwards [hle, h₁ c hc] with n hn₁ hn₂
  exact hn₂.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn₁) hc.le)

/-! ### Turnstile Streams, Sparsity, Matrix Rank, RPCA, and Tensor CP-Rank -/

/-- A single turnstile stream update `(idx, delta)` adding `delta : ℤ` to coordinate `idx : Fin n`
(Section 1, Introduction). -/
@[ext]
structure TurnstileUpdate (n : ℕ) where
  /-- Coordinate updated by this stream element. -/
  idx : Fin n
  /-- Signed integer additive update to coordinate `idx`. -/
  delta : ℤ
  deriving DecidableEq

/-- The underlying `n`-dimensional integer vector defined by a turnstile stream `s`, starting from
the zero vector `0`. -/
def streamVec {n : ℕ} (s : List (TurnstileUpdate n)) : Fin n → ℤ :=
  s.foldl (fun x u ↦ Function.update x u.idx (x u.idx + u.delta)) 0

@[simp]
theorem streamVec_nil {n : ℕ} : streamVec (n := n) [] = 0 := by
  rfl

theorem streamVec_concat {n : ℕ} (s : List (TurnstileUpdate n)) (u : TurnstileUpdate n) :
    streamVec (s ++ [u]) =
      Function.update (streamVec s) u.idx (streamVec s u.idx + u.delta) := by
  simp [streamVec, List.foldl_append]

theorem streamVec_concat_apply {n : ℕ} (s : List (TurnstileUpdate n)) (u : TurnstileUpdate n)
    (i : Fin n) :
    streamVec (s ++ [u]) i = streamVec s i + if i = u.idx then u.delta else 0 := by
  rw [streamVec_concat]
  by_cases hi : i = u.idx
  · subst hi; simp
  · simp [hi]

theorem streamVec_append {n : ℕ} (s t : List (TurnstileUpdate n)) (i : Fin n) :
    streamVec (s ++ t) i = streamVec s i + streamVec t i := by
  induction t using List.reverseRecOn with
  | nil => simp
  | append_singleton t u ih =>
    rw [← List.append_assoc, streamVec_concat_apply, streamVec_concat_apply, ih]
    ring

/-- Coordinatewise `ℓ_∞` entry bound `∀ i, |x i| ≤ β`, representing `x ∈ [-β, β]^ι`. -/
@[expose] def InEntryBound {ι : Type*} (β : ℕ) (x : ι → ℤ) : Prop :=
  ∀ i, |x i| ≤ (β : ℤ)

instance {ι : Type*} [Fintype ι] (β : ℕ) (x : ι → ℤ) : Decidable (InEntryBound β x) :=
  inferInstanceAs (Decidable (∀ i, |x i| ≤ (β : ℤ)))

theorem inEntryBound_zero {ι : Type*} (β : ℕ) : InEntryBound β (0 : ι → ℤ) := by
  intro i
  simp

theorem InEntryBound.mono {ι : Type*} {β₁ β₂ : ℕ} {x : ι → ℤ} (h : InEntryBound β₁ x)
    (hβ : β₁ ≤ β₂) : InEntryBound β₂ x :=
  fun i ↦ (h i).trans (Nat.cast_le.mpr hβ)

/-- A turnstile stream respects the entry bound `β` throughout all prefixes (Section 1). -/
@[expose] def StreamInEntryBound {n : ℕ} (β : ℕ) (s : List (TurnstileUpdate n)) : Prop :=
  ∀ t, t ≤ s.length → InEntryBound β (streamVec (s.take t))

/-- The support `{i | x i ≠ 0}` of an integer vector. -/
@[expose] def vecSupport {ι : Type*} [Fintype ι] (x : ι → ℤ) : Finset ι :=
  Finset.univ.filter fun i ↦ x i ≠ 0

theorem mem_vecSupport {ι : Type*} [Fintype ι] {x : ι → ℤ} {i : ι} :
    i ∈ vecSupport x ↔ x i ≠ 0 := by
  simp [vecSupport]

/-- The `ℓ₀` norm (support cardinality) of an integer vector. -/
@[expose] def vecL0 {ι : Type*} [Fintype ι] (x : ι → ℤ) : ℕ :=
  (vecSupport x).card

@[simp]
theorem vecL0_zero {ι : Type*} [Fintype ι] : vecL0 (0 : ι → ℤ) = 0 := by
  simp [vecL0, vecSupport]

theorem vecL0_le_card {ι : Type*} [Fintype ι] (x : ι → ℤ) : vecL0 x ≤ Fintype.card ι :=
  Finset.card_le_univ _

/-- An integer vector `x` is `k`-sparse when its support has cardinality at most `k`. -/
@[expose] def IsKSparse {ι : Type*} [Fintype ι] (k : ℕ) (x : ι → ℤ) : Prop :=
  vecL0 x ≤ k

instance {ι : Type*} [Fintype ι] (k : ℕ) (x : ι → ℤ) : Decidable (IsKSparse k x) :=
  inferInstanceAs (Decidable (vecL0 x ≤ k))

theorem isKSparse_iff {ι : Type*} [Fintype ι] {k : ℕ} {x : ι → ℤ} :
    IsKSparse k x ↔ vecL0 x ≤ k := Iff.rfl

theorem isKSparse_zero {ι : Type*} [Fintype ι] (k : ℕ) : IsKSparse k (0 : ι → ℤ) := by
  simp [IsKSparse]

theorem IsKSparse.mono {ι : Type*} [Fintype ι] {k₁ k₂ : ℕ} {x : ι → ℤ}
    (hx : IsKSparse k₁ x) (hk : k₁ ≤ k₂) : IsKSparse k₂ x :=
  hx.trans hk

/-- Row-major vectorization of a `d × d` matrix into `Fin (d * d) → R`. -/
@[expose] def matToVec {d : ℕ} {R : Type*} (X : Matrix (Fin d) (Fin d) R) : Fin (d * d) → R :=
  fun k ↦ let p := finProdFinEquiv.symm k; X p.1 p.2

theorem matToVec_apply {d : ℕ} {R : Type*} (X : Matrix (Fin d) (Fin d) R) (k : Fin (d * d)) :
    matToVec X k = X (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 := rfl

theorem matToVec_zero {d : ℕ} {R : Type*} [Zero R] :
    matToVec (0 : Matrix (Fin d) (Fin d) R) = 0 := rfl

/-- Inverse of `matToVec`: reshapes a vector of length `d * d` into a `d × d` matrix. -/
@[expose] def vecToMat {d : ℕ} {R : Type*} (x : Fin (d * d) → R) : Matrix (Fin d) (Fin d) R :=
  fun i j ↦ x (finProdFinEquiv (i, j))

theorem vecToMat_apply {d : ℕ} {R : Type*} (x : Fin (d * d) → R) (i j : Fin d) :
    vecToMat x i j = x (finProdFinEquiv (i, j)) := rfl

@[simp]
theorem vecToMat_matToVec {d : ℕ} {R : Type*} (X : Matrix (Fin d) (Fin d) R) :
    vecToMat (matToVec X) = X := by
  ext i j
  simp [vecToMat, matToVec]

@[simp]
theorem matToVec_vecToMat {d : ℕ} {R : Type*} (x : Fin (d * d) → R) :
    matToVec (vecToMat x) = x := by
  funext k
  change x (finProdFinEquiv (finProdFinEquiv.symm k)) = x k
  rw [finProdFinEquiv.apply_symm_apply]

theorem matToVec_injective {d : ℕ} {R : Type*} :
    Function.Injective (matToVec (d := d) (R := R)) :=
  Function.LeftInverse.injective vecToMat_matToVec

theorem matToVec_add {d : ℕ} {R : Type*} [Add R] (X Y : Matrix (Fin d) (Fin d) R) :
    matToVec (X + Y) = matToVec X + matToVec Y := by
  funext k
  rfl

theorem matToVec_sub {d : ℕ} {R : Type*} [Sub R] (X Y : Matrix (Fin d) (Fin d) R) :
    matToVec (X - Y) = matToVec X - matToVec Y := by
  funext k
  rfl

/-- Number of nonzero entries `nnz(X)` of a finite matrix. -/
@[expose] def matNnz {m n : ℕ} {R : Type*} [Zero R] [DecidableEq R]
    (X : Matrix (Fin m) (Fin n) R) : ℕ :=
  (Finset.univ.filter fun p : Fin m × Fin n ↦ X p.1 p.2 ≠ 0).card

theorem matNnz_eq_card_filter {m n : ℕ} {R : Type*} [Zero R] [DecidableEq R]
    (X : Matrix (Fin m) (Fin n) R) :
    matNnz X = (Finset.univ.filter fun p : Fin m × Fin n ↦ X p.1 p.2 ≠ 0).card := rfl

@[simp]
theorem matNnz_zero {m n : ℕ} {R : Type*} [Zero R] [DecidableEq R] :
    matNnz (0 : Matrix (Fin m) (Fin n) R) = 0 := by
  simp [matNnz]

theorem matNnz_eq_vecL0_matToVec {d : ℕ} (X : Matrix (Fin d) (Fin d) ℤ) :
    matNnz X = vecL0 (matToVec X) := by
  unfold matNnz vecL0 vecSupport
  refine Finset.card_bij (fun p _ ↦ finProdFinEquiv p) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    simpa [matToVec] using hp
  · intro p₁ _ p₂ _ h
    exact finProdFinEquiv.injective h
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    refine ⟨finProdFinEquiv.symm k, ?_, finProdFinEquiv.apply_symm_apply k⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hk

/-- Entrywise `ℓ_∞` bound on an integer matrix. -/
@[expose] def MatInEntryBound {m n : ℕ} (β : ℕ) (X : Matrix (Fin m) (Fin n) ℤ) : Prop :=
  ∀ i j, |X i j| ≤ (β : ℤ)

theorem matInEntryBound_iff_matToVec {d β : ℕ} {X : Matrix (Fin d) (Fin d) ℤ} :
    MatInEntryBound β X ↔ InEntryBound β (matToVec X) := by
  constructor
  · intro h k
    exact h (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  · intro h i j
    have hij := h (finProdFinEquiv (i, j))
    simpa [matToVec] using hij

/-- Exact rank of an integer matrix over `ℝ` (equivalently over `ℚ`). -/
@[expose] noncomputable def matRank {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℤ) : ℕ :=
  (X.map (Int.cast : ℤ → ℝ)).rank

theorem matRank_eq_rank_map {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℤ) :
    matRank X = (X.map (Int.cast : ℤ → ℝ)).rank := rfl

theorem matRank_le_rows {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℤ) : matRank X ≤ m := by
  rw [matRank_eq_rank_map, Matrix.rank]
  simpa using Submodule.finrank_le (LinearMap.range (X.map (Int.cast : ℤ → ℝ)).mulVecLin)

/-- Exact rank of an integer matrix over `ℚ`. -/
@[expose] noncomputable def matRankRat {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℤ) : ℕ :=
  (X.map (Int.cast : ℤ → ℚ)).rank

/-- Definition 4.8 (Robust Principal Component Analysis): integer matrix decomposition `X = L + S`
with `rank(L) ≤ k` and `nnz(S) ≤ r`. -/
@[expose] def IsRPCADecomp {d : ℕ} (k r : ℕ) (X L S : Matrix (Fin d) (Fin d) ℤ) : Prop :=
  X = L + S ∧ matRank L ≤ k ∧ matNnz S ≤ r

/-- Modular RPCA decomposition over `ℤ_q^{d × d}` (Definition 4.8). -/
@[expose] def IsRPCADecompMod {d q : ℕ} (k r : ℕ)
    (M L S : Matrix (Fin d) (Fin d) (ZMod q)) : Prop :=
  M = L + S ∧ L.rank ≤ k ∧ matNnz S ≤ r

/-- Definition 4.12 (CP-rank): a tensor `X : Holor R ds` has CP-rank at most `k` when it can be
expressed as a sum of at most `k` rank-1 outer products (`Holor.CPRankMax k X`). -/
abbrev IsCPRankLe {R : Type} [Mul R] [AddMonoid R] {ds : List ℕ} (k : ℕ) (X : Holor R ds) :
    Prop :=
  Holor.CPRankMax k X

/-! ### Upstream Recalls: Pseudorandom Functions & Short Integer Solution Problem -/

/-- Definition (`def: prf`, Section 1.2): Pseudorandom Function family, directly recalling
`Cslib.Crypto.PseudorandomFunctionOver`. -/
abbrev PseudorandomFunctionFamily (inLen outLen : ℕ → ℕ)
    (family : List Bool → List Bool → List Bool) : Prop :=
  Cslib.Crypto.PseudorandomFunctionOver inLen outLen family

/-- Definition (Section 2.1): Short Integer Solution (SIS) problem in Euclidean norm `ℓ₂`,
directly recalling `Cslib.Crypto.SIS.IsEll2Solution`. -/
abbrev IsSISSolution {q : ℕ} {ρ ι : Type*} [Fintype ι] (A : Matrix ρ ι (ZMod q)) (β : ℝ)
    (z : ι → ℤ) : Prop :=
  Cslib.Crypto.SIS.IsEll2Solution A β z

/-! ### Assumption 2.3 (`asm:strong`): Exponential Hardness of SIS -/

/-- Polynomial parameter schedule `(n, m(n), q(n), β(n))` with `q(n) ≥ n * β(n)` and
`m, β, q ∈ poly(n)` (Section 2.2, Assumption 2.3). -/
structure IsPolySISParams (P : SISParams) : Prop where
  /-- The row dimension equals the security parameter `n`. -/
  n_eq : ∀ n, P.n n = n
  /-- Column count `m(n)` is polynomially bounded in `n`. -/
  m_poly : PolynomiallyBounded P.m
  /-- Norm bound `β(n)` is polynomially bounded in `n`. -/
  β_poly : PolynomiallyBounded P.β
  /-- Modulus `q(n)` is polynomially bounded in `n`. -/
  q_poly : PolynomiallyBounded P.q
  /-- Modulus threshold `q(n) ≥ n * β(n)`. -/
  q_ge : ∀ n, n * P.β n ≤ P.q n

/-- A SIS solver `S : P.Solver` runs in `o(2^n)` time on a halting multi-tape probabilistic
Turing machine (`Cslib.Probability.ComputesInTimeOn`). -/
@[expose] def SISSubexpSolver (P : SISParams) (S : P.Solver) : Prop :=
  ∃ t : ℕ → ℕ, IsSubexpStep t ∧
    ComputesInTimeOn P.encInput Turing.MultiTapeTM.encBits
      (fun x ↦ t x.secParam) (fun x ↦ SIS.encodeVec <$> S x.secParam x.matrix)

/-- Exponential SIS hardness for a fixed parameter family `P`: no `o(2^n)`-time probabilistic
Turing machine solves `ℓ₂`-SIS with non-negligible probability (Assumption 2.3, `asm:strong`). -/
@[expose] def ExponentialSISHardness (P : SISParams) : Prop :=
  ∀ S : P.Solver, SISSubexpSolver P S →
    Negligible fun n ↦ sisEll2Advantage (P.q n) (P.β n : ℝ) (S n)

/-- Global form of Assumption 2.3 (`asm:strong`): `ExponentialSISHardness P` holds for polynomial
SIS parameter schedules `P` satisfying `q(n) ≥ n * β(n)`. -/
@[expose] def Assumption2_3 : Prop :=
  ∀ P : SISParams, IsPolySISParams P → ExponentialSISHardness P

/-! ### White-Box Adversarial Streaming Model in the Random Oracle Model -/

/-- A one-pass streaming algorithm in the white-box adversarial random-oracle model
(Sections 1.1–1.2). The read-only random oracle `O : Oracle n` is sampled uniformly and shared
with both the algorithm and the adversary; `State n` is the algorithm's stored internal memory,
and `Rand n` is fresh per-step randomness acquired at each round `t`. -/
structure WhiteBoxStreamingAlg (Oracle State Rand Update Output : ℕ → Type) where
  /-- Initial internal memory state `D₀`. -/
  init : (n : ℕ) → State n
  /-- One-step state transition `D_t = step n O D_{t-1} u_t R_t`. -/
  step : (n : ℕ) → Oracle n → State n → Update n → Rand n → State n
  /-- Query response `A_t = query n O D_t`. -/
  query : (n : ℕ) → Oracle n → State n → Output n

namespace WhiteBoxStreamingAlg

variable {Oracle State Rand Update Output : ℕ → Type}

/-- An oracle-deterministic white-box streaming algorithm (`Rand n = PUnit`) directly induces a
`Cslib.Streaming.Algorithm` for each oracle realization `O`. -/
@[expose] def toCslibAlg (A : WhiteBoxStreamingAlg Oracle State (fun _ ↦ PUnit) Update Output)
    (n : ℕ) (O : Oracle n) : Cslib.Streaming.Algorithm (State n) (Update n) (Output n) where
  init := A.init n
  update st u := A.step n O st u PUnit.unit
  output st := A.query n O st

theorem toCslibAlg_run (A : WhiteBoxStreamingAlg Oracle State (fun _ ↦ PUnit) Update Output)
    (n : ℕ) (O : Oracle n) (s : List (Update n)) :
    (A.toCslibAlg n O).run s = A.query n O ((A.toCslibAlg n O).state s) := rfl

/-- Bit-space bound `b` on streams of length at most `m` for an oracle-deterministic algorithm,
directly using `Cslib.Streaming.Algorithm.SpaceLE` (excluding the read-only random oracle). -/
@[expose] def SpaceLE (A : WhiteBoxStreamingAlg Oracle State (fun _ ↦ PUnit) Update Output)
    (n m b : ℕ) : Prop :=
  ∀ O : Oracle n, (A.toCslibAlg n O).SpaceLE m b

theorem spaceLE_of_card_le
    (A : WhiteBoxStreamingAlg Oracle State (fun _ ↦ PUnit) Update Output)
    {n m b : ℕ} [Fintype (State n)] (hcard : Fintype.card (State n) ≤ 2 ^ b) :
    A.SpaceLE n m b :=
  fun _ ↦ Cslib.Streaming.Algorithm.spaceLE_of_card_le hcard

end WhiteBoxStreamingAlg

/-- Transcript entry observed by the white-box adversary after round `t`: the chosen update `u_t`,
the algorithm's fresh randomness `R_t`, its updated internal state `D_t`, and its response `A_t`
(Section 1.1, steps 1–3). -/
@[ext]
structure RoundTranscript (Update Rand State Output : Type) where
  /-- Update sent by the adversary in this round. -/
  update : Update
  /-- Fresh randomness acquired by the streaming algorithm in this round. -/
  rand : Rand
  /-- Internal memory state of the streaming algorithm after this round. -/
  state : State
  /-- Response output by the streaming algorithm in this round. -/
  output : Output

/-- An interactive white-box adversary (Section 1.1): at each round, given the security parameter
`n`, the random oracle `O`, and the complete transcript of all previous updates, randomness,
internal states, and outputs, it adaptively produces the next stream update. -/
abbrev WhiteBoxAdversary (Oracle State Rand Update Output : ℕ → Type) : Type :=
  (n : ℕ) → Oracle n → List (RoundTranscript (Update n) (Rand n) (State n) (Output n)) →
    ProbComp (Update n)

/-- Execute `rounds` steps of the interactive white-box game between `A` and `Adv` on a fixed
oracle realization `O`, returning the final state and full chronological transcript. -/
noncomputable def runWhiteBoxRounds
    {Oracle State Rand Update Output : ℕ → Type}
    [∀ n, Fintype (Rand n)] [∀ n, Nonempty (Rand n)]
    (A : WhiteBoxStreamingAlg Oracle State Rand Update Output)
    (Adv : WhiteBoxAdversary Oracle State Rand Update Output)
    (n : ℕ) (O : Oracle n) :
    ℕ → ProbComp (State n × List (RoundTranscript (Update n) (Rand n) (State n) (Output n)))
  | 0 => pure (A.init n, [])
  | t + 1 => do
    let (st, hist) ← runWhiteBoxRounds A Adv n O t
    let u ← Adv n O hist
    let r ← ProbComp.uniform (Rand n)
    let st' := A.step n O st u r
    let out := A.query n O st'
    return (st', hist ++ [⟨u, r, st', out⟩])

/-- Extract the chronological stream of updates from a white-box transcript. -/
def transcriptStream {U R S O : Type} (hist : List (RoundTranscript U R S O)) : List U :=
  hist.map RoundTranscript.update

/-- An adversary wins the white-box game with respect to stream promise `Valid` and query
correctness predicate `Q` if the generated stream satisfies `Valid` and at some round `t` the
algorithm's response fails `Q` on the prefix `stream.take (t + 1)` (Section 1.1). -/
def WhiteBoxAdvWins {U R S O : Type}
    (Valid : List U → Prop) (Q : List U → O → Prop)
    (hist : List (RoundTranscript U R S O)) : Prop :=
  Valid (transcriptStream hist) ∧
    ∃ (i : ℕ) (hi : i < hist.length),
      ¬ Q ((transcriptStream hist).take (i + 1)) (hist[i]'hi).output

/-- Full white-box adversarial game (Section 1.1) with `rounds n` interactive rounds under a
uniformly random oracle `O : Oracle n`. -/
noncomputable def whiteBoxGame
    {Oracle State Rand Update Output : ℕ → Type}
    [∀ n, Fintype (Oracle n)] [∀ n, Nonempty (Oracle n)]
    [∀ n, Fintype (Rand n)] [∀ n, Nonempty (Rand n)]
    (A : WhiteBoxStreamingAlg Oracle State Rand Update Output)
    (Adv : WhiteBoxAdversary Oracle State Rand Update Output)
    (rounds : ℕ → ℕ)
    (Valid : ∀ n, List (Update n) → Prop)
    (Q : ∀ n, List (Update n) → Output n → Prop)
    (n : ℕ) : ProbComp Bool := do
  let O ← ProbComp.uniform (Oracle n)
  let (_, hist) ← runWhiteBoxRounds A Adv n O (rounds n)
  return @decide (WhiteBoxAdvWins (Valid n) (Q n) hist) (Classical.propDecidable _)

/-- Winning probability of `Adv` in the white-box game at parameter `n`. -/
noncomputable def whiteBoxWinProb
    {Oracle State Rand Update Output : ℕ → Type}
    [∀ n, Fintype (Oracle n)] [∀ n, Nonempty (Oracle n)]
    [∀ n, Fintype (Rand n)] [∀ n, Nonempty (Rand n)]
    (A : WhiteBoxStreamingAlg Oracle State Rand Update Output)
    (Adv : WhiteBoxAdversary Oracle State Rand Update Output)
    (rounds : ℕ → ℕ)
    (Valid : ∀ n, List (Update n) → Prop)
    (Q : ∀ n, List (Update n) → Output n → Prop)
    (n : ℕ) : ℝ≥0 :=
  Game.succProbability (ProbComp.eval (whiteBoxGame A Adv rounds Valid Q n))

/-- The stream distribution generated by running `Adv` for `rounds n` rounds against `A` on
oracle `O`. -/
noncomputable def whiteBoxStreamGen
    {Oracle State Rand Update Output : ℕ → Type}
    [∀ n, Fintype (Rand n)] [∀ n, Nonempty (Rand n)]
    (A : WhiteBoxStreamingAlg Oracle State Rand Update Output)
    (Adv : WhiteBoxAdversary Oracle State Rand Update Output)
    (rounds : ℕ → ℕ) (n : ℕ) (O : Oracle n) : ProbComp (List (Update n)) := do
  let (_, hist) ← runWhiteBoxRounds A Adv n O (rounds n)
  return transcriptStream hist

/-- For an oracle-deterministic streaming algorithm (`Rand n = PUnit`), every entry in the
transcript produced by `runWhiteBoxRounds` has state and output equal to the `Cslib.Streaming`
execution on the corresponding stream prefix. -/
theorem runWhiteBoxRounds_oracleDet_invariant
    {Oracle State Update Output : ℕ → Type}
    (A : WhiteBoxStreamingAlg Oracle State (fun _ ↦ PUnit) Update Output)
    (Adv : WhiteBoxAdversary Oracle State (fun _ ↦ PUnit) Update Output)
    (n : ℕ) (O : Oracle n) (t : ℕ) :
    ∀ p ∈ (ProbComp.eval (runWhiteBoxRounds A Adv n O t)).support,
      p.2.length = t ∧
      p.1 = (A.toCslibAlg n O).state (transcriptStream p.2) ∧
      ∀ (i : ℕ) (hi : i < p.2.length),
        (p.2[i]'hi).state = (A.toCslibAlg n O).state ((transcriptStream p.2).take (i + 1)) ∧
        (p.2[i]'hi).output = (A.toCslibAlg n O).run ((transcriptStream p.2).take (i + 1)) := by
  induction t with
  | zero =>
    intro p hp
    simp only [runWhiteBoxRounds, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hp
    subst hp
    refine ⟨rfl, rfl, fun i hi ↦ ?_⟩
    simp at hi
  | succ t ih =>
    intro p hp
    simp only [runWhiteBoxRounds, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hp
    rcases hp with ⟨⟨st, hist⟩, hrec, u, _, r, _, rfl⟩
    obtain ⟨hlen, hst, hinv⟩ := ih ⟨st, hist⟩ hrec
    have hr : r = PUnit.unit := rfl
    subst hr
    have htr : transcriptStream (hist ++ [⟨u, PUnit.unit, A.step n O st u PUnit.unit,
        A.query n O (A.step n O st u PUnit.unit)⟩]) = transcriptStream hist ++ [u] := by
      simp [transcriptStream]
    refine ⟨by simp [hlen], ?_, ?_⟩
    · rw [htr, (A.toCslibAlg n O).state_append, ← hst]
      rfl
    · intro i hi
      dsimp only at hi
      rw [List.length_append, List.length_singleton] at hi
      by_cases hilt : i < hist.length
      · have hget : (hist ++ [⟨u, PUnit.unit, A.step n O st u PUnit.unit,
            A.query n O (A.step n O st u PUnit.unit)⟩])[i] = hist[i] :=
          List.getElem_append_left hilt
        have htake : (transcriptStream (hist ++ [⟨u, PUnit.unit, A.step n O st u PUnit.unit,
            A.query n O (A.step n O st u PUnit.unit)⟩])).take (i + 1) =
            (transcriptStream hist).take (i + 1) := by
          rw [htr, List.take_append_of_le_length (by simp [transcriptStream]; omega)]
        rw [hget, htake]
        exact hinv i hilt
      · have hieq : i = hist.length := by omega
        subst hieq
        have hget : (hist ++ [⟨u, PUnit.unit, A.step n O st u PUnit.unit,
            A.query n O (A.step n O st u PUnit.unit)⟩])[hist.length] =
            ⟨u, PUnit.unit, A.step n O st u PUnit.unit,
              A.query n O (A.step n O st u PUnit.unit)⟩ := by
          simp
        have htake : (transcriptStream (hist ++ [⟨u, PUnit.unit, A.step n O st u PUnit.unit,
            A.query n O (A.step n O st u PUnit.unit)⟩])).take (hist.length + 1) =
            transcriptStream hist ++ [u] := by
          rw [htr, List.take_of_length_le (by simp [transcriptStream])]
        dsimp only
        rw [hget, htake]
        change A.step n O st u PUnit.unit =
            (A.toCslibAlg n O).state (transcriptStream hist ++ [u]) ∧
          A.query n O (A.step n O st u PUnit.unit) =
            (A.toCslibAlg n O).output ((A.toCslibAlg n O).state (transcriptStream hist ++ [u]))
        rw [(A.toCslibAlg n O).state_append, ← hst]
        exact ⟨rfl, rfl⟩

/-- If every update emitted by `Adv` satisfies `P`, then every stream in the support of
`whiteBoxStreamGen A Adv rounds n O` has length `rounds n` and all its elements satisfy `P`. -/
theorem whiteBoxStreamGen_length_and_mem
    {Oracle State Rand Update Output : ℕ → Type}
    [∀ n, Fintype (Rand n)] [∀ n, Nonempty (Rand n)]
    (A : WhiteBoxStreamingAlg Oracle State Rand Update Output)
    (Adv : WhiteBoxAdversary Oracle State Rand Update Output)
    (rounds : ℕ → ℕ) (P : ∀ n, Update n → Prop)
    (hAdv : ∀ n O hist u, u ∈ (ProbComp.eval (Adv n O hist)).support → P n u)
    (n : ℕ) (O : Oracle n) :
    ∀ s ∈ (ProbComp.eval (whiteBoxStreamGen A Adv rounds n O)).support,
      s.length = rounds n ∧ ∀ u ∈ s, P n u := by
  have hrounds : ∀ t : ℕ, ∀ p ∈ (ProbComp.eval (runWhiteBoxRounds A Adv n O t)).support,
      (transcriptStream p.2).length = t ∧ ∀ u ∈ transcriptStream p.2, P n u := by
    intro t
    induction t with
    | zero =>
      intro p hp
      simp only [runWhiteBoxRounds, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hp
      subst hp
      simp [transcriptStream]
    | succ t ih =>
      intro p hp
      simp only [runWhiteBoxRounds, ProbComp.eval_bind, ProbComp.eval_pure,
        PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hp
      rcases hp with ⟨⟨st, hist⟩, hrec, u, hu, r, _, rfl⟩
      obtain ⟨hlen, hupd⟩ := ih ⟨st, hist⟩ hrec
      have htr : transcriptStream (hist ++ [⟨u, r, A.step n O st u r,
          A.query n O (A.step n O st u r)⟩]) = transcriptStream hist ++ [u] := by
        simp [transcriptStream]
      rw [htr]
      refine ⟨by simp [hlen], fun v hv ↦ ?_⟩
      rcases List.mem_append.mp hv with hv | hv
      · exact hupd v hv
      · simp only [List.mem_singleton] at hv
        rw [hv]
        exact hAdv n O hist u hu
  intro s hs
  simp only [whiteBoxStreamGen, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hs
  rcases hs with ⟨p, hp, rfl⟩
  exact hrounds (rounds n) p hp

/-- **White-box reduction for oracle-deterministic streaming algorithms**: the winning probability
in the interactive `m`-round white-box game is bounded by the probability that the generated
stream `s` is valid and some prefix `s.take (i + 1)` causes `(A.toCslibAlg n O).run` to fail `Q`,
and hence by the sum over rounds `i < rounds n` of the single-prefix failure probabilities. -/
theorem whiteBoxWinProb_le_sum_rounds
    {Oracle State Update Output : ℕ → Type}
    [∀ n, Fintype (Oracle n)] [∀ n, Nonempty (Oracle n)]
    (A : WhiteBoxStreamingAlg Oracle State (fun _ ↦ PUnit) Update Output)
    (Adv : WhiteBoxAdversary Oracle State (fun _ ↦ PUnit) Update Output)
    (rounds : ℕ → ℕ)
    (Valid : ∀ n, List (Update n) → Prop)
    (Q : ∀ n, List (Update n) → Output n → Prop)
    (n : ℕ) :
    whiteBoxWinProb A Adv rounds Valid Q n ≤
      ∑ i ∈ Finset.range (rounds n),
        Game.succProbability (ProbComp.eval do
          let O ← ProbComp.uniform (Oracle n)
          let s ← whiteBoxStreamGen A Adv rounds n O
          return @decide (Valid n s ∧ ¬ Q n (s.take (i + 1))
            ((A.toCslibAlg n O).run (s.take (i + 1)))) (Classical.propDecidable _)) := by
  classical
  have hle_enn :
      (ProbComp.eval (whiteBoxGame A Adv rounds Valid Q n)) true ≤
        ∑ i ∈ Finset.range (rounds n),
          (ProbComp.eval do
            let O ← ProbComp.uniform (Oracle n)
            let s ← whiteBoxStreamGen A Adv rounds n O
            return @decide (Valid n s ∧ ¬ Q n (s.take (i + 1))
              ((A.toCslibAlg n O).run (s.take (i + 1)))) (Classical.propDecidable _)) true := by
    simp only [whiteBoxGame, whiteBoxStreamGen, bind_assoc, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.bind_apply, PMF.pure_apply, ite_mul, one_mul, zero_mul, tsum_ite_eq]
    rw [← Summable.tsum_finsetSum (fun _ _ ↦ CompleteLattice.summable)]
    refine tsum_le_tsum fun O ↦ ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_right ?_ _
    rw [← Summable.tsum_finsetSum (fun _ _ ↦ CompleteLattice.summable)]
    refine tsum_le_tsum fun p ↦ ?_
    by_cases hp : p ∈ (ProbComp.eval (runWhiteBoxRounds A Adv n O (rounds n))).support
    · rw [← Finset.mul_sum]
      refine mul_le_mul_right ?_ _
      by_cases hwin : WhiteBoxAdvWins (Valid n) (Q n) p.2
      · obtain ⟨hval, i, hi, hfail⟩ := hwin
        obtain ⟨hlen, _, hinv⟩ := runWhiteBoxRounds_oracleDet_invariant A Adv n O (rounds n) p hp
        have himem : i ∈ Finset.range (rounds n) := Finset.mem_range.mpr (hlen ▸ hi)
        have hout := (hinv i hi).2
        have hprop : Valid n (transcriptStream p.2) ∧
            ¬ Q n ((transcriptStream p.2).take (i + 1))
              ((A.toCslibAlg n O).run ((transcriptStream p.2).take (i + 1))) :=
          ⟨hval, hout ▸ hfail⟩
        refine le_trans (b := (1 : ENNReal)) (by split_ifs <;> simp) ?_
        refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ zero_le) himem)
        simp [hprop]
      · simp [hwin]
    · rw [PMF.mem_support_iff, not_not] at hp
      simp [hp]
  have hfin : ∀ i ∈ Finset.range (rounds n),
      (ProbComp.eval do
        let O ← ProbComp.uniform (Oracle n)
        let s ← whiteBoxStreamGen A Adv rounds n O
        return @decide (Valid n s ∧ ¬ Q n (s.take (i + 1))
          ((A.toCslibAlg n O).run (s.take (i + 1)))) (Classical.propDecidable _)) true ≠ ⊤ :=
    fun _ _ ↦ PMF.apply_ne_top _ _
  calc whiteBoxWinProb A Adv rounds Valid Q n
      = ((ProbComp.eval (whiteBoxGame A Adv rounds Valid Q n)) true).toNNReal := rfl
    _ ≤ (∑ i ∈ Finset.range (rounds n),
          (ProbComp.eval do
            let O ← ProbComp.uniform (Oracle n)
            let s ← whiteBoxStreamGen A Adv rounds n O
            return @decide (Valid n s ∧ ¬ Q n (s.take (i + 1))
              ((A.toCslibAlg n O).run (s.take (i + 1))))
              (Classical.propDecidable _)) true).toNNReal :=
        ENNReal.toNNReal_mono (ENNReal.sum_ne_top.mpr hfin) hle_enn
    _ = ∑ i ∈ Finset.range (rounds n),
          Game.succProbability (ProbComp.eval do
            let O ← ProbComp.uniform (Oracle n)
            let s ← whiteBoxStreamGen A Adv rounds n O
            return @decide (Valid n s ∧ ¬ Q n (s.take (i + 1))
              ((A.toCslibAlg n O).run (s.take (i + 1)))) (Classical.propDecidable _)) := by
        rw [ENNReal.toNNReal_sum hfin]

/-- Concrete non-degenerate witness that `IsPolySISParams` is inhabited by a nontrivial polynomial
schedule with `q(n) ≥ n * β(n)`. -/
def canonicalSISParams : SISParams where
  n κ := κ
  m κ := κ ^ 2 + 1
  q κ := κ * (κ + 1) + 1
  β κ := κ + 1
  hq _ := ⟨Nat.succ_ne_zero _⟩

theorem isPolySISParams_canonical : IsPolySISParams canonicalSISParams where
  n_eq _ := rfl
  m_poly := (PolynomiallyBounded.id.pow 2).add (PolynomiallyBounded.const 1)
  β_poly := PolynomiallyBounded.id.add (PolynomiallyBounded.const 1)
  q_poly := (PolynomiallyBounded.id.mul
    (PolynomiallyBounded.id.add (PolynomiallyBounded.const 1))).add (PolynomiallyBounded.const 1)
  q_ge _ := Nat.le_succ _

end Papers.arxiv_2307_03529
