module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pascal Bergsträßer, Moses Ganardi, Anthony
   W. Lin, Georg Zetzsche, "Ramsey Quantifiers in Linear Arithmetics", arXiv:2311.04031,
   https://arxiv.org/abs/2311.04031. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_04031.Defs
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Real Profiles, `d_∞` Extraction, and Compatible Vector Characterization

This module formalizes the three core structural lemmas of Section 5 (`sec:reals`,
`main.tex:1336-1611`) for conjunctive linear real systems of strict inequalities and equalities:

* **Lemma `lem:ramsey-compatible`** (`main.tex:1373-1420`): an infinite directed clique in `ℝ^d`
  exists iff there is a `c`-admissible profile admitting a compatible sequence satisfying the
  equality constraints.
* **Lemma `existence-d-infty`** (`main.tex:1452-1502`): if `A a_k → v` and `B` is simultaneously
  unbounded on `a_k`, then there exist `a` with `A a = v` and `d_∞` with `A d_∞ = 0` and
  `B d_∞ ≫ 0`.
* **Lemma `lem:compatible-vectors`** (`main.tex:1549-1611`): existence of a compatible sequence
  satisfying the equality constraints is equivalent to existence of vectors `(a, d_c, d_∞)`
  (`d_c ≠ 0`) satisfying the linear constraints `(1)-(4)` (`L_p, C_p, D_p, U_p` and equalities).

The backward directions (`real_vectors_implies_compatible` and `real_compatible_implies_clique`)
are proved uniformly over every Archimedean linearly ordered field `K`, so they yield rational
cliques directly for **Theorem `thm:rational-main`** (`main.tex:1693-1739`).

## Main definitions

* `Papers.arxiv_2311_04031.RealSystem`: conjunctive system of strict inequalities and equalities
  (`main.tex:1338`).
* `Papers.arxiv_2311_04031.ConvType`: five convergence/divergence types `{-ω, -1, 0, 1, ω}`.
* `Papers.arxiv_2311_04031.RealProfile`: profile `(ρ, σ, t_ρ, t_σ)` (`main.tex:1350-1352`).
* `Papers.arxiv_2311_04031.RealProfile.Admissible`: `c`-admissibility (`main.tex:1361-1368`).
* `Papers.arxiv_2311_04031.RealSystem.CompatibleSeq`: sequence compatibility with a profile.
* `Papers.arxiv_2311_04031.RealSystem.CompatibleVectors`: vector conditions `(1)-(4)` of
  **Lemma `lem:compatible-vectors`**.

## Main results

* `Papers.arxiv_2311_04031.real_compatible_implies_clique`: backward direction of
  **Lemma `lem:ramsey-compatible`** over any linearly ordered field `K`.
* `Papers.arxiv_2311_04031.real_clique_iff_admissible_compatible`:
  **Lemma `lem:ramsey-compatible`** over `ℝ`.
* `Papers.arxiv_2311_04031.existence_d_infty`: **Lemma `existence-d-infty`**.
* `Papers.arxiv_2311_04031.real_vectors_implies_compatible`: backward direction of
  **Lemma `lem:compatible-vectors`** over any Archimedean linearly ordered field `K`.
* `Papers.arxiv_2311_04031.real_compatible_iff_vectors`:
  **Lemma `lem:compatible-vectors`** over `ℝ`.
-/

public section

namespace Papers.arxiv_2311_04031

/-- Dot product of two `Fin l → K` vectors over a commutative ring `K`. -/
@[expose] def fieldDot {K : Type*} [CommRing K] {l : ℕ} (a b : Fin l → K) : K :=
  ∑ i : Fin l, a i * b i

theorem fieldDot_eq_sum {K : Type*} [CommRing K] {l : ℕ} (a b : Fin l → K) :
    fieldDot a b = ∑ i : Fin l, a i * b i := rfl

theorem fieldDot_add {K : Type*} [CommRing K] {l : ℕ} (a b₁ b₂ : Fin l → K) :
    fieldDot a (b₁ + b₂) = fieldDot a b₁ + fieldDot a b₂ := by
  simp only [fieldDot, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem fieldDot_sub {K : Type*} [CommRing K] {l : ℕ} (a b₁ b₂ : Fin l → K) :
    fieldDot a (b₁ - b₂) = fieldDot a b₁ - fieldDot a b₂ := by
  simp only [fieldDot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem fieldDot_smul {K : Type*} [CommRing K] {l : ℕ} (a : Fin l → K) (α : K) (b : Fin l → K) :
    fieldDot a (fun i => α * b i) = α * fieldDot a b := by
  simp only [fieldDot, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

/-- Conjunctive linear system over a field `K` (`main.tex:1338`):
`⋀_{i < n} r_i^T x < s_i^T y + t_i^T z + h_i ∧ ⋀_{j < k} u_j^T x = v_j^T y + w_j^T z + d_j`. -/
@[ext]
structure RealSystem (K : Type*) (d m n k : ℕ) where
  /-- Left-hand `x`-coefficients of strict inequalities. -/
  r : Fin n → (Fin d → K)
  /-- Right-hand `y`-coefficients of strict inequalities. -/
  s : Fin n → (Fin d → K)
  /-- Parameter `z`-coefficients of strict inequalities. -/
  t : Fin n → (Fin m → K)
  /-- Constant offsets of strict inequalities. -/
  h : Fin n → K
  /-- Left-hand `x`-coefficients of equalities. -/
  u : Fin k → (Fin d → K)
  /-- Right-hand `y`-coefficients of equalities. -/
  v : Fin k → (Fin d → K)
  /-- Parameter `z`-coefficients of equalities. -/
  w : Fin k → (Fin m → K)
  /-- Constant offsets of equalities. -/
  dConst : Fin k → K

namespace RealSystem

variable {K : Type*} [CommRing K] [LT K] {d m n k : ℕ}

/-- Satisfaction of the `j`-th equality constraint at `(x, y, c)`. -/
@[expose] def EqHolds (sys : RealSystem K d m n k) (c : Fin m → K) (j : Fin k)
    (x y : Fin d → K) : Prop :=
  fieldDot (sys.u j) x = fieldDot (sys.v j) y + fieldDot (sys.w j) c + sys.dConst j

omit [LT K] in
theorem eqHolds_iff (sys : RealSystem K d m n k) (c : Fin m → K) (j : Fin k)
    (x y : Fin d → K) :
    sys.EqHolds c j x y ↔
      fieldDot (sys.u j) x = fieldDot (sys.v j) y + fieldDot (sys.w j) c + sys.dConst j := Iff.rfl

/-- Full satisfaction of `sys` at `(x, y, c)`. -/
@[expose] def Holds (sys : RealSystem K d m n k) (c : Fin m → K) (x y : Fin d → K) : Prop :=
  (∀ i : Fin n, fieldDot (sys.r i) x < fieldDot (sys.s i) y + fieldDot (sys.t i) c + sys.h i) ∧
  (∀ j : Fin k, sys.EqHolds c j x y)

end RealSystem

/-- Convergence/divergence type of a monotone real sequence (`main.tex:1352`):
`{-ω, -1, 0, 1, ω}`. -/
inductive ConvType where
  /-- Strictly decreasing and diverging to `-∞` (`-ω`). -/
  | negInf
  /-- Strictly decreasing and converging to a finite limit from above (`-1`). -/
  | dec
  /-- Constant (`0`). -/
  | const
  /-- Strictly increasing and converging to a finite limit from below (`1`). -/
  | inc
  /-- Strictly increasing and diverging to `+∞` (`ω`). -/
  | posInf
  deriving DecidableEq, Repr

/-- Whether a `ConvType` represents a finite limit (`-1`, `0`, or `1`). -/
@[expose] def ConvType.isFinite : ConvType → Bool
  | .dec | .const | .inc => true
  | .negInf | .posInf => false

@[simp] theorem ConvType.isFinite_negInf : ConvType.negInf.isFinite = false := rfl
@[simp] theorem ConvType.isFinite_dec : ConvType.dec.isFinite = true := rfl
@[simp] theorem ConvType.isFinite_const : ConvType.const.isFinite = true := rfl
@[simp] theorem ConvType.isFinite_inc : ConvType.inc.isFinite = true := rfl
@[simp] theorem ConvType.isFinite_posInf : ConvType.posInf.isFinite = false := rfl

/-- Integer code in `{-2, -1, 0, 1, 2}` for a `ConvType` (`main.tex:1632-1633`). -/
@[expose] def ConvType.code : ConvType → ℤ
  | .negInf => -2
  | .dec => -1
  | .const => 0
  | .inc => 1
  | .posInf => 2

@[simp] theorem ConvType.code_negInf : ConvType.negInf.code = -2 := rfl
@[simp] theorem ConvType.code_dec : ConvType.dec.code = -1 := rfl
@[simp] theorem ConvType.code_const : ConvType.const.code = 0 := rfl
@[simp] theorem ConvType.code_inc : ConvType.inc.code = 1 := rfl
@[simp] theorem ConvType.code_posInf : ConvType.posInf.code = 2 := rfl

/-- Convergence/divergence behavior of a sequence `f : ℕ → K` with type `t` and finite limit `val`
(ignored when `t ∈ {negInf, posInf}`). -/
@[expose] def ConvBehavior {K : Type*} [LinearOrder K] [AddGroup K]
    (f : ℕ → K) (t : ConvType) (val : K) : Prop :=
  match t with
  | .const => ∀ l : ℕ, f l = val
  | .inc => StrictMono f ∧ (∀ l : ℕ, f l < val) ∧
      ∀ ε : K, 0 < ε → ∃ N : ℕ, ∀ l ≥ N, val - ε < f l
  | .dec => StrictAnti f ∧ (∀ l : ℕ, val < f l) ∧
      ∀ ε : K, 0 < ε → ∃ N : ℕ, ∀ l ≥ N, f l < val + ε
  | .posInf => StrictMono f ∧ ∀ M : K, ∃ N : ℕ, ∀ l ≥ N, M < f l
  | .negInf => StrictAnti f ∧ ∀ M : K, ∃ N : ℕ, ∀ l ≥ N, f l < M

/-- Strictly increasing subsequences preserve `ConvBehavior`. -/
theorem ConvBehavior.comp_strictMono {K : Type*} [LinearOrder K] [AddGroup K]
    {f : ℕ → K} {t : ConvType} {val : K} (hf : ConvBehavior f t val)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) : ConvBehavior (f ∘ φ) t val := by
  cases t with
  | const => exact fun l => hf (φ l)
  | inc =>
    obtain ⟨hmono, hlt, hconv⟩ := hf
    refine ⟨hmono.comp hφ, fun l => hlt (φ l), fun ε hε => ?_⟩
    obtain ⟨N, hN⟩ := hconv ε hε
    exact ⟨N, fun l hl => hN (φ l) (le_trans hl (hφ.id_le l))⟩
  | dec =>
    obtain ⟨hanti, hgt, hconv⟩ := hf
    refine ⟨hanti.comp_strictMono hφ, fun l => hgt (φ l), fun ε hε => ?_⟩
    obtain ⟨N, hN⟩ := hconv ε hε
    exact ⟨N, fun l hl => hN (φ l) (le_trans hl (hφ.id_le l))⟩
  | posInf =>
    obtain ⟨hmono, hdiv⟩ := hf
    refine ⟨hmono.comp hφ, fun M => ?_⟩
    obtain ⟨N, hN⟩ := hdiv M
    exact ⟨N, fun l hl => hN (φ l) (le_trans hl (hφ.id_le l))⟩
  | negInf =>
    obtain ⟨hanti, hdiv⟩ := hf
    refine ⟨hanti.comp_strictMono hφ, fun M => ?_⟩
    obtain ⟨N, hN⟩ := hdiv M
    exact ⟨N, fun l hl => hN (φ l) (le_trans hl (hφ.id_le l))⟩

/-- A real profile `p = (ρ, σ, t_ρ, t_σ)` (`main.tex:1350-1352`). -/
@[ext]
structure RealProfile (K : Type*) (n : ℕ) where
  /-- Finite limit values `ρ(i)` (meaningful when `(tρ i).isFinite`). -/
  ρ : Fin n → K
  /-- Finite limit values `σ(i)` (meaningful when `(tσ i).isFinite`). -/
  σ : Fin n → K
  /-- Convergence/divergence types `t_ρ(i)`. -/
  tρ : Fin n → ConvType
  /-- Convergence/divergence types `t_σ(i)`. -/
  tσ : Fin n → ConvType

/-- A profile `p` is `c`-admissible (`main.tex:1361-1368`) for a `RealSystem` and parameter `c`. -/
@[expose] def RealProfile.Admissible {K : Type*} [CommRing K] [LinearOrder K]
    {d m n k : ℕ} (sys : RealSystem K d m n k) (c : Fin m → K) (p : RealProfile K n) : Prop :=
  ∀ i : Fin n,
    p.tσ i ≠ .negInf ∧
    (p.tρ i = .posInf → p.tσ i = .posInf) ∧
    (((p.tρ i = .dec ∨ p.tρ i = .const) ∧ (p.tσ i = .const ∨ p.tσ i = .inc)) ∨
      (p.tρ i = .dec ∧ p.tσ i = .dec) →
      p.ρ i < p.σ i + fieldDot (sys.t i) c + sys.h i) ∧
    (((p.tρ i = .const ∧ p.tσ i = .dec) ∨ (p.tρ i = .inc ∧ p.tσ i ≠ .posInf)) →
      p.ρ i ≤ p.σ i + fieldDot (sys.t i) c + sys.h i)

namespace RealSystem

variable {K : Type*} [CommRing K] [LinearOrder K] {d m n k : ℕ}

/-- A sequence `a : ℕ → Fin d → K` is compatible with profile `p` and satisfies the equality
constraints of `sys` for `c` (`main.tex:1354-1371`). -/
@[expose] def CompatibleSeq (sys : RealSystem K d m n k) (p : RealProfile K n)
    (c : Fin m → K) (a : ℕ → Fin d → K) : Prop :=
  Function.Injective a ∧
  (∀ ⦃l₁ l₂ : ℕ⦄, l₁ < l₂ → ∀ j : Fin k, sys.EqHolds c j (a l₁) (a l₂)) ∧
  (∀ i : Fin n,
    ConvBehavior (fun l => fieldDot (sys.r i) (a l)) (p.tρ i) (p.ρ i) ∧
    ConvBehavior (fun l => fieldDot (sys.s i) (a l)) (p.tσ i) (p.σ i))

theorem CompatibleSeq.comp_strictMono {sys : RealSystem K d m n k} {p : RealProfile K n}
    {c : Fin m → K} {a : ℕ → Fin d → K} (ha : sys.CompatibleSeq p c a)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) : sys.CompatibleSeq p c (a ∘ φ) :=
  ⟨ha.1.comp hφ.injective, fun _ _ hl j => ha.2.1 (hφ hl) j,
   fun i => ⟨(ha.2.2 i).1.comp_strictMono hφ, (ha.2.2 i).2.comp_strictMono hφ⟩⟩

/-- Vector characterization `(1)-(4)` of **Lemma `lem:compatible-vectors`**
(`main.tex:1552-1559`). -/
@[expose] def CompatibleVectors (sys : RealSystem K d m n k) (p : RealProfile K n)
    (c : Fin m → K) (a dc dinf : Fin d → K) : Prop :=
  dc ≠ 0 ∧
  (∀ i : Fin n,
    ((p.tρ i).isFinite = true → fieldDot (sys.r i) a = p.ρ i) ∧
    ((p.tσ i).isFinite = true → fieldDot (sys.s i) a = p.σ i)) ∧
  (∀ i : Fin n,
    (p.tρ i = .inc → 0 < fieldDot (sys.r i) dc) ∧
    (p.tρ i = .dec → fieldDot (sys.r i) dc < 0) ∧
    (p.tρ i = .const → fieldDot (sys.r i) dc = 0) ∧
    (p.tσ i = .inc → 0 < fieldDot (sys.s i) dc) ∧
    (p.tσ i = .dec → fieldDot (sys.s i) dc < 0) ∧
    (p.tσ i = .const → fieldDot (sys.s i) dc = 0)) ∧
  (∀ i : Fin n,
    ((p.tρ i).isFinite = true → fieldDot (sys.r i) dinf = 0) ∧
    ((p.tσ i).isFinite = true → fieldDot (sys.s i) dinf = 0) ∧
    (p.tρ i = .posInf → 0 < fieldDot (sys.r i) dinf) ∧
    (p.tρ i = .negInf → fieldDot (sys.r i) dinf < 0) ∧
    (p.tσ i = .posInf → 0 < fieldDot (sys.s i) dinf) ∧
    (p.tσ i = .negInf → fieldDot (sys.s i) dinf < 0)) ∧
  (∀ j : Fin k,
    fieldDot (sys.u j) dc = 0 ∧ fieldDot (sys.u j) dinf = 0 ∧
    fieldDot (sys.v j) dc = 0 ∧ fieldDot (sys.v j) dinf = 0 ∧
    fieldDot (sys.u j) a - fieldDot (sys.v j) a = fieldDot (sys.w j) c + sys.dConst j)

end RealSystem

/-! ### Part 1: Backward Direction of `lem:ramsey-compatible` Over Any Linearly Ordered Field `K` -/

/-- Backward direction of **Lemma `lem:ramsey-compatible`** (`main.tex:1399-1420`), proved
uniformly over every linearly ordered field `K` (including both `ℝ` and `ℚ`). -/
theorem real_compatible_implies_clique {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {d m n k : ℕ}
    (sys : RealSystem K d m n k) (c : Fin m → K) (p : RealProfile K n)
    (hadm : p.Admissible sys c) (a₀ : ℕ → Fin d → K) (ha₀ : sys.CompatibleSeq p c a₀) :
    HasInfiniteClique (sys.Holds c) := by
  classical
  have hstep : ∀ r : ℕ, r ≤ n →
      ∃ a : ℕ → Fin d → K, sys.CompatibleSeq p c a ∧
        ∀ i : Fin n, i.val < r → ∀ ⦃l₁ l₂ : ℕ⦄, l₁ < l₂ →
          fieldDot (sys.r i) (a l₁) <
            fieldDot (sys.s i) (a l₂) + fieldDot (sys.t i) c + sys.h i := by
    intro r hr
    induction r with
    | zero => exact ⟨a₀, ha₀, fun _ hi => by omega⟩
    | succ r' ih =>
      obtain ⟨a, ha_comp, ha_prev⟩ := ih (by omega)
      let idx : Fin n := ⟨r', hr⟩
      let u : ℕ → K := fun l => fieldDot (sys.r idx) (a l)
      let v : ℕ → K := fun l => fieldDot (sys.s idx) (a l) + fieldDot (sys.t idx) c + sys.h idx
      let shift : K := fieldDot (sys.t idx) c + sys.h idx
      obtain ⟨hu_beh, hv_beh⟩ := ha_comp.2.2 idx
      obtain ⟨hσ_ne, hρ_inf, hadm_lt, hadm_le⟩ := hadm idx
      -- Construct a strictly increasing subsequence `φ` making `u (φ l₁) < v (φ l₂)` for `l₁ < l₂`
      have hex_φ : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ ⦃l₁ l₂ : ℕ⦄, l₁ < l₂ → u (φ l₁) < v (φ l₂) := by
        cases htσ : p.tσ idx with
        | negInf => exact False.elim (hσ_ne htσ)
        | posInf =>
          rw [htσ] at hv_beh
          obtain ⟨_, hdiv⟩ := hv_beh
          have hv_div : ∀ M : K, ∃ N : ℕ, ∀ l ≥ N, M < v l := fun M => by
            obtain ⟨N, hN⟩ := hdiv (M - shift)
            exact ⟨N, fun l hl => by have := hN l hl; dsimp only [v, shift]; linarith⟩
          let nextIdx : ℕ → K → ℕ := fun prev M => max (prev + 1) (Classical.choose (hv_div M))
          let build : ℕ → ℕ × K := fun s =>
            Nat.rec (0, u 0)
              (fun _ prev =>
                let nxt := nextIdx prev.1 prev.2
                (nxt, max prev.2 (u nxt))) s
          let φ : ℕ → ℕ := fun s => (build s).1
          have hφ : StrictMono φ := strictMono_nat_of_lt_succ fun s => by
            change (build s).1 < nextIdx (build s).1 (build s).2
            exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
          have hmax_le : ∀ s t : ℕ, t ≤ s → u (φ t) ≤ (build s).2 := by
            intro s
            induction s with
            | zero =>
              intro t ht; rw [Nat.le_zero.mp ht]; exact le_refl _
            | succ s' ihs =>
              intro t ht
              change u (φ t) ≤ max (build s').2 (u (φ (s' + 1)))
              by_cases hle : t ≤ s'
              · exact (ihs t hle).trans (le_max_left _ _)
              · have ht1 : t = s' + 1 := by omega
                subst ht1; exact le_max_right _ _
          have hv_gt : ∀ s : ℕ, (build s).2 < v (φ (s + 1)) := fun s =>
            Classical.choose_spec (hv_div (build s).2) (φ (s + 1)) (le_max_right _ _)
          refine ⟨φ, hφ, fun l₁ l₂ hl => ?_⟩
          cases l₂ with
          | zero => omega
          | succ l₂' => exact lt_of_le_of_lt (hmax_le l₂' l₁ (by omega)) (hv_gt l₂')
        | dec =>
          rw [htσ] at hv_beh
          obtain ⟨_, hv_gt, hv_conv⟩ := hv_beh
          cases htρ : p.tρ idx with
          | posInf => exact absurd (hρ_inf htρ) (by rw [htσ]; simp)
          | negInf =>
            rw [htρ] at hu_beh
            obtain ⟨_, hu_div⟩ := hu_beh
            obtain ⟨N, hN⟩ := hu_div (p.σ idx + shift)
            refine ⟨fun l => N + l, fun _ _ h => by dsimp only; omega, fun l₁ l₂ _ => ?_⟩
            have h1 : u (N + l₁) < p.σ idx + shift := hN (N + l₁) (by omega)
            have h2 : p.σ idx < fieldDot (sys.s idx) (a (N + l₂)) := hv_gt (N + l₂)
            dsimp only [v, shift]; linarith
          | const =>
            rw [htρ] at hu_beh
            have hle := hadm_le (Or.inl ⟨htρ, htσ⟩)
            refine ⟨id, strictMono_id, fun l₁ l₂ _ => ?_⟩
            have h1 : u l₁ = p.ρ idx := hu_beh l₁
            have h2 : p.σ idx < fieldDot (sys.s idx) (a l₂) := hv_gt l₂
            dsimp only [id_eq, v, shift] at hle ⊢; linarith
          | inc =>
            rw [htρ] at hu_beh
            have hle := hadm_le (Or.inr ⟨htρ, by rw [htσ]; simp⟩)
            refine ⟨id, strictMono_id, fun l₁ l₂ _ => ?_⟩
            have h1 : u l₁ < p.ρ idx := hu_beh.2.1 l₁
            have h2 : p.σ idx < fieldDot (sys.s idx) (a l₂) := hv_gt l₂
            dsimp only [id_eq, v, shift] at hle ⊢; linarith
          | dec =>
            rw [htρ] at hu_beh
            have hlt := hadm_lt (Or.inr ⟨htρ, htσ⟩)
            have hε : 0 < (p.σ idx + shift - p.ρ idx) := by dsimp only [shift]; linarith
            obtain ⟨N, hN⟩ := hu_beh.2.2 _ hε
            refine ⟨fun l => N + l, fun _ _ h => by dsimp only; omega, fun l₁ l₂ _ => ?_⟩
            have h1 : u (N + l₁) < p.ρ idx + (p.σ idx + shift - p.ρ idx) := hN (N + l₁) (by omega)
            have h2 : p.σ idx < fieldDot (sys.s idx) (a (N + l₂)) := hv_gt (N + l₂)
            dsimp only [v, shift]; linarith
        | const =>
          rw [htσ] at hv_beh
          cases htρ : p.tρ idx with
          | posInf => exact absurd (hρ_inf htρ) (by rw [htσ]; simp)
          | negInf =>
            rw [htρ] at hu_beh
            obtain ⟨N, hN⟩ := hu_beh.2 (p.σ idx + shift)
            refine ⟨fun l => N + l, fun _ _ h => by dsimp only; omega, fun l₁ l₂ _ => ?_⟩
            have h1 : u (N + l₁) < p.σ idx + shift := hN (N + l₁) (by omega)
            have h2 : fieldDot (sys.s idx) (a (N + l₂)) = p.σ idx := hv_beh (N + l₂)
            dsimp only [v, shift]; linarith
          | inc =>
            rw [htρ] at hu_beh
            have hle := hadm_le (Or.inr ⟨htρ, by rw [htσ]; simp⟩)
            refine ⟨id, strictMono_id, fun l₁ l₂ _ => ?_⟩
            have h1 : u l₁ < p.ρ idx := hu_beh.2.1 l₁
            have h2 : fieldDot (sys.s idx) (a l₂) = p.σ idx := hv_beh l₂
            dsimp only [id_eq, v, shift] at hle ⊢; linarith
          | const =>
            rw [htρ] at hu_beh
            have hlt := hadm_lt (Or.inl ⟨Or.inr htρ, Or.inl htσ⟩)
            refine ⟨id, strictMono_id, fun l₁ l₂ _ => ?_⟩
            have h1 : u l₁ = p.ρ idx := hu_beh l₁
            have h2 : fieldDot (sys.s idx) (a l₂) = p.σ idx := hv_beh l₂
            dsimp only [id_eq, v, shift] at hlt ⊢; linarith
          | dec =>
            rw [htρ] at hu_beh
            have hlt := hadm_lt (Or.inl ⟨Or.inl htρ, Or.inl htσ⟩)
            have hε : 0 < (p.σ idx + shift - p.ρ idx) := by dsimp only [shift]; linarith
            obtain ⟨N, hN⟩ := hu_beh.2.2 _ hε
            refine ⟨fun l => N + l, fun _ _ h => by dsimp only; omega, fun l₁ l₂ _ => ?_⟩
            have h1 : u (N + l₁) < p.ρ idx + (p.σ idx + shift - p.ρ idx) := hN (N + l₁) (by omega)
            have h2 : fieldDot (sys.s idx) (a (N + l₂)) = p.σ idx := hv_beh (N + l₂)
            dsimp only [v, shift]; linarith
        | inc =>
          rw [htσ] at hv_beh
          obtain ⟨_, _, hv_conv⟩ := hv_beh
          cases htρ : p.tρ idx with
          | posInf => exact absurd (hρ_inf htρ) (by rw [htσ]; simp)
          | negInf =>
            rw [htρ] at hu_beh
            obtain ⟨N₁, hN₁⟩ := hv_conv 1 zero_lt_one
            obtain ⟨N₂, hN₂⟩ := hu_beh.2 (p.σ idx + shift - 1)
            let N := max N₁ N₂
            refine ⟨fun l => N + l, fun _ _ h => by dsimp only; omega, fun l₁ l₂ _ => ?_⟩
            have h1 : u (N + l₁) < p.σ idx + shift - 1 := hN₂ (N + l₁) (by omega)
            have h2 : p.σ idx - 1 < fieldDot (sys.s idx) (a (N + l₂)) := hN₁ (N + l₂) (by omega)
            dsimp only [v, shift]; linarith
          | const =>
            rw [htρ] at hu_beh
            have hlt := hadm_lt (Or.inl ⟨Or.inr htρ, Or.inr htσ⟩)
            have hε : 0 < p.σ idx + shift - p.ρ idx := by dsimp only [shift]; linarith
            obtain ⟨N, hN⟩ := hv_conv _ hε
            refine ⟨fun l => N + l, fun _ _ h => by dsimp only; omega, fun l₁ l₂ _ => ?_⟩
            have h1 : u (N + l₁) = p.ρ idx := hu_beh (N + l₁)
            have h2 : p.σ idx - (p.σ idx + shift - p.ρ idx) < fieldDot (sys.s idx) (a (N + l₂)) :=
              hN (N + l₂) (by omega)
            dsimp only [v, shift]; linarith
          | dec =>
            rw [htρ] at hu_beh
            have hlt := hadm_lt (Or.inl ⟨Or.inl htρ, Or.inr htσ⟩)
            have hε : 0 < (p.σ idx + shift - p.ρ idx) / 2 := by dsimp only [shift]; linarith
            obtain ⟨N₁, hN₁⟩ := hu_beh.2.2 _ hε
            obtain ⟨N₂, hN₂⟩ := hv_conv _ hε
            let N := max N₁ N₂
            refine ⟨fun l => N + l, fun _ _ h => by dsimp only; omega, fun l₁ l₂ _ => ?_⟩
            have h1 := hN₁ (N + l₁) (by omega)
            have h2 := hN₂ (N + l₂) (by omega)
            dsimp only [v, shift]; linarith
          | inc =>
            rw [htρ] at hu_beh
            obtain ⟨hu_mono, hu_lt, _⟩ := hu_beh
            have hle := hadm_le (Or.inr ⟨htρ, by rw [htσ]; simp⟩)
            have hv_gt_u : ∀ k : ℕ, ∃ N : ℕ, ∀ l ≥ N, u k < v l := fun k => by
              have hε : 0 < p.σ idx + shift - u k := by
                have := hu_lt k; dsimp only [shift] at hle ⊢; linarith
              obtain ⟨N, hN⟩ := hv_conv _ hε
              exact ⟨N, fun l hl => by
                have := hN l hl; dsimp only [v, shift]; linarith⟩
            let φ : ℕ → ℕ := fun s =>
              Nat.rec 0 (fun _ prev => max (prev + 1) (Classical.choose (hv_gt_u prev))) s
            have hφ : StrictMono φ := strictMono_nat_of_lt_succ fun s =>
              lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
            refine ⟨φ, hφ, fun l₁ l₂ hl => ?_⟩
            cases l₂ with
            | zero => omega
            | succ l₂' =>
              have h1 : u (φ l₁) ≤ u (φ l₂') := hu_mono.monotone (hφ.monotone (by omega))
              have h2 : u (φ l₂') < v (φ (l₂' + 1)) :=
                Classical.choose_spec (hv_gt_u (φ l₂')) (φ (l₂' + 1)) (le_max_right _ _)
              exact lt_of_le_of_lt h1 h2
      obtain ⟨φ, hφ, hφ_lt⟩ := hex_φ
      refine ⟨a ∘ φ, ha_comp.comp_strictMono hφ, fun i hi l₁ l₂ hl => ?_⟩
      by_cases hlt : i.val < r'
      · exact ha_prev i hlt (hφ hl)
      · have heq : i = idx := Fin.ext (by dsimp only [idx]; omega)
        subst heq
        exact hφ_lt hl
  obtain ⟨a, ha_comp, ha_ineq⟩ := hstep n (le_refl n)
  exact ⟨a, ha_comp.1, fun l₁ l₂ hl => ⟨fun i => ha_ineq i i.isLt hl, ha_comp.2.1 hl⟩⟩

/-! ### Part 2: Monotone Convergence Subsequence Over `ℝ` and `lem:ramsey-compatible` -/

/-- Every real sequence admits a strictly increasing subsequence with a definite `ConvBehavior`. -/
private theorem exists_convBehavior_subseq (f : ℕ → ℝ) :
    ∃ (t : ConvType) (val : ℝ) (φ : ℕ → ℕ), StrictMono φ ∧ ConvBehavior (f ∘ φ) t val := by
  classical
  let col : ℕ → ℕ → Fin 3 := fun i j =>
    if f i < f j then 0 else if f i = f j then 1 else 2
  obtain ⟨c, φ, hφ, hc⟩ := ramsey_subseq col
  rcases c with ⟨cv, hcv⟩
  match cv with
  | 0 =>
    -- Color 0: strictly increasing
    have hmono : StrictMono (f ∘ φ) := fun i j hij => by
      have h := hc hij
      dsimp only [col] at h
      split_ifs at h with h1 h2
      · exact h1
      · simp at h
      · simp at h
    by_cases hbdd : ∃ M : ℝ, ∀ k : ℕ, f (φ k) ≤ M
    · obtain ⟨M, hM⟩ := hbdd
      have hBddAbove : BddAbove (Set.range (f ∘ φ)) := ⟨M, by rintro _ ⟨k, rfl⟩; exact hM k⟩
      let L : ℝ := sSup (Set.range (f ∘ φ))
      refine ⟨.inc, L, φ, hφ, hmono, fun k => ?_, fun ε hε => ?_⟩
      · exact lt_of_lt_of_le (hmono (Nat.lt_succ_self k)) (le_csSup hBddAbove ⟨k + 1, rfl⟩)
      · have hlt : L - ε < sSup (Set.range (f ∘ φ)) := by dsimp only [L]; linarith
        obtain ⟨_, ⟨N, rfl⟩, hN⟩ := exists_lt_of_lt_csSup (Set.range_nonempty _) hlt
        exact ⟨N, fun k hk => lt_of_lt_of_le hN (hmono.monotone hk)⟩
    · push Not at hbdd
      refine ⟨.posInf, 0, φ, hφ, hmono, fun M => ?_⟩
      obtain ⟨N, hN⟩ := hbdd M
      exact ⟨N, fun k hk => lt_of_lt_of_le hN (hmono.monotone hk)⟩
  | 1 =>
    -- Color 1: constant
    have hconst : ∀ k : ℕ, f (φ k) = f (φ 0) := fun k => by
      cases k with
      | zero => rfl
      | succ k' =>
        have h := hc (Nat.zero_lt_succ k')
        dsimp only [col] at h
        split_ifs at h with h1 h2
        · simp at h
        · exact h2.symm
        · simp at h
    exact ⟨.const, f (φ 0), φ, hφ, hconst⟩
  | 2 =>
    -- Color 2: strictly decreasing
    have hanti : StrictAnti (f ∘ φ) := fun i j hij => by
      have h := hc hij
      dsimp only [col] at h
      split_ifs at h with h1 h2
      · simp at h
      · simp at h
      · exact lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2)
    by_cases hbdd : ∃ M : ℝ, ∀ k : ℕ, M ≤ f (φ k)
    · obtain ⟨M, hM⟩ := hbdd
      have hBddBelow : BddBelow (Set.range (f ∘ φ)) := ⟨M, by rintro _ ⟨k, rfl⟩; exact hM k⟩
      let L : ℝ := sInf (Set.range (f ∘ φ))
      refine ⟨.dec, L, φ, hφ, hanti, fun k => ?_, fun ε hε => ?_⟩
      · exact lt_of_le_of_lt (csInf_le hBddBelow ⟨k + 1, rfl⟩) (hanti (Nat.lt_succ_self k))
      · have hgt : sInf (Set.range (f ∘ φ)) < L + ε := by dsimp only [L]; linarith
        obtain ⟨_, ⟨N, rfl⟩, hN⟩ := exists_lt_of_csInf_lt (Set.range_nonempty _) hgt
        exact ⟨N, fun k hk => lt_of_le_of_lt (hanti.antitone hk) hN⟩
    · push Not at hbdd
      refine ⟨.negInf, 0, φ, hφ, hanti, fun M => ?_⟩
      obtain ⟨N, hN⟩ := hbdd M
      exact ⟨N, fun k hk => lt_of_le_of_lt (hanti.antitone hk) hN⟩
  | _ + 3 => omega

/-- **Lemma `lem:ramsey-compatible`** (`main.tex:1373-1420`):
For a conjunctive real system `sys` and `c : Fin m → ℝ`, an infinite clique exists iff there is a
`c`-admissible profile admitting a compatible sequence satisfying the equality constraints. -/
theorem real_clique_iff_admissible_compatible {d m n k : ℕ}
    (sys : RealSystem ℝ d m n k) (c : Fin m → ℝ) :
    HasInfiniteClique (sys.Holds c) ↔
      ∃ p : RealProfile ℝ n, p.Admissible sys c ∧ ∃ a, sys.CompatibleSeq p c a := by
  classical
  constructor
  · rintro ⟨a₀, ha₀_inj, ha₀_edge⟩
    -- Iteratively refine `a₀` across all `2 * n` coordinate functions `(r_i, s_i)`
    have href : ∀ r : ℕ, r ≤ n →
        ∃ (a : ℕ → Fin d → ℝ) (ρ σ : Fin n → ℝ) (tρ tσ : Fin n → ConvType),
          Function.Injective a ∧
          (∀ ⦃l₁ l₂ : ℕ⦄, l₁ < l₂ → sys.Holds c (a l₁) (a l₂)) ∧
          ∀ i : Fin n, i.val < r →
            ConvBehavior (fun l => fieldDot (sys.r i) (a l)) (tρ i) (ρ i) ∧
            ConvBehavior (fun l => fieldDot (sys.s i) (a l)) (tσ i) (σ i) := by
      intro r hr
      induction r with
      | zero =>
        exact ⟨a₀, fun _ => 0, fun _ => 0, fun _ => .const, fun _ => .const,
          ha₀_inj, ha₀_edge, fun _ hi => by omega⟩
      | succ r' ih =>
        obtain ⟨a, ρ, σ, tρ, tσ, ha_inj, ha_edge, ha_beh⟩ := ih (by omega)
        let idx : Fin n := ⟨r', hr⟩
        obtain ⟨tr, vr, φ₁, hφ₁, hbr⟩ :=
          exists_convBehavior_subseq (fun l => fieldDot (sys.r idx) (a l))
        obtain ⟨ts, vs, φ₂, hφ₂, hbs⟩ :=
          exists_convBehavior_subseq (fun l => fieldDot (sys.s idx) (a (φ₁ l)))
        let φ := φ₁ ∘ φ₂
        have hφ : StrictMono φ := hφ₁.comp hφ₂
        refine ⟨a ∘ φ, Function.update ρ idx vr, Function.update σ idx vs,
          Function.update tρ idx tr, Function.update tσ idx ts,
          ha_inj.comp hφ.injective, fun l₁ l₂ hl => ha_edge (hφ hl), fun i hi => ?_⟩
        by_cases hlt : i.val < r'
        · have hne : i ≠ idx := fun h => by subst h; dsimp only [idx] at hlt; omega
          simp only [Function.update_of_ne hne]
          exact ⟨(ha_beh i hlt).1.comp_strictMono hφ, (ha_beh i hlt).2.comp_strictMono hφ⟩
        · have heq : i = idx := Fin.ext (by dsimp only [idx]; omega)
          subst heq
          simp only [Function.update_self]
          exact ⟨hbr.comp_strictMono hφ₂, hbs⟩
    obtain ⟨a, ρ, σ, tρ, tσ, ha_inj, ha_edge, ha_beh⟩ := href n (le_refl n)
    let p : RealProfile ℝ n := ⟨ρ, σ, tρ, tσ⟩
    refine ⟨p, ?_, a, ha_inj, fun l₁ l₂ hl j => (ha_edge hl).2 j, fun i => ha_beh i i.isLt⟩
    -- Verify `c`-admissibility of `p`
    intro i
    dsimp only [p]
    obtain ⟨hbr, hbs⟩ := ha_beh i i.isLt
    let shift : ℝ := fieldDot (sys.t i) c + sys.h i
    have hlt_edge : ∀ ⦃l₁ l₂ : ℕ⦄, l₁ < l₂ →
        fieldDot (sys.r i) (a l₁) < fieldDot (sys.s i) (a l₂) + shift :=
      fun l₁ l₂ hl => by
        have := (ha_edge hl).1 i
        dsimp only [shift]; linarith
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hneg
      rw [hneg] at hbs
      obtain ⟨N, hN⟩ := hbs.2 (fieldDot (sys.r i) (a 0) - shift)
      have h1 := hN (max 1 N) (le_max_right _ _)
      have h2 := hlt_edge (lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 N))
      linarith
    · intro hpos
      rw [hpos] at hbr
      cases hts : tσ i with
      | posInf => rfl
      | negInf =>
        rw [hts] at hbs
        obtain ⟨N, hN⟩ := hbs.2 (fieldDot (sys.r i) (a 0) - shift)
        have h1 := hN (max 1 N) (le_max_right _ _)
        have h2 := hlt_edge (lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 N))
        linarith
      | const =>
        rw [hts] at hbs
        obtain ⟨N, hN⟩ := hbr.2 (σ i + shift)
        have h1 := hN N (le_refl N)
        have h2 := hlt_edge (Nat.lt_succ_self N)
        have h3 := hbs (N + 1)
        linarith
      | inc =>
        rw [hts] at hbs
        obtain ⟨N, hN⟩ := hbr.2 (σ i + shift)
        have h1 := hN N (le_refl N)
        have h2 := hlt_edge (Nat.lt_succ_self N)
        have h3 := hbs.2.1 (N + 1)
        linarith
      | dec =>
        rw [hts] at hbs
        obtain ⟨N₁, hN₁⟩ := hbs.2.2 1 zero_lt_one
        obtain ⟨N₂, hN₂⟩ := hbr.2 (σ i + 1 + shift)
        let N := max N₁ N₂
        have h1 := hN₂ N (le_max_right _ _)
        have h2 := hlt_edge (Nat.lt_succ_self N)
        have h3 := hN₁ (N + 1) (by omega)
        linarith
    · rintro (⟨h1 | h1, h2 | h2⟩ | ⟨h1, h2⟩)
      · -- `tρ = dec`, `tσ = const`: `ρ < r(a 0) < s(a 1) + shift = σ + shift`
        rw [h1] at hbr; rw [h2] at hbs
        have hr0 := hbr.2.1 0
        have hs1 := hbs 1
        have he := hlt_edge (by omega : (0 : ℕ) < 1)
        dsimp only [p, shift] at he ⊢; linarith
      · -- `tρ = dec`, `tσ = inc`: `ρ < r(a 0) < s(a 1) + shift < σ + shift`
        rw [h1] at hbr; rw [h2] at hbs
        have hr0 := hbr.2.1 0
        have hs1 := hbs.2.1 1
        have he := hlt_edge (by omega : (0 : ℕ) < 1)
        dsimp only [p, shift] at he ⊢; linarith
      · -- `tρ = const`, `tσ = const`: `ρ = r(a 0) < s(a 1) + shift = σ + shift`
        rw [h1] at hbr; rw [h2] at hbs
        have hr0 := hbr 0
        have hs1 := hbs 1
        have he := hlt_edge (by omega : (0 : ℕ) < 1)
        dsimp only [p, shift] at he ⊢; linarith
      · -- `tρ = const`, `tσ = inc`: `ρ = r(a 0) < s(a 1) + shift < σ + shift`
        rw [h1] at hbr; rw [h2] at hbs
        have hr0 := hbr 0
        have hs1 := hbs.2.1 1
        have he := hlt_edge (by omega : (0 : ℕ) < 1)
        dsimp only [p, shift] at he ⊢; linarith
      · -- `tρ = dec`, `tσ = dec`: `ρ < r(a 0) ≤ σ + shift`
        rw [h1] at hbr; rw [h2] at hbs
        have hr0 := hbr.2.1 0
        have hle0 : fieldDot (sys.r i) (a 0) ≤ σ i + shift := by
          by_contra hgt
          push Not at hgt
          have hε : 0 < fieldDot (sys.r i) (a 0) - (σ i + shift) := by linarith
          obtain ⟨N, hN⟩ := hbs.2.2 _ hε
          have h1' := hN (max 1 N) (le_max_right _ _)
          have h2' := hlt_edge (lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 N))
          linarith
        dsimp only [p, shift] at hle0 ⊢; linarith
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · -- `tρ = const`, `tσ = dec`: `ρ = r(a 0) < s(a l) + shift → σ + shift`, so `ρ ≤ σ + shift`
        rw [h1] at hbr; rw [h2] at hbs
        by_contra hgt; push Not at hgt
        have hε : 0 < ρ i - (σ i + shift) := by dsimp only [p, shift] at hgt ⊢; linarith
        obtain ⟨N, hN⟩ := hbs.2.2 _ hε
        have h1' := hN (max 1 N) (le_max_right _ _)
        have h2' := hlt_edge (lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 N))
        have hr0 := hbr 0
        linarith
      · -- `tρ = inc`, `tσ ≠ posInf`: `r(a l) → ρ` from below, `s(a l) → σ`
        rw [h1] at hbr
        by_contra hgt; push Not at hgt
        have hgap : 0 < ρ i - (σ i + shift) := by dsimp only [p, shift] at hgt ⊢; linarith
        cases hts : tσ i with
        | posInf => exact h2 hts
        | negInf =>
          rw [hts] at hbs
          obtain ⟨N, hN⟩ := hbs.2 (fieldDot (sys.r i) (a 0) - shift)
          have h1' := hN (max 1 N) (le_max_right _ _)
          have h2' := hlt_edge (lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 N))
          linarith
        | const =>
          rw [hts] at hbs
          obtain ⟨N, hN⟩ := hbr.2.2 _ hgap
          have h1' := hN N (le_refl N)
          have h2' := hlt_edge (Nat.lt_succ_self N)
          have h3' := hbs (N + 1)
          linarith
        | inc =>
          rw [hts] at hbs
          obtain ⟨N, hN⟩ := hbr.2.2 _ hgap
          have h1' := hN N (le_refl N)
          have h2' := hlt_edge (Nat.lt_succ_self N)
          have h3' := hbs.2.1 (N + 1)
          linarith
        | dec =>
          rw [hts] at hbs
          have hε : 0 < (ρ i - (σ i + shift)) / 2 := by linarith
          obtain ⟨N₁, hN₁⟩ := hbr.2.2 _ hε
          obtain ⟨N₂, hN₂⟩ := hbs.2.2 _ hε
          let N := max N₁ N₂
          have h1' := hN₁ N (le_max_left _ _)
          have h2' := hN₂ (N + 1) (by omega)
          have h3' := hlt_edge (Nat.lt_succ_self N)
          linarith
  · rintro ⟨p, hadm, a, ha⟩
    exact real_compatible_implies_clique sys c p hadm a ha

/-! ### Part 3: **Lemma `existence-d-infty`** (`main.tex:1452-1502`) -/

private theorem max_fin_val {K : Type*} [LinearOrder K] [Zero K] {n : ℕ} (f : Fin n → K) :
    ∃ M : K, ∀ j : Fin n, f j ≤ M := by
  let l := List.finRange n
  let M : K := l.foldl (fun acc j => max acc (f j)) 0
  have hfold : ∀ (xs : List (Fin n)) (init : K),
      init ≤ xs.foldl (fun acc j => max acc (f j)) init ∧
      ∀ j ∈ xs, f j ≤ xs.foldl (fun acc j => max acc (f j)) init := by
    intro xs
    induction xs with
    | nil => intro init; exact ⟨le_refl _, fun _ h => by simp at h⟩
    | cons x rest ih =>
      intro init
      simp only [List.foldl_cons, List.mem_cons]
      obtain ⟨h1, h2⟩ := ih (max init (f x))
      refine ⟨le_trans (le_max_left _ _) h1, fun y hy => ?_⟩
      rcases hy with rfl | hy'
      · exact le_trans (le_max_right _ _) h1
      · exact h2 y hy'
  exact ⟨M, fun j => (hfold l 0).2 j (List.mem_finRange j)⟩

/-- **Lemma `existence-d-infty`** (`main.tex:1452-1502`):
Let `A : Fin m → Fin d → K` and `B : Fin n → Fin d → K` be linear maps over an Archimedean
linearly ordered field `K`. If a sequence `a : ℕ → Fin d → K` satisfies `A a_k → v` and `B` is
simultaneously unbounded on `a`, then there exist `a*` with `A a* = v` and `d_∞` with
`A d_∞ = 0` and `B d_∞ ≫ 0`. -/
theorem existence_d_infty {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [Archimedean K] {d m n : ℕ}
    (A : Fin m → (Fin d → K)) (B : Fin n → (Fin d → K)) (v : Fin m → K)
    (a₀ : ℕ → Fin d → K)
    (hA : ∀ ε : K, 0 < ε → ∃ N : ℕ, ∀ k ≥ N, ∀ i : Fin m, |fieldDot (A i) (a₀ k) - v i| < ε)
    (hB : ∀ M : K, ∃ N : ℕ, ∀ k ≥ N, ∀ q : Fin n, M ≤ fieldDot (B q) (a₀ k)) :
    ∃ (aStar dinf : Fin d → K),
      (∀ i : Fin m, fieldDot (A i) aStar = v i) ∧
      (∀ i : Fin m, fieldDot (A i) dinf = 0) ∧
      (∀ q : Fin n, 0 < fieldDot (B q) dinf) := by
  classical
  let Good (a : ℕ → Fin d → K) : Prop :=
    (∀ ε : K, 0 < ε → ∃ N : ℕ, ∀ k ≥ N, ∀ i : Fin m, |fieldDot (A i) (a k) - v i| < ε) ∧
    (∀ M : K, ∃ N : ℕ, ∀ k ≥ N, ∀ q : Fin n, M ≤ fieldDot (B q) (a k))
  have hstep : ∀ r : ℕ, r ≤ m →
      ∃ a : ℕ → Fin d → K, Good a ∧
        ∀ i : Fin m, i.val < r → ∀ k : ℕ, fieldDot (A i) (a k) = v i := by
    intro r hr
    induction r with
    | zero => exact ⟨a₀, ⟨hA, hB⟩, fun _ hi => by omega⟩
    | succ r' ih =>
      obtain ⟨a, ⟨hAa, hBa⟩, hprev⟩ := ih (by omega)
      let j : Fin m := ⟨r', hr⟩
      let f : ℕ → K := fun k => fieldDot (A j) (a k) - v j
      by_cases hinf0 : ∀ K₀ : ℕ, ∃ k ≥ K₀, f k = 0
      · -- Infinitely many indices already hit `f k = 0`
        let φ : ℕ → ℕ := fun s =>
          Nat.rec (Classical.choose (hinf0 0))
            (fun _ prev => Classical.choose (hinf0 (prev + 1))) s
        have hφ : StrictMono φ := strictMono_nat_of_lt_succ fun s => by
          have hspec := (Classical.choose_spec (hinf0 (φ s + 1))).1
          exact Nat.lt_of_succ_le hspec
        have hφ0 : ∀ s : ℕ, f (φ s) = 0 := fun s => by
          cases s with
          | zero => exact (Classical.choose_spec (hinf0 0)).2
          | succ s' => exact (Classical.choose_spec (hinf0 (φ s' + 1))).2
        refine ⟨a ∘ φ, ⟨fun ε hε => ?_, fun M => ?_⟩, fun i hi s => ?_⟩
        · obtain ⟨N, hN⟩ := hAa ε hε
          exact ⟨N, fun s hs i => hN (φ s) (le_trans hs (hφ.id_le s)) i⟩
        · obtain ⟨N, hN⟩ := hBa M
          exact ⟨N, fun s hs q => hN (φ s) (le_trans hs (hφ.id_le s)) q⟩
        · by_cases hlt : i.val < r'
          · exact hprev i hlt (φ s)
          · have heq : i = j := Fin.ext (by dsimp only [j]; omega)
            subst heq
            have h0 := hφ0 s
            dsimp only [f, Function.comp_apply] at h0 ⊢
            linarith
      · -- Eventually `f k ≠ 0`; extract constant-sign subsequence and project onto `T_{r'+1}`
        push Not at hinf0
        obtain ⟨K₀, hK₀⟩ := hinf0
        let a₁ : ℕ → Fin d → K := fun k => a (K₀ + k)
        have hne0 : ∀ k : ℕ, fieldDot (A j) (a₁ k) - v j ≠ 0 :=
          fun k => hK₀ (K₀ + k) (by omega)
        obtain ⟨posSign, ψ, hψ, hsign⟩ :=
          pigeonhole_subseq (fun k => decide (0 < fieldDot (A j) (a₁ k) - v j))
        let a₂ : ℕ → Fin d → K := fun k => a₁ (ψ k)
        have hGood2 : Good a₂ := by
          constructor
          · intro ε hε
            obtain ⟨N, hN⟩ := hAa ε hε
            exact ⟨N, fun k hk i => hN (K₀ + ψ k)
              (by have := hψ.id_le k; dsimp only [id_eq] at this; omega) i⟩
          · intro M
            obtain ⟨N, hN⟩ := hBa M
            exact ⟨N, fun k hk q => hN (K₀ + ψ k)
              (by have := hψ.id_le k; dsimp only [id_eq] at this; omega) q⟩
        have hprev2 : ∀ i : Fin m, i.val < r' → ∀ k : ℕ, fieldDot (A i) (a₂ k) = v i :=
          fun i hi k => hprev i hi (K₀ + ψ k)
        let f₂ : ℕ → K := fun k => fieldDot (A j) (a₂ k) - v j
        have hf₂_sign : (∀ k : ℕ, 0 < f₂ k) ∨ (∀ k : ℕ, f₂ k < 0) := by
          cases hps : posSign
          · right; intro k
            have h := hsign k; rw [hps, decide_eq_false_iff_not, not_lt] at h
            exact lt_of_le_of_ne h (hne0 (ψ k))
          · left; intro k
            have h := hsign k; rw [hps, decide_eq_true_eq] at h
            exact h
        -- For every `(M, ε)` with `ε > 0`, construct a single vector `a' ∈ T_{r'+1}`
        have hpoint : ∀ (M ε : K), 0 < ε →
            ∃ a' : Fin d → K,
              (∀ i : Fin m, i.val < r' + 1 → fieldDot (A i) a' = v i) ∧
              (∀ i : Fin m, |fieldDot (A i) a' - v i| < ε) ∧
              (∀ q : Fin n, M ≤ fieldDot (B q) a') := by
          intro M ε hε
          let δ : K := ε / 5
          have hδ : 0 < δ := by dsimp only [δ]; linarith
          obtain ⟨N₁, hN₁⟩ := hGood2.1 δ hδ
          obtain ⟨N₂, hN₂⟩ := hGood2.2 M
          let k : ℕ := max N₁ N₂
          have hkA : ∀ i : Fin m, |fieldDot (A i) (a₂ k) - v i| < δ := hN₁ k (le_max_left _ _)
          have hkB : ∀ q : Fin n, M ≤ fieldDot (B q) (a₂ k) := hN₂ k (le_max_right _ _)
          obtain ⟨MB, hMB⟩ := max_fin_val (fun q => fieldDot (B q) (a₂ k))
          have hfk_abs_pos : 0 < |f₂ k| := abs_pos.mpr (hne0 (ψ k))
          obtain ⟨N₃, hN₃⟩ := hGood2.1 (min δ (|f₂ k| / 2)) (lt_min hδ (by linarith))
          obtain ⟨N₄, hN₄⟩ := hGood2.2 (MB + 1)
          let l : ℕ := max N₃ N₄
          have hlA : ∀ i : Fin m, |fieldDot (A i) (a₂ l) - v i| < δ :=
            fun i => lt_of_lt_of_le (hN₃ l (le_max_left _ _) i) (min_le_left _ _)
          have hl_half : |f₂ l| < |f₂ k| / 2 :=
            lt_of_lt_of_le (hN₃ l (le_max_left _ _) j) (min_le_right _ _)
          have hlB : ∀ q : Fin n, fieldDot (B q) (a₂ k) < fieldDot (B q) (a₂ l) := fun q => by
            have h1 := hN₄ l (le_max_right _ _) q
            have h2 := hMB q
            linarith
          have hdenom_ne : f₂ k - f₂ l ≠ 0 := by
            intro h0
            have heq : f₂ l = f₂ k := by linarith
            rw [heq] at hl_half
            linarith
          let α : K := f₂ k / (f₂ k - f₂ l)
          have hα_bounds : 1 < α ∧ α < 2 := by
            rcases hf₂_sign with hpos | hneg
            · have hk_pos := hpos k
              have hl_pos := hpos l
              rw [abs_of_pos hk_pos, abs_of_pos hl_pos] at hl_half
              have hd_pos : 0 < f₂ k - f₂ l := by linarith
              dsimp only [α]
              constructor
              · rw [one_lt_div hd_pos]; linarith
              · rw [div_lt_iff₀ hd_pos]; linarith
            · have hk_neg := hneg k
              have hl_neg := hneg l
              rw [abs_of_neg hk_neg, abs_of_neg hl_neg] at hl_half
              have hd_neg : f₂ k - f₂ l < 0 := by linarith
              have hdiv_eq : f₂ k / (f₂ k - f₂ l) = (-f₂ k) / (-(f₂ k - f₂ l)) := by
                rw [neg_div_neg_eq]
              have hd_pos : 0 < -(f₂ k - f₂ l) := by linarith
              dsimp only [α]
              rw [hdiv_eq]
              constructor
              · rw [one_lt_div hd_pos]; linarith
              · rw [div_lt_iff₀ hd_pos]; linarith
          let a' : Fin d → K := fun idx' => a₂ k idx' + α * (a₂ l idx' - a₂ k idx')
          have hdot : ∀ (row : Fin d → K),
              fieldDot row a' =
                fieldDot row (a₂ k) + α * (fieldDot row (a₂ l) - fieldDot row (a₂ k)) := by
            intro row
            have : a' = a₂ k + fun idx' => α * (a₂ l - a₂ k) idx' := rfl
            rw [this, fieldDot_add, fieldDot_smul, fieldDot_sub]
          refine ⟨a', fun i hi => ?_, fun i => ?_, fun q => ?_⟩
          · by_cases hlt : i.val < r'
            · rw [hdot, hprev2 i hlt k, hprev2 i hlt l]; ring
            · have heq : i = j := Fin.ext (by dsimp only [j]; omega)
              subst heq
              rw [hdot]
              have hmul : α * (fieldDot (A j) (a₂ l) - fieldDot (A j) (a₂ k)) = -f₂ k := by
                have hdiff : fieldDot (A j) (a₂ l) - fieldDot (A j) (a₂ k) = -(f₂ k - f₂ l) := by
                  dsimp only [f₂]; ring
                rw [hdiff]
                dsimp only [α]
                field_simp [hdenom_ne]
              rw [hmul]
              dsimp only [f₂]; ring
          · rw [hdot]
            let dk := fieldDot (A i) (a₂ k) - v i
            let dl := fieldDot (A i) (a₂ l) - v i
            have heq : fieldDot (A i) (a₂ k) + α * (fieldDot (A i) (a₂ l) - fieldDot (A i) (a₂ k))
                - v i = dk + α * (dl - dk) := by dsimp only [dk, dl]; ring
            rw [heq]
            have h1 : |dk| < δ := hkA i
            have h2 : |dl| < δ := hlA i
            have htri1 := abs_add_le dk (α * (dl - dk))
            rw [abs_mul, abs_of_pos (by linarith : 0 < α)] at htri1
            have htri2 := abs_sub dl dk
            have hmul_le : α * |dl - dk| ≤ 2 * (δ + δ) := by
              have h3 : |dl - dk| ≤ δ + δ := le_trans htri2 (by linarith)
              nlinarith [hα_bounds.1, hα_bounds.2, abs_nonneg (dl - dk)]
            have h5δ : 5 * δ = ε := by dsimp only [δ]; ring
            linarith
          · rw [hdot]
            have h1 := hkB q
            have h2 := hlB q
            nlinarith [hα_bounds.1]
        -- Assemble `a_new s` from `hpoint (s : K) (1 / (s + 1 : K))`
        have hpos_eps : ∀ s : ℕ, (0 : K) < 1 / ((s + 1 : ℕ) : K) := fun s =>
          one_div_pos.mpr (by exact_mod_cast Nat.succ_pos s)
        let aNew : ℕ → Fin d → K := fun s =>
          Classical.choose (hpoint (s : K) (1 / ((s + 1 : ℕ) : K)) (hpos_eps s))
        have haNew_spec : ∀ s : ℕ,
            (∀ i : Fin m, i.val < r' + 1 → fieldDot (A i) (aNew s) = v i) ∧
            (∀ i : Fin m, |fieldDot (A i) (aNew s) - v i| < 1 / ((s + 1 : ℕ) : K)) ∧
            (∀ q : Fin n, (s : K) ≤ fieldDot (B q) (aNew s)) :=
          fun s => Classical.choose_spec (hpoint (s : K) (1 / ((s + 1 : ℕ) : K)) (hpos_eps s))
        refine ⟨aNew, ⟨fun ε hε => ?_, fun M => ?_⟩, fun i hi s => (haNew_spec s).1 i hi⟩
        · obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
          refine ⟨N, fun s hs i => lt_trans ((haNew_spec s).2.1 i) ?_⟩
          have hpos : (0 : K) < ((s + 1 : ℕ) : K) := by exact_mod_cast Nat.succ_pos s
          have hgt : 1 / ε < ((s + 1 : ℕ) : K) := by
            have hle : (N : K) ≤ (s : K) := by exact_mod_cast hs
            push_cast; linarith
          rw [div_lt_iff₀ hpos]
          rw [div_lt_iff₀ hε] at hgt
          linarith
        · obtain ⟨N, hN⟩ := exists_nat_ge M
          exact ⟨N, fun s hs q =>
            le_trans hN (le_trans (by exact_mod_cast hs) ((haNew_spec s).2.2 q))⟩
  obtain ⟨a, ⟨_, hBa⟩, ha_eq⟩ := hstep m (le_refl m)
  obtain ⟨MB, hMB⟩ := max_fin_val (fun q => fieldDot (B q) (a 0))
  obtain ⟨N, hN⟩ := hBa (MB + 1)
  refine ⟨a 0, a N - a 0, fun i => ha_eq i i.isLt 0, fun i => ?_, fun q => ?_⟩
  · rw [fieldDot_sub, ha_eq i i.isLt N, ha_eq i i.isLt 0, sub_self]
  · rw [fieldDot_sub]
    have h1 := hN N (le_refl N) q
    have h2 := hMB q
    linarith

/-! ### Part 4: **Lemma `lem:compatible-vectors`** (`main.tex:1549-1611`) -/

/-- Backward direction of **Lemma `lem:compatible-vectors`** (`main.tex:1586-1611`), proved
uniformly over every Archimedean linearly ordered field `K` (including both `ℝ` and `ℚ`):
vectors `(a, d_c, d_∞)` in `K^d` yield a compatible sequence in `K^d`. -/
theorem real_vectors_implies_compatible {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [Archimedean K] {d m n k : ℕ}
    (sys : RealSystem K d m n k) (p : RealProfile K n) (c : Fin m → K)
    (a dc dinf : Fin d → K) (hvec : sys.CompatibleVectors p c a dc dinf) :
    ∃ seq : ℕ → Fin d → K, sys.CompatibleSeq p c seq := by
  classical
  obtain ⟨hdc_ne, hA, hD, hU, hEq⟩ := hvec
  -- Choose coordinate `idx₀` where `dc idx₀ ≠ 0`
  have hex_dc : ∃ idx₀ : Fin d, dc idx₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hdc_ne (funext hall)
  obtain ⟨idx₀, hidx₀⟩ := hex_dc
  -- Choose `k₀ ≥ 1` so `(1/k) dc` is dominated by `k dinf` on all nonzero `dinf` rows
  have hdom : ∀ (x y : K), y ≠ 0 → ∃ K₀ : ℕ, 1 ≤ K₀ ∧ ∀ k₁ k₂ : ℕ, K₀ ≤ k₁ → k₁ < k₂ →
      |x / ((k₁ : K) * (k₂ : K))| < |y| := fun x y hy => by
    obtain ⟨N, hN⟩ := exists_nat_gt (|x| / |y|)
    refine ⟨max 1 N, le_max_left _ _, fun k₁ k₂ hk₁ h12 => ?_⟩
    have hk₁_pos : (0 : K) < (k₁ : K) := by
      have : 1 ≤ k₁ := le_trans (le_max_left 1 N) hk₁
      exact_mod_cast (by omega : 0 < k₁)
    have hk₂_pos : (0 : K) < (k₂ : K) := by
      have : 1 ≤ k₂ := le_trans (le_max_left 1 N) (le_of_lt (lt_of_le_of_lt hk₁ h12))
      exact_mod_cast (by omega : 0 < k₂)
    have hprod_pos : (0 : K) < (k₁ : K) * (k₂ : K) := mul_pos hk₁_pos hk₂_pos
    have hge1 : (1 : K) ≤ (k₂ : K) := by
      have : 1 ≤ k₂ := le_trans (le_max_left 1 N) (le_of_lt (lt_of_le_of_lt hk₁ h12))
      exact_mod_cast this
    have hk₁_le : (N : K) ≤ (k₁ : K) := by exact_mod_cast le_trans (le_max_right 1 N) hk₁
    have hk₁_gt : |x| / |y| < (k₁ : K) := lt_of_lt_of_le hN hk₁_le
    have hprod_gt : |x| / |y| < (k₁ : K) * (k₂ : K) := by nlinarith
    rw [abs_div, abs_of_pos hprod_pos, div_lt_iff₀ hprod_pos]
    have hy_pos : 0 < |y| := abs_pos.mpr hy
    rw [div_lt_iff₀ hy_pos] at hprod_gt
    linarith
  let boundFor : K → K → ℕ := fun x y =>
    if h : y ≠ 0 then Classical.choose (hdom x y h) else 1
  have hboundFor_spec : ∀ (x y : K), y ≠ 0 →
      1 ≤ boundFor x y ∧ ∀ k₁ k₂ : ℕ, boundFor x y ≤ k₁ → k₁ < k₂ →
        |x / ((k₁ : K) * (k₂ : K))| < |y| := fun x y hy => by
    dsimp only [boundFor]
    rw [dite_eq_left_of_eq_true (eq_true hy)]
    exact Classical.choose_spec (hdom x y hy)
  let rBound : Fin n → ℕ := fun i => boundFor (fieldDot (sys.r i) dc) (fieldDot (sys.r i) dinf)
  let sBound : Fin n → ℕ := fun i => boundFor (fieldDot (sys.s i) dc) (fieldDot (sys.s i) dinf)
  let k₀_inj : ℕ := boundFor (dc idx₀) (dinf idx₀)
  let maxList (f : Fin n → ℕ) : ℕ := (List.finRange n).foldl (fun acc i => max acc (f i)) 1
  have hmaxList : ∀ (f : Fin n → ℕ), 1 ≤ maxList f ∧ ∀ i : Fin n, f i ≤ maxList f := fun f => by
    have hfold : ∀ (xs : List (Fin n)) (init : ℕ),
        init ≤ xs.foldl (fun acc i => max acc (f i)) init ∧
        ∀ i ∈ xs, f i ≤ xs.foldl (fun acc i => max acc (f i)) init := by
      intro xs
      induction xs with
      | nil => intro init; exact ⟨le_refl _, fun _ h => by simp at h⟩
      | cons x rest ih =>
        intro init
        simp only [List.foldl_cons, List.mem_cons]
        obtain ⟨h1, h2⟩ := ih (max init (f x))
        refine ⟨le_trans (le_max_left _ _) h1, fun y hy => ?_⟩
        rcases hy with rfl | hy'
        · exact le_trans (le_max_right _ _) h1
        · exact h2 y hy'
    exact ⟨(hfold (List.finRange n) 1).1, fun i =>
      (hfold (List.finRange n) 1).2 i (List.mem_finRange i)⟩
  let k₀ : ℕ := max k₀_inj (max (maxList rBound) (maxList sBound))
  have hk₀_pos : 1 ≤ k₀ :=
    le_trans (hmaxList rBound).1 (le_trans (le_max_left _ _) (le_max_right _ _))
  have hk_lt : ∀ {l₁ l₂ : ℕ}, l₁ < l₂ → ((k₀ + l₁ : ℕ) : K) < ((k₀ + l₂ : ℕ) : K) :=
    fun h => by exact_mod_cast (by omega : k₀ + _ < k₀ + _)
  let seq : ℕ → Fin d → K := fun l idx =>
    a idx - (1 / ((k₀ + l : ℕ) : K)) * dc idx + ((k₀ + l : ℕ) : K) * dinf idx
  have hseq_dot : ∀ (row : Fin d → K) (l : ℕ),
      fieldDot row (seq l) =
        fieldDot row a - (1 / ((k₀ + l : ℕ) : K)) * fieldDot row dc +
          ((k₀ + l : ℕ) : K) * fieldDot row dinf := by
    intro row l
    have h1 : seq l = (a - fun idx => (1 / ((k₀ + l : ℕ) : K)) * dc idx) +
        fun idx => ((k₀ + l : ℕ) : K) * dinf idx := rfl
    rw [h1, fieldDot_add, fieldDot_sub, fieldDot_smul, fieldDot_smul]
  have hdiff_factor : ∀ (x y : K) (k₁ k₂ : ℕ), 1 ≤ k₁ → k₁ < k₂ →
      (1 / (k₁ : K) - 1 / (k₂ : K)) * x + ((k₂ : K) - (k₁ : K)) * y =
        ((k₂ : K) - (k₁ : K)) * (x / ((k₁ : K) * (k₂ : K)) + y) := fun x y k₁ k₂ hk₁ h12 => by
    have hk₁_ne : (k₁ : K) ≠ 0 := by exact_mod_cast (by omega : k₁ ≠ 0)
    have hk₂_ne : (k₂ : K) ≠ 0 := by exact_mod_cast (by omega : k₂ ≠ 0)
    field_simp [hk₁_ne, hk₂_ne]
  -- Helper proving `ConvBehavior` for any row `(row, t, val)` matching the profile conditions
  have hbeh_row : ∀ (row : Fin d → K) (t : ConvType) (val : K),
      boundFor (fieldDot row dc) (fieldDot row dinf) ≤ k₀ →
      (t.isFinite = true → fieldDot row a = val) →
      (t = .inc → 0 < fieldDot row dc) →
      (t = .dec → fieldDot row dc < 0) →
      (t = .const → fieldDot row dc = 0) →
      (t.isFinite = true → fieldDot row dinf = 0) →
      (t = .posInf → 0 < fieldDot row dinf) →
      (t = .negInf → fieldDot row dinf < 0) →
      ConvBehavior (fun l => fieldDot row (seq l)) t val := by
    intro row t val hbk hval hinc hdec hconst hfin0 hposInf hnegInf
    cases t with
    | const =>
      intro l; dsimp only
      rw [hseq_dot, hval rfl, hconst rfl, hfin0 rfl]; ring
    | inc =>
      have ha_eq := hval rfl
      have hdc_pos := hinc rfl
      have hinf0 := hfin0 rfl
      refine ⟨fun l₁ l₂ hl => ?_, fun l => ?_, fun ε hε => ?_⟩
      · dsimp only; rw [hseq_dot, hseq_dot, ha_eq, hinf0]
        have h1 : (0 : K) < ((k₀ + l₁ : ℕ) : K) := by exact_mod_cast (by omega : 0 < k₀ + l₁)
        have hinv : 1 / ((k₀ + l₂ : ℕ) : K) < 1 / ((k₀ + l₁ : ℕ) : K) :=
          one_div_lt_one_div_of_lt h1 (hk_lt hl)
        nlinarith
      · dsimp only; rw [hseq_dot, ha_eq, hinf0]
        have h1 : (0 : K) < 1 / ((k₀ + l : ℕ) : K) :=
          one_div_pos.mpr (by exact_mod_cast (by omega : 0 < k₀ + l))
        nlinarith
      · obtain ⟨N, hN⟩ := exists_nat_gt (fieldDot row dc / ε)
        refine ⟨N, fun l hl => ?_⟩
        dsimp only; rw [hseq_dot, ha_eq, hinf0]
        have hpos : (0 : K) < ((k₀ + l : ℕ) : K) := by exact_mod_cast (by omega : 0 < k₀ + l)
        have hgt : fieldDot row dc / ε < ((k₀ + l : ℕ) : K) :=
          lt_of_lt_of_le hN (by exact_mod_cast (by omega : N ≤ k₀ + l))
        have hmul : fieldDot row dc < ε * ((k₀ + l : ℕ) : K) := by
          rw [div_lt_iff₀ hε] at hgt; linarith
        have hdiv : 1 / ((k₀ + l : ℕ) : K) * fieldDot row dc < ε := by
          rw [one_div_mul_eq_div, div_lt_iff₀ hpos]; linarith
        linarith
    | dec =>
      have ha_eq := hval rfl
      have hdc_neg := hdec rfl
      have hinf0 := hfin0 rfl
      refine ⟨fun l₁ l₂ hl => ?_, fun l => ?_, fun ε hε => ?_⟩
      · dsimp only; rw [hseq_dot, hseq_dot, ha_eq, hinf0]
        have h1 : (0 : K) < ((k₀ + l₁ : ℕ) : K) := by exact_mod_cast (by omega : 0 < k₀ + l₁)
        have hinv : 1 / ((k₀ + l₂ : ℕ) : K) < 1 / ((k₀ + l₁ : ℕ) : K) :=
          one_div_lt_one_div_of_lt h1 (hk_lt hl)
        nlinarith
      · dsimp only; rw [hseq_dot, ha_eq, hinf0]
        have h1 : (0 : K) < 1 / ((k₀ + l : ℕ) : K) :=
          one_div_pos.mpr (by exact_mod_cast (by omega : 0 < k₀ + l))
        nlinarith
      · obtain ⟨N, hN⟩ := exists_nat_gt ((-fieldDot row dc) / ε)
        refine ⟨N, fun l hl => ?_⟩
        dsimp only; rw [hseq_dot, ha_eq, hinf0]
        have hpos : (0 : K) < ((k₀ + l : ℕ) : K) := by exact_mod_cast (by omega : 0 < k₀ + l)
        have hgt : (-fieldDot row dc) / ε < ((k₀ + l : ℕ) : K) :=
          lt_of_lt_of_le hN (by exact_mod_cast (by omega : N ≤ k₀ + l))
        have hmul : -fieldDot row dc < ε * ((k₀ + l : ℕ) : K) := by
          rw [div_lt_iff₀ hε] at hgt; linarith
        have hdiv : 1 / ((k₀ + l : ℕ) : K) * (-fieldDot row dc) < ε := by
          rw [one_div_mul_eq_div, div_lt_iff₀ hpos]; linarith
        linarith
    | posInf =>
      have hinf_pos := hposInf rfl
      refine ⟨fun l₁ l₂ hl => ?_, fun M => ?_⟩
      · dsimp only; rw [hseq_dot, hseq_dot]
        have hdiff_eq :
            (fieldDot row a - 1 / ((k₀ + l₂ : ℕ) : K) * fieldDot row dc +
              ((k₀ + l₂ : ℕ) : K) * fieldDot row dinf) -
            (fieldDot row a - 1 / ((k₀ + l₁ : ℕ) : K) * fieldDot row dc +
              ((k₀ + l₁ : ℕ) : K) * fieldDot row dinf) =
            (1 / ((k₀ + l₁ : ℕ) : K) - 1 / ((k₀ + l₂ : ℕ) : K)) * fieldDot row dc +
              (((k₀ + l₂ : ℕ) : K) - ((k₀ + l₁ : ℕ) : K)) * fieldDot row dinf := by ring
        have hfac := hdiff_factor (fieldDot row dc) (fieldDot row dinf) (k₀ + l₁) (k₀ + l₂)
          (by omega) (by omega)
        have hlt_abs := (hboundFor_spec _ _ (ne_of_gt hinf_pos)).2 (k₀ + l₁) (k₀ + l₂)
          (le_trans hbk (by omega)) (by omega)
        rw [abs_of_pos hinf_pos] at hlt_abs
        have hterm_pos : 0 < fieldDot row dc / (((k₀ + l₁ : ℕ) : K) * ((k₀ + l₂ : ℕ) : K)) +
            fieldDot row dinf := by
          have := neg_abs_le (fieldDot row dc / (((k₀ + l₁ : ℕ) : K) * ((k₀ + l₂ : ℕ) : K)))
          linarith
        have hk_pos : (0 : K) < ((k₀ + l₂ : ℕ) : K) - ((k₀ + l₁ : ℕ) : K) := sub_pos.mpr (hk_lt hl)
        have hpos_prod := mul_pos hk_pos hterm_pos
        linarith
      · obtain ⟨N, hN⟩ :=
          exists_nat_gt ((M - fieldDot row a + |fieldDot row dc|) / fieldDot row dinf)
        refine ⟨N, fun l hl => ?_⟩
        dsimp only; rw [hseq_dot]
        have hge1 : (1 : K) ≤ ((k₀ + l : ℕ) : K) := by exact_mod_cast (by omega : 1 ≤ k₀ + l)
        have hinv_le : 1 / ((k₀ + l : ℕ) : K) ≤ 1 := by
          rw [div_le_one (by linarith)]; exact hge1
        have hinv_nn : (0 : K) ≤ 1 / ((k₀ + l : ℕ) : K) := by positivity
        have hdc_bound : (1 / ((k₀ + l : ℕ) : K)) * fieldDot row dc ≤ |fieldDot row dc| := by
          have h1 := le_abs_self (fieldDot row dc)
          nlinarith [abs_nonneg (fieldDot row dc)]
        have hgt : (M - fieldDot row a + |fieldDot row dc|) / fieldDot row dinf <
            ((k₀ + l : ℕ) : K) :=
          lt_of_lt_of_le hN (by exact_mod_cast (by omega : N ≤ k₀ + l))
        rw [div_lt_iff₀ hinf_pos] at hgt
        linarith
    | negInf =>
      have hinf_neg := hnegInf rfl
      refine ⟨fun l₁ l₂ hl => ?_, fun M => ?_⟩
      · dsimp only; rw [hseq_dot, hseq_dot]
        have hdiff_eq :
            (fieldDot row a - 1 / ((k₀ + l₂ : ℕ) : K) * fieldDot row dc +
              ((k₀ + l₂ : ℕ) : K) * fieldDot row dinf) -
            (fieldDot row a - 1 / ((k₀ + l₁ : ℕ) : K) * fieldDot row dc +
              ((k₀ + l₁ : ℕ) : K) * fieldDot row dinf) =
            (1 / ((k₀ + l₁ : ℕ) : K) - 1 / ((k₀ + l₂ : ℕ) : K)) * fieldDot row dc +
              (((k₀ + l₂ : ℕ) : K) - ((k₀ + l₁ : ℕ) : K)) * fieldDot row dinf := by ring
        have hfac := hdiff_factor (fieldDot row dc) (fieldDot row dinf) (k₀ + l₁) (k₀ + l₂)
          (by omega) (by omega)
        have hlt_abs := (hboundFor_spec _ _ (ne_of_lt hinf_neg)).2 (k₀ + l₁) (k₀ + l₂)
          (le_trans hbk (by omega)) (by omega)
        rw [abs_of_neg hinf_neg] at hlt_abs
        have hterm_neg : fieldDot row dc / (((k₀ + l₁ : ℕ) : K) * ((k₀ + l₂ : ℕ) : K)) +
            fieldDot row dinf < 0 := by
          have := le_abs_self (fieldDot row dc / (((k₀ + l₁ : ℕ) : K) * ((k₀ + l₂ : ℕ) : K)))
          linarith
        have hk_pos : (0 : K) < ((k₀ + l₂ : ℕ) : K) - ((k₀ + l₁ : ℕ) : K) := sub_pos.mpr (hk_lt hl)
        have hneg_prod : (((k₀ + l₂ : ℕ) : K) - ((k₀ + l₁ : ℕ) : K)) *
            (fieldDot row dc / (((k₀ + l₁ : ℕ) : K) * ((k₀ + l₂ : ℕ) : K)) +
              fieldDot row dinf) < 0 := mul_neg_of_pos_of_neg hk_pos hterm_neg
        linarith
      · obtain ⟨N, hN⟩ :=
          exists_nat_gt ((fieldDot row a + |fieldDot row dc| - M) / (-fieldDot row dinf))
        refine ⟨N, fun l hl => ?_⟩
        dsimp only; rw [hseq_dot]
        have hge1 : (1 : K) ≤ ((k₀ + l : ℕ) : K) := by exact_mod_cast (by omega : 1 ≤ k₀ + l)
        have hinv_le : 1 / ((k₀ + l : ℕ) : K) ≤ 1 := by
          rw [div_le_one (by linarith)]; exact hge1
        have hinv_nn : (0 : K) ≤ 1 / ((k₀ + l : ℕ) : K) := by positivity
        have hdc_bound : -|fieldDot row dc| ≤ (1 / ((k₀ + l : ℕ) : K)) * fieldDot row dc := by
          have h1 := neg_abs_le (fieldDot row dc)
          nlinarith [abs_nonneg (fieldDot row dc)]
        have hgt : (fieldDot row a + |fieldDot row dc| - M) / (-fieldDot row dinf) <
            ((k₀ + l : ℕ) : K) :=
          lt_of_lt_of_le hN (by exact_mod_cast (by omega : N ≤ k₀ + l))
        rw [div_lt_iff₀ (by linarith : 0 < -fieldDot row dinf)] at hgt
        linarith
  refine ⟨seq, ?_, ?_, fun i => ⟨?_, ?_⟩⟩
  · -- Injectivity of `seq` via coordinate `idx₀`
    intro l₁ l₂ heq
    by_contra hne
    have hlt_ne : ∀ r₁ r₂ : ℕ, r₁ < r₂ → seq r₁ idx₀ ≠ seq r₂ idx₀ := fun r₁ r₂ hr => by
      have hdiff_eq : seq r₂ idx₀ - seq r₁ idx₀ =
          (1 / ((k₀ + r₁ : ℕ) : K) - 1 / ((k₀ + r₂ : ℕ) : K)) * dc idx₀ +
            (((k₀ + r₂ : ℕ) : K) - ((k₀ + r₁ : ℕ) : K)) * dinf idx₀ := by
        dsimp only [seq]; ring
      have hfac := hdiff_factor (dc idx₀) (dinf idx₀) (k₀ + r₁) (k₀ + r₂) (by omega) (by omega)
      have hk_ne : ((k₀ + r₂ : ℕ) : K) - ((k₀ + r₁ : ℕ) : K) ≠ 0 := by
        have : ((k₀ + r₁ : ℕ) : K) < ((k₀ + r₂ : ℕ) : K) := by
          exact_mod_cast (by omega : k₀ + r₁ < k₀ + r₂)
        linarith
      intro heq0
      have hprod0 : (((k₀ + r₂ : ℕ) : K) - ((k₀ + r₁ : ℕ) : K)) *
          (dc idx₀ / (((k₀ + r₁ : ℕ) : K) * ((k₀ + r₂ : ℕ) : K)) + dinf idx₀) = 0 := by
        linarith
      have hsum0 := (mul_eq_zero.mp hprod0).resolve_left hk_ne
      by_cases hinf0 : dinf idx₀ = 0
      · rw [hinf0, add_zero] at hsum0
        have hp_ne : ((k₀ + r₁ : ℕ) : K) * ((k₀ + r₂ : ℕ) : K) ≠ 0 := by
          have h1 : (0 : K) < ((k₀ + r₁ : ℕ) : K) := by exact_mod_cast (by omega : 0 < k₀ + r₁)
          have h2 : (0 : K) < ((k₀ + r₂ : ℕ) : K) := by exact_mod_cast (by omega : 0 < k₀ + r₂)
          exact ne_of_gt (mul_pos h1 h2)
        exact hidx₀ ((div_eq_zero_iff.mp hsum0).resolve_right hp_ne)
      · have hlt_abs := (hboundFor_spec (dc idx₀) (dinf idx₀) hinf0).2 (k₀ + r₁) (k₀ + r₂)
          (le_trans (le_max_left _ _) (Nat.le_add_right k₀ r₁)) (by omega)
        have heq_neg : dc idx₀ / (((k₀ + r₁ : ℕ) : K) * ((k₀ + r₂ : ℕ) : K)) = -dinf idx₀ := by
          linarith
        rw [heq_neg, abs_neg] at hlt_abs
        exact lt_irrefl _ hlt_abs
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hlt_ne l₁ l₂ hlt (congrFun heq idx₀)
    · exact hlt_ne l₂ l₁ hgt (congrFun heq idx₀).symm
  · -- Equality constraints
    intro l₁ l₂ _ j
    obtain ⟨hudc, huinf, hvdc, hvinf, hua⟩ := hEq j
    dsimp only [RealSystem.EqHolds]
    rw [hseq_dot, hseq_dot, hudc, huinf, hvdc, hvinf]
    linarith
  · exact hbeh_row (sys.r i) (p.tρ i) (p.ρ i)
      (le_trans ((hmaxList rBound).2 i) (le_trans (le_max_left _ _) (le_max_right _ _)))
      (hA i).1 (hD i).1 (hD i).2.1 (hD i).2.2.1 (hU i).1 (hU i).2.2.1 (hU i).2.2.2.1
  · exact hbeh_row (sys.s i) (p.tσ i) (p.σ i)
      (le_trans ((hmaxList sBound).2 i) (le_trans (le_max_right _ _) (le_max_right _ _)))
      (hA i).2 (hD i).2.2.2.1 (hD i).2.2.2.2.1 (hD i).2.2.2.2.2 (hU i).2.1 (hU i).2.2.2.2.1
      (hU i).2.2.2.2.2

/-- **Lemma `lem:compatible-vectors`** (`main.tex:1549-1611`):
For a conjunctive real system `sys`, profile `p`, and `c : Fin m → ℝ`, a compatible sequence
satisfying the equality constraints exists iff there exist `(a, d_c, d_∞)` satisfying
`sys.CompatibleVectors p c a d_c d_∞`. -/
theorem real_compatible_iff_vectors {d m n k : ℕ}
    (sys : RealSystem ℝ d m n k) (p : RealProfile ℝ n) (c : Fin m → ℝ) :
    (∃ seq : ℕ → Fin d → ℝ, sys.CompatibleSeq p c seq) ↔
      ∃ (a dc dinf : Fin d → ℝ), sys.CompatibleVectors p c a dc dinf := by
  classical
  constructor
  · rintro ⟨seq₀, hseq₀_inj, hseq₀_eq, hseq₀_beh⟩
    -- Shift by 1 so `u_j^T a_l`, `v_j^T a_l` are constant and `(u_j - v_j)^T a_l = w_j^T c + d_j`
    let seq : ℕ → Fin d → ℝ := fun l => seq₀ (l + 1)
    have hseq_comp : sys.CompatibleSeq p c seq :=
      RealSystem.CompatibleSeq.comp_strictMono ⟨hseq₀_inj, hseq₀_eq, hseq₀_beh⟩
        (fun _ _ h => by omega)
    have hu_const : ∀ j l, fieldDot (sys.u j) (seq l) = fieldDot (sys.u j) (seq 0) := by
      intro j l
      have h1 := hseq₀_eq (by omega : 0 + 1 < l + 2) j
      have h2 := hseq₀_eq (by omega : l + 1 < l + 2) j
      dsimp only [RealSystem.EqHolds] at h1 h2
      dsimp only [seq]; linarith
    have hv_const : ∀ j l, fieldDot (sys.v j) (seq l) = fieldDot (sys.v j) (seq 0) := by
      intro j l
      have h1 := hseq₀_eq (by omega : 0 < 0 + 1) j
      have h2 := hseq₀_eq (by omega : 0 < l + 1) j
      dsimp only [RealSystem.EqHolds] at h1 h2
      dsimp only [seq]; linarith
    have huv_const : ∀ j : Fin k, ∀ l : ℕ,
        fieldDot (sys.u j) (seq l) - fieldDot (sys.v j) (seq l) =
          fieldDot (sys.w j) c + sys.dConst j := by
      intro j l
      have h1 := hseq₀_eq (by omega : l + 1 < l + 2) j
      have h2 := hv_const j (l + 1)
      have h3 := hv_const j l
      dsimp only [RealSystem.EqHolds] at h1
      dsimp only [seq] at h2 h3 ⊢; linarith
    -- Take `dc := seq 1 - seq 0`
    let dc : Fin d → ℝ := seq 1 - seq 0
    have hdc_ne : dc ≠ 0 := by
      intro h0
      have heq : seq 1 = seq 0 := sub_eq_zero.mp h0
      exact absurd (hseq_comp.1 heq) (by omega)
    -- Pack all finite-limit rows `(L_p, C_p)` and equality rows `(u_j, v_j, u_j - v_j)` into `A`,
    -- and all divergent rows `(U_p)` into `B`, then apply `existence_d_infty`!
    let A : Fin (2 * n + 3 * k) → (Fin d → ℝ) := fun idx =>
      if h1 : idx.val < n then
        if (p.tρ ⟨idx.val, h1⟩).isFinite then sys.r ⟨idx.val, h1⟩ else 0
      else if h2 : idx.val < 2 * n then
        if (p.tσ ⟨idx.val - n, by omega⟩).isFinite then sys.s ⟨idx.val - n, by omega⟩ else 0
      else if h3 : idx.val < 2 * n + k then
        sys.u ⟨idx.val - 2 * n, by omega⟩
      else if h4 : idx.val < 2 * n + 2 * k then
        sys.v ⟨idx.val - (2 * n + k), by omega⟩
      else
        sys.u ⟨idx.val - (2 * n + 2 * k), by omega⟩ - sys.v ⟨idx.val - (2 * n + 2 * k), by omega⟩
    let vTarget : Fin (2 * n + 3 * k) → ℝ := fun idx =>
      if h1 : idx.val < n then
        if (p.tρ ⟨idx.val, h1⟩).isFinite then p.ρ ⟨idx.val, h1⟩ else 0
      else if h2 : idx.val < 2 * n then
        if (p.tσ ⟨idx.val - n, by omega⟩).isFinite then p.σ ⟨idx.val - n, by omega⟩ else 0
      else if h3 : idx.val < 2 * n + k then
        fieldDot (sys.u ⟨idx.val - 2 * n, by omega⟩) (seq 0)
      else if h4 : idx.val < 2 * n + 2 * k then
        fieldDot (sys.v ⟨idx.val - (2 * n + k), by omega⟩) (seq 0)
      else
        fieldDot (sys.w ⟨idx.val - (2 * n + 2 * k), by omega⟩) c +
          sys.dConst ⟨idx.val - (2 * n + 2 * k), by omega⟩
    -- Divergent rows `B` (for non-divergent slots use dummy `0`? Wait: `0` is NOT unbounded!
    -- Instead collect only the genuinely divergent rows in a list!)
    let divRows : List (Fin d → ℝ) :=
      ((List.finRange n).filterMap fun i =>
        match p.tρ i with
        | .posInf => some (sys.r i)
        | .negInf => some (-sys.r i)
        | _ => none) ++
      ((List.finRange n).filterMap fun i =>
        match p.tσ i with
        | .posInf => some (sys.s i)
        | .negInf => some (-sys.s i)
        | _ => none)
    let B : Fin divRows.length → (Fin d → ℝ) := fun q => divRows[q.val]'q.isLt
    have hdot_neg : ∀ (row x : Fin d → ℝ), fieldDot (-row) x = -fieldDot row x := by
      intro row x
      simp only [fieldDot, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
    have hdot_sub_left : ∀ (r₁ r₂ x : Fin d → ℝ),
        fieldDot (r₁ - r₂) x = fieldDot r₁ x - fieldDot r₂ x := by
      intro r₁ r₂ x
      simp only [fieldDot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
    have hconv_fin : ∀ (f : ℕ → ℝ) (t : ConvType) (val : ℝ),
        t.isFinite = true → ConvBehavior f t val →
        ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ l ≥ N, |f l - val| < ε := by
      intro f t val hfin hbeh ε hε
      cases t with
      | const => exact ⟨0, fun l _ => by rw [hbeh l, sub_self, abs_zero]; exact hε⟩
      | inc =>
        obtain ⟨_, hlt, hconv⟩ := hbeh
        obtain ⟨N, hN⟩ := hconv ε hε
        exact ⟨N, fun l hl => by
          have h1 := hlt l; have h2 := hN l hl
          rw [abs_lt]; constructor <;> linarith⟩
      | dec =>
        obtain ⟨_, hgt, hconv⟩ := hbeh
        obtain ⟨N, hN⟩ := hconv ε hε
        exact ⟨N, fun l hl => by
          have h1 := hgt l; have h2 := hN l hl
          rw [abs_lt]; constructor <;> linarith⟩
      | posInf => simp [ConvType.isFinite] at hfin
      | negInf => simp [ConvType.isFinite] at hfin
    -- Show `A (seq l) → vTarget` coordinatewise (hence uniformly across finite `Fin (2*n + 3*k)`)
    have hA_coord : ∀ (idx : Fin (2 * n + 3 * k)) (ε : ℝ), 0 < ε →
        ∃ N : ℕ, ∀ l ≥ N, |fieldDot (A idx) (seq l) - vTarget idx| < ε := by
      intro idx ε hε
      dsimp only [A, vTarget]
      split_ifs with h1 hf1 h2 hf2 h3 h4
      · exact hconv_fin _ _ _ hf1 (hseq_comp.2.2 ⟨idx.val, h1⟩).1 ε hε
      · exact ⟨0, fun l _ => by simp [fieldDot, hε]⟩
      · exact hconv_fin _ _ _ hf2 (hseq_comp.2.2 ⟨idx.val - n, by omega⟩).2 ε hε
      · exact ⟨0, fun l _ => by simp [fieldDot, hε]⟩
      · exact ⟨0, fun l _ => by
          rw [hu_const ⟨idx.val - 2 * n, by omega⟩ l, sub_self, abs_zero]; exact hε⟩
      · exact ⟨0, fun l _ => by
          rw [hv_const ⟨idx.val - (2 * n + k), by omega⟩ l, sub_self, abs_zero]; exact hε⟩
      · exact ⟨0, fun l _ => by
          rw [hdot_sub_left, huv_const ⟨idx.val - (2 * n + 2 * k), by omega⟩ l, sub_self,
            abs_zero]; exact hε⟩
    have hA_unif : ∀ ε : ℝ, 0 < ε →
        ∃ N : ℕ, ∀ l ≥ N, ∀ idx : Fin (2 * n + 3 * k),
          |fieldDot (A idx) (seq l) - vTarget idx| < ε := fun ε hε => by
      let th : Fin (2 * n + 3 * k) → ℕ := fun idx => Classical.choose (hA_coord idx ε hε)
      obtain ⟨N, hN⟩ := max_fin_val th
      exact ⟨N, fun l hl idx => Classical.choose_spec (hA_coord idx ε hε) l (le_trans (hN idx) hl)⟩
    have hB_coord : ∀ (q : Fin divRows.length) (M : ℝ),
        ∃ N : ℕ, ∀ l ≥ N, M ≤ fieldDot (B q) (seq l) := by
      intro q M
      have hmem : divRows[q.val]'q.isLt ∈ divRows := List.getElem_mem q.isLt
      simp only [divRows, List.mem_append, List.mem_filterMap, List.mem_finRange, true_and] at hmem
      rcases hmem with ⟨i, hi⟩ | ⟨i, hi⟩
      · cases ht : p.tρ i <;> rw [ht] at hi <;> simp only [Option.some.injEq, reduceCtorEq] at hi
        · have hbeh := (hseq_comp.2.2 i).1; rw [ht] at hbeh
          obtain ⟨N, hN⟩ := hbeh.2 (-M)
          exact ⟨N, fun l hl => by
            dsimp only [B]; rw [← hi, hdot_neg]; have := hN l hl; linarith⟩
        · have hbeh := (hseq_comp.2.2 i).1; rw [ht] at hbeh
          obtain ⟨N, hN⟩ := hbeh.2 M
          exact ⟨N, fun l hl => by
            dsimp only [B]; rw [← hi]; exact le_of_lt (hN l hl)⟩
      · cases ht : p.tσ i <;> rw [ht] at hi <;> simp only [Option.some.injEq, reduceCtorEq] at hi
        · have hbeh := (hseq_comp.2.2 i).2; rw [ht] at hbeh
          obtain ⟨N, hN⟩ := hbeh.2 (-M)
          exact ⟨N, fun l hl => by
            dsimp only [B]; rw [← hi, hdot_neg]; have := hN l hl; linarith⟩
        · have hbeh := (hseq_comp.2.2 i).2; rw [ht] at hbeh
          obtain ⟨N, hN⟩ := hbeh.2 M
          exact ⟨N, fun l hl => by
            dsimp only [B]; rw [← hi]; exact le_of_lt (hN l hl)⟩
    have hB_unif : ∀ M : ℝ, ∃ N : ℕ, ∀ l ≥ N, ∀ q : Fin divRows.length,
        M ≤ fieldDot (B q) (seq l) := fun M => by
      let th : Fin divRows.length → ℕ := fun q => Classical.choose (hB_coord q M)
      obtain ⟨N, hN⟩ := max_fin_val th
      exact ⟨N, fun l hl q => Classical.choose_spec (hB_coord q M) l (le_trans (hN q) hl)⟩
    obtain ⟨aStar, dinf, haStar, hdinf0, hdinfPos⟩ :=
      existence_d_infty A B vTarget seq hA_unif hB_unif
    refine ⟨aStar, dc, dinf, hdc_ne, ?_, ?_, ?_, ?_⟩
    · intro i
      exact ⟨fun hfin => by simpa [A, vTarget, i.isLt, hfin] using haStar ⟨i.val, by omega⟩,
        fun hfin => by
          simpa [A, vTarget, show ¬n + i.val < n by omega, show n + i.val < 2 * n by omega, hfin]
            using haStar ⟨n + i.val, by omega⟩⟩
    · intro i
      obtain ⟨hbr, hbs⟩ := hseq_comp.2.2 i
      refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
      · rw [h] at hbr; dsimp only [dc]; rw [fieldDot_sub]; have := hbr.1 Nat.zero_lt_one; linarith
      · rw [h] at hbr; dsimp only [dc]; rw [fieldDot_sub]; have := hbr.1 Nat.zero_lt_one; linarith
      · rw [h] at hbr; dsimp only [dc]; rw [fieldDot_sub]; have := hbr 1; have := hbr 0; linarith
      · rw [h] at hbs; dsimp only [dc]; rw [fieldDot_sub]; have := hbs.1 Nat.zero_lt_one; linarith
      · rw [h] at hbs; dsimp only [dc]; rw [fieldDot_sub]; have := hbs.1 Nat.zero_lt_one; linarith
      · rw [h] at hbs; dsimp only [dc]; rw [fieldDot_sub]; have := hbs 1; have := hbs 0; linarith
    · intro i
      refine ⟨fun hfin => by simpa [A, i.isLt, hfin] using hdinf0 ⟨i.val, by omega⟩,
        fun hfin => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
      · have h := hdinf0 ⟨n + i.val, by omega⟩
        have h1 : ¬n + i.val < n := by omega
        have h2 : n + i.val < 2 * n := by omega
        simpa [A, h1, h2, hfin] using h
      · have hmem : sys.r i ∈ divRows := by
          simp only [divRows, List.mem_append, List.mem_filterMap, List.mem_finRange, true_and]
          exact Or.inl ⟨i, by simp [h]⟩
        rw [List.mem_iff_getElem] at hmem
        obtain ⟨idx, hidx, heq⟩ := hmem
        simpa [B, heq] using hdinfPos ⟨idx, hidx⟩
      · have hmem : -sys.r i ∈ divRows := by
          simp only [divRows, List.mem_append, List.mem_filterMap, List.mem_finRange, true_and]
          exact Or.inl ⟨i, by simp [h]⟩
        obtain ⟨idx, hidx, heq⟩ := List.mem_iff_getElem.mp hmem
        have hpos := hdinfPos ⟨idx, hidx⟩
        dsimp only [B] at hpos; rw [heq, hdot_neg] at hpos; linarith
      · have hmem : sys.s i ∈ divRows := by
          simp only [divRows, List.mem_append, List.mem_filterMap, List.mem_finRange, true_and]
          exact Or.inr ⟨i, by simp [h]⟩
        obtain ⟨idx, hidx, heq⟩ := List.mem_iff_getElem.mp hmem
        simpa [B, heq] using hdinfPos ⟨idx, hidx⟩
      · have hmem : -sys.s i ∈ divRows := by
          simp only [divRows, List.mem_append, List.mem_filterMap, List.mem_finRange, true_and]
          exact Or.inr ⟨i, by simp [h]⟩
        obtain ⟨idx, hidx, heq⟩ := List.mem_iff_getElem.mp hmem
        have hpos := hdinfPos ⟨idx, hidx⟩
        dsimp only [B] at hpos; rw [heq, hdot_neg] at hpos; linarith
    · -- Equality constraints for `(aStar, dc, dinf)`
      intro j
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · dsimp only [dc]; rw [fieldDot_sub, hu_const j 1, sub_self]
      · have h := hdinf0 ⟨2 * n + j.val, by omega⟩
        simpa [A, show ¬2 * n + j.val < n by omega, show ¬2 * n + j.val < 2 * n by omega,
          show 2 * n + j.val < 2 * n + k by omega] using h
      · dsimp only [dc]; rw [fieldDot_sub, hv_const j 1, sub_self]
      · have h := hdinf0 ⟨2 * n + k + j.val, by omega⟩
        simpa [A, show ¬2 * n + k + j.val < n by omega, show ¬2 * n + k + j.val < 2 * n by omega,
          show ¬2 * n + k + j.val < 2 * n + k by omega,
          show 2 * n + k + j.val < 2 * n + 2 * k by omega] using h
      · have h := haStar ⟨2 * n + 2 * k + j.val, by omega⟩
        simp only [A, vTarget, show ¬2 * n + 2 * k + j.val < n by omega,
          show ¬2 * n + 2 * k + j.val < 2 * n by omega,
          show ¬2 * n + 2 * k + j.val < 2 * n + k by omega,
          show ¬2 * n + 2 * k + j.val < 2 * n + 2 * k by omega, ↓reduceDIte] at h
        have hidx : (⟨2 * n + 2 * k + j.val - (2 * n + 2 * k), by omega⟩ : Fin k) = j :=
          Fin.ext (by dsimp; omega)
        rw [hidx, hdot_sub_left] at h; exact h
  · rintro ⟨a, dc, dinf, hvec⟩
    exact real_vectors_implies_compatible sys p c a dc dinf hvec

end Papers.arxiv_2311_04031
