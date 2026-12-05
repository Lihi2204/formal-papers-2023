module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddharth Iyer, Anup Rao, "XOR Lemmas for
   Communication via Marginal Information", arXiv:2312.03076v2, https://arxiv.org/abs/2312.03076v2.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_03076.Defs
public import Papers.arxiv_2312_03076.MarginalInfoBounds
public import Papers.arxiv_2312_03076.Consequences
public import Papers.arxiv_2312_03076.ConsequencesKL
public import Papers.arxiv_2312_03076.ConsequencesRounds
public import Papers.arxiv_2312_03076.RoundSim
public import Papers.arxiv_2312_03076.SendFin
public import Papers.arxiv_2312_03076.SimReject
import Papers.arxiv_2312_03076.ProtocolMarginal
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounded-Round Simulation Context and Protocol Construction (`thm:bounded-round-sim`)

Defines the `BoundedRoundCtx` context, the `r`-round public-coin protocol `brPi`, and proves its
exact output semantics (`brRun_det`), round bound (`brRounds_det`), depth bound (`brDepth_det`),
advantage identity (`brAdv_eq`), and exact marginal distribution of the true simulated transcript
(`brTrueM_dist` in `SimBoundedRoundDist.lean`), along with Boolean branch helpers (`brIf_pos`,
`brIf_neg`) and round-index transport lemmas (`brStage_sub_lt_succ`, `brStage_r2_lt`,
`brStage_r2_add1_lt`, `brStage_r2_add1`, `brStage_r2_add2`, `brStage_r2_add2_lt`,
`brStage_sub_lt`, `brStage_j_add_one_lt`, `brStage_j_add_one`, `brStage_j_add_two`,
`brStage_j_add_two_lt`, `brStage_det_u0`, `brStage_det_one`).
-/

public section

namespace Papers.arxiv_2312_03076

open Cslib.Communication Cslib.Probability Cslib.Probability.PMF
open scoped ENNReal

section SimBoundedRoundDefs

/-! ### Pure parameter definitions -/

/-- Constant `K = 12` used in `thm:bounded-round-sim`. -/
@[expose] def brK : ℝ := 12

/-- Upper bound `t₀ = α + 13` on `t = M_eff / I`. -/
@[expose] def brT0 (α : ℝ) : ℝ := α + brK + 1

/-- Output constant `Δ(α)` for `thm:bounded-round-sim`. -/
@[expose] noncomputable def brDelta (α : ℝ) : ℝ :=
  max (300 * brT0 α + 300) ((2 : ℝ) ^ (5 * brT0 α + 12))

/-- Realizing rectangular bound `Mval = α * I + I`. -/
@[expose] def brMval (α I : ℝ) : ℝ := α * I + I

/-- Effective bound `M_eff = Mval + 12 * I`. -/
@[expose] def brMeff (α I : ℝ) : ℝ := brMval α I + brK * I

/-- Ratio `t = M_eff / I`. -/
@[expose] noncomputable def brT (α I : ℝ) : ℝ := brMeff α I / I

/-- Rejection exponent `K_eff = 3 * t + 1`. -/
@[expose] noncomputable def brKeff (α I : ℝ) : ℝ := 3 * brT α I + 1

/-- Per-round message-budget exponent `L`. -/
@[expose] noncomputable def brL (α I : ℝ) (r : ℕ) : ℝ :=
  14 * brMeff α I + 5 * Real.logb 2 ((r : ℝ) + 1)

/-- Per-round error parameter `ε`. -/
@[expose] noncomputable def brEps (α I : ℝ) (r : ℕ) : ℝ :=
  1 / ((2 : ℝ) ^ (4 * brT α I + 14) * ((r : ℝ) + 1))

/-- Hash output alphabet size `H = ⌈1 / ε⌉`. -/
@[expose] noncomputable def brH (α I : ℝ) (r : ℕ) : ℕ :=
  Nat.ceil (1 / brEps α I r)

/-- Whether round `r` is spoken by Bob (`r` even). -/
@[expose] def brLastIsBob (r : ℕ) : Bool := decide (r % 2 = 0)

theorem brIf_pos {α' : Sort*} {c : Bool} {a b : α'} (h : c = true) :
    (if c then a else b) = a := by rw [h]; rfl

theorem brIf_neg {α' : Sort*} {c : Bool} {a b : α'} (h : ¬(c = true)) :
    (if c then a else b) = b := by rw [Bool.eq_false_iff.mpr h]; rfl

/-- Sender's rectangular factor `gS` (Alice if `r` is even, Bob if `r` is odd). -/
@[expose] def brGS {X Y : Type*} {r : ℕ} {M : Fin (r + 1) → Type*}
    (g₁ : X → Transcript M → ℝ) (g₂ : Y → Transcript M → ℝ) (x : X) (y : Y) (m : Transcript M) :
    ℝ :=
  if brLastIsBob r then g₁ x m else g₂ y m

/-- Receiver's rectangular factor `gR` (Bob if `r` is even, Alice if `r` is odd). -/
@[expose] def brGR {X Y : Type*} {r : ℕ} {M : Fin (r + 1) → Type*}
    (g₁ : X → Transcript M → ℝ) (g₂ : Y → Transcript M → ℝ) (x : X) (y : Y) (m : Transcript M) :
    ℝ :=
  if brLastIsBob r then g₂ y m else g₁ x m

/-- Effective typical set `S_eff`. -/
@[expose] def brSeff {X Y : Type*} {r : ℕ} {M : Fin (r + 1) → Type*}
    (g₁ : X → Transcript M → ℝ) (g₂ : Y → Transcript M → ℝ) (α I : ℝ) :
    Set (X × Y × Transcript M) :=
  { u | |((Int.ceil (Real.logb 2 (brGS g₁ g₂ u.1 u.2.1 u.2.2)) : ℤ) : ℝ) +
        Real.logb 2 (brGR g₁ g₂ u.1 u.2.1 u.2.2)| ≤ brKeff α I }

/-- Integer hash range bound `B` covering all `⌈log₂ gS⌉` and `candZ gR K_eff`. -/
@[expose] noncomputable def brB {X Y : Type*} [Fintype X] [Fintype Y]
    {r : ℕ} {M : Fin (r + 1) → Type*} [∀ j, Fintype (M j)]
    (g₁ : X → Transcript M → ℝ) (g₂ : Y → Transcript M → ℝ) (α I : ℝ) : ℕ :=
  (Finset.univ.image (fun u : X × Y × Transcript M =>
    Int.natAbs (Int.ceil (Real.logb 2 (brGS g₁ g₂ u.1 u.2.1 u.2.2))) +
    Int.natAbs (Int.floor (-Real.logb 2 (brGR g₁ g₂ u.1 u.2.1 u.2.2) - brKeff α I)) +
    Int.natAbs (Int.ceil (-Real.logb 2 (brGR g₁ g₂ u.1 u.2.1 u.2.2) + brKeff α I)))).sup id + 1

/-- Boolean coercion `M r → Bool` from `hMr : M r = Bool`. -/
@[expose] def brToB {r : ℕ} {M : Fin (r + 1) → Type} (hMr : M ⟨r, by omega⟩ = Bool) :
    M ⟨r, by omega⟩ → Bool := fun v => hMr ▸ v

/-- Boolean coercion `Bool → M r` from `hMr : M r = Bool`. -/
@[expose] def brOfB {r : ℕ} {M : Fin (r + 1) → Type} (hMr : M ⟨r, by omega⟩ = Bool) :
    Bool → M ⟨r, by omega⟩ := fun b => hMr.symm ▸ b

@[simp]
theorem brToB_ofB {r : ℕ} {M : Fin (r + 1) → Type} (hMr : M ⟨r, by omega⟩ = Bool) (b : Bool) :
    brToB hMr (brOfB hMr b) = b := by
  dsimp only [brToB, brOfB]; rw [eqRec_eq_cast, eqRec_eq_cast, cast_cast, cast_eq]

@[simp]
theorem brOfB_toB {r : ℕ} {M : Fin (r + 1) → Type} (hMr : M ⟨r, by omega⟩ = Bool)
    (v : M ⟨r, by omega⟩) : brOfB hMr (brToB hMr v) = v := by
  dsimp only [brToB, brOfB]; rw [eqRec_eq_cast, eqRec_eq_cast, cast_cast, cast_eq]

/-- Probability that the round-`r` message equals `true`. -/
@[expose] noncomputable def brProbMrTrue.{u} {X Y : Type u} [Fintype X] [Fintype Y]
    {r : ℕ} {M : Fin (r + 1) → Type} [∀ j, Fintype (M j)] [∀ j, Nonempty (M j)]
    (hMr : M ⟨r, by omega⟩ = Bool) (p : PMF (X × Y × Transcript M)) :
    (if brLastIsBob r then Y else X) × PrefixLT M ⟨r, by omega⟩ → ℝ := fun z =>
  if h : brLastIsBob r then
    (condPMFY p ⟨r, by omega⟩ (cast (by simp [h]) z.1) z.2 (brOfB hMr true)).toReal
  else
    (condPMFX p ⟨r, by omega⟩ (cast (by simp [h]) z.1) z.2 (brOfB hMr true)).toReal

theorem brProbMrTrue_pos.{u} {X Y : Type u} [Fintype X] [Fintype Y]
    {r : ℕ} {M : Fin (r + 1) → Type} [∀ j, Fintype (M j)] [∀ j, Nonempty (M j)]
    (hMr : M ⟨r, by omega⟩ = Bool) (p : PMF (X × Y × Transcript M))
    (z : (if brLastIsBob r then Y else X) × PrefixLT M ⟨r, by omega⟩)
    (hlb : brLastIsBob r = true) :
    brProbMrTrue hMr p z =
      (condPMFY p ⟨r, by omega⟩ (cast (by simp [hlb]) z.1) z.2 (brOfB hMr true)).toReal := by
  dsimp only [brProbMrTrue]; simp only [hlb, ↓reduceDIte]

theorem brProbMrTrue_neg.{u} {X Y : Type u} [Fintype X] [Fintype Y]
    {r : ℕ} {M : Fin (r + 1) → Type} [∀ j, Fintype (M j)] [∀ j, Nonempty (M j)]
    (hMr : M ⟨r, by omega⟩ = Bool) (p : PMF (X × Y × Transcript M))
    (z : (if brLastIsBob r then Y else X) × PrefixLT M ⟨r, by omega⟩)
    (hlb : ¬brLastIsBob r = true) :
    brProbMrTrue hMr p z =
      (condPMFX p ⟨r, by omega⟩ (cast (by simp [hlb]) z.1) z.2 (brOfB hMr true)).toReal := by
  dsimp only [brProbMrTrue]; simp only [hlb, Bool.false_eq_true, ↓reduceDIte]

/-- Sender acceptance probability `α_S`. -/
@[expose] noncomputable def brAlphaS.{u} {X Y : Type u} {r : ℕ} {M : Fin (r + 1) → Type}
    (g₁ : X → Transcript M → ℝ) (g₂ : Y → Transcript M → ℝ) :
    (if brLastIsBob r then X else Y) × Transcript M → ℝ := fun z =>
  let v := if h : brLastIsBob r then g₁ (cast (by simp [h]) z.1) z.2
           else g₂ (cast (by simp [h]) z.1) z.2
  if 0 < v then v * (2 : ℝ) ^ (-(Int.ceil (Real.logb 2 v) : ℝ)) else 0

/-- Receiver acceptance probability `α_R`. -/
@[expose] noncomputable def brAlphaR.{u} {X Y : Type u} {r : ℕ} {M : Fin (r + 1) → Type}
    (g₁ : X → Transcript M → ℝ) (g₂ : Y → Transcript M → ℝ) (α I : ℝ) :
    ((if brLastIsBob r then Y else X) × Transcript M) × ℤ → ℝ := fun z =>
  let v := if h : brLastIsBob r then g₂ (cast (by simp [h]) z.1.1) z.1.2
           else g₁ (cast (by simp [h]) z.1.1) z.1.2
  if 0 < v then min 1 (v * (2 : ℝ) ^ ((z.2 : ℝ) - brKeff α I)) else 0

/-! ### Basic parameter inequalities -/

theorem brDelta_pos {α : ℝ} (hα : 0 < α) : 0 < brDelta α :=
  lt_of_lt_of_le (by dsimp [brT0, brK]; positivity) (le_max_left _ _)

theorem brT_ge {α I : ℝ} (hα : 0 < α) (hI : 1 ≤ I) : brK ≤ brT α I := by
  dsimp [brT, brMeff, brMval, brK]; rw [le_div_iff₀ (by linarith)]; nlinarith

theorem brT_le {α I : ℝ} (_hα : 0 < α) (hI : 1 ≤ I) : brT α I ≤ brT0 α := by
  dsimp [brT, brMeff, brMval, brT0, brK]; rw [div_le_iff₀ (by linarith)]; nlinarith

theorem brL_nonneg {α I : ℝ} {r : ℕ} (hα : 0 < α) (hI : 1 ≤ I) : 0 ≤ brL α I r := by
  have hlog : 0 ≤ Real.logb 2 ((r : ℝ) + 1) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ r + 1))
  dsimp [brL, brMeff, brMval, brK]; positivity

theorem brEps_pos {α I : ℝ} {r : ℕ} : 0 < brEps α I r := by dsimp [brEps]; positivity

theorem brEps_le_half {α I : ℝ} {r : ℕ} (hα : 0 < α) (hI : 1 ≤ I) : brEps α I r ≤ 1 / 2 := by
  have ht := brT_ge hα hI
  dsimp [brEps]; rw [div_le_iff₀ (by positivity)]
  have h1 : (2 : ℝ) ≤ (2 : ℝ) ^ (4 * brT α I + 14) := by
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (x := (2 : ℝ)) (by norm_num)
      (by dsimp [brK] at ht; linarith : (1 : ℝ) ≤ 4 * brT α I + 14)
  have h2 : (1 : ℝ) ≤ (r : ℝ) + 1 := by exact_mod_cast (by omega : 1 ≤ r + 1)
  nlinarith

theorem brH_pos {α I : ℝ} {r : ℕ} : 0 < brH α I r :=
  Nat.ceil_pos.mpr (by have := brEps_pos (α := α) (I := I) (r := r); positivity)

theorem brH_ge {α I : ℝ} {r : ℕ} : 1 / brEps α I r ≤ (brH α I r : ℝ) := Nat.le_ceil _

theorem brB_gS {X Y : Type*} [Fintype X] [Fintype Y] {r : ℕ} {M : Fin (r + 1) → Type*}
    [∀ j, Fintype (M j)] (g₁ : X → Transcript M → ℝ) (g₂ : Y → Transcript M → ℝ)
    (α I : ℝ) (x : X) (y : Y) (m : Transcript M) :
    -(brB g₁ g₂ α I : ℤ) ≤ Int.ceil (Real.logb 2 (brGS g₁ g₂ x y m)) ∧
      Int.ceil (Real.logb 2 (brGS g₁ g₂ x y m)) ≤ (brB g₁ g₂ α I : ℤ) := by
  let fB : X × Y × Transcript M → ℕ := fun u =>
    Int.natAbs (Int.ceil (Real.logb 2 (brGS g₁ g₂ u.1 u.2.1 u.2.2))) +
    Int.natAbs (Int.floor (-Real.logb 2 (brGR g₁ g₂ u.1 u.2.1 u.2.2) - brKeff α I)) +
    Int.natAbs (Int.ceil (-Real.logb 2 (brGR g₁ g₂ u.1 u.2.1 u.2.2) + brKeff α I))
  have h2 := Finset.le_sup (f := id) (Finset.mem_image_of_mem fB (Finset.mem_univ (x, y, m)))
  have hle : Int.natAbs (Int.ceil (Real.logb 2 (brGS g₁ g₂ x y m))) ≤ brB g₁ g₂ α I := by
    dsimp [brB, fB] at h2 ⊢; omega
  omega

theorem brB_cand {X Y : Type*} [Fintype X] [Fintype Y] {r : ℕ} {M : Fin (r + 1) → Type*}
    [∀ j, Fintype (M j)] (g₁ : X → Transcript M → ℝ) (g₂ : Y → Transcript M → ℝ)
    (α I : ℝ) (x : X) (y : Y) (m : Transcript M) :
    ∀ z ∈ candZ (brGR g₁ g₂ x y m) (brKeff α I),
      -(brB g₁ g₂ α I : ℤ) ≤ z ∧ z ≤ (brB g₁ g₂ α I : ℤ) := by
  intro z hz; rw [mem_candZ_iff] at hz
  let fB : X × Y × Transcript M → ℕ := fun u =>
    Int.natAbs (Int.ceil (Real.logb 2 (brGS g₁ g₂ u.1 u.2.1 u.2.2))) +
    Int.natAbs (Int.floor (-Real.logb 2 (brGR g₁ g₂ u.1 u.2.1 u.2.2) - brKeff α I)) +
    Int.natAbs (Int.ceil (-Real.logb 2 (brGR g₁ g₂ u.1 u.2.1 u.2.2) + brKeff α I))
  have h2 := Finset.le_sup (f := id) (Finset.mem_image_of_mem fB (Finset.mem_univ (x, y, m)))
  have hb1 : Int.natAbs (Int.floor (-Real.logb 2 (brGR g₁ g₂ x y m) - brKeff α I)) ≤
      brB g₁ g₂ α I := by dsimp [brB, fB] at h2 ⊢; omega
  have hb2 : Int.natAbs (Int.ceil (-Real.logb 2 (brGR g₁ g₂ x y m) + brKeff α I)) ≤
      brB g₁ g₂ α I := by dsimp [brB, fB] at h2 ⊢; omega
  omega

theorem brSeff_subset {X Y : Type*} {r : ℕ} {M : Fin (r + 1) → Type*}
    (g₁ : X → Transcript M → ℝ) (g₂ : Y → Transcript M → ℝ)
    {q : PMF (X × Y × Transcript M)} {α I : ℝ} (_hα : 0 < α) (hI : 1 ≤ I) :
    setS g₁ g₂ I (brMval α I) brK ∩ q.support ⊆ brSeff g₁ g₂ α I := by
  have hI_pos : 0 < I := by linarith
  intro ⟨x, y, m⟩ ⟨hS, _⟩; simp only [brSeff, Set.mem_ofPred_eq]
  have h3t : 3 * (brMval α I + brK * I) / I = 3 * brT α I := by dsimp [brT, brMeff]; ring
  by_cases hev : r % 2 = 0
  · simp only [brLastIsBob, hev, decide_true, ↓reduceIte, brGS, brGR]
    simp only [mem_setS] at hS; rw [h3t] at hS; simp [brKeff]; linarith
  · simp only [brLastIsBob, hev, decide_false, Bool.false_eq_true, ↓reduceIte, brGS, brGR]
    have h1 := Int.le_ceil (Real.logb 2 (g₁ x m))
    have h2 := int_sub_one_lt_ceil (Real.logb 2 (g₁ x m))
    have h3 := Int.le_ceil (Real.logb 2 (g₂ y m))
    have h4 := int_sub_one_lt_ceil (Real.logb 2 (g₂ y m))
    have hS' : |((Int.ceil (Real.logb 2 (g₁ x m)) : ℤ) : ℝ) + Real.logb 2 (g₂ y m)| ≤
        3 * brT α I := by simp only [mem_setS] at hS; rw [h3t] at hS; exact hS
    rw [abs_le] at hS' ⊢; dsimp [brKeff]; constructor <;> linarith

/-! ### Packaged bounded-round simulation context -/

/-- Packaged data for `thm:bounded-round-sim`. -/
structure BoundedRoundCtx.{u} {X Y : Type u} [Fintype X] [Fintype Y]
    {r : ℕ} (hr : 2 ≤ r) {M : Fin (r + 1) → Type} [∀ j, Fintype (M j)] [∀ j, Nonempty (M j)]
    (hMr : M ⟨r, by omega⟩ = Bool)
    (p : PMF (X × Y × Transcript M)) (f : X → Y → Bool) (α I : ℝ) where
  instNX : Nonempty X
  instNY : Nonempty Y
  hp : IsProtocolDist p
  hα : 0 < α
  hI : 1 ≤ I
  /-- Near-optimal rectangular distribution `q`. -/ q : PMF (X × Y × Transcript M)
  hq_rect : IsRectangularDist (margXY p) q
  hq_ub : marginalInfoDist I q p f ≤ ((brMval α I : ℝ) : EReal)
  hsupp : q.support ⊆ p.support
  /-- Alice-side density factor `g₁(x, m)`. -/ g₁ : X → Transcript M → ℝ
  /-- Bob-side density factor `g₂(y, m)`. -/ g₂ : Y → Transcript M → ℝ
  hg₁_nn : ∀ x m, 0 ≤ g₁ x m
  hg₂_nn : ∀ y m, 0 ≤ g₂ y m
  hfac : ∀ x y m, (x, y, m) ∈ q.support →
    0 < g₁ x m ∧ 0 < g₂ y m ∧ (q (x, y, m)).toReal / (p (x, y, m)).toReal = g₁ x m * g₂ y m
  hfac_supp : ∀ x y m, (x, y, m) ∈ p.support → 0 < g₁ x m → 0 < g₂ y m → (x, y, m) ∈ q.support
  /-- Per-round `round_sim` packages for rounds `1..r-1`. -/
  pkg : ∀ j : Fin (r - 1),
    if (j.val + 1) % 2 = 1 then
      RoundSimPkg.{u, u, 0}
        (fun a : X × PrefixLT M ⟨j.val + 1, by omega⟩ => condPMFX p ⟨j.val + 1, by omega⟩ a.1 a.2)
        (fun b : Y × PrefixLT M ⟨j.val + 1, by omega⟩ => condPMFY p ⟨j.val + 1, by omega⟩ b.1 b.2)
        (brL α I r) (brEps α I r)
    else
      RoundSimPkg.{u, u, 0}
        (fun a : Y × PrefixLT M ⟨j.val + 1, by omega⟩ => condPMFY p ⟨j.val + 1, by omega⟩ a.1 a.2)
        (fun b : X × PrefixLT M ⟨j.val + 1, by omega⟩ => condPMFX p ⟨j.val + 1, by omega⟩ b.1 b.2)
        (brL α I r) (brEps α I r)
  /-- Last-round bit sampling coin space. -/ Ω_b : Type
  /-- Finiteness of `Ω_b`. -/ instFΩb : Fintype Ω_b
  /-- Distribution on `Ω_b`. -/ ν_b : PMF Ω_b
  /-- Last-round bit sampler. -/
  sampleMr : (if brLastIsBob r then Y else X) × PrefixLT M ⟨r, by omega⟩ → Ω_b → Bool
  hsampleMr_prob : ∀ z,
    ∑ ω : Ω_b, (if sampleMr z ω then (ν_b ω).toReal else 0) = brProbMrTrue hMr p z
  /-- Sender rejection coin space. -/ Ω_S : Type
  /-- Finiteness of `Ω_S`. -/ instFΩS : Fintype Ω_S
  /-- Distribution on `Ω_S`. -/ ν_S : PMF Ω_S
  /-- Sender acceptance indicator. -/
  accS : (if brLastIsBob r then X else Y) × Transcript M → Ω_S → Bool
  haccS_prob : ∀ z,
    ∑ ω : Ω_S, (if accS z ω then (ν_S ω).toReal else 0) = brAlphaS g₁ g₂ z
  /-- Receiver rejection coin space. -/ Ω_R : Type
  /-- Finiteness of `Ω_R`. -/ instFΩR : Fintype Ω_R
  /-- Distribution on `Ω_R`. -/ ν_R : PMF Ω_R
  /-- Receiver acceptance indicator. -/
  accR : ((if brLastIsBob r then Y else X) × Transcript M) × ℤ → Ω_R → Bool
  haccR_prob : ∀ z, -(brB g₁ g₂ α I : ℤ) ≤ z.2 → z.2 ≤ (brB g₁ g₂ α I : ℤ) →
    ∑ ω : Ω_R, (if accR z ω then (ν_R ω).toReal else 0) = brAlphaR g₁ g₂ α I z

/-- Construct `BoundedRoundCtx` from the hypotheses of `thm:bounded-round-sim`. -/
theorem exists_boundedRoundCtx.{u} {X Y : Type u} [Fintype X] [Fintype Y]
    {r : ℕ} (hr : 2 ≤ r) {M : Fin (r + 1) → Type} [∀ j, Fintype (M j)] [∀ j, Nonempty (M j)]
    (hMr : M ⟨r, by omega⟩ = Bool)
    {p : PMF (X × Y × Transcript M)} (hp : IsProtocolDist p)
    {f : X → Y → Bool} {α I : ℝ} (hα : 0 < α) (hI : 1 ≤ I)
    (hM_inf : marginalInfo I p f ≤ ((α * I : ℝ) : EReal)) :
    Nonempty (BoundedRoundCtx hr hMr p f α I) := by
  classical
  have hXY_ne : Nonempty X ∧ Nonempty Y := by
    obtain ⟨⟨x, y, _⟩, _⟩ := p.support_nonempty; exact ⟨⟨x⟩, ⟨y⟩⟩
  have hMval_lt : marginalInfo I p f < ((brMval α I : ℝ) : EReal) :=
    lt_of_le_of_lt hM_inf (EReal.coe_lt_coe_iff.mpr (by dsimp [brMval]; linarith))
  simp_rw [marginalInfo_eq_sInf] at hMval_lt
  obtain ⟨_, ⟨q, hq_rect, rfl⟩, hq_lt⟩ := sInf_lt_iff.mp hMval_lt
  have hq_ub : marginalInfoDist I q p f ≤ (brMval α I : EReal) := hq_lt.le
  have hsupp : q.support ⊆ p.support := fun ⟨x, y, m⟩ hm =>
    (pmf_toReal_pos_iff p _).mp (lt_of_le_of_ne ENNReal.toReal_nonneg
      (Ne.symm ((marginalInfoDist_le_iff.mp hq_ub) x y m hm).1))
  obtain ⟨g₁, g₂, hg₁_nn, hg₂_nn, hfac, hfac_supp⟩ :=
    exists_g1_g2_factorization_strict hp hq_rect hsupp
  let pkg : ∀ j : Fin (r - 1),
      if (j.val + 1) % 2 = 1 then
        RoundSimPkg.{u, u, 0}
          (fun a : X × PrefixLT M ⟨j.val + 1, by omega⟩ =>
            condPMFX p ⟨j.val + 1, by omega⟩ a.1 a.2)
          (fun b : Y × PrefixLT M ⟨j.val + 1, by omega⟩ =>
            condPMFY p ⟨j.val + 1, by omega⟩ b.1 b.2)
          (brL α I r) (brEps α I r)
      else
        RoundSimPkg.{u, u, 0}
          (fun a : Y × PrefixLT M ⟨j.val + 1, by omega⟩ =>
            condPMFY p ⟨j.val + 1, by omega⟩ a.1 a.2)
          (fun b : X × PrefixLT M ⟨j.val + 1, by omega⟩ =>
            condPMFX p ⟨j.val + 1, by omega⟩ b.1 b.2)
          (brL α I r) (brEps α I r) :=
    fun j => by
      split_ifs with hodd
      · exact mkRoundSimPkg.{u, u, 0} _ _ (brL_nonneg hα hI) brEps_pos (brEps_le_half hα hI)
      · exact mkRoundSimPkg.{u, u, 0} _ _ (brL_nonneg hα hI) brEps_pos (brEps_le_half hα hI)
  have hprobMr_01 : ∀ z, 0 ≤ brProbMrTrue hMr p z ∧ brProbMrTrue hMr p z ≤ 1 := fun z => by
    dsimp [brProbMrTrue]
    split_ifs <;>
      exact ⟨ENNReal.toReal_nonneg,
        by simpa using ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one _ _)⟩
  have hFinYX : Fintype (if brLastIsBob r then Y else X) := by
    split_ifs <;> infer_instance
  have hFinXY : Fintype (if brLastIsBob r then X else Y) := by
    split_ifs <;> infer_instance
  obtain ⟨Ω_b, instFΩb, ν_b, sampleMr, hsampleMr_prob, _⟩ :=
    exists_exact_threshold_pmf (brProbMrTrue hMr p) hprobMr_01
  have hαS_01 : ∀ z, 0 ≤ brAlphaS g₁ g₂ z ∧ brAlphaS g₁ g₂ z ≤ 1 := fun z => by
    have hnorm : ∀ v : ℝ, 0 < v →
        0 ≤ v * (2 : ℝ) ^ (-(Int.ceil (Real.logb 2 v) : ℝ)) ∧
        v * (2 : ℝ) ^ (-(Int.ceil (Real.logb 2 v) : ℝ)) ≤ 1 := fun v hv => by
      refine ⟨by positivity, ?_⟩
      have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        (Int.le_ceil (Real.logb 2 v))
      rw [Real.rpow_logb (by norm_num) (by norm_num) hv] at hpow
      rw [Real.rpow_neg (by norm_num),
        mul_inv_le_iff₀ (Real.rpow_pos_of_pos (by norm_num) _)]
      linarith
    dsimp only [brAlphaS]
    generalize (if h : brLastIsBob r then g₁ (cast (by simp [h]) z.1) z.2
                else g₂ (cast (by simp [h]) z.1) z.2) = v
    split_ifs with hv
    · exact hnorm v hv
    · exact ⟨le_rfl, zero_le_one⟩
  obtain ⟨Ω_S, instFΩS, ν_S, accS, haccS_prob, _⟩ :=
    exists_exact_threshold_pmf (brAlphaS g₁ g₂) hαS_01
  let B := brB g₁ g₂ α I
  let toIntB : Fin (2 * B + 1) → ℤ := fun k => (k.val : ℤ) - (B : ℤ)
  let fromIntB : ℤ → Fin (2 * B + 1) := fun z =>
    ⟨Int.toNat (min (max (z + (B : ℤ)) 0) (2 * (B : ℤ))), by omega⟩
  have htoFromB : ∀ z : ℤ, -(B : ℤ) ≤ z → z ≤ (B : ℤ) → toIntB (fromIntB z) = z := by
    intro z hz1 hz2; dsimp [toIntB, fromIntB]; omega
  have hαR_01 : ∀ z : ((if brLastIsBob r then Y else X) × Transcript M) × Fin (2 * B + 1),
      0 ≤ brAlphaR g₁ g₂ α I (z.1, toIntB z.2) ∧ brAlphaR g₁ g₂ α I (z.1, toIntB z.2) ≤ 1 :=
    fun z => by
      dsimp only [brAlphaR]
      by_cases hv : 0 < (if h : brLastIsBob r then g₂ (cast (by simp [h]) z.1.1) z.1.2
                         else g₁ (cast (by simp [h]) z.1.1) z.1.2)
      · simp only [hv, ↓reduceIte]; exact ⟨le_min zero_le_one (by positivity), min_le_left _ _⟩
      · simp only [hv, ↓reduceIte]; exact ⟨le_rfl, zero_le_one⟩
  obtain ⟨Ω_R, instFΩR, ν_R, accR_fin, haccR_fin_prob, _⟩ :=
    exists_exact_threshold_pmf
      (fun z : ((if brLastIsBob r then Y else X) × Transcript M) × Fin (2 * B + 1) =>
        brAlphaR g₁ g₂ α I (z.1, toIntB z.2))
      hαR_01
  let accR : ((if brLastIsBob r then Y else X) × Transcript M) × ℤ → Ω_R → Bool :=
    fun z ω => accR_fin (z.1, fromIntB z.2) ω
  have haccR_prob : ∀ z, -(B : ℤ) ≤ z.2 → z.2 ≤ (B : ℤ) →
      ∑ ω : Ω_R, (if accR z ω then (ν_R ω).toReal else 0) = brAlphaR g₁ g₂ α I z := by
    intro z hz1 hz2
    simpa [accR, htoFromB z.2 hz1 hz2] using haccR_fin_prob (z.1, fromIntB z.2)
  exact ⟨⟨hXY_ne.1, hXY_ne.2, hp, hα, hI, q, hq_rect, hq_ub, hsupp, g₁, g₂, hg₁_nn, hg₂_nn,
    hfac, hfac_supp, pkg, Ω_b, instFΩb, ν_b, sampleMr, hsampleMr_prob,
    Ω_S, instFΩS, ν_S, accS, haccS_prob, Ω_R, instFΩR, ν_R, accR, haccR_prob⟩⟩

/-! ### Encoding helpers and prefix casts -/

/-- Encode `Option (Fin H)` into `Fin (H + 1)`. -/
@[expose] def brEncOptH {H : ℕ} (o : Option (Fin H)) : Fin (H + 1) :=
  o.elim ⟨0, by omega⟩ fun k => ⟨k.val + 1, by omega⟩

/-- Decode `Fin (H + 1)` into `Option (Fin H)`. -/
@[expose] def brDecOptH {H : ℕ} (k : Fin (H + 1)) : Option (Fin H) :=
  if h : k.val = 0 then none else some ⟨k.val - 1, by omega⟩

theorem brDec_encOptH {H : ℕ} (o : Option (Fin H)) : brDecOptH (brEncOptH o) = o := by
  cases o <;> simp [brEncOptH, brDecOptH]

/-- Encode `Option Bool` into `Fin 3`. -/
@[expose] def brEncOptB (o : Option Bool) : Fin 3 :=
  o.elim ⟨0, by omega⟩ fun b => if b then ⟨2, by omega⟩ else ⟨1, by omega⟩

/-- Decode `Fin 3` into `Option Bool`. -/
@[expose] def brDecOptB (k : Fin 3) : Option Bool :=
  if k.val = 0 then none else if k.val = 1 then some false else some true

theorem brDec_encOptB (o : Option Bool) : brDecOptB (brEncOptB o) = o := by
  cases o with
  | none => simp [brEncOptB, brDecOptB]
  | some b => cases b <;> simp [brEncOptB, brDecOptB]

/-- Transport a `PrefixLT M i` along `i = j`. -/
@[expose] def castPrefixLT {r : ℕ} {M : Fin (r + 1) → Type*} {i j : Fin (r + 1)}
    (h : i = j) (pre : PrefixLT M i) : PrefixLT M j := h ▸ pre

@[simp]
theorem castPrefixLT_rfl {r : ℕ} {M : Fin (r + 1) → Type*} {i : Fin (r + 1)}
    (pre : PrefixLT M i) : castPrefixLT rfl pre = pre := rfl

theorem brStage_sub_lt_succ (r d : ℕ) : r - 1 - d < r + 1 := by omega
theorem brStage_r2_lt {r : ℕ} (hr : 2 ≤ r) : r - 2 < r - 1 := by omega
theorem brStage_r2_add1_lt {r : ℕ} (hr : 2 ≤ r) : r - 2 + 1 < r + 1 := by omega
theorem brStage_r2_add1 {r : ℕ} (hr : 2 ≤ r) : r - 2 + 1 = r - 1 - 0 := by omega
theorem brStage_r2_add2 {r : ℕ} (hr : 2 ≤ r) : r - 2 + 1 + 1 = r := by omega
theorem brStage_r2_add2_lt {r : ℕ} (hr : 2 ≤ r) : r - 2 + 1 + 1 < r + 1 := by omega
theorem brLast_odd_pred {r : ℕ} (hr : 2 ≤ r) (hlb : brLastIsBob r = true) :
    (r - 2 + 1) % 2 = 1 := by
  have : r % 2 = 0 := of_decide_eq_true hlb; omega
theorem brLast_even_pred {r : ℕ} (hr : 2 ≤ r) (hlb : ¬brLastIsBob r = true) :
    (r - 2 + 1) % 2 ≠ 1 := by
  have : r % 2 ≠ 0 := of_decide_eq_false (Bool.eq_false_iff.mpr hlb); omega
theorem brStage_sub_lt {r d : ℕ} (hd : d + 1 ≤ r - 2) : r - 3 - d < r - 1 := by omega
theorem brStage_j_add_one_lt {r d : ℕ} (hd : d + 1 ≤ r - 2) :
    r - 3 - d + 1 < r + 1 := by omega
theorem brStage_j_add_one {r d : ℕ} (hr : 2 ≤ r) (hd : d + 1 ≤ r - 2) :
    r - 3 - d + 1 = r - 1 - (d + 1) := by omega
theorem brStage_j_add_two {r d : ℕ} (hr : 2 ≤ r) (hd : d + 1 ≤ r - 2) :
    r - 3 - d + 1 + 1 = r - 1 - d := by omega
theorem brStage_j_add_two_lt {r d : ℕ} (hr : 2 ≤ r) :
    r - 3 - d + 1 + 1 < r + 1 := by omega
theorem brStage_det_u0 {r : ℕ} (u : { u : Fin (r + 1) // u.val < 1 }) :
    (0 : Fin (r + 1)) = u.1 :=
  Fin.ext
    ((Fin.val_zero (r + 1)).trans (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ u.2)).symm)
theorem brStage_det_one {r : ℕ} (hr : 2 ≤ r) : 1 = r - 1 - (r - 2) := by omega

/-! ### Accessors and public-coin space on `BoundedRoundCtx` -/

section CtxOps

universe u

variable {X Y : Type u} [Fintype X] [Fintype Y]
  {r : ℕ} {hr : 2 ≤ r} {M : Fin (r + 1) → Type} [∀ j, Fintype (M j)] [∀ j, Nonempty (M j)]
  {hMr : M ⟨r, by omega⟩ = Bool}
  {p : PMF (X × Y × Transcript M)} {f : X → Y → Bool} {α I : ℝ}

/-- Odd-round `RoundSimPkg` accessor. -/
@[expose] noncomputable def brPkgOdd (c : BoundedRoundCtx hr hMr p f α I) (j : Fin (r - 1))
    (hodd : (j.val + 1) % 2 = 1) :
    RoundSimPkg.{u, u, 0}
      (fun a : X × PrefixLT M ⟨j.val + 1, by omega⟩ => condPMFX p ⟨j.val + 1, by omega⟩ a.1 a.2)
      (fun b : Y × PrefixLT M ⟨j.val + 1, by omega⟩ => condPMFY p ⟨j.val + 1, by omega⟩ b.1 b.2)
      (brL α I r) (brEps α I r) := cast (by simp [hodd]) (c.pkg j)

/-- Even-round `RoundSimPkg` accessor. -/
@[expose] noncomputable def brPkgEven (c : BoundedRoundCtx hr hMr p f α I) (j : Fin (r - 1))
    (hev : (j.val + 1) % 2 ≠ 1) :
    RoundSimPkg.{u, u, 0}
      (fun a : Y × PrefixLT M ⟨j.val + 1, by omega⟩ => condPMFY p ⟨j.val + 1, by omega⟩ a.1 a.2)
      (fun b : X × PrefixLT M ⟨j.val + 1, by omega⟩ => condPMFX p ⟨j.val + 1, by omega⟩ b.1 b.2)
      (brL α I r) (brEps α I r) := cast (by simp [hev]) (c.pkg j)

/-- Public randomness alphabet for round `j + 1`. -/
@[expose] noncomputable def brRj (c : BoundedRoundCtx hr hMr p f α I) (j : Fin (r - 1)) : Type :=
  if h : (j.val + 1) % 2 = 1 then (brPkgOdd c j h).R else (brPkgEven c j h).R

/-- One-way message alphabet for round `j + 1`. -/
@[expose] noncomputable def brMsgj (c : BoundedRoundCtx hr hMr p f α I) (j : Fin (r - 1)) : Type :=
  if h : (j.val + 1) % 2 = 1 then (brPkgOdd c j h).Msg else (brPkgEven c j h).Msg

/-- `Fintype` instance for `c.Ω_b`. -/
local instance instFΩb (c : BoundedRoundCtx hr hMr p f α I) : Fintype c.Ω_b := c.instFΩb
/-- `Fintype` instance for `c.Ω_S`. -/
local instance instFΩS (c : BoundedRoundCtx hr hMr p f α I) : Fintype c.Ω_S := c.instFΩS
/-- `Fintype` instance for `c.Ω_R`. -/
local instance instFΩR (c : BoundedRoundCtx hr hMr p f α I) : Fintype c.Ω_R := c.instFΩR

/-- `Fintype` instance for `brRj c j`. -/
noncomputable local instance instFRj (c : BoundedRoundCtx hr hMr p f α I) (j : Fin (r - 1)) :
    Fintype (brRj c j) := by
  dsimp [brRj]; split_ifs with h
  · exact (brPkgOdd c j h).instFR
  · exact (brPkgEven c j h).instFR

/-- `Fintype` instance for `brMsgj c j`. -/
noncomputable local instance instFMsgj (c : BoundedRoundCtx hr hMr p f α I) (j : Fin (r - 1)) :
    Fintype (brMsgj c j) := by
  dsimp [brMsgj]; split_ifs with h
  · exact (brPkgOdd c j h).instFMsg
  · exact (brPkgEven c j h).instFMsg

/-- Public-randomness distribution for round `j + 1`. -/
@[expose] noncomputable def brRhoJ (c : BoundedRoundCtx hr hMr p f α I) (j : Fin (r - 1)) :
    PMF (brRj c j) := by
  dsimp [brRj]; split_ifs with h
  · exact (brPkgOdd c j h).ρ
  · exact (brPkgEven c j h).ρ

/-- Alice's message map in odd round `j + 1`. -/
@[expose] noncomputable def brSendAj (c : BoundedRoundCtx hr hMr p f α I) (j : Fin (r - 1))
    (hodd : (j.val + 1) % 2 = 1) :
    X × PrefixLT M ⟨j.val + 1, by omega⟩ → brRj c j → brMsgj c j := fun a rj =>
  cast (by simp [brMsgj, hodd]) ((brPkgOdd c j hodd).sendA a (cast (by simp [brRj, hodd]) rj))

/-- Alice's output map in odd round `j + 1`. -/
@[expose] noncomputable def brOutAAj (c : BoundedRoundCtx hr hMr p f α I) (j : Fin (r - 1))
    (hodd : (j.val + 1) % 2 = 1) :
    X × PrefixLT M ⟨j.val + 1, by omega⟩ → brRj c j → M ⟨j.val + 1, by omega⟩ := fun a rj =>
  (brPkgOdd c j hodd).outA a (cast (by simp [brRj, hodd]) rj)

/-- Bob's decoded output map in odd round `j + 1`. -/
@[expose] noncomputable def brOutBAj (c : BoundedRoundCtx hr hMr p f α I) (j : Fin (r - 1))
    (hodd : (j.val + 1) % 2 = 1) :
    Y × PrefixLT M ⟨j.val + 1, by omega⟩ → brRj c j → brMsgj c j →
      Option (M ⟨j.val + 1, by omega⟩) := fun b rj msg =>
  (brPkgOdd c j hodd).outB b (cast (by simp [brRj, hodd]) rj) (cast (by simp [brMsgj, hodd]) msg)

/-- Bob's message map in even round `j + 1`. -/
@[expose] noncomputable def brSendBj (c : BoundedRoundCtx hr hMr p f α I) (j : Fin (r - 1))
    (hev : (j.val + 1) % 2 ≠ 1) :
    Y × PrefixLT M ⟨j.val + 1, by omega⟩ → brRj c j → brMsgj c j := fun a rj =>
  cast (by simp [brMsgj, hev]) ((brPkgEven c j hev).sendA a (cast (by simp [brRj, hev]) rj))

/-- Bob's output map in even round `j + 1`. -/
@[expose] noncomputable def brOutBBj (c : BoundedRoundCtx hr hMr p f α I) (j : Fin (r - 1))
    (hev : (j.val + 1) % 2 ≠ 1) :
    Y × PrefixLT M ⟨j.val + 1, by omega⟩ → brRj c j → M ⟨j.val + 1, by omega⟩ := fun a rj =>
  (brPkgEven c j hev).outA a (cast (by simp [brRj, hev]) rj)

/-- Alice's decoded output map in even round `j + 1`. -/
@[expose] noncomputable def brOutABj (c : BoundedRoundCtx hr hMr p f α I) (j : Fin (r - 1))
    (hev : (j.val + 1) % 2 ≠ 1) :
    X × PrefixLT M ⟨j.val + 1, by omega⟩ → brRj c j → brMsgj c j →
      Option (M ⟨j.val + 1, by omega⟩) := fun b rj msg =>
  (brPkgEven c j hev).outB b (cast (by simp [brRj, hev]) rj) (cast (by simp [brMsgj, hev]) msg)

theorem brMsg_pos (c : BoundedRoundCtx hr hMr p f α I) (j : Fin (r - 1)) :
    0 < Fintype.card (brMsgj c j) := by
  have := c.instNX; have := c.instNY; obtain ⟨r0, _⟩ := (brRhoJ c j).support_nonempty
  by_cases hodd : (j.val + 1) % 2 = 1
  · exact Fintype.card_pos_iff.mpr
      ⟨brSendAj c j hodd (Classical.arbitrary _, fun _ => Classical.arbitrary _) r0⟩
  · exact Fintype.card_pos_iff.mpr
      ⟨brSendBj c j hodd (Classical.arbitrary _, fun _ => Classical.arbitrary _) r0⟩

theorem brMsg_card (c : BoundedRoundCtx hr hMr p f α I) (j : Fin (r - 1)) :
    (Fintype.card (brMsgj c j) : ℝ) ≤
      (2 : ℝ) ^ (brL α I r + Real.logb 2 (1 / brEps α I r) +
        Real.logb 2 (Real.logb 2 (1 / brEps α I r) + 4) + 12) := by
  by_cases h : (j.val + 1) % 2 = 1
  · have h1 := (brPkgOdd c j h).hcard
    have heq : brMsgj c j ≃ (brPkgOdd c j h).Msg := Equiv.cast (by simp [brMsgj, h])
    rw [@Fintype.card_congr _ _ (instFMsgj c j) (brPkgOdd c j h).instFMsg heq]; exact h1
  · have h1 := (brPkgEven c j h).hcard
    have heq : brMsgj c j ≃ (brPkgEven c j h).Msg := Equiv.cast (by simp [brMsgj, h])
    rw [@Fintype.card_congr _ _ (instFMsgj c j) (brPkgEven c j h).instFMsg heq]; exact h1

/-- Product public-randomness space for rounds `1..r-1`. -/
noncomputable abbrev brOmegaRound (c : BoundedRoundCtx hr hMr p f α I) : Type :=
  ∀ j : Fin (r - 1), brRj c j

/-- Product PMF on `brOmegaRound c`. -/
@[expose] noncomputable def brNuRound (c : BoundedRoundCtx hr hMr p f α I) :
    PMF (brOmegaRound c) := PMF.pi (brRhoJ c)

/-- Hash function randomness space. -/
noncomputable abbrev brOmegaHash (c : BoundedRoundCtx hr hMr p f α I) : Type :=
  Fin (2 * brB c.g₁ c.g₂ α I + 1) → Fin (brH α I r)

/-- Uniform PMF on `brOmegaHash c`. -/
@[expose] noncomputable def brNuHash (c : BoundedRoundCtx hr hMr p f α I) :
    PMF (brOmegaHash c) := @PMF.uniformOfFintype (brOmegaHash c) _ ⟨fun _ => ⟨0, brH_pos⟩⟩

/-- Combined public-randomness space of the bounded-round simulation. -/
noncomputable abbrev brOmegaMain (c : BoundedRoundCtx hr hMr p f α I) : Type :=
  M 0 × brOmegaRound c × c.Ω_b × c.Ω_S × c.Ω_S × c.Ω_R × brOmegaHash c

/-- Joint PMF on `brOmegaMain c`. -/
@[expose] noncomputable def brNuMain (c : BoundedRoundCtx hr hMr p f α I) : PMF (brOmegaMain c) :=
  pmfProd (margM0 p) (pmfProd (brNuRound c) (pmfProd c.ν_b
    (pmfProd c.ν_S (pmfProd c.ν_S (pmfProd c.ν_R (brNuHash c))))))

/-- Transcript-sampling marginal PMF on `M 0 × brOmegaRound c × c.Ω_b`. -/
@[expose] noncomputable def brNuT (c : BoundedRoundCtx hr hMr p f α I) :
    PMF (M 0 × brOmegaRound c × c.Ω_b) := pmfProd (margM0 p) (pmfProd (brNuRound c) c.ν_b)

/-! ### Hash, receiver check, state evolution, and `r`-round protocol -/

/-- Sender-side optional hash transmitted in round `r - 1`. -/
@[expose] noncomputable def brHashOpt (c : BoundedRoundCtx hr hMr p f α I) (h : brOmegaHash c)
    (ηS : c.Ω_S) (z : (if brLastIsBob r then X else Y) × Transcript M) :
    Option (Fin (brH α I r)) :=
  let v := if hlb : brLastIsBob r then c.g₁ (cast (brIf_pos hlb) z.1) z.2
           else c.g₂ (cast (brIf_neg hlb) z.1) z.2
  if 0 < v ∧ c.accS z ηS then some (evalHash brH_pos h (Int.ceil (Real.logb 2 v))) else none

/-- Receiver-side hash verification and rejection decision. -/
@[expose] noncomputable def brRecvCheck (c : BoundedRoundCtx hr hMr p f α I) (h : brOmegaHash c)
    (ηR : c.Ω_R) (z_recv : (if brLastIsBob r then Y else X) × Transcript M)
    (hOpt : Option (Fin (brH α I r))) : Option Bool :=
  match hOpt with
  | none => none
  | some hv =>
    let v := if hlb : brLastIsBob r then c.g₂ (cast (brIf_pos hlb) z_recv.1) z_recv.2
             else c.g₁ (cast (brIf_neg hlb) z_recv.1) z_recv.2
    if 0 < v then
      let cands := @Finset.filter _ (fun (z : ℤ) =>
        |(z : ℝ) + Real.logb 2 v| ≤ brKeff α I ∧ evalHash brH_pos h z = hv)
        (Classical.decPred _) (candZ v (brKeff α I))
      if hcard : cands.card = 1 then
        let z0 := cands.min' (Finset.card_pos.mp (by omega))
        if c.accR (z_recv, z0) ηR then some (decide (condAdv c.q f z_recv.2 < 0)) else none
      else none
    else none

/-- Single round-`k` state transition of the bounded-round simulation. -/
noncomputable def brStepSim (c : BoundedRoundCtx hr hMr p f α I)
    (k : ℕ) (hk : 1 ≤ k ∧ k ≤ r - 1) (r_vec : brOmegaRound c) (x : X) (y : Y)
    (preA preB : PrefixLT M ⟨k, Nat.lt_succ_of_le (Nat.le_trans hk.2 (Nat.sub_le r 1))⟩)
    (abA abB : Bool) :
    PrefixLT M ⟨k + 1, Nat.succ_lt_succ (Nat.lt_of_le_of_lt hk.2
      (Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_two hr) Nat.zero_lt_one))⟩ ×
    PrefixLT M ⟨k + 1, Nat.succ_lt_succ (Nat.lt_of_le_of_lt hk.2
      (Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_two hr) Nat.zero_lt_one))⟩ ×
    Bool × Bool :=
  let j : Fin (r - 1) := ⟨k - 1, Nat.lt_of_lt_of_le (Nat.sub_lt hk.1 Nat.zero_lt_one) hk.2⟩
  have hjk : j.val + 1 = k := Nat.sub_add_cancel hk.1
  let preA' : PrefixLT M ⟨j.val + 1,
      hjk ▸ Nat.lt_succ_of_le (Nat.le_trans hk.2 (Nat.sub_le r 1))⟩ :=
    castPrefixLT (Fin.ext hjk.symm) preA
  let preB' : PrefixLT M ⟨j.val + 1,
      hjk ▸ Nat.lt_succ_of_le (Nat.le_trans hk.2 (Nat.sub_le r 1))⟩ :=
    castPrefixLT (Fin.ext hjk.symm) preB
  have hjr : j.val + 1 + 1 < r + 1 :=
    Nat.succ_lt_succ (hjk ▸ Nat.lt_of_le_of_lt hk.2
      (Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_two hr) Nat.zero_lt_one))
  if hodd : (j.val + 1) % 2 = 1 then
    let msg := brSendAj c j hodd (x, preA') (r_vec j)
    let mA := brOutAAj c j hodd (x, preA') (r_vec j)
    let oB := brOutBAj c j hodd (y, preB') (r_vec j) msg
    let nA : PrefixLT M ⟨k + 1, Nat.succ_lt_succ (Nat.lt_of_le_of_lt hk.2
        (Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_two hr) Nat.zero_lt_one))⟩ :=
      castPrefixLT (Fin.ext (congrArg (· + 1) hjk)) (snocPrefix hjr preA' mA)
    let nB : PrefixLT M ⟨k + 1, Nat.succ_lt_succ (Nat.lt_of_le_of_lt hk.2
        (Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_two hr) Nat.zero_lt_one))⟩ :=
      castPrefixLT (Fin.ext (congrArg (· + 1) hjk))
        (snocPrefix hjr preB' (oB.getD (Classical.arbitrary _)))
    (nA, nB, abA, abB || oB.isNone)
  else
    let msg := brSendBj c j hodd (y, preB') (r_vec j)
    let mB := brOutBBj c j hodd (y, preB') (r_vec j)
    let oA := brOutABj c j hodd (x, preA') (r_vec j) msg
    let nA : PrefixLT M ⟨k + 1, Nat.succ_lt_succ (Nat.lt_of_le_of_lt hk.2
        (Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_two hr) Nat.zero_lt_one))⟩ :=
      castPrefixLT (Fin.ext (congrArg (· + 1) hjk))
        (snocPrefix hjr preA' (oA.getD (Classical.arbitrary _)))
    let nB : PrefixLT M ⟨k + 1, Nat.succ_lt_succ (Nat.lt_of_le_of_lt hk.2
        (Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_two hr) Nat.zero_lt_one))⟩ :=
      castPrefixLT (Fin.ext (congrArg (· + 1) hjk)) (snocPrefix hjr preB' mB)
    (nA, nB, abA || oA.isNone, abB)

/-- Iterated simulation state through round `k`. -/
noncomputable def brSimRun (c : BoundedRoundCtx hr hMr p f α I) :
    (k : ℕ) → (hk : 1 ≤ k ∧ k ≤ r) → M 0 → brOmegaRound c → X → Y →
      PrefixLT M ⟨k, Nat.lt_succ_of_le hk.2⟩ × PrefixLT M ⟨k, Nat.lt_succ_of_le hk.2⟩ × Bool × Bool
  | 0, hk, _, _, _, _ => absurd hk.1 (Nat.not_succ_le_zero 0)
  | 1, _, m0, _, _, _ =>
    let p0 : PrefixLT M ⟨1, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_succ 1) hr)⟩ := fun u =>
      cast (congrArg M (brStage_det_u0 u)) m0
    (p0, p0, false, false)
  | k + 2, hk, m0, r_vec, x, y =>
    let st := brSimRun c (k + 1) ⟨Nat.succ_le_succ (Nat.zero_le k), Nat.le_of_succ_le hk.2⟩
      m0 r_vec x y
    brStepSim c (k + 1) ⟨Nat.succ_le_succ (Nat.zero_le k), Nat.le_sub_of_add_le hk.2⟩
      r_vec x y st.1 st.2.1 st.2.2.1 st.2.2.2
termination_by k => k

/-- True sender-generated prefix through round `k`. -/
noncomputable def brTruePre (c : BoundedRoundCtx hr hMr p f α I) :
    (k : ℕ) → (hk : 1 ≤ k ∧ k ≤ r) → M 0 → brOmegaRound c → X → Y →
      PrefixLT M ⟨k, Nat.lt_succ_of_le hk.2⟩
  | 0, hk, _, _, _, _ => absurd hk.1 (Nat.not_succ_le_zero 0)
  | 1, _, m0, _, _, _ => fun u =>
    cast (congrArg M (brStage_det_u0 u)) m0
  | k + 2, hk, m0, r_vec, x, y =>
    let pre := brTruePre c (k + 1) ⟨Nat.succ_le_succ (Nat.zero_le k), Nat.le_of_succ_le hk.2⟩
      m0 r_vec x y
    let j : Fin (r - 1) :=
      ⟨k, Nat.lt_of_lt_of_le (Nat.lt_succ_self k) (Nat.le_sub_of_add_le hk.2)⟩
    let pre' : PrefixLT M ⟨j.val + 1, Nat.lt_succ_of_le (Nat.le_of_succ_le hk.2)⟩ :=
      castPrefixLT (Fin.ext rfl) pre
    let v := if hodd : (j.val + 1) % 2 = 1 then brOutAAj c j hodd (x, pre') (r_vec j)
             else brOutBBj c j hodd (y, pre') (r_vec j)
    castPrefixLT (Fin.ext rfl) (snocPrefix (Nat.lt_succ_of_le hk.2) pre' v)
termination_by k => k

/-- Full true transcript produced by `brTruePre` and `sampleMr`. -/
@[expose] noncomputable def brTrueM (c : BoundedRoundCtx hr hMr p f α I)
    (x : X) (y : Y) (m0 : M 0) (r_vec : brOmegaRound c) (ω_b : c.Ω_b) : Transcript M :=
  let pre_r := brTruePre c r ⟨Nat.le_trans (Nat.le_succ 1) hr, le_rfl⟩ m0 r_vec x y
  let spk_r : if brLastIsBob r then Y else X :=
    if h : brLastIsBob r then cast (brIf_pos h).symm y else cast (brIf_neg h).symm x
  liftPrefix pre_r (brOfB hMr (c.sampleMr (spk_r, pre_r) ω_b))

/-- Optional output of the bounded-round simulation protocol before default fallback. -/
@[expose] noncomputable def brProtoOutOpt (c : BoundedRoundCtx hr hMr p f α I)
    (x : X) (y : Y) (ω : brOmegaMain c) : Option Bool :=
  let ⟨m0, r_vec, ω_b, ηSf, ηSt, ηR, h⟩ := ω
  let st := brSimRun c r ⟨Nat.le_trans (Nat.le_succ 1) hr, le_rfl⟩ m0 r_vec x y
  if st.2.2.1 || st.2.2.2 then none
  else if hlb : brLastIsBob r then
    let b : Bool := c.sampleMr ((cast (brIf_pos hlb).symm y), st.2.1) ω_b
    let hOpt := brHashOpt c h (if b then ηSt else ηSf)
      ((cast (brIf_pos hlb).symm x), liftPrefix st.1 (brOfB hMr b))
    brRecvCheck c h ηR ((cast (brIf_pos hlb).symm y), liftPrefix st.2.1 (brOfB hMr b)) hOpt
  else
    let b : Bool := c.sampleMr ((cast (brIf_neg hlb).symm x), st.1) ω_b
    let hOpt := brHashOpt c h (if b then ηSt else ηSf)
      ((cast (brIf_neg hlb).symm y), liftPrefix st.2.1 (brOfB hMr b))
    brRecvCheck c h ηR ((cast (brIf_neg hlb).symm x), liftPrefix st.1 (brOfB hMr b)) hOpt

/-! ### Exact distribution of `brTrueM` -/

theorem brTrueM_iff (c : BoundedRoundCtx hr hMr p f α I)
    (x : X) (y : Y) (m : Transcript M) (m0 : M 0) (r_vec : brOmegaRound c) (ω_b : c.Ω_b) :
    brTrueM c x y m0 r_vec ω_b = m ↔
      (m0 = m 0 ∧
       (∀ j : Fin (r - 1),
         (if hodd : (j.val + 1) % 2 = 1 then
           brOutAAj c j hodd (x, prefixLT m ⟨j.val + 1, by omega⟩) (r_vec j)
          else
           brOutBBj c j hodd (y, prefixLT m ⟨j.val + 1, by omega⟩) (r_vec j)) =
           m ⟨j.val + 1, by omega⟩) ∧
       c.sampleMr ((if h : brLastIsBob r then cast (by simp [h]) y
                    else cast (by simp [h]) x), prefixLT m ⟨r, by omega⟩) ω_b =
         brToB hMr (m ⟨r, by omega⟩)) := by
  have hpre_iff : ∀ (k : ℕ) (hk : 1 ≤ k ∧ k ≤ r),
      brTruePre c k hk m0 r_vec x y = prefixLT m ⟨k, by omega⟩ ↔
        (m0 = m 0 ∧
         ∀ j : Fin (r - 1), j.val + 1 < k →
           (if hodd : (j.val + 1) % 2 = 1 then
             brOutAAj c j hodd (x, prefixLT m ⟨j.val + 1, by omega⟩) (r_vec j)
            else
             brOutBBj c j hodd (y, prefixLT m ⟨j.val + 1, by omega⟩) (r_vec j)) =
             m ⟨j.val + 1, by omega⟩) := by
    intro k
    induction k with
    | zero => intro hk; omega
    | succ k ih =>
      intro hk
      by_cases hk0 : k = 0
      · subst hk0
        have hno : ∀ j : Fin (r - 1), ¬(j.val + 1 < 1) := fun j => by omega
        simp only [hno, IsEmpty.forall_iff]
        constructor
        · intro h
          have := congrFun h ⟨0, by dsimp; omega⟩
          simpa [brTruePre, prefixLT_apply] using this
        · intro h; funext u
          have hu : u.1 = 0 := Fin.ext (by have := u.2; dsimp at *; omega)
          rcases u with ⟨u1, hu1⟩; dsimp only at hu ⊢; subst hu
          simp [brTruePre, prefixLT_apply, h]
      · obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
        have hstep : brTruePre c (k' + 2) hk m0 r_vec x y = prefixLT m ⟨k' + 2, by omega⟩ ↔
            (brTruePre c (k' + 1) ⟨by omega, by omega⟩ m0 r_vec x y =
                prefixLT m ⟨k' + 1, by omega⟩ ∧
             (let j : Fin (r - 1) := ⟨k', by omega⟩
              (if hodd : (j.val + 1) % 2 = 1 then
                brOutAAj c j hodd (x, brTruePre c (k' + 1) ⟨by omega, by omega⟩ m0 r_vec x y)
                  (r_vec j)
               else
                brOutBBj c j hodd (y, brTruePre c (k' + 1) ⟨by omega, by omega⟩ m0 r_vec x y)
                  (r_vec j)) =
              m ⟨j.val + 1, by omega⟩)) := by
          rw [brTruePre]; dsimp only [castPrefixLT_rfl]
          constructor
          · intro h
            refine ⟨funext fun u => ?_, ?_⟩
            · have := congrFun h ⟨u.1, by have := u.2; dsimp at *; omega⟩
              have hlt : u.1.val < k' + 1 := u.2
              rcases u with ⟨u1, hu1⟩
              simp only [prefixLT_apply, snocPrefix_apply, hlt, ↓reduceDIte] at this
              exact this
            · have := congrFun h ⟨⟨k' + 1, by omega⟩, by dsimp; omega⟩
              simp only [prefixLT_apply, snocPrefix_apply] at this
              have hnl : ¬(k' + 1 < k' + 1) := lt_irrefl _
              simpa [hnl] using this
          · rintro ⟨h1, h2⟩; funext u
            by_cases hu : u.1.val < k' + 1
            · have := congrFun h1 ⟨u.1, hu⟩; simpa [prefixLT_apply, snocPrefix_apply, hu] using this
            · have huk : u.1 = ⟨k' + 1, by omega⟩ :=
                Fin.ext (by have := u.2; dsimp at *; omega)
              have hu_eq : u = ⟨⟨k' + 1, by omega⟩, by dsimp; omega⟩ := Subtype.ext huk
              rw [hu_eq]; simpa [prefixLT_apply, snocPrefix_apply] using h2
        rw [hstep, ih ⟨by omega, by omega⟩]
        constructor
        · rintro ⟨⟨hm0, hlt⟩, hcur⟩
          refine ⟨hm0, fun j hj => ?_⟩
          by_cases hjk : j.val + 1 < k' + 1
          · exact hlt j hjk
          · have h1 : brTruePre c (k' + 1) ⟨by omega, by omega⟩ m0 r_vec x y =
                prefixLT m ⟨k' + 1, by omega⟩ :=
              (ih ⟨by omega, by omega⟩).mpr ⟨hm0, hlt⟩
            have hjeq : j = ⟨k', by omega⟩ := Fin.ext (by have := j.isLt; dsimp at *; omega)
            rw [hjeq]; simpa [h1] using hcur
        · rintro ⟨hm0, hall⟩
          refine ⟨⟨hm0, fun j hj => hall j (by omega)⟩, ?_⟩
          have h1 : brTruePre c (k' + 1) ⟨by omega, by omega⟩ m0 r_vec x y =
              prefixLT m ⟨k' + 1, by omega⟩ :=
            (ih ⟨by omega, by omega⟩).mpr ⟨hm0, fun j hj => hall j (by omega)⟩
          have := hall ⟨k', by omega⟩ (by dsimp; omega)
          simpa [h1] using this
  constructor
  · intro hm
    have hpre_r : brTruePre c r ⟨by omega, le_rfl⟩ m0 r_vec x y =
        prefixLT m ⟨r, by omega⟩ := by
      rw [← hm]; exact (prefixLT_liftPrefix _ _).symm
    have hmr : brOfB hMr (c.sampleMr ((if h : brLastIsBob r then cast (by simp [h]) y
          else cast (by simp [h]) x), brTruePre c r ⟨by omega, le_rfl⟩ m0 r_vec x y) ω_b) =
        m ⟨r, by omega⟩ := by
      have := congrFun hm ⟨r, by omega⟩; simpa [brTrueM, liftPrefix_apply] using this
    have hpr := (hpre_iff r ⟨by omega, le_rfl⟩).mp hpre_r
    refine ⟨hpr.1, fun j => hpr.2 j (by omega), ?_⟩
    have := congrArg (brToB hMr) hmr
    dsimp [brToB, brOfB] at this ⊢; rw [eqRec_eq_cast, eqRec_eq_cast, cast_cast, cast_eq] at this
    simpa [hpre_r] using this
  · rintro ⟨hm0, hall, hmr⟩
    have hpre_r : brTruePre c r ⟨by omega, le_rfl⟩ m0 r_vec x y =
        prefixLT m ⟨r, by omega⟩ :=
      (hpre_iff r ⟨by omega, le_rfl⟩).mpr ⟨hm0, fun j _ => hall j⟩
    funext u
    by_cases hu : u.val < r
    · have := congrFun hpre_r ⟨u, hu⟩
      simpa [brTrueM, liftPrefix_apply, hu, prefixLT_apply] using this
    · have hlt := u.isLt; have hur : u = ⟨r, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hur]; simp only [brTrueM, liftPrefix_apply, lt_irrefl, ↓reduceDIte, hpre_r]
      rw [hmr]; dsimp [brToB, brOfB]; rw [eqRec_eq_cast, eqRec_eq_cast, cast_cast, cast_eq]

/-- Recursive `r`-round protocol builder for `BoundedRoundCtx`. -/
noncomputable def brStageProto (c : BoundedRoundCtx hr hMr p f α I) :
    (d : ℕ) → d ≤ r - 2 → brOmegaMain c → Bool →
      (X → PrefixLT M ⟨r - 1 - d, brStage_sub_lt_succ r d⟩) →
      (Y → PrefixLT M ⟨r - 1 - d, brStage_sub_lt_succ r d⟩) →
      (X → Bool) → (Y → Bool) → Protocol X Y Bool
  | 0, _, ω, b_rand, preA, preB, abA, abB =>
    let r_vec := ω.2.1
    let ω_b := ω.2.2.1
    let ηSf := ω.2.2.2.1
    let ηSt := ω.2.2.2.2.1
    let ηR := ω.2.2.2.2.2.1
    let h := ω.2.2.2.2.2.2
    let j : Fin (r - 1) := ⟨r - 2, brStage_r2_lt hr⟩
    let preA' : X → PrefixLT M ⟨j.val + 1, brStage_r2_add1_lt hr⟩ :=
      fun x => castPrefixLT (Fin.ext (brStage_r2_add1 hr).symm) (preA x)
    let preB' : Y → PrefixLT M ⟨j.val + 1, brStage_r2_add1_lt hr⟩ :=
      fun y => castPrefixLT (Fin.ext (brStage_r2_add1 hr).symm) (preB y)
    let Comb := Fin (Fintype.card (brMsgj c j)) × Fin (brH α I r + 1) ×
      Fin (brH α I r + 1) × Bool
    let eMsg := Fintype.equivFin (brMsgj c j)
    let eComb := Fintype.equivFin Comb
    have hComb : 0 < Fintype.card Comb := Fintype.card_pos_iff.mpr
      ⟨(⟨0, brMsg_pos c j⟩, ⟨0, Nat.zero_lt_succ _⟩, ⟨0, Nat.zero_lt_succ _⟩, false)⟩
    if hlb : brLastIsBob r then
      have hodd_j : (j.val + 1) % 2 = 1 := brLast_odd_pred hr hlb
      aliceSendFin hComb
        (fun x =>
          let msg := brSendAj c j hodd_j (x, preA' x) (r_vec j)
          let mA := brOutAAj c j hodd_j (x, preA' x) (r_vec j)
          let preA_r : PrefixLT M ⟨r, Nat.lt_succ_self r⟩ :=
            castPrefixLT (Fin.ext (brStage_r2_add2 hr))
              (snocPrefix (brStage_r2_add2_lt hr) (preA' x) mA)
          let hf := brHashOpt c h ηSf
            ((cast (brIf_pos hlb).symm x), liftPrefix preA_r (brOfB hMr false))
          let ht := brHashOpt c h ηSt
            ((cast (brIf_pos hlb).symm x), liftPrefix preA_r (brOfB hMr true))
          eComb (eMsg msg, brEncOptH hf, brEncOptH ht, abA x))
        (fun code =>
          let ⟨cMsg, cHf, cHt, abA_rec⟩ := eComb.symm code
          let msg := eMsg.symm cMsg
          bobSendFin (Nat.zero_lt_succ 2)
            (fun y =>
              match brOutBAj c j hodd_j (y, preB' y) (r_vec j) msg with
              | none => brEncOptB none
              | some mB =>
                if abA_rec || abB y then brEncOptB none
                else
                  let preB_r : PrefixLT M ⟨r, Nat.lt_succ_self r⟩ :=
                    castPrefixLT (Fin.ext (brStage_r2_add2 hr))
                      (snocPrefix (brStage_r2_add2_lt hr) (preB' y) mB)
                  let b : Bool := c.sampleMr ((cast (brIf_pos hlb).symm y), preB_r) ω_b
                  brEncOptB (brRecvCheck c h ηR
                    ((cast (brIf_pos hlb).symm y), liftPrefix preB_r (brOfB hMr b))
                    (brDecOptH (if b then cHt else cHf))))
            (fun cOut => Protocol.output ((brDecOptB cOut).getD b_rand)))
    else
      have hev_j : (j.val + 1) % 2 ≠ 1 := brLast_even_pred hr hlb
      bobSendFin hComb
        (fun y =>
          let msg := brSendBj c j hev_j (y, preB' y) (r_vec j)
          let mB := brOutBBj c j hev_j (y, preB' y) (r_vec j)
          let preB_r : PrefixLT M ⟨r, Nat.lt_succ_self r⟩ :=
            castPrefixLT (Fin.ext (brStage_r2_add2 hr))
              (snocPrefix (brStage_r2_add2_lt hr) (preB' y) mB)
          let hf := brHashOpt c h ηSf
            ((cast (brIf_neg hlb).symm y), liftPrefix preB_r (brOfB hMr false))
          let ht := brHashOpt c h ηSt
            ((cast (brIf_neg hlb).symm y), liftPrefix preB_r (brOfB hMr true))
          eComb (eMsg msg, brEncOptH hf, brEncOptH ht, abB y))
        (fun code =>
          let ⟨cMsg, cHf, cHt, abB_rec⟩ := eComb.symm code
          let msg := eMsg.symm cMsg
          aliceSendFin (Nat.zero_lt_succ 2)
            (fun x =>
              match brOutABj c j hev_j (x, preA' x) (r_vec j) msg with
              | none => brEncOptB none
              | some mA =>
                if abA x || abB_rec then brEncOptB none
                else
                  let preA_r : PrefixLT M ⟨r, Nat.lt_succ_self r⟩ :=
                    castPrefixLT (Fin.ext (brStage_r2_add2 hr))
                      (snocPrefix (brStage_r2_add2_lt hr) (preA' x) mA)
                  let b : Bool := c.sampleMr ((cast (brIf_neg hlb).symm x), preA_r) ω_b
                  brEncOptB (brRecvCheck c h ηR
                    ((cast (brIf_neg hlb).symm x), liftPrefix preA_r (brOfB hMr b))
                    (brDecOptH (if b then cHt else cHf))))
            (fun cOut => Protocol.output ((brDecOptB cOut).getD b_rand)))
  | d + 1, hd, ω, b_rand, preA, preB, abA, abB =>
    let r_vec := ω.2.1
    let j : Fin (r - 1) := ⟨r - 3 - d, brStage_sub_lt hd⟩
    let eMsg := Fintype.equivFin (brMsgj c j)
    let preA' : X → PrefixLT M ⟨j.val + 1, brStage_j_add_one_lt hd⟩ :=
      fun x => castPrefixLT (Fin.ext (brStage_j_add_one hr hd).symm) (preA x)
    let preB' : Y → PrefixLT M ⟨j.val + 1, brStage_j_add_one_lt hd⟩ :=
      fun y => castPrefixLT (Fin.ext (brStage_j_add_one hr hd).symm) (preB y)
    if hodd : (j.val + 1) % 2 = 1 then
      aliceSendFin (brMsg_pos c j)
        (fun x => eMsg (brSendAj c j hodd (x, preA' x) (r_vec j))) fun cMsg =>
          let msg := eMsg.symm cMsg
          brStageProto c d (Nat.le_of_succ_le hd) ω b_rand
            (fun x => castPrefixLT (Fin.ext (brStage_j_add_two hr hd))
              (snocPrefix (brStage_j_add_two_lt hr) (preA' x)
                (brOutAAj c j hodd (x, preA' x) (r_vec j))))
            (fun y => castPrefixLT (Fin.ext (brStage_j_add_two hr hd))
              (snocPrefix (brStage_j_add_two_lt hr) (preB' y)
                ((brOutBAj c j hodd (y, preB' y) (r_vec j) msg).getD (Classical.arbitrary _))))
            abA (fun y => abB y || (brOutBAj c j hodd (y, preB' y) (r_vec j) msg).isNone)
    else
      bobSendFin (brMsg_pos c j)
        (fun y => eMsg (brSendBj c j hodd (y, preB' y) (r_vec j))) fun cMsg =>
          let msg := eMsg.symm cMsg
          brStageProto c d (Nat.le_of_succ_le hd) ω b_rand
            (fun x => castPrefixLT (Fin.ext (brStage_j_add_two hr hd))
              (snocPrefix (brStage_j_add_two_lt hr) (preA' x)
                ((brOutABj c j hodd (x, preA' x) (r_vec j) msg).getD (Classical.arbitrary _))))
            (fun y => castPrefixLT (Fin.ext (brStage_j_add_two hr hd))
              (snocPrefix (brStage_j_add_two_lt hr) (preB' y)
                (brOutBBj c j hodd (y, preB' y) (r_vec j))))
            (fun x => abA x || (brOutABj c j hodd (x, preA' x) (r_vec j) msg).isNone) abB

/-- Deterministic `r`-round protocol for fixed public coins `(ω, b_rand)`. -/
noncomputable def brDetProto (c : BoundedRoundCtx hr hMr p f α I)
    (ω : brOmegaMain c) (b_rand : Bool) : Protocol X Y Bool :=
  let p0 : PrefixLT M ⟨1, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_succ 1) hr)⟩ :=
    fun u => cast (congrArg M (brStage_det_u0 u)) ω.1
  let p0' : PrefixLT M ⟨r - 1 - (r - 2), brStage_sub_lt_succ r (r - 2)⟩ :=
    castPrefixLT (Fin.ext (brStage_det_one hr)) p0
  brStageProto c (r - 2) le_rfl ω b_rand (fun _ => p0') (fun _ => p0')
    (fun _ => false) (fun _ => false)

/-- Public-coin `r`-round simulation protocol `brPi c`. -/
@[expose] noncomputable def brPi (c : BoundedRoundCtx hr hMr p f α I) : PublicCoin X Y Bool :=
  (pmfProd (brNuMain c) (PMF.uniformOfFintype Bool)).map fun z => brDetProto c z.1 z.2

theorem brK_eq : brK = 12 := rfl

theorem brT0_eq (α : ℝ) : brT0 α = α + brK + 1 := rfl

theorem brMeff_eq (α I : ℝ) : brMeff α I = brMval α I + brK * I := rfl

theorem brT_eq (α I : ℝ) : brT α I = brMeff α I / I := rfl

theorem brKeff_eq (α I : ℝ) : brKeff α I = 3 * brT α I + 1 := rfl

theorem brL_eq (α I : ℝ) (r : ℕ) :
    brL α I r = 14 * brMeff α I + 5 * Real.logb 2 ((r : ℝ) + 1) := rfl

theorem brEps_eq (α I : ℝ) (r : ℕ) :
    brEps α I r = 1 / ((2 : ℝ) ^ (4 * brT α I + 14) * ((r : ℝ) + 1)) := rfl

theorem brGS_eq {X' Y' : Type*} {r' : ℕ} {M' : Fin (r' + 1) → Type*}
    (g₁ : X' → Transcript M' → ℝ) (g₂ : Y' → Transcript M' → ℝ)
    (x : X') (y : Y') (m : Transcript M') :
    brGS g₁ g₂ x y m = if brLastIsBob r' then g₁ x m else g₂ y m := rfl

theorem brGR_eq {X' Y' : Type*} {r' : ℕ} {M' : Fin (r' + 1) → Type*}
    (g₁ : X' → Transcript M' → ℝ) (g₂ : Y' → Transcript M' → ℝ)
    (x : X') (y : Y') (m : Transcript M') :
    brGR g₁ g₂ x y m = if brLastIsBob r' then g₂ y m else g₁ x m := rfl

theorem mem_brSeff {X' Y' : Type*} {r' : ℕ} {M' : Fin (r' + 1) → Type*}
    {g₁ : X' → Transcript M' → ℝ} {g₂ : Y' → Transcript M' → ℝ} {α' I' : ℝ}
    {u : X' × Y' × Transcript M'} :
    u ∈ brSeff g₁ g₂ α' I' ↔
      |((Int.ceil (Real.logb 2 (brGS g₁ g₂ u.1 u.2.1 u.2.2)) : ℤ) : ℝ) +
        Real.logb 2 (brGR g₁ g₂ u.1 u.2.1 u.2.2)| ≤ brKeff α' I' := Iff.rfl

theorem brToB_eq {r' : ℕ} {M' : Fin (r' + 1) → Type} (hM' : M' ⟨r', by omega⟩ = Bool)
    (v : M' ⟨r', by omega⟩) : brToB hM' v = (hM' ▸ v) := rfl

theorem brOfB_eq {r' : ℕ} {M' : Fin (r' + 1) → Type} (hM' : M' ⟨r', by omega⟩ = Bool) (b : Bool) :
    brOfB hM' b = (hM'.symm ▸ b) := rfl

theorem brAlphaS_eq {X' Y' : Type u} {r' : ℕ} {M' : Fin (r' + 1) → Type}
    (g₁ : X' → Transcript M' → ℝ) (g₂ : Y' → Transcript M' → ℝ)
    (z : (if brLastIsBob r' then X' else Y') × Transcript M') :
    brAlphaS g₁ g₂ z =
      let v := if h : brLastIsBob r' then g₁ (cast (by simp [h]) z.1) z.2
               else g₂ (cast (by simp [h]) z.1) z.2
      if 0 < v then v * (2 : ℝ) ^ (-(Int.ceil (Real.logb 2 v) : ℝ)) else 0 := rfl

theorem brAlphaR_eq {X' Y' : Type u} {r' : ℕ} {M' : Fin (r' + 1) → Type}
    (g₁ : X' → Transcript M' → ℝ) (g₂ : Y' → Transcript M' → ℝ) (α' I' : ℝ)
    (z : ((if brLastIsBob r' then Y' else X') × Transcript M') × ℤ) :
    brAlphaR g₁ g₂ α' I' z =
      let v := if h : brLastIsBob r' then g₂ (cast (by simp [h]) z.1.1) z.1.2
               else g₁ (cast (by simp [h]) z.1.1) z.1.2
      if 0 < v then min 1 (v * (2 : ℝ) ^ ((z.2 : ℝ) - brKeff α' I')) else 0 := rfl

theorem brRj_eq (c : BoundedRoundCtx hr hMr p f α I) (j : Fin (r - 1)) :
    brRj c j =
      if h : (j.val + 1) % 2 = 1 then (brPkgOdd c j h).R else (brPkgEven c j h).R := rfl

theorem brRhoJ_odd (c : BoundedRoundCtx hr hMr p f α I) (j : Fin (r - 1))
    (hodd : (j.val + 1) % 2 = 1) :
    brRhoJ c j = cast (congrArg PMF (by simp [brRj, hodd] : (brPkgOdd c j hodd).R = brRj c j))
      (brPkgOdd c j hodd).ρ := by
  dsimp [brRhoJ]; simp only [hodd, ↓reduceDIte]; rfl

theorem brRhoJ_even (c : BoundedRoundCtx hr hMr p f α I) (j : Fin (r - 1))
    (hev : (j.val + 1) % 2 ≠ 1) :
    brRhoJ c j = cast (congrArg PMF (by simp [brRj, hev] : (brPkgEven c j hev).R = brRj c j))
      (brPkgEven c j hev).ρ := by
  dsimp [brRhoJ]; simp only [hev, ↓reduceDIte]; rfl

theorem brSendAj_apply (c : BoundedRoundCtx hr hMr p f α I) (j : Fin (r - 1))
    (hodd : (j.val + 1) % 2 = 1) (a : X × PrefixLT M ⟨j.val + 1, by omega⟩) (rj : brRj c j) :
    brSendAj c j hodd a rj =
      cast (by simp [brMsgj, hodd])
        ((brPkgOdd c j hodd).sendA a (cast (by simp [brRj, hodd]) rj)) := rfl

theorem brOutAAj_apply (c : BoundedRoundCtx hr hMr p f α I) (j : Fin (r - 1))
    (hodd : (j.val + 1) % 2 = 1) (a : X × PrefixLT M ⟨j.val + 1, by omega⟩) (rj : brRj c j) :
    brOutAAj c j hodd a rj =
      (brPkgOdd c j hodd).outA a (cast (by simp [brRj, hodd]) rj) := rfl

theorem brOutBAj_apply (c : BoundedRoundCtx hr hMr p f α I) (j : Fin (r - 1))
    (hodd : (j.val + 1) % 2 = 1) (b : Y × PrefixLT M ⟨j.val + 1, by omega⟩)
    (rj : brRj c j) (msg : brMsgj c j) :
    brOutBAj c j hodd b rj msg =
      (brPkgOdd c j hodd).outB b (cast (by simp [brRj, hodd]) rj)
        (cast (by simp [brMsgj, hodd]) msg) := rfl

theorem brSendBj_apply (c : BoundedRoundCtx hr hMr p f α I) (j : Fin (r - 1))
    (hev : (j.val + 1) % 2 ≠ 1) (a : Y × PrefixLT M ⟨j.val + 1, by omega⟩) (rj : brRj c j) :
    brSendBj c j hev a rj =
      cast (by simp [brMsgj, hev])
        ((brPkgEven c j hev).sendA a (cast (by simp [brRj, hev]) rj)) := rfl

theorem brOutBBj_apply (c : BoundedRoundCtx hr hMr p f α I) (j : Fin (r - 1))
    (hev : (j.val + 1) % 2 ≠ 1) (a : Y × PrefixLT M ⟨j.val + 1, by omega⟩) (rj : brRj c j) :
    brOutBBj c j hev a rj =
      (brPkgEven c j hev).outA a (cast (by simp [brRj, hev]) rj) := rfl

theorem brOutABj_apply (c : BoundedRoundCtx hr hMr p f α I) (j : Fin (r - 1))
    (hev : (j.val + 1) % 2 ≠ 1) (b : X × PrefixLT M ⟨j.val + 1, by omega⟩)
    (rj : brRj c j) (msg : brMsgj c j) :
    brOutABj c j hev b rj msg =
      (brPkgEven c j hev).outB b (cast (by simp [brRj, hev]) rj)
        (cast (by simp [brMsgj, hev]) msg) := rfl

theorem brNuRound_eq (c : BoundedRoundCtx hr hMr p f α I) :
    brNuRound c = PMF.pi (brRhoJ c) := rfl

theorem brNuT_eq (c : BoundedRoundCtx hr hMr p f α I) :
    brNuT c = pmfProd (margM0 p) (pmfProd (brNuRound c) c.ν_b) := rfl

theorem brProbMrTrue_eq {X' Y' : Type u} [Fintype X'] [Fintype Y']
    {r' : ℕ} {M' : Fin (r' + 1) → Type} [∀ j, Fintype (M' j)] [∀ j, Nonempty (M' j)]
    (hM' : M' ⟨r', by omega⟩ = Bool) (p' : PMF (X' × Y' × Transcript M'))
    (z : (if brLastIsBob r' then Y' else X') × PrefixLT M' ⟨r', by omega⟩) :
    brProbMrTrue hM' p' z =
      if h : brLastIsBob r' then
        (condPMFY p' ⟨r', by omega⟩ (cast (by simp [h]) z.1) z.2 (brOfB hM' true)).toReal
      else
        (condPMFX p' ⟨r', by omega⟩ (cast (by simp [h]) z.1) z.2 (brOfB hM' true)).toReal := rfl

theorem brHashOpt_eq (c : BoundedRoundCtx hr hMr p f α I) (h : brOmegaHash c)
    (ηS : c.Ω_S) (z : (if brLastIsBob r then X else Y) × Transcript M) :
    brHashOpt c h ηS z =
      let v := if hlb : brLastIsBob r then c.g₁ (cast (brIf_pos hlb) z.1) z.2
               else c.g₂ (cast (brIf_neg hlb) z.1) z.2
      if 0 < v ∧ c.accS z ηS then some (evalHash brH_pos h (Int.ceil (Real.logb 2 v)))
      else none := rfl

theorem brRecvCheck_none (c : BoundedRoundCtx hr hMr p f α I) (h : brOmegaHash c)
    (ηR : c.Ω_R) (z_recv : (if brLastIsBob r then Y else X) × Transcript M) :
    brRecvCheck c h ηR z_recv none = none := rfl

theorem brRecvCheck_some (c : BoundedRoundCtx hr hMr p f α I) (h : brOmegaHash c)
    (ηR : c.Ω_R) (z_recv : (if brLastIsBob r then Y else X) × Transcript M)
    (hv : Fin (brH α I r)) :
    brRecvCheck c h ηR z_recv (some hv) =
      let v := if hlb : brLastIsBob r then c.g₂ (cast (brIf_pos hlb) z_recv.1) z_recv.2
               else c.g₁ (cast (brIf_neg hlb) z_recv.1) z_recv.2
      if 0 < v then
        let cands := @Finset.filter _ (fun (z : ℤ) =>
          |(z : ℝ) + Real.logb 2 v| ≤ brKeff α I ∧ evalHash brH_pos h z = hv)
          (Classical.decPred _) (candZ v (brKeff α I))
        if hcard : cands.card = 1 then
          let z0 := cands.min' (Finset.card_pos.mp (by omega))
          if c.accR (z_recv, z0) ηR then some (decide (condAdv c.q f z_recv.2 < 0)) else none
        else none
      else none := rfl

theorem brStepSim_eq (c : BoundedRoundCtx hr hMr p f α I)
    (k : ℕ) (hk : 1 ≤ k ∧ k ≤ r - 1) (r_vec : brOmegaRound c) (x : X) (y : Y)
    (preA preB : PrefixLT M ⟨k, Nat.lt_succ_of_le (Nat.le_trans hk.2 (Nat.sub_le r 1))⟩)
    (abA abB : Bool) :
    brStepSim c k hk r_vec x y preA preB abA abB =
      let j : Fin (r - 1) := ⟨k - 1, Nat.lt_of_lt_of_le (Nat.sub_lt hk.1 Nat.zero_lt_one) hk.2⟩
      have hjk : j.val + 1 = k := Nat.sub_add_cancel hk.1
      let preA' : PrefixLT M ⟨j.val + 1,
          hjk ▸ Nat.lt_succ_of_le (Nat.le_trans hk.2 (Nat.sub_le r 1))⟩ :=
        castPrefixLT (Fin.ext hjk.symm) preA
      let preB' : PrefixLT M ⟨j.val + 1,
          hjk ▸ Nat.lt_succ_of_le (Nat.le_trans hk.2 (Nat.sub_le r 1))⟩ :=
        castPrefixLT (Fin.ext hjk.symm) preB
      have hjr : j.val + 1 + 1 < r + 1 :=
        Nat.succ_lt_succ (hjk ▸ Nat.lt_of_le_of_lt hk.2
          (Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_two hr) Nat.zero_lt_one))
      if hodd : (j.val + 1) % 2 = 1 then
        let msg := brSendAj c j hodd (x, preA') (r_vec j)
        let mA := brOutAAj c j hodd (x, preA') (r_vec j)
        let oB := brOutBAj c j hodd (y, preB') (r_vec j) msg
        let nA : PrefixLT M ⟨k + 1, Nat.succ_lt_succ (Nat.lt_of_le_of_lt hk.2
            (Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_two hr) Nat.zero_lt_one))⟩ :=
          castPrefixLT (Fin.ext (congrArg (· + 1) hjk)) (snocPrefix hjr preA' mA)
        let nB : PrefixLT M ⟨k + 1, Nat.succ_lt_succ (Nat.lt_of_le_of_lt hk.2
            (Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_two hr) Nat.zero_lt_one))⟩ :=
          castPrefixLT (Fin.ext (congrArg (· + 1) hjk))
            (snocPrefix hjr preB' (oB.getD (Classical.arbitrary _)))
        (nA, nB, abA, abB || oB.isNone)
      else
        let msg := brSendBj c j hodd (y, preB') (r_vec j)
        let mB := brOutBBj c j hodd (y, preB') (r_vec j)
        let oA := brOutABj c j hodd (x, preA') (r_vec j) msg
        let nA : PrefixLT M ⟨k + 1, Nat.succ_lt_succ (Nat.lt_of_le_of_lt hk.2
            (Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_two hr) Nat.zero_lt_one))⟩ :=
          castPrefixLT (Fin.ext (congrArg (· + 1) hjk))
            (snocPrefix hjr preA' (oA.getD (Classical.arbitrary _)))
        let nB : PrefixLT M ⟨k + 1, Nat.succ_lt_succ (Nat.lt_of_le_of_lt hk.2
            (Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_two hr) Nat.zero_lt_one))⟩ :=
          castPrefixLT (Fin.ext (congrArg (· + 1) hjk)) (snocPrefix hjr preB' mB)
        (nA, nB, abA || oA.isNone, abB) := by
  unfold brStepSim; rfl

theorem brSimRun_one (c : BoundedRoundCtx hr hMr p f α I)
    (hk : 1 ≤ 1 ∧ 1 ≤ r) (m0 : M 0) (r_vec : brOmegaRound c) (x : X) (y : Y) :
    brSimRun c 1 hk m0 r_vec x y =
      let p0 : PrefixLT M ⟨1, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_succ 1) hr)⟩ := fun u =>
        cast (congrArg M (brStage_det_u0 u)) m0
      (p0, p0, false, false) := by
  rw [brSimRun]

theorem brSimRun_add_two (c : BoundedRoundCtx hr hMr p f α I)
    (k : ℕ) (hk : 1 ≤ k + 2 ∧ k + 2 ≤ r) (m0 : M 0) (r_vec : brOmegaRound c) (x : X) (y : Y) :
    brSimRun c (k + 2) hk m0 r_vec x y =
      let st := brSimRun c (k + 1) ⟨Nat.succ_le_succ (Nat.zero_le k), Nat.le_of_succ_le hk.2⟩
        m0 r_vec x y
      brStepSim c (k + 1) ⟨Nat.succ_le_succ (Nat.zero_le k), Nat.le_sub_of_add_le hk.2⟩
        r_vec x y st.1 st.2.1 st.2.2.1 st.2.2.2 := by
  rw [brSimRun]

theorem brTruePre_one (c : BoundedRoundCtx hr hMr p f α I)
    (hk : 1 ≤ 1 ∧ 1 ≤ r) (m0 : M 0) (r_vec : brOmegaRound c) (x : X) (y : Y) :
    brTruePre c 1 hk m0 r_vec x y = fun (u : { u : Fin (r + 1) // u.val < 1 }) =>
      cast (congrArg M (brStage_det_u0 u)) m0 := by
  rw [brTruePre]

theorem brTruePre_add_two (c : BoundedRoundCtx hr hMr p f α I)
    (k : ℕ) (hk : 1 ≤ k + 2 ∧ k + 2 ≤ r) (m0 : M 0) (r_vec : brOmegaRound c) (x : X) (y : Y) :
    brTruePre c (k + 2) hk m0 r_vec x y =
      let pre := brTruePre c (k + 1) ⟨Nat.succ_le_succ (Nat.zero_le k), Nat.le_of_succ_le hk.2⟩
        m0 r_vec x y
      let j : Fin (r - 1) :=
        ⟨k, Nat.lt_of_lt_of_le (Nat.lt_succ_self k) (Nat.le_sub_of_add_le hk.2)⟩
      let pre' : PrefixLT M ⟨j.val + 1, Nat.lt_succ_of_le (Nat.le_of_succ_le hk.2)⟩ :=
        castPrefixLT (Fin.ext rfl) pre
      let v := if hodd : (j.val + 1) % 2 = 1 then brOutAAj c j hodd (x, pre') (r_vec j)
               else brOutBBj c j hodd (y, pre') (r_vec j)
      castPrefixLT (Fin.ext rfl) (snocPrefix (Nat.lt_succ_of_le hk.2) pre' v) := by
  rw [brTruePre]

theorem brTrueM_eq (c : BoundedRoundCtx hr hMr p f α I)
    (x : X) (y : Y) (m0 : M 0) (r_vec : brOmegaRound c) (ω_b : c.Ω_b) :
    brTrueM c x y m0 r_vec ω_b =
      let pre_r := brTruePre c r ⟨Nat.le_trans (Nat.le_succ 1) hr, le_rfl⟩ m0 r_vec x y
      let spk_r : if brLastIsBob r then Y else X :=
        if h : brLastIsBob r then cast (brIf_pos h).symm y else cast (brIf_neg h).symm x
      liftPrefix pre_r (brOfB hMr (c.sampleMr (spk_r, pre_r) ω_b)) := rfl

theorem brProtoOutOpt_eq (c : BoundedRoundCtx hr hMr p f α I)
    (x : X) (y : Y) (ω : brOmegaMain c) :
    brProtoOutOpt c x y ω =
      let ⟨m0, r_vec, ω_b, ηSf, ηSt, ηR, h⟩ := ω
      let st := brSimRun c r ⟨Nat.le_trans (Nat.le_succ 1) hr, le_rfl⟩ m0 r_vec x y
      if st.2.2.1 || st.2.2.2 then none
      else if hlb : brLastIsBob r then
        let b : Bool := c.sampleMr ((cast (brIf_pos hlb).symm y), st.2.1) ω_b
        let hOpt := brHashOpt c h (if b then ηSt else ηSf)
          ((cast (brIf_pos hlb).symm x), liftPrefix st.1 (brOfB hMr b))
        brRecvCheck c h ηR ((cast (brIf_pos hlb).symm y), liftPrefix st.2.1 (brOfB hMr b)) hOpt
      else
        let b : Bool := c.sampleMr ((cast (brIf_neg hlb).symm x), st.1) ω_b
        let hOpt := brHashOpt c h (if b then ηSt else ηSf)
          ((cast (brIf_neg hlb).symm y), liftPrefix st.2.1 (brOfB hMr b))
        brRecvCheck c h ηR ((cast (brIf_neg hlb).symm x), liftPrefix st.1 (brOfB hMr b)) hOpt := rfl

theorem brStageProto_zero (c : BoundedRoundCtx hr hMr p f α I) (hd : 0 ≤ r - 2)
    (ω : brOmegaMain c) (b_rand : Bool)
    (preA : X → PrefixLT M ⟨r - 1 - 0, brStage_sub_lt_succ r 0⟩)
    (preB : Y → PrefixLT M ⟨r - 1 - 0, brStage_sub_lt_succ r 0⟩)
    (abA : X → Bool) (abB : Y → Bool) :
    brStageProto c 0 hd ω b_rand preA preB abA abB =
      let r_vec := ω.2.1
      let ω_b := ω.2.2.1
      let ηSf := ω.2.2.2.1
      let ηSt := ω.2.2.2.2.1
      let ηR := ω.2.2.2.2.2.1
      let h := ω.2.2.2.2.2.2
      let j : Fin (r - 1) := ⟨r - 2, brStage_r2_lt hr⟩
      let preA' : X → PrefixLT M ⟨j.val + 1, brStage_r2_add1_lt hr⟩ :=
        fun x => castPrefixLT (Fin.ext (brStage_r2_add1 hr).symm) (preA x)
      let preB' : Y → PrefixLT M ⟨j.val + 1, brStage_r2_add1_lt hr⟩ :=
        fun y => castPrefixLT (Fin.ext (brStage_r2_add1 hr).symm) (preB y)
      let Comb := Fin (Fintype.card (brMsgj c j)) × Fin (brH α I r + 1) ×
        Fin (brH α I r + 1) × Bool
      let eMsg := Fintype.equivFin (brMsgj c j)
      let eComb := Fintype.equivFin Comb
      have hComb : 0 < Fintype.card Comb := Fintype.card_pos_iff.mpr
        ⟨(⟨0, brMsg_pos c j⟩, ⟨0, Nat.zero_lt_succ _⟩, ⟨0, Nat.zero_lt_succ _⟩, false)⟩
      if hlb : brLastIsBob r then
        have hodd_j : (j.val + 1) % 2 = 1 := brLast_odd_pred hr hlb
        aliceSendFin hComb
          (fun x =>
            let msg := brSendAj c j hodd_j (x, preA' x) (r_vec j)
            let mA := brOutAAj c j hodd_j (x, preA' x) (r_vec j)
            let preA_r : PrefixLT M ⟨r, Nat.lt_succ_self r⟩ :=
              castPrefixLT (Fin.ext (brStage_r2_add2 hr))
                (snocPrefix (brStage_r2_add2_lt hr) (preA' x) mA)
            let hf := brHashOpt c h ηSf
              ((cast (brIf_pos hlb).symm x), liftPrefix preA_r (brOfB hMr false))
            let ht := brHashOpt c h ηSt
              ((cast (brIf_pos hlb).symm x), liftPrefix preA_r (brOfB hMr true))
            eComb (eMsg msg, brEncOptH hf, brEncOptH ht, abA x))
          (fun code =>
            let ⟨cMsg, cHf, cHt, abA_rec⟩ := eComb.symm code
            let msg := eMsg.symm cMsg
            bobSendFin (Nat.zero_lt_succ 2)
              (fun y =>
                match brOutBAj c j hodd_j (y, preB' y) (r_vec j) msg with
                | none => brEncOptB none
                | some mB =>
                  if abA_rec || abB y then brEncOptB none
                  else
                    let preB_r : PrefixLT M ⟨r, Nat.lt_succ_self r⟩ :=
                      castPrefixLT (Fin.ext (brStage_r2_add2 hr))
                        (snocPrefix (brStage_r2_add2_lt hr) (preB' y) mB)
                    let b : Bool := c.sampleMr ((cast (brIf_pos hlb).symm y), preB_r) ω_b
                    brEncOptB (brRecvCheck c h ηR
                      ((cast (brIf_pos hlb).symm y), liftPrefix preB_r (brOfB hMr b))
                      (brDecOptH (if b then cHt else cHf))))
              (fun cOut => Protocol.output ((brDecOptB cOut).getD b_rand)))
      else
        have hev_j : (j.val + 1) % 2 ≠ 1 := brLast_even_pred hr hlb
        bobSendFin hComb
          (fun y =>
            let msg := brSendBj c j hev_j (y, preB' y) (r_vec j)
            let mB := brOutBBj c j hev_j (y, preB' y) (r_vec j)
            let preB_r : PrefixLT M ⟨r, Nat.lt_succ_self r⟩ :=
              castPrefixLT (Fin.ext (brStage_r2_add2 hr))
                (snocPrefix (brStage_r2_add2_lt hr) (preB' y) mB)
            let hf := brHashOpt c h ηSf
              ((cast (brIf_neg hlb).symm y), liftPrefix preB_r (brOfB hMr false))
            let ht := brHashOpt c h ηSt
              ((cast (brIf_neg hlb).symm y), liftPrefix preB_r (brOfB hMr true))
            eComb (eMsg msg, brEncOptH hf, brEncOptH ht, abB y))
          (fun code =>
            let ⟨cMsg, cHf, cHt, abB_rec⟩ := eComb.symm code
            let msg := eMsg.symm cMsg
            aliceSendFin (Nat.zero_lt_succ 2)
              (fun x =>
                match brOutABj c j hev_j (x, preA' x) (r_vec j) msg with
                | none => brEncOptB none
                | some mA =>
                  if abA x || abB_rec then brEncOptB none
                  else
                    let preA_r : PrefixLT M ⟨r, Nat.lt_succ_self r⟩ :=
                      castPrefixLT (Fin.ext (brStage_r2_add2 hr))
                        (snocPrefix (brStage_r2_add2_lt hr) (preA' x) mA)
                    let b : Bool := c.sampleMr ((cast (brIf_neg hlb).symm x), preA_r) ω_b
                    brEncOptB (brRecvCheck c h ηR
                      ((cast (brIf_neg hlb).symm x), liftPrefix preA_r (brOfB hMr b))
                      (brDecOptH (if b then cHt else cHf))))
              (fun cOut => Protocol.output ((brDecOptB cOut).getD b_rand))) := by
  unfold brStageProto; rfl

theorem brStageProto_succ (c : BoundedRoundCtx hr hMr p f α I) (d : ℕ) (hd : d + 1 ≤ r - 2)
    (ω : brOmegaMain c) (b_rand : Bool)
    (preA : X → PrefixLT M ⟨r - 1 - (d + 1), brStage_sub_lt_succ r (d + 1)⟩)
    (preB : Y → PrefixLT M ⟨r - 1 - (d + 1), brStage_sub_lt_succ r (d + 1)⟩)
    (abA : X → Bool) (abB : Y → Bool) :
    brStageProto c (d + 1) hd ω b_rand preA preB abA abB =
      let r_vec := ω.2.1
      let j : Fin (r - 1) := ⟨r - 3 - d, brStage_sub_lt hd⟩
      let eMsg := Fintype.equivFin (brMsgj c j)
      let preA' : X → PrefixLT M ⟨j.val + 1, brStage_j_add_one_lt hd⟩ :=
        fun x => castPrefixLT (Fin.ext (brStage_j_add_one hr hd).symm) (preA x)
      let preB' : Y → PrefixLT M ⟨j.val + 1, brStage_j_add_one_lt hd⟩ :=
        fun y => castPrefixLT (Fin.ext (brStage_j_add_one hr hd).symm) (preB y)
      if hodd : (j.val + 1) % 2 = 1 then
        aliceSendFin (brMsg_pos c j)
          (fun x => eMsg (brSendAj c j hodd (x, preA' x) (r_vec j))) fun cMsg =>
            let msg := eMsg.symm cMsg
            brStageProto c d (Nat.le_of_succ_le hd) ω b_rand
              (fun x => castPrefixLT (Fin.ext (brStage_j_add_two hr hd))
                (snocPrefix (brStage_j_add_two_lt hr) (preA' x)
                  (brOutAAj c j hodd (x, preA' x) (r_vec j))))
              (fun y => castPrefixLT (Fin.ext (brStage_j_add_two hr hd))
                (snocPrefix (brStage_j_add_two_lt hr) (preB' y)
                  ((brOutBAj c j hodd (y, preB' y) (r_vec j) msg).getD (Classical.arbitrary _))))
              abA (fun y => abB y || (brOutBAj c j hodd (y, preB' y) (r_vec j) msg).isNone)
      else
        bobSendFin (brMsg_pos c j)
          (fun y => eMsg (brSendBj c j hodd (y, preB' y) (r_vec j))) fun cMsg =>
            let msg := eMsg.symm cMsg
            brStageProto c d (Nat.le_of_succ_le hd) ω b_rand
              (fun x => castPrefixLT (Fin.ext (brStage_j_add_two hr hd))
                (snocPrefix (brStage_j_add_two_lt hr) (preA' x)
                  ((brOutABj c j hodd (x, preA' x) (r_vec j) msg).getD (Classical.arbitrary _))))
              (fun y => castPrefixLT (Fin.ext (brStage_j_add_two hr hd))
                (snocPrefix (brStage_j_add_two_lt hr) (preB' y)
                  (brOutBBj c j hodd (y, preB' y) (r_vec j))))
              (fun x => abA x || (brOutABj c j hodd (x, preA' x) (r_vec j) msg).isNone) abB := by
  unfold brStageProto; rfl

theorem brDetProto_eq (c : BoundedRoundCtx hr hMr p f α I)
    (ω : brOmegaMain c) (b_rand : Bool) :
    brDetProto c ω b_rand =
      let p0 : PrefixLT M ⟨1, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_succ 1) hr)⟩ :=
        fun u => cast (congrArg M (brStage_det_u0 u)) ω.1
      let p0' : PrefixLT M ⟨r - 1 - (r - 2), brStage_sub_lt_succ r (r - 2)⟩ :=
        castPrefixLT (Fin.ext (brStage_det_one hr)) p0
      brStageProto c (r - 2) le_rfl ω b_rand (fun _ => p0') (fun _ => p0')
        (fun _ => false) (fun _ => false) := by
  unfold brDetProto; rfl

theorem brPi_eq (c : BoundedRoundCtx hr hMr p f α I) :
    brPi c =
      (pmfProd (brNuMain c) (PMF.uniformOfFintype Bool)).map fun z => brDetProto c z.1 z.2 := rfl

end CtxOps

end SimBoundedRoundDefs

end Papers.arxiv_2312_03076
