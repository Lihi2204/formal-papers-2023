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
public import Papers.arxiv_2312_03076.FirstDiff
public import Papers.arxiv_2312_03076.MarginalInfoBounds
public import Papers.arxiv_2312_03076.ProtocolMarginal
public import Papers.arxiv_2312_03076.SimBravermanDefs
public import Papers.arxiv_2312_03076.SimGeneralDefs
public import Papers.arxiv_2312_03076.SimReject
import Papers.arxiv_2312_03076.Consequences
import Papers.arxiv_2312_03076.SendFin
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# General Simulation Context, Protocol, and Bad-Event Bound (`sim-2.tex`)

Defines the simulation context `Sim2Ctx`, the deterministic simulation protocol `s2DetProto`
(running `RoundSimPkg` for `m_1`, `T_rep + 1` iterations of `first_diff_protocol_fintype` for
`m_2..m_C`, and hash/rejection verification), its depth bound `s2DetProto_depth`, and the
bad-event probability bound `s2Bad_le`.
-/

public section

namespace Papers.arxiv_2312_03076

open Cslib.Communication Cslib.Probability Cslib.Probability.PMF
open scoped ENNReal

section SimGeneralProto

universe u

/-! ### Context for `C ≥ 2` (`sim-2.tex:1-245`) -/

/-- Bundled parameters, round-1 simulation package, exact threshold couplings, first-difference
protocol, and rejection-sampling couplings for the `C ≥ 2` general simulation. -/
structure Sim2Ctx {X Y : Type u} [Fintype X] [Fintype Y]
    {C : ℕ} (hC : 2 ≤ C) {M : Fin (C + 1) → Type}
    [∀ j, Fintype (M j)] [∀ j, Nonempty (M j)]
    (hM : ∀ j : Fin (C + 1), 1 < j.val → M j = Bool)
    (p : PMF (X × Y × Transcript M)) (f : X → Y → Bool) (α I : ℝ) where
  hp : IsProtocolDist p
  hα : 0 < α
  hI : 1 ≤ I
  /-- Near-optimal rectangular distribution `q`. -/ q : PMF (X × Y × Transcript M)
  hq_rect : IsRectangularDist (margXY p) q
  hq_ub : marginalInfoDist I q p f ≤ ((α * I + 1 : ℝ) : EReal)
  /-- Alice-side density factor `g₁(x, m)`. -/ g₁ : X → Transcript M → ℝ
  /-- Bob-side density factor `g₂(y, m)`. -/ g₂ : Y → Transcript M → ℝ
  hg₁_nn : ∀ x m, 0 ≤ g₁ x m
  hg₂_nn : ∀ y m, 0 ≤ g₂ y m
  hfac : ∀ x y m, (x, y, m) ∈ q.support →
    0 < g₁ x m ∧ 0 < g₂ y m ∧ (q (x, y, m)).toReal / (p (x, y, m)).toReal = g₁ x m * g₂ y m
  hfac_supp : ∀ x y m, (x, y, m) ∈ p.support → 0 < g₁ x m → 0 < g₂ y m → (x, y, m) ∈ q.support
  /-- Bound `B` on the hash integer domain `[-B, B]`. -/ B : ℕ
  hB_g1 : ∀ (x : X) (_y : Y) (m : Transcript M), -(B : ℤ) ≤ Int.ceil (Real.logb 2 (g₁ x m)) ∧
    Int.ceil (Real.logb 2 (g₁ x m)) ≤ (B : ℤ)
  hB_cand : ∀ (_x : X) (y : Y) (m : Transcript M),
    ∀ z ∈ candZ (g₂ y m) (3 * (((α * I + 1) + 16 * I) / I)),
      -(B : ℤ) ≤ z ∧ z ≤ (B : ℤ)
  /-- Round-1 simulation package from `round_sim`. -/
  pkg1 : RoundSimPkg
    (fun (a : X × M 0) => condPMFX p ⟨1, by omega⟩ a.1
      (prefixLT (sim2TransOfBits hC hM a.2 (Classical.arbitrary _) (fun _ => false)) ⟨1, by omega⟩))
    (fun (b : Y × M 0) => condPMFY p ⟨1, by omega⟩ b.1
      (prefixLT (sim2TransOfBits hC hM b.2 (Classical.arbitrary _) (fun _ => false)) ⟨1, by omega⟩))
    (6 * ((α * I + 1) + 16 * I))
    (1 / ((2 : ℝ) ^ (12 * (((α * I + 1) + 16 * I) / I) + 18) *
      Real.sqrt ((C : ℝ) * ((α * I + 1) + 16 * I))))
  /-- Correlated sampling coin spaces for rounds `2..C`. -/ Ω_ρ : Fin (C - 1) → Type
  /-- Finiteness of `Ω_ρ i`. -/ instFΩρ : ∀ i, Fintype (Ω_ρ i)
  /-- Coin distributions on `Ω_ρ i`. -/ ν_ρ : ∀ i, PMF (Ω_ρ i)
  /-- Round-`i` correlated coin bit indicator. -/
  acc_ρ : ∀ i, (X ⊕ Y) × PrefixLT M ⟨i.val + 2, by omega⟩ → Ω_ρ i → Bool
  hacc_ρ : ∀ i u,
    (∑ ω : Ω_ρ i, if acc_ρ i u ω = true then (ν_ρ i ω).toReal else 0) = sim2ProbTrue hM p i u
  hacc_ρ_and : ∀ i u₁ u₂,
    (∑ ω : Ω_ρ i, if acc_ρ i u₁ ω = true ∧ acc_ρ i u₂ ω = true then (ν_ρ i ω).toReal else 0) =
      min (sim2ProbTrue hM p i u₁) (sim2ProbTrue hM p i u₂)
  /-- Randomness space for `firstDiff` sub-protocol. -/ Ω_τ : Type
  /-- Finiteness of `Ω_τ`. -/ instFΩτ : Fintype Ω_τ
  /-- Distribution on `Ω_τ`. -/ ν_τ : PMF Ω_τ
  /-- Deterministic `firstDiff` protocols indexed by `Ω_τ`. -/
  proto_τ : Ω_τ → Protocol (Fin (C - 1) → Bool) (Fin (C - 1) → Bool) (Option (Fin (C - 1)))
  hτ_depth : ∀ ω, ((proto_τ ω).depth : ℝ) ≤
    128 * (Real.logb 2 (((C - 1 : ℕ) : ℝ) + 2) +
      Real.logb 2 (1 / (1 / ((2 : ℝ) ^ (12 * (((α * I + 1) + 16 * I) / I) + 18) *
        Real.sqrt ((C : ℝ) * ((α * I + 1) + 16 * I))))) + 4)
  hτ_err : ∀ mA mB : Fin (C - 1) → Bool,
    (ν_τ.toOuterMeasure { ω | (proto_τ ω).run mA mB ≠ firstDiff mA mB }).toReal ≤
      1 / ((2 : ℝ) ^ (12 * (((α * I + 1) + 16 * I) / I) + 18) *
        Real.sqrt ((C : ℝ) * ((α * I + 1) + 16 * I)))
  /-- Alice's Step-4 rejection coin space. -/ Ω_ηA : Type
  /-- Finiteness of `Ω_ηA`. -/ instFΩηA : Fintype Ω_ηA
  /-- Distribution on `Ω_ηA`. -/ ν_ηA : PMF Ω_ηA
  /-- Alice's Step-4 acceptance indicator. -/ accηA : X × Transcript M → Ω_ηA → Bool
  haccηA_prob : ∀ u, (∑ ω : Ω_ηA, if accηA u ω = true then (ν_ηA ω).toReal else 0) =
    if 0 < g₁ u.1 u.2 then g₁ u.1 u.2 * (2 : ℝ) ^ (-(Int.ceil (Real.logb 2 (g₁ u.1 u.2)) : ℝ))
    else 0
  /-- Bob's Step-4 rejection coin space. -/ Ω_ηB : Type
  /-- Finiteness of `Ω_ηB`. -/ instFΩηB : Fintype Ω_ηB
  /-- Distribution on `Ω_ηB`. -/ ν_ηB : PMF Ω_ηB
  /-- Bob's Step-4 acceptance indicator. -/ accηB : (Y × Transcript M) × ℤ → Ω_ηB → Bool
  haccηB_prob : ∀ u, -(B : ℤ) ≤ u.2 → u.2 ≤ (B : ℤ) →
    (∑ ω : Ω_ηB, if accηB u ω = true then (ν_ηB ω).toReal else 0) =
      if 0 < g₂ u.1.1 u.1.2 then
        min 1 (g₂ u.1.1 u.1.2 * (2 : ℝ) ^ ((u.2 : ℝ) - 3 * (((α * I + 1) + 16 * I) / I)))
      else 0

/-- Target marginal-information upper bound `M = α * I + 1`. -/
@[expose] def Sim2Ctx.Mval {X Y : Type u} [Fintype X] [Fintype Y]
    {C : ℕ} {hC : 2 ≤ C} {M : Fin (C + 1) → Type} [∀ j, Fintype (M j)] [∀ j, Nonempty (M j)]
    {hM : ∀ j : Fin (C + 1), 1 < j.val → M j = Bool}
    {p : PMF (X × Y × Transcript M)} {f : X → Y → Bool} {α I : ℝ}
    (_c : Sim2Ctx hC hM p f α I) : ℝ := α * I + 1

/-- Effective marginal information `M_eff = Mval + 16 * I`. -/
@[expose] def Sim2Ctx.M_eff {X Y : Type u} [Fintype X] [Fintype Y]
    {C : ℕ} {hC : 2 ≤ C} {M : Fin (C + 1) → Type} [∀ j, Fintype (M j)] [∀ j, Nonempty (M j)]
    {hM : ∀ j : Fin (C + 1), 1 < j.val → M j = Bool}
    {p : PMF (X × Y × Transcript M)} {f : X → Y → Bool} {α I : ℝ}
    (c : Sim2Ctx hC hM p f α I) : ℝ := c.Mval + 16 * I

/-- Normalized ratio `t = (Mval + 16 * I) / I`. -/
@[expose] noncomputable def Sim2Ctx.t {X Y : Type u} [Fintype X] [Fintype Y]
    {C : ℕ} {hC : 2 ≤ C} {M : Fin (C + 1) → Type} [∀ j, Fintype (M j)] [∀ j, Nonempty (M j)]
    {hM : ∀ j : Fin (C + 1), 1 < j.val → M j = Bool}
    {p : PMF (X × Y × Transcript M)} {f : X → Y → Bool} {α I : ℝ}
    (c : Sim2Ctx hC hM p f α I) : ℝ := (c.Mval + 16 * I) / I

/-- Log-ratio window `K_ratio = 3 * t`. -/
@[expose] noncomputable def Sim2Ctx.K_ratio {X Y : Type u} [Fintype X] [Fintype Y]
    {C : ℕ} {hC : 2 ≤ C} {M : Fin (C + 1) → Type} [∀ j, Fintype (M j)] [∀ j, Nonempty (M j)]
    {hM : ∀ j : Fin (C + 1), 1 < j.val → M j = Bool}
    {p : PMF (X × Y × Transcript M)} {f : X → Y → Bool} {α I : ℝ}
    (c : Sim2Ctx hC hM p f α I) : ℝ := 3 * c.t

/-- Round-1 KL budget `L = 6 * (Mval + 16 * I)`. -/
@[expose] def Sim2Ctx.L {X Y : Type u} [Fintype X] [Fintype Y]
    {C : ℕ} {hC : 2 ≤ C} {M : Fin (C + 1) → Type} [∀ j, Fintype (M j)] [∀ j, Nonempty (M j)]
    {hM : ∀ j : Fin (C + 1), 1 < j.val → M j = Bool}
    {p : PMF (X × Y × Transcript M)} {f : X → Y → Bool} {α I : ℝ}
    (c : Sim2Ctx hC hM p f α I) : ℝ := 6 * (c.Mval + 16 * I)

/-- Per-subroutine error parameter `ε`. -/
@[expose] noncomputable def Sim2Ctx.ε {X Y : Type u} [Fintype X] [Fintype Y]
    {C : ℕ} {hC : 2 ≤ C} {M : Fin (C + 1) → Type} [∀ j, Fintype (M j)] [∀ j, Nonempty (M j)]
    {hM : ∀ j : Fin (C + 1), 1 < j.val → M j = Bool}
    {p : PMF (X × Y × Transcript M)} {f : X → Y → Bool} {α I : ℝ}
    (c : Sim2Ctx hC hM p f α I) : ℝ :=
  1 / ((2 : ℝ) ^ (12 * c.t + 18) * Real.sqrt ((C : ℝ) * c.M_eff))

/-- Maximum number of `firstDiff` correction steps `T_rep`. -/
@[expose] noncomputable def Sim2Ctx.T_rep {X Y : Type u} [Fintype X] [Fintype Y]
    {C : ℕ} {hC : 2 ≤ C} {M : Fin (C + 1) → Type} [∀ j, Fintype (M j)] [∀ j, Nonempty (M j)]
    {hM : ∀ j : Fin (C + 1), 1 < j.val → M j = Bool}
    {p : PMF (X × Y × Transcript M)} {f : X → Y → Bool} {α I : ℝ}
    (c : Sim2Ctx hC hM p f α I) : ℕ :=
  Nat.ceil ((2 : ℝ) ^ (7 * c.t) * Real.sqrt ((C : ℝ) * c.M_eff))

/-- Hash range size `H = ⌈1 / ε⌉ + 1`. -/
@[expose] noncomputable def Sim2Ctx.H {X Y : Type u} [Fintype X] [Fintype Y]
    {C : ℕ} {hC : 2 ≤ C} {M : Fin (C + 1) → Type} [∀ j, Fintype (M j)] [∀ j, Nonempty (M j)]
    {hM : ∀ j : Fin (C + 1), 1 < j.val → M j = Bool}
    {p : PMF (X × Y × Transcript M)} {f : X → Y → Bool} {α I : ℝ}
    (c : Sim2Ctx hC hM p f α I) : ℕ :=
  Nat.ceil (1 / c.ε) + 1

/-- Existence of a `Sim2Ctx` whenever `marginalInfo I p f ≤ α * I`. -/
theorem exists_sim2Ctx {X Y : Type u} [Fintype X] [Fintype Y]
    {C : ℕ} (hC : 2 ≤ C) {M : Fin (C + 1) → Type}
    [∀ j, Fintype (M j)] [∀ j, Nonempty (M j)]
    (hM : ∀ j : Fin (C + 1), 1 < j.val → M j = Bool)
    {p : PMF (X × Y × Transcript M)} (hp : IsProtocolDist p)
    {f : X → Y → Bool} {α I : ℝ} (hα : 0 < α) (hI : 1 ≤ I)
    (hM_inf : marginalInfo I p f ≤ ((α * I : ℝ) : EReal)) :
    Nonempty (Sim2Ctx hC hM p f α I) := by
  classical
  have hI_pos : 0 < I := by linarith
  let Mval : ℝ := α * I + 1
  let M_eff : ℝ := Mval + 16 * I
  let t : ℝ := M_eff / I
  let K_ratio : ℝ := 3 * t
  let L : ℝ := 6 * M_eff
  let ε : ℝ := 1 / ((2 : ℝ) ^ (12 * t + 18) * Real.sqrt ((C : ℝ) * M_eff))
  have ht_ge : 16 ≤ t := by dsimp [t, M_eff, Mval]; rw [le_div_iff₀ hI_pos]; nlinarith
  have hMeff_ge : 16 ≤ M_eff := by dsimp [M_eff, Mval]; nlinarith
  have hC_ge2 : (2 : ℝ) ≤ (C : ℝ) := by exact_mod_cast hC
  have hC_pos : 0 < C := by omega
  have hMeff_pos : 0 < M_eff := by linarith
  have hε0 : 0 < ε := by dsimp [ε]; positivity
  have hε1 : ε ≤ 1 / 2 := by
    dsimp [ε]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have h1 : (2 : ℝ) ≤ (2 : ℝ) ^ (12 * t + 18) :=
      calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
        _ ≤ (2 : ℝ) ^ (12 * t + 18) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have h2 : (1 : ℝ) ≤ Real.sqrt ((C : ℝ) * M_eff) := by
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt ((C : ℝ) * M_eff) := Real.sqrt_le_sqrt (by nlinarith)
    nlinarith
  have hlt : marginalInfo I p f < (Mval : EReal) :=
    lt_of_le_of_lt hM_inf (EReal.coe_lt_coe_iff.mpr (by dsimp [Mval]; linarith))
  obtain ⟨v, ⟨q, hq_rect, rfl⟩, hv_lt⟩ := sInf_lt_iff.mp hlt
  have hq_ub : marginalInfoDist I q p f ≤ (Mval : EReal) := hv_lt.le
  have hpt := marginalInfoDist_le_iff.mp hq_ub
  have hsupp : q.support ⊆ p.support := fun ⟨x, y, m⟩ h =>
    (pmf_toReal_pos_iff p _).mp (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm (hpt x y m h).1))
  obtain ⟨g₁, g₂, hg₁_nn, hg₂_nn, hfac, hfac_supp⟩ :=
    exists_g1_g2_factorization_strict hp hq_rect hsupp
  let fB : X × Y × Transcript M → ℕ := fun u =>
    Int.natAbs (Int.ceil (Real.logb 2 (g₁ u.1 u.2.2))) +
    Int.natAbs (Int.floor (-Real.logb 2 (g₂ u.2.1 u.2.2) - K_ratio)) +
    Int.natAbs (Int.ceil (-Real.logb 2 (g₂ u.2.1 u.2.2) + K_ratio))
  let B : ℕ := (Finset.univ.image fB).sup id
  have hB_g1 : ∀ x y m, -(B : ℤ) ≤ Int.ceil (Real.logb 2 (g₁ x m)) ∧
      Int.ceil (Real.logb 2 (g₁ x m)) ≤ (B : ℤ) := fun x y m => by
    have h2 := Finset.le_sup (f := id) (Finset.mem_image_of_mem fB (Finset.mem_univ (x, y, m)))
    have hle : Int.natAbs (Int.ceil (Real.logb 2 (g₁ x m))) ≤ B := by
      dsimp [B, fB] at h2 ⊢; omega
    omega
  have hB_cand : ∀ x y m, ∀ z ∈ candZ (g₂ y m) K_ratio, -(B : ℤ) ≤ z ∧ z ≤ (B : ℤ) :=
    fun x y m z hz => by
      rw [mem_candZ_iff] at hz
      have h2 := Finset.le_sup (f := id) (Finset.mem_image_of_mem fB (Finset.mem_univ (x, y, m)))
      have hb1 : Int.natAbs (Int.floor (-Real.logb 2 (g₂ y m) - K_ratio)) ≤ B := by
        dsimp [B, fB] at h2 ⊢; omega
      have hb2 : Int.natAbs (Int.ceil (-Real.logb 2 (g₂ y m) + K_ratio)) ≤ B := by
        dsimp [B, fB] at h2 ⊢; omega
      omega
  have hL_nn : 0 ≤ L := by dsimp [L]; linarith
  let pkg1 := mkRoundSimPkg
    (fun (a : X × M 0) => condPMFX p ⟨1, by omega⟩ a.1
      (prefixLT (sim2TransOfBits hC hM a.2 (Classical.arbitrary _) (fun _ => false)) ⟨1, by omega⟩))
    (fun (b : Y × M 0) => condPMFY p ⟨1, by omega⟩ b.1
      (prefixLT (sim2TransOfBits hC hM b.2 (Classical.arbitrary _) (fun _ => false)) ⟨1, by omega⟩))
    hL_nn hε0 hε1
  have hρ_ex : ∀ i : Fin (C - 1),
      ∃ (Ω : Type) (_ : Fintype Ω) (ν : PMF Ω)
        (acc : (X ⊕ Y) × PrefixLT M ⟨i.val + 2, by omega⟩ → Ω → Bool),
        (∀ u, (∑ ω : Ω, if acc u ω = true then (ν ω).toReal else 0) = sim2ProbTrue hM p i u) ∧
        (∀ u₁ u₂, (∑ ω : Ω, if acc u₁ ω = true ∧ acc u₂ ω = true then (ν ω).toReal else 0) =
          min (sim2ProbTrue hM p i u₁) (sim2ProbTrue hM p i u₂)) := fun i => by
    obtain ⟨Ω, instF, ν, acc, h1, h2⟩ :=
      exists_exact_threshold_pmf (sim2ProbTrue hM p i) (sim2ProbTrue_bounds hM p i)
    exact ⟨Ω, instF, ν, acc, h1, fun u₁ u₂ => exact_threshold_and_prob _ ν acc h1 h2 u₁ u₂⟩
  choose Ω_ρ instFΩρ ν_ρ acc_ρ hacc_ρ hacc_ρ_and using hρ_ex
  obtain ⟨Ω_τ, instFΩτ, ν_τ, proto_τ, hτ_depth, hτ_err⟩ :=
    first_diff_protocol_fintype (C - 1) hε0 hε1
  let tηA : X × Transcript M → ℝ := fun u =>
    if 0 < g₁ u.1 u.2 then g₁ u.1 u.2 * (2 : ℝ) ^ (-(Int.ceil (Real.logb 2 (g₁ u.1 u.2)) : ℝ))
    else 0
  have htηA : ∀ u, 0 ≤ tηA u ∧ tηA u ≤ 1 := fun ⟨x, m⟩ => by
    dsimp [tηA]; split_ifs with hv
    · refine ⟨by positivity, ?_⟩
      have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        (Int.le_ceil (Real.logb 2 (g₁ x m)))
      rw [Real.rpow_logb (by norm_num) (by norm_num) hv] at hpow
      rw [Real.rpow_neg (by norm_num),
        mul_inv_le_iff₀ (Real.rpow_pos_of_pos (by norm_num) _)]
      linarith
    · exact ⟨le_rfl, zero_le_one⟩
  obtain ⟨Ω_ηA, instFΩηA, ν_ηA, accηA, haccηA_prob, _⟩ := exists_exact_threshold_pmf tηA htηA
  let toIntB : Fin (2 * B + 1) → ℤ := fun k => (k.val : ℤ) - (B : ℤ)
  let fromIntB : ℤ → Fin (2 * B + 1) := fun z =>
    ⟨Int.toNat (min (max (z + (B : ℤ)) 0) (2 * (B : ℤ))), by omega⟩
  have htoFromB : ∀ z : ℤ, -(B : ℤ) ≤ z → z ≤ (B : ℤ) → toIntB (fromIntB z) = z := by
    intro z hz1 hz2; dsimp [toIntB, fromIntB]; omega
  let tηB : (Y × Transcript M) × ℤ → ℝ := fun u =>
    if 0 < g₂ u.1.1 u.1.2 then min 1 (g₂ u.1.1 u.1.2 * (2 : ℝ) ^ ((u.2 : ℝ) - K_ratio)) else 0
  have htηB : ∀ u : (Y × Transcript M) × Fin (2 * B + 1),
      0 ≤ tηB (u.1, toIntB u.2) ∧ tηB (u.1, toIntB u.2) ≤ 1 := fun ⟨⟨y, m⟩, k⟩ => by
    dsimp [tηB]; split_ifs with hv
    · exact ⟨le_min zero_le_one (by positivity), min_le_left _ _⟩
    · exact ⟨le_rfl, zero_le_one⟩
  obtain ⟨Ω_ηB, instFΩηB, ν_ηB, accηB_fin, haccηB_fin, _⟩ :=
    exists_exact_threshold_pmf
      (fun u : (Y × Transcript M) × Fin (2 * B + 1) => tηB (u.1, toIntB u.2)) htηB
  let accηB : (Y × Transcript M) × ℤ → Ω_ηB → Bool := fun u ω => accηB_fin (u.1, fromIntB u.2) ω
  have haccηB_prob : ∀ u, -(B : ℤ) ≤ u.2 → u.2 ≤ (B : ℤ) →
      (∑ ω : Ω_ηB, if accηB u ω = true then (ν_ηB ω).toReal else 0) = tηB u := fun u h1 h2 => by
    simpa [accηB, htoFromB u.2 h1 h2] using haccηB_fin (u.1, fromIntB u.2)
  exact ⟨{
    hp := hp, hα := hα, hI := hI, q := q, hq_rect := hq_rect, hq_ub := hq_ub,
    g₁ := g₁, g₂ := g₂, hg₁_nn := hg₁_nn, hg₂_nn := hg₂_nn, hfac := hfac, hfac_supp := hfac_supp,
    B := B, hB_g1 := hB_g1, hB_cand := hB_cand, pkg1 := pkg1,
    Ω_ρ := Ω_ρ, instFΩρ := instFΩρ, ν_ρ := ν_ρ, acc_ρ := acc_ρ,
    hacc_ρ := hacc_ρ, hacc_ρ_and := hacc_ρ_and,
    Ω_τ := Ω_τ, instFΩτ := instFΩτ, ν_τ := ν_τ, proto_τ := proto_τ,
    hτ_depth := hτ_depth, hτ_err := hτ_err,
    Ω_ηA := Ω_ηA, instFΩηA := instFΩηA, ν_ηA := ν_ηA, accηA := accηA, haccηA_prob := haccηA_prob,
    Ω_ηB := Ω_ηB, instFΩηB := instFΩηB, ν_ηB := ν_ηB, accηB := accηB, haccηB_prob := haccηB_prob
  }⟩

/-! ### Numeric assembly helpers for `SimGeneral` -/

/-- Communication depth bound for `SimGeneral` (`C ≥ 2`). -/
theorem sim2_depth_bound {C T_rep : ℕ} {α I M_eff t ε : ℝ} {H : ℕ} {d_psi d_tau d_fin : ℕ}
    (hC : 2 ≤ C) (hI : 1 ≤ I) (ht_ge : 16 ≤ t) (ht_le : t ≤ α + 17)
    (hMeff : M_eff = t * I)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hε_inv : 1 / ε ≤ (2 : ℝ) ^ (12 * t + 18) * Real.sqrt ((C : ℝ) * M_eff))
    (hH_le : (H : ℝ) ≤ 1 / ε + 2)
    (hT_le : (T_rep : ℝ) ≤ (2 : ℝ) ^ (7 * t) * Real.sqrt ((C : ℝ) * M_eff) + 1)
    (hd_psi : (d_psi : ℝ) ≤ 6 * M_eff + Real.logb 2 (1 / ε) +
      Real.logb 2 (Real.logb 2 (1 / ε) + 4) + 14)
    (hd_tau : (d_tau : ℝ) ≤ 128 * (Real.logb 2 ((C : ℝ) + 2) + Real.logb 2 (1 / ε) + 4))
    (hd_fin : (d_fin : ℝ) ≤ (d_psi : ℝ) + ((T_rep : ℝ) + 1) * (d_tau : ℝ) +
      Real.logb 2 ((H : ℝ) + 1) + 4) :
    (d_fin : ℝ) ≤ (2 : ℝ) ^ (9 * α + 175) *
      (I + Real.sqrt ((C : ℝ) * I) * Real.logb 2 ((C : ℝ) * I)) := by
  have hI_pos : 0 < I := by linarith
  have hC_ge2 : (2 : ℝ) ≤ (C : ℝ) := by exact_mod_cast hC
  have hCI_ge2 : (2 : ℝ) ≤ (C : ℝ) * I := by nlinarith
  have hlogCI : (1 : ℝ) ≤ Real.logb 2 ((C : ℝ) * I) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_one]; exact hCI_ge2
  have hMeff_ge : (16 : ℝ) ≤ M_eff := by rw [hMeff]; nlinarith
  have hMeff_le : M_eff ≤ (α + 17) * I := by rw [hMeff]; nlinarith
  have hsqrt_le : Real.sqrt ((C : ℝ) * M_eff) ≤ Real.sqrt (α + 17) * Real.sqrt ((C : ℝ) * I) := by
    rw [← Real.sqrt_mul (by linarith : (0 : ℝ) ≤ α + 17)]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hsqrt_CI_ge1 : (1 : ℝ) ≤ Real.sqrt ((C : ℝ) * I) := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt ((C : ℝ) * I) := Real.sqrt_le_sqrt (by linarith)
  have hsqrt_CM_ge1 : (1 : ℝ) ≤ Real.sqrt ((C : ℝ) * M_eff) := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt ((C : ℝ) * M_eff) := Real.sqrt_le_sqrt (by nlinarith)
  have hinv_ge2 : (2 : ℝ) ≤ 1 / ε := by
    rw [le_div_iff₀ hε0]; linarith
  have hlog_inv_nn : 0 ≤ Real.logb 2 (1 / ε) := Real.logb_nonneg (by norm_num) (by linarith)
  have hln2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    have h1 := mul_le_mul_of_nonneg_right
      (show (1 / 2 : ℝ) ≤ Real.exp (-1 / 2 : ℝ) by linarith [Real.add_one_le_exp (-1 / 2 : ℝ)])
      (Real.exp_pos (1 / 2 : ℝ)).le
    rw [← Real.exp_add, show (-1 / 2 : ℝ) + 1 / 2 = 0 by ring, Real.exp_zero] at h1; linarith
  have hlin_pow : ∀ u : ℝ, 0 ≤ u → u ≤ (2 : ℝ) ^ u := fun u hu => by
    rw [Real.rpow_def_of_pos (by norm_num)]
    have h1 : 1 + u / 4 ≤ Real.exp (Real.log 2 * u / 2) := by
      have : u / 4 ≤ Real.log 2 * u / 2 := by nlinarith
      linarith [Real.add_one_le_exp (Real.log 2 * u / 2)]
    have h2 : (1 + u / 4) * (1 + u / 4) ≤ Real.exp (Real.log 2 * u) := by
      have hsq := mul_le_mul h1 h1 (by positivity) (Real.exp_pos _).le
      rwa [← Real.exp_add, add_halves] at hsq
    have h3 : u ≤ (1 + u / 4) * (1 + u / 4) := by nlinarith [sq_nonneg (u / 4 - 1)]
    linarith
  have hlog_le_self : ∀ u : ℝ, 0 < u → Real.logb 2 u ≤ u := fun u hu => by
    by_cases h1 : u ≤ 1
    · exact (Real.logb_nonpos (by norm_num) hu.le h1).trans hu.le
    · exact (Real.logb_le_iff_le_rpow (by norm_num) hu).mpr (hlin_pow u hu.le)
  have hlog_inv_le : Real.logb 2 (1 / ε) ≤
      (12 * t + 18) + (1 / 2) * Real.logb 2 ((C : ℝ) * M_eff) := by
    have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by linarith only [hinv_ge2])
      hε_inv
    have hp1 : 0 < (2 : ℝ) ^ (12 * t + 18) := Real.rpow_pos_of_pos (by norm_num) _
    have hp2 : 0 < Real.sqrt ((C : ℝ) * M_eff) := by linarith only [hsqrt_CM_ge1]
    have hpCM : 0 < (C : ℝ) * M_eff := mul_pos (by linarith only [hC_ge2])
      (by linarith only [hMeff_ge])
    rw [Real.logb_mul hp1.ne' hp2.ne',
      Real.logb_rpow (by norm_num) (by norm_num),
      Real.sqrt_eq_rpow, Real.logb_rpow_eq_mul_logb_of_pos hpCM] at h1
    linarith only [h1]
  have hlog_CM : Real.logb 2 ((C : ℝ) * M_eff) ≤ Real.logb 2 ((C : ℝ) * I) + t := by
    have hpCI : 0 < (C : ℝ) * I := by linarith only [hCI_ge2]
    have hpt : 0 < t := by linarith only [ht_ge]
    rw [hMeff, show (C : ℝ) * (t * I) = ((C : ℝ) * I) * t by ring,
      Real.logb_mul hpCI.ne' hpt.ne']
    have hlt := hlog_le_self t hpt
    linarith only [hlt]
  have hlog_inv_simple : Real.logb 2 (1 / ε) ≤ (13 * t + 18) * Real.logb 2 ((C : ℝ) * I) := by
    have h1 : 2 * Real.logb 2 (1 / ε) ≤ (25 * t + 36) + Real.logb 2 ((C : ℝ) * I) := by
      linarith only [hlog_inv_le, hlog_CM]
    have h2 : (25 * t + 36) * 1 ≤ (25 * t + 36) * Real.logb 2 ((C : ℝ) * I) :=
      mul_le_mul_of_nonneg_left hlogCI (by linarith only [ht_ge])
    have h3 : Real.logb 2 ((C : ℝ) * I) ≤ t * Real.logb 2 ((C : ℝ) * I) := by
      have := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ t by linarith only [ht_ge])
        (show 0 ≤ Real.logb 2 ((C : ℝ) * I) by linarith only [hlogCI])
      linarith only [this]
    linarith only [h1, h2, h3]
  have hlog_C2 : Real.logb 2 ((C : ℝ) + 2) ≤ 2 * Real.logb 2 ((C : ℝ) * I) := by
    have hCI_pos : 0 < (C : ℝ) * I := by linarith only [hCI_ge2]
    have hC2_pos : 0 < (C : ℝ) + 2 := by linarith only [hC_ge2]
    have hle : (C : ℝ) + 2 ≤ ((C : ℝ) * I) * ((C : ℝ) * I) := by
      have h2C : (C : ℝ) + 2 ≤ 2 * (C : ℝ) := by linarith only [hC_ge2]
      have hCI : (C : ℝ) ≤ (C : ℝ) * I := by
        simpa using mul_le_mul_of_nonneg_left hI (by linarith only [hC_ge2])
      have hmul := mul_le_mul hCI_ge2 hCI (by linarith only [hC_ge2]) hCI_pos.le
      linarith only [h2C, hmul]
    have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hC2_pos hle
    rw [Real.logb_mul hCI_pos.ne' hCI_pos.ne'] at h1
    linarith only [h1]
  have hd_tau_le : (d_tau : ℝ) ≤ 128 * (13 * t + 24) * Real.logb 2 ((C : ℝ) * I) := by
    have h4 : (4 : ℝ) ≤ 4 * Real.logb 2 ((C : ℝ) * I) := by linarith only [hlogCI]
    linarith only [hd_tau, hlog_C2, hlog_inv_simple, h4]
  have hH_log : Real.logb 2 ((H : ℝ) + 1) ≤ Real.logb 2 (1 / ε) + 2 := by
    have hH1_pos : 0 < (H : ℝ) + 1 := by positivity
    have hinv_pos : 0 < 1 / ε := by linarith only [hinv_ge2]
    have hle : (H : ℝ) + 1 ≤ 4 * (1 / ε) := by linarith only [hH_le, hinv_ge2]
    have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hH1_pos hle
    rw [Real.logb_mul (by norm_num) hinv_pos.ne',
      show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
      Real.logb_rpow (by norm_num) (by norm_num)] at h1
    linarith only [h1]
  have hlog_log : Real.logb 2 (Real.logb 2 (1 / ε) + 4) ≤ Real.logb 2 (1 / ε) + 4 :=
    hlog_le_self _ (by linarith only [hlog_inv_nn])
  have hd_psi_le : (d_psi : ℝ) ≤
      6 * (α + 17) * I + 2 * (13 * t + 18) * Real.logb 2 ((C : ℝ) * I) + 18 := by
    linarith only [hd_psi, hMeff_le, hlog_log, hlog_inv_simple]
  have hT1_le : (T_rep : ℝ) + 1 ≤
      3 * (2 : ℝ) ^ (7 * t) * Real.sqrt (α + 17) * Real.sqrt ((C : ℝ) * I) := by
    have h2_ge : (1 : ℝ) ≤ (2 : ℝ) ^ (7 * t) :=
      Real.one_le_rpow (by norm_num) (by linarith only [ht_ge])
    have hsq_ge : (1 : ℝ) ≤ Real.sqrt (α + 17) := by
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (α + 17) := Real.sqrt_le_sqrt (by linarith only [ht_ge, ht_le])
    have hprod_ge : (1 : ℝ) ≤ (2 : ℝ) ^ (7 * t) * Real.sqrt (α + 17) * Real.sqrt ((C : ℝ) * I) := by
      have h12 : (1 : ℝ) ≤ (2 : ℝ) ^ (7 * t) * Real.sqrt (α + 17) := by
        simpa using mul_le_mul h2_ge hsq_ge zero_le_one (by linarith only [h2_ge])
      simpa using mul_le_mul h12 hsqrt_CI_ge1 zero_le_one (by linarith only [h12])
    have hmul : (2 : ℝ) ^ (7 * t) * Real.sqrt ((C : ℝ) * M_eff) ≤
        (2 : ℝ) ^ (7 * t) * (Real.sqrt (α + 17) * Real.sqrt ((C : ℝ) * I)) :=
      mul_le_mul_of_nonneg_left hsqrt_le (by linarith only [h2_ge])
    linarith only [hT_le, hprod_ge, hmul]
  have hstep_main : (d_fin : ℝ) ≤
      (6 * (α + 17)) * I +
      (384 * (13 * t + 24) * Real.sqrt (α + 17) * (2 : ℝ) ^ (7 * t) + 3 * (13 * t + 18) + 24) *
        (Real.sqrt ((C : ℝ) * I) * Real.logb 2 ((C : ℝ) * I)) := by
    have hSL_ge : (1 : ℝ) ≤ Real.sqrt ((C : ℝ) * I) * Real.logb 2 ((C : ℝ) * I) := by
      simpa using mul_le_mul hsqrt_CI_ge1 hlogCI zero_le_one (by linarith only [hsqrt_CI_ge1])
    have hL_le_SL : Real.logb 2 ((C : ℝ) * I) ≤
        Real.sqrt ((C : ℝ) * I) * Real.logb 2 ((C : ℝ) * I) := by
      have h := mul_le_mul_of_nonneg_right hsqrt_CI_ge1
        (show 0 ≤ Real.logb 2 ((C : ℝ) * I) by linarith only [hlogCI])
      linarith only [h]
    have hTtau : ((T_rep : ℝ) + 1) * (d_tau : ℝ) ≤
        (384 * (13 * t + 24) * Real.sqrt (α + 17) * (2 : ℝ) ^ (7 * t)) *
          (Real.sqrt ((C : ℝ) * I) * Real.logb 2 ((C : ℝ) * I)) := by
      have hd_nn : 0 ≤ (d_tau : ℝ) := Nat.cast_nonneg _
      have h3_nn : 0 ≤ 3 * (2 : ℝ) ^ (7 * t) * Real.sqrt (α + 17) * Real.sqrt ((C : ℝ) * I) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (by norm_num) _))
          (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
      have h1 := mul_le_mul hT1_le hd_tau_le hd_nn h3_nn
      linarith only [h1]
    have hrest : (3 * (13 * t + 18)) * Real.logb 2 ((C : ℝ) * I) ≤
        (3 * (13 * t + 18)) * (Real.sqrt ((C : ℝ) * I) * Real.logb 2 ((C : ℝ) * I)) :=
      mul_le_mul_of_nonneg_left hL_le_SL (by linarith only [ht_ge])
    have h24 : (24 : ℝ) ≤ 24 * (Real.sqrt ((C : ℝ) * I) * Real.logb 2 ((C : ℝ) * I)) := by
      linarith only [hSL_ge]
    linarith only [hd_fin, hd_psi_le, hTtau, hH_log, hlog_inv_simple, hrest, h24]
  have ha17_ge : (16 : ℝ) ≤ α + 17 := by linarith only [ht_ge, ht_le]
  have hsqrt_a : Real.sqrt (α + 17) ≤ α + 17 := by
    calc Real.sqrt (α + 17) ≤ Real.sqrt ((α + 17) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith only [ha17_ge])
      _ = α + 17 := Real.sqrt_sq (by linarith only [ha17_ge])
  have hpoly_le : 384 * (13 * t + 24) * Real.sqrt (α + 17) * (2 : ℝ) ^ (7 * t) +
      3 * (13 * t + 18) + 24 ≤ (2 : ℝ) ^ (9 * α + 175) := by
    have hpow7 : (2 : ℝ) ^ (7 * t) ≤ (2 : ℝ) ^ (7 * α + 119) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [ht_le])
    have hpoly_a : 384 * (13 * (α + 17) + 24) * (α + 17) + 3 * (13 * (α + 17) + 18) + 24 ≤
        (2 : ℝ) ^ (14 : ℝ) * ((α + 17) ^ 2) := by
      have : (2 : ℝ) ^ (14 : ℝ) = 16384 := by norm_num
      rw [this]; nlinarith only [ha17_ge]
    have ha_pow : (α + 17) ^ 2 ≤ (2 : ℝ) ^ (2 * α + 34) := by
      have h1 := hlin_pow (α + 17) (by linarith only [ha17_ge])
      have hsq : (α + 17) ^ 2 ≤ ((2 : ℝ) ^ (α + 17)) ^ 2 :=
        pow_le_pow_left₀ (by linarith only [ha17_ge]) h1 2
      have hmul2 : ((2 : ℝ) ^ (α + 17)) ^ 2 = (2 : ℝ) ^ (2 * α + 34) := by
        rw [sq, ← Real.rpow_add (by norm_num)]; congr 1; ring
      rwa [hmul2] at hsq
    have hstep1 : 384 * (13 * t + 24) * Real.sqrt (α + 17) * (2 : ℝ) ^ (7 * t) +
        3 * (13 * t + 18) + 24 ≤
        (384 * (13 * (α + 17) + 24) * (α + 17) + 3 * (13 * (α + 17) + 18) + 24) *
          (2 : ℝ) ^ (7 * α + 119) := by
      have hcoef : 384 * (13 * t + 24) * Real.sqrt (α + 17) ≤
          384 * (13 * (α + 17) + 24) * (α + 17) := by
        have h1 : 384 * (13 * t + 24) ≤ 384 * (13 * (α + 17) + 24) := by linarith only [ht_le]
        exact mul_le_mul h1 hsqrt_a (Real.sqrt_nonneg _) (by linarith only [ha17_ge])
      have hmul1 : 384 * (13 * t + 24) * Real.sqrt (α + 17) * (2 : ℝ) ^ (7 * t) ≤
          (384 * (13 * (α + 17) + 24) * (α + 17)) * (2 : ℝ) ^ (7 * α + 119) :=
        mul_le_mul hcoef hpow7 (Real.rpow_nonneg (by norm_num) _)
          (by nlinarith only [ha17_ge])
      have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (7 * α + 119) :=
        Real.one_le_rpow (by norm_num) (by linarith only [ha17_ge])
      have htail : 3 * (13 * t + 18) + 24 ≤
          (3 * (13 * (α + 17) + 18) + 24) * (2 : ℝ) ^ (7 * α + 119) := by
        have ht1 : 3 * (13 * t + 18) + 24 ≤ 3 * (13 * (α + 17) + 18) + 24 := by
          linarith only [ht_le]
        have ht2 := mul_le_mul_of_nonneg_left h2
          (show 0 ≤ 3 * (13 * (α + 17) + 18) + 24 by linarith only [ha17_ge])
        linarith only [ht1, ht2]
      linarith only [hmul1, htail]
    have hstep2 : (384 * (13 * (α + 17) + 24) * (α + 17) + 3 * (13 * (α + 17) + 18) + 24) *
        (2 : ℝ) ^ (7 * α + 119) ≤
        ((2 : ℝ) ^ (14 : ℝ) * (2 : ℝ) ^ (2 * α + 34)) * (2 : ℝ) ^ (7 * α + 119) :=
      mul_le_mul_of_nonneg_right
        (hpoly_a.trans (mul_le_mul_of_nonneg_left ha_pow (by norm_num)))
        (Real.rpow_nonneg (by norm_num) _)
    have hstep3 : ((2 : ℝ) ^ (14 : ℝ) * (2 : ℝ) ^ (2 * α + 34)) * (2 : ℝ) ^ (7 * α + 119) =
        (2 : ℝ) ^ (9 * α + 167) := by
      rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]; congr 1; ring
    have hstep4 : (2 : ℝ) ^ (9 * α + 167) ≤ (2 : ℝ) ^ (9 * α + 175) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only)
    linarith only [hstep1, hstep2, hstep3, hstep4]
  have hI_coef : 6 * (α + 17) ≤ (2 : ℝ) ^ (9 * α + 175) := by
    have h1 := hlin_pow (α + 17) (by linarith only [ha17_ge])
    have h2 : (6 : ℝ) ≤ (2 : ℝ) ^ (3 : ℝ) := by norm_num
    have h2n : (0 : ℝ) ≤ (2 : ℝ) ^ (α + 17) := Real.rpow_nonneg (by norm_num) _
    have hm : 6 * (α + 17) ≤ (2 : ℝ) ^ (3 : ℝ) * (2 : ℝ) ^ (α + 17) :=
      mul_le_mul h2 h1 (by linarith only [ha17_ge]) (by norm_num)
    have h3 : (2 : ℝ) ^ (3 : ℝ) * (2 : ℝ) ^ (α + 17) = (2 : ℝ) ^ (α + 20) := by
      rw [← Real.rpow_add (by norm_num)]; congr 1; ring
    have h4 : (2 : ℝ) ^ (α + 20) ≤ (2 : ℝ) ^ (9 * α + 175) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [ha17_ge])
    linarith only [hm, h3, h4]
  have hSL_nn : 0 ≤ Real.sqrt ((C : ℝ) * I) * Real.logb 2 ((C : ℝ) * I) :=
    mul_nonneg (Real.sqrt_nonneg _) (by linarith only [hlogCI])
  have hpart1 := mul_le_mul_of_nonneg_right hI_coef hI_pos.le
  have hpart2 := mul_le_mul_of_nonneg_right hpoly_le hSL_nn
  linarith only [hstep_main, hpart1, hpart2]

/-! ### Helper instances, protocol, and bad-event bound on `Sim2Ctx` -/

section WithCtx

variable {X Y : Type u} [Fintype X] [Fintype Y]
  {C : ℕ} {hC : 2 ≤ C} {M : Fin (C + 1) → Type}
  [∀ j, Fintype (M j)] [∀ j, Nonempty (M j)]
  {hM : ∀ j : Fin (C + 1), 1 < j.val → M j = Bool}
  {p : PMF (X × Y × Transcript M)} {f : X → Y → Bool} {α I : ℝ}

/-- `Fintype` instance for `c.Ω_ρ i`. -/
local instance instFΩρ' (c : Sim2Ctx hC hM p f α I) (i : Fin (C - 1)) : Fintype (c.Ω_ρ i) :=
  c.instFΩρ i
/-- `Fintype` instance for `c.Ω_τ`. -/
local instance instFΩτ' (c : Sim2Ctx hC hM p f α I) : Fintype c.Ω_τ := c.instFΩτ
/-- `Fintype` instance for `c.Ω_ηA`. -/
local instance instFΩηA' (c : Sim2Ctx hC hM p f α I) : Fintype c.Ω_ηA := c.instFΩηA
/-- `Fintype` instance for `c.Ω_ηB`. -/
local instance instFΩηB' (c : Sim2Ctx hC hM p f α I) : Fintype c.Ω_ηB := c.instFΩηB
/-- `Fintype` instance for `c.pkg1.R`. -/
local instance instFR1' (c : Sim2Ctx hC hM p f α I) : Fintype c.pkg1.R := c.pkg1.instFR
/-- `Fintype` instance for `c.pkg1.Msg`. -/
local instance instFMsg1' (c : Sim2Ctx hC hM p f α I) : Fintype c.pkg1.Msg := c.pkg1.instFMsg

/-- Randomness space for `ρ_2..ρ_C`. -/
abbrev s2Rho (c : Sim2Ctx hC hM p f α I) := ∀ i : Fin (C - 1), c.Ω_ρ i

/-- Randomness space for `T_rep + 1` runs of `firstDiff`. -/
abbrev s2Tau (c : Sim2Ctx hC hM p f α I) := Fin (c.T_rep + 1) → c.Ω_τ

/-- Randomness space for the hash function `h`. -/
abbrev s2Hash (c : Sim2Ctx hC hM p f α I) := Fin (2 * c.B + 1) → Fin c.H

/-- Full shared-randomness space of the `sim-2.tex` protocol. -/
abbrev s2Omega (c : Sim2Ctx hC hM p f α I) :=
  M 0 × c.pkg1.R × s2Rho c × s2Tau c × c.Ω_ηA × c.Ω_ηB × s2Hash c

lemma s2H_pos (c : Sim2Ctx hC hM p f α I) : 0 < c.H := by dsimp [Sim2Ctx.H]; omega

lemma s2T_pos (c : Sim2Ctx hC hM p f α I) : 0 < c.t := by
  have hα := c.hα; have hI : 0 < I := by linarith [c.hI]
  dsimp [Sim2Ctx.t, Sim2Ctx.Mval]; positivity

lemma s2Kr_pos (c : Sim2Ctx hC hM p f α I) : 0 < c.K_ratio := by
  have := s2T_pos c; dsimp [Sim2Ctx.K_ratio]; linarith

lemma s2Eps_pos (c : Sim2Ctx hC hM p f α I) : 0 < c.ε := by
  have hC0 : (0 : ℝ) < (C : ℝ) := by exact_mod_cast (show 0 < C by omega)
  have hMe : 0 < c.M_eff := by dsimp [Sim2Ctx.M_eff, Sim2Ctx.Mval]; nlinarith [c.hα, c.hI]
  dsimp [Sim2Ctx.ε]; positivity

/-- Product distribution on `s2Rho c`. -/
@[expose] noncomputable def s2NuRho (c : Sim2Ctx hC hM p f α I) : PMF (s2Rho c) := PMF.pi c.ν_ρ

/-- Product distribution on `s2Tau c`. -/
@[expose] noncomputable def s2NuTau (c : Sim2Ctx hC hM p f α I) : PMF (s2Tau c) :=
  PMF.pi (fun _ => c.ν_τ)

/-- Uniform distribution on `s2Hash c`. -/
@[expose] noncomputable def s2NuHash (c : Sim2Ctx hC hM p f α I) : PMF (s2Hash c) :=
  @PMF.uniformOfFintype (s2Hash c) _ ⟨fun _ => ⟨0, s2H_pos c⟩⟩

/-- Full shared-randomness distribution `s2Nu c`. -/
@[expose] noncomputable def s2Nu (c : Sim2Ctx hC hM p f α I) : PMF (s2Omega c) :=
  pmfProd (margM0 p) (pmfProd c.pkg1.ρ (pmfProd (s2NuRho c)
    (pmfProd (s2NuTau c) (pmfProd c.ν_ηA (pmfProd c.ν_ηB (s2NuHash c))))))

/-- Alice's local sampling rule for rounds `2..C`. -/
@[expose] def s2RuleA (c : Sim2Ctx hC hM p f α I) (x : X) (ρ : s2Rho c) :
    (i : Fin (C - 1)) →
      PrefixLT M ⟨i.val + 2,
        Nat.lt_of_lt_of_eq (Nat.add_lt_add_right i.isLt 2)
          (congrArg Nat.succ (Nat.sub_add_cancel (Nat.le_of_succ_le hC)))⟩ → Bool :=
  fun i pre => c.acc_ρ i (Sum.inl x, pre) (ρ i)

/-- Bob's local sampling rule for rounds `2..C`. -/
@[expose] def s2RuleB (c : Sim2Ctx hC hM p f α I) (y : Y) (ρ : s2Rho c) :
    (i : Fin (C - 1)) →
      PrefixLT M ⟨i.val + 2,
        Nat.lt_of_lt_of_eq (Nat.add_lt_add_right i.isLt 2)
          (congrArg Nat.succ (Nat.sub_add_cancel (Nat.le_of_succ_le hC)))⟩ → Bool :=
  fun i pre => c.acc_ρ i (Sum.inr y, pre) (ρ i)

/-- Idealized true transcript sampled by `(m0, r1, ρ)`. -/
@[expose] def s2TrueM (c : Sim2Ctx hC hM p f α I) (x : X) (y : Y)
    (m0 : M 0) (r1 : c.pkg1.R) (ρ : s2Rho c) : Transcript M :=
  let m1 := c.pkg1.outA (x, m0) r1
  sim2TransOfBits hC hM m0 m1 (sim2Build hC hM m0 m1 (sim2TrueRule (s2RuleA c x ρ) (s2RuleB c y ρ)))

/-- Recursive Step-4 protocol: runs `k` iterations of `proto_τ` updating Alice's private `mA x`
and Bob's private `mB y`, then runs the final check `ωτ c.T_rep` and continues with `cont`. -/
noncomputable def s2LoopProto (c : Sim2Ctx hC hM p f α I) (m0 : M 0)
    (m1A : X → M ⟨1, by omega⟩) (m1B : Y → M ⟨1, by omega⟩)
    (ρ : s2Rho c) (ωτ : s2Tau c) :
    (k : ℕ) → k ≤ c.T_rep →
    (X → Fin (C - 1) → Bool) → (Y → Fin (C - 1) → Bool) →
    ((X → Fin (C - 1) → Bool) → (Y → Fin (C - 1) → Bool) → Option (Fin (C - 1)) →
      Protocol X Y Bool) →
    Protocol X Y Bool
  | 0, _, mA, mB, cont =>
    protocolBind (protocolComap mA mB (c.proto_τ (ωτ ⟨c.T_rep, by omega⟩))) fun o => cont mA mB o
  | k + 1, hk, mA, mB, cont =>
    let stepIdx : Fin (c.T_rep + 1) := ⟨c.T_rep - (k + 1), by omega⟩
    protocolBind (protocolComap mA mB (c.proto_τ (ωτ stepIdx))) fun o =>
      let mA' : X → Fin (C - 1) → Bool := fun x =>
        (sim2Step hC hM m0 (m1A x) (s2RuleA c x ρ) (fun _ _ => false) (mA x, fun _ => false) o).1
      let mB' : Y → Fin (C - 1) → Bool := fun y =>
        (sim2Step hC hM m0 (m1B y) (fun _ _ => false) (s2RuleB c y ρ) (fun _ => false, mB y) o).2
      s2LoopProto c m0 m1A m1B ρ ωτ k (by omega) mA' mB' cont

/-- Run value of `s2LoopProto`: evaluates `k` updates of `(mA x, mB y)` using `ωτ` and returns
`(mA_fin, mB_fin, finalCheck)`. -/
noncomputable def s2LoopEval (c : Sim2Ctx hC hM p f α I) (m0 : M 0) (m1A m1B : M ⟨1, by omega⟩)
    (ρ : s2Rho c) (ωτ : s2Tau c) (x : X) (y : Y) :
    (k : ℕ) → k ≤ c.T_rep → (Fin (C - 1) → Bool) → (Fin (C - 1) → Bool) →
    (Fin (C - 1) → Bool) × (Fin (C - 1) → Bool) × Option (Fin (C - 1))
  | 0, _, mA, mB => (mA, mB, (c.proto_τ (ωτ ⟨c.T_rep, by omega⟩)).run mA mB)
  | k + 1, hk, mA, mB =>
    let stepIdx : Fin (c.T_rep + 1) := ⟨c.T_rep - (k + 1), by omega⟩
    let o := (c.proto_τ (ωτ stepIdx)).run mA mB
    let mA' := (sim2Step hC hM m0 m1A (s2RuleA c x ρ) (fun _ _ => false) (mA, fun _ => false) o).1
    let mB' := (sim2Step hC hM m0 m1B (fun _ _ => false) (s2RuleB c y ρ) (fun _ => false, mB) o).2
    s2LoopEval c m0 m1A m1B ρ ωτ x y k (by omega) mA' mB'

lemma s2LoopProto_run (c : Sim2Ctx hC hM p f α I) (m0 : M 0)
    (m1A : X → M ⟨1, by omega⟩) (m1B : Y → M ⟨1, by omega⟩)
    (ρ : s2Rho c) (ωτ : s2Tau c) :
    ∀ (k : ℕ) (hk : k ≤ c.T_rep) (mA : X → Fin (C - 1) → Bool) (mB : Y → Fin (C - 1) → Bool)
      (cont : (X → Fin (C - 1) → Bool) → (Y → Fin (C - 1) → Bool) → Option (Fin (C - 1)) →
        Protocol X Y Bool)
      (x : X) (y : Y),
      (∀ mA₁ mA₂ mB₁ mB₂ o, mA₁ x = mA₂ x → mB₁ y = mB₂ y →
        (cont mA₁ mB₁ o).run x y = (cont mA₂ mB₂ o).run x y) →
      (s2LoopProto c m0 m1A m1B ρ ωτ k hk mA mB cont).run x y =
        let res := s2LoopEval c m0 (m1A x) (m1B y) ρ ωτ x y k hk (mA x) (mB y)
        (cont (fun _ => res.1) (fun _ => res.2.1) res.2.2).run x y := by
  intro k; induction k with
  | zero =>
    intro hk mA mB cont x y hcont
    dsimp only [s2LoopProto, s2LoopEval]
    rw [run_protocolBind, run_protocolComap]
    exact hcont _ _ _ _ _ rfl rfl
  | succ k ih =>
    intro hk mA mB cont x y hcont
    dsimp only [s2LoopProto, s2LoopEval]
    rw [run_protocolBind, run_protocolComap]
    exact ih (by omega) _ _ cont x y hcont

lemma s2LoopProto_depth (c : Sim2Ctx hC hM p f α I) (m0 : M 0)
    (m1A : X → M ⟨1, by omega⟩) (m1B : Y → M ⟨1, by omega⟩)
    (ρ : s2Rho c) (ωτ : s2Tau c) :
    ∀ (k : ℕ) (hk : k ≤ c.T_rep) (mA : X → Fin (C - 1) → Bool) (mB : Y → Fin (C - 1) → Bool)
      (cont : (X → Fin (C - 1) → Bool) → (Y → Fin (C - 1) → Bool) → Option (Fin (C - 1)) →
        Protocol X Y Bool)
      {d_tau d_cont : ℕ},
      (∀ ω, (c.proto_τ ω).depth ≤ d_tau) →
      (∀ mA' mB' o, (cont mA' mB' o).depth ≤ d_cont) →
      (s2LoopProto c m0 m1A m1B ρ ωτ k hk mA mB cont).depth ≤ (k + 1) * d_tau + d_cont := by
  intro k; induction k with
  | zero =>
    intro hk mA mB cont d_tau d_cont hτ hc
    dsimp only [s2LoopProto]
    refine (depth_protocolBind_le _ _ fun o => hc _ _ o).trans ?_
    rw [depth_protocolComap]
    have := hτ (ωτ ⟨c.T_rep, by omega⟩); omega
  | succ k ih =>
    intro hk mA mB cont d_tau d_cont hτ hc
    dsimp only [s2LoopProto]
    refine (depth_protocolBind_le _ _ fun o => ih (by omega) _ _ cont hτ hc).trans ?_
    rw [depth_protocolComap]
    have := hτ (ωτ ⟨c.T_rep - (k + 1), by omega⟩)
    calc
      (c.proto_τ _).depth + ((k + 1) * d_tau + d_cont) ≤ d_tau + ((k + 1) * d_tau + d_cont) := by
        omega
      _ = (k + 1 + 1) * d_tau + d_cont := by ring

/-- Forward state `(mA_s, mB_s)` right before step `s ≤ c.T_rep` of `s2LoopEval`. -/
noncomputable def s2LoopState (c : Sim2Ctx hC hM p f α I) (m0 : M 0) (m1 : M ⟨1, by omega⟩)
    (ρ : s2Rho c) (ωτ : s2Tau c) (x : X) (y : Y) :
    (s : ℕ) → s ≤ c.T_rep → (Fin (C - 1) → Bool) × (Fin (C - 1) → Bool)
  | 0, _ => (sim2Build hC hM m0 m1 (s2RuleA c x ρ), sim2Build hC hM m0 m1 (s2RuleB c y ρ))
  | s + 1, hs =>
    let st := s2LoopState c m0 m1 ρ ωτ x y s (by omega)
    let o := (c.proto_τ (ωτ ⟨s, by omega⟩)).run st.1 st.2
    sim2Step hC hM m0 m1 (s2RuleA c x ρ) (s2RuleB c y ρ) st o

lemma s2LoopState_indep (c : Sim2Ctx hC hM p f α I) (m0 : M 0) (m1 : M ⟨1, by omega⟩)
    (ρ : s2Rho c) (x : X) (y : Y) :
    ∀ (s : ℕ) (hs : s ≤ c.T_rep) (ωτ₁ ωτ₂ : s2Tau c),
      (∀ j : Fin (c.T_rep + 1), j.val < s → ωτ₁ j = ωτ₂ j) →
      s2LoopState c m0 m1 ρ ωτ₁ x y s hs = s2LoopState c m0 m1 ρ ωτ₂ x y s hs := by
  intro s; induction s with
  | zero => intro _ _ _ _; rfl
  | succ s ih =>
    intro hs ωτ₁ ωτ₂ hagree
    dsimp only [s2LoopState]
    rw [ih (by omega) ωτ₁ ωτ₂ (fun j hj => hagree j (by omega)),
      hagree ⟨s, by omega⟩ (Nat.lt_succ_self s)]

lemma s2LoopEval_eq_state (c : Sim2Ctx hC hM p f α I) (m0 : M 0) (m1 : M ⟨1, by omega⟩)
    (ρ : s2Rho c) (ωτ : s2Tau c) (x : X) (y : Y) :
    ∀ (k : ℕ) (hk : k ≤ c.T_rep),
      let st := s2LoopState c m0 m1 ρ ωτ x y (c.T_rep - k) (by omega)
      s2LoopEval c m0 m1 m1 ρ ωτ x y k hk st.1 st.2 =
        let fin := s2LoopState c m0 m1 ρ ωτ x y c.T_rep le_rfl
        (fin.1, fin.2, (c.proto_τ (ωτ ⟨c.T_rep, by omega⟩)).run fin.1 fin.2) := by
  intro k; induction k with
  | zero =>
    intro _
    rfl
  | succ k ih =>
    intro hk
    have hstep_eq : ∀ (a b : Fin (C - 1) → Bool) (o : Option (Fin (C - 1))),
        ((sim2Step hC hM m0 m1 (s2RuleA c x ρ) (fun _ _ => false) (a, fun _ => false) o).1,
         (sim2Step hC hM m0 m1 (fun _ _ => false) (s2RuleB c y ρ) (fun _ => false, b) o).2) =
        sim2Step hC hM m0 m1 (s2RuleA c x ρ) (s2RuleB c y ρ) (a, b) o := fun _ _ o => by
      cases o with
      | none => rfl
      | some j => dsimp [sim2Step_some]; split_ifs <;> rfl
    have hst_succ : s2LoopState c m0 m1 ρ ωτ x y (c.T_rep - k) (by omega) =
        let st := s2LoopState c m0 m1 ρ ωτ x y (c.T_rep - (k + 1)) (by omega)
        sim2Step hC hM m0 m1 (s2RuleA c x ρ) (s2RuleB c y ρ) st
          ((c.proto_τ (ωτ ⟨c.T_rep - (k + 1), by omega⟩)).run st.1 st.2) := by
      have haux : ∀ (a b : ℕ) (ha : a = b + 1) (h1 : a ≤ c.T_rep) (h2 : b ≤ c.T_rep),
          s2LoopState c m0 m1 ρ ωτ x y a h1 =
            let st := s2LoopState c m0 m1 ρ ωτ x y b h2
            sim2Step hC hM m0 m1 (s2RuleA c x ρ) (s2RuleB c y ρ) st
              ((c.proto_τ (ωτ ⟨b, by omega⟩)).run st.1 st.2) := by
        rintro _ b rfl _ _; rfl
      exact haux (c.T_rep - k) (c.T_rep - (k + 1)) (by omega) (by omega) (by omega)
    dsimp only [s2LoopEval]
    have hih := ih (by omega)
    rw [hst_succ] at hih
    dsimp only at hih ⊢
    let st := s2LoopState c m0 m1 ρ ωτ x y (c.T_rep - (k + 1)) (by omega)
    let o := (c.proto_τ (ωτ ⟨c.T_rep - (k + 1), by omega⟩)).run st.1 st.2
    have h1 := congrArg Prod.fst (hstep_eq st.1 st.2 o)
    have h2 := congrArg Prod.snd (hstep_eq st.1 st.2 o)
    dsimp only [st, o] at h1 h2
    rw [h1, h2, hih]

lemma s2LoopEval_fail_exists (c : Sim2Ctx hC hM p f α I) (m0 : M 0) (m1 : M ⟨1, by omega⟩)
    (ρ : s2Rho c) (ωτ : s2Tau c) (x : X) (y : Y) :
    let res := s2LoopEval c m0 m1 m1 ρ ωτ x y c.T_rep le_rfl
      (sim2Build hC hM m0 m1 (s2RuleA c x ρ)) (sim2Build hC hM m0 m1 (s2RuleB c y ρ))
    res.2.2 = none →
    ¬(res.1 = sim2Build hC hM m0 m1 (sim2TrueRule (s2RuleA c x ρ) (s2RuleB c y ρ)) ∧
      res.2.1 = sim2Build hC hM m0 m1 (sim2TrueRule (s2RuleA c x ρ) (s2RuleB c y ρ))) →
    ∃ s : Fin (c.T_rep + 1),
      let st := s2LoopState c m0 m1 ρ ωτ x y s.val (by omega)
      (c.proto_τ (ωτ s)).run st.1 st.2 ≠ firstDiff st.1 st.2 := by
  intro res hnone hnot
  by_contra hall; push Not at hall
  have hall' : ∀ s : Fin (c.T_rep + 1),
      (c.proto_τ (ωτ s)).run (s2LoopState c m0 m1 ρ ωτ x y s.val (by omega)).1
        (s2LoopState c m0 m1 ρ ωτ x y s.val (by omega)).2 =
      firstDiff (s2LoopState c m0 m1 ρ ωτ x y s.val (by omega)).1
        (s2LoopState c m0 m1 ρ ωτ x y s.val (by omega)).2 :=
    fun s => not_ne_iff.mp (hall s)
  have hinv_all : ∀ (s : ℕ) (hs : s ≤ c.T_rep),
      ∃ pos : ℕ, Sim2InvAt hC hM m0 m1 (s2RuleA c x ρ) (s2RuleB c y ρ) pos
        (s2LoopState c m0 m1 ρ ωτ x y s hs).1 (s2LoopState c m0 m1 ρ ωτ x y s hs).2 := by
    intro s; induction s with
    | zero =>
      intro _; refine ⟨0, fun i hi => by omega, fun i _ => ?_⟩
      exact ⟨sim2Build_eq_rule hC hM m0 m1 _ i, sim2Build_eq_rule hC hM m0 m1 _ i⟩
    | succ s ih =>
      intro hs
      obtain ⟨pos, hInv⟩ := ih (by omega)
      dsimp only [s2LoopState]
      rw [hall' ⟨s, by omega⟩]
      cases hf : firstDiff (s2LoopState c m0 m1 ρ ωτ x y s (by omega)).1
          (s2LoopState c m0 m1 ρ ωτ x y s (by omega)).2 with
      | none => exact ⟨pos, hInv⟩
      | some j => exact ⟨j.val + 1, (sim2_firstDiff_step hC hM m0 m1 _ _ hInv hf).2.2⟩
  obtain ⟨pos, hInv⟩ := hinv_all c.T_rep le_rfl
  have hres_eq : res =
      let fin := s2LoopState c m0 m1 ρ ωτ x y c.T_rep le_rfl
      (fin.1, fin.2, (c.proto_τ (ωτ ⟨c.T_rep, by omega⟩)).run fin.1 fin.2) := by
    have h0 := s2LoopEval_eq_state c m0 m1 ρ ωτ x y c.T_rep le_rfl
    simpa only [Nat.sub_self, s2LoopState] using h0
  rw [hres_eq] at hnone hnot
  dsimp only at hnone hnot
  rw [hall' ⟨c.T_rep, by omega⟩] at hnone
  have hEq : (s2LoopState c m0 m1 ρ ωτ x y c.T_rep le_rfl).1 =
      (s2LoopState c m0 m1 ρ ωτ x y c.T_rep le_rfl).2 :=
    (firstDiff_eq_none_iff _ _).mp hnone
  have h1 := funext fun i => sim2InvAt_eq_true hC hM m0 m1 (s2RuleA c x ρ) (s2RuleB c y ρ)
    hInv (C - 1) (fun j _ => congrFun hEq j) i i.isLt
  exact hnot ⟨h1, hEq.symm.trans h1⟩

/-- If every `firstDiff` step succeeds on the actual state `s2LoopState` and the total mistake
count is `≤ c.T_rep`, then `s2LoopEval` recovers the true transcript and returns `none`. -/
lemma s2LoopEval_ok_of_state (c : Sim2Ctx hC hM p f α I) (m0 : M 0) (m1 : M ⟨1, by omega⟩)
    (ρ : s2Rho c) (ωτ : s2Tau c) (x : X) (y : Y)
    (hgood : ∀ s : Fin (c.T_rep + 1),
      let st := s2LoopState c m0 m1 ρ ωτ x y s.val (by omega)
      (c.proto_τ (ωτ s)).run st.1 st.2 = firstDiff st.1 st.2)
    (hmis : (Finset.univ.filter fun i : Fin (C - 1) =>
      sim2Mistake hC hM m0 m1 (s2RuleA c x ρ) (s2RuleB c y ρ) i = true).card ≤ c.T_rep) :
    let res := s2LoopEval c m0 m1 m1 ρ ωτ x y c.T_rep le_rfl
      (sim2Build hC hM m0 m1 (s2RuleA c x ρ)) (sim2Build hC hM m0 m1 (s2RuleB c y ρ))
    res.1 = sim2Build hC hM m0 m1 (sim2TrueRule (s2RuleA c x ρ) (s2RuleB c y ρ)) ∧
    res.2.1 = sim2Build hC hM m0 m1 (sim2TrueRule (s2RuleA c x ρ) (s2RuleB c y ρ)) ∧
    res.2.2 = none := by
  let allM := Finset.univ.filter fun i : Fin (C - 1) =>
    sim2Mistake hC hM m0 m1 (s2RuleA c x ρ) (s2RuleB c y ρ) i = true
  have hinv : ∀ (s : ℕ) (hs : s ≤ c.T_rep),
      let st := s2LoopState c m0 m1 ρ ωτ x y s hs
      ∃ pos : ℕ, Sim2InvAt hC hM m0 m1 (s2RuleA c x ρ) (s2RuleB c y ρ) pos st.1 st.2 ∧
        (st.1 = st.2 ∨
          (Finset.univ.filter fun i : Fin (C - 1) =>
            pos ≤ i.val ∧ sim2Mistake hC hM m0 m1 (s2RuleA c x ρ) (s2RuleB c y ρ) i = true).card +
            s ≤ allM.card) := by
    intro s; induction s with
    | zero =>
      intro _
      refine ⟨0, ⟨fun i hi => by omega, fun i _ =>
        ⟨sim2Build_eq_rule hC hM m0 m1 _ i, sim2Build_eq_rule hC hM m0 m1 _ i⟩⟩, Or.inr ?_⟩
      simp [allM]
    | succ s ih =>
      intro hs
      obtain ⟨pos, hInv, hor⟩ := ih (by omega)
      dsimp only [s2LoopState]
      rw [hgood ⟨s, by omega⟩]
      cases hf : firstDiff (s2LoopState c m0 m1 ρ ωτ x y s (by omega)).1
          (s2LoopState c m0 m1 ρ ωτ x y s (by omega)).2 with
      | none =>
        have hEq := (firstDiff_eq_none_iff _ _).mp hf
        exact ⟨pos, hInv, Or.inl hEq⟩
      | some j =>
        obtain ⟨hpj, hmj, hInv'⟩ := sim2_firstDiff_step hC hM m0 m1 _ _ hInv hf
        have hne : (s2LoopState c m0 m1 ρ ωτ x y s (by omega)).1 ≠
            (s2LoopState c m0 m1 ρ ωτ x y s (by omega)).2 := fun hEq => by
          have hfn := (firstDiff_eq_none_iff _ _).mpr hEq
          rw [hfn] at hf; nomatch hf
        have hle := hor.resolve_left hne
        let S₁ := Finset.univ.filter fun i : Fin (C - 1) =>
          j.val + 1 ≤ i.val ∧ sim2Mistake hC hM m0 m1 (s2RuleA c x ρ) (s2RuleB c y ρ) i = true
        let S₂ := Finset.univ.filter fun i : Fin (C - 1) =>
          pos ≤ i.val ∧ sim2Mistake hC hM m0 m1 (s2RuleA c x ρ) (s2RuleB c y ρ) i = true
        have hss : S₁ ⊂ S₂ := by
          rw [Finset.ssubset_iff_of_subset (fun i hi => by
            simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
            exact ⟨by omega, hi.2⟩)]
          exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpj, hmj⟩, by
            simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and, not_and]; omega⟩
        have hlt := Finset.card_lt_card hss
        dsimp only [S₁, S₂] at hlt
        exact ⟨j.val + 1, hInv', Or.inr (by omega)⟩
  obtain ⟨pos, hInv, hor⟩ := hinv c.T_rep le_rfl
  have hres_eq : s2LoopEval c m0 m1 m1 ρ ωτ x y c.T_rep le_rfl
        (sim2Build hC hM m0 m1 (s2RuleA c x ρ)) (sim2Build hC hM m0 m1 (s2RuleB c y ρ)) =
      let fin := s2LoopState c m0 m1 ρ ωτ x y c.T_rep le_rfl
      (fin.1, fin.2, (c.proto_τ (ωτ ⟨c.T_rep, by omega⟩)).run fin.1 fin.2) := by
    have h0 := s2LoopEval_eq_state c m0 m1 ρ ωτ x y c.T_rep le_rfl
    simpa only [Nat.sub_self, s2LoopState] using h0
  dsimp only; rw [hres_eq]; dsimp only
  rw [hgood ⟨c.T_rep, by omega⟩]
  have hEq : (s2LoopState c m0 m1 ρ ωτ x y c.T_rep le_rfl).1 =
      (s2LoopState c m0 m1 ρ ωτ x y c.T_rep le_rfl).2 := by
    rcases hor with h | hle
    · exact h
    · cases hf : firstDiff (s2LoopState c m0 m1 ρ ωτ x y c.T_rep le_rfl).1
          (s2LoopState c m0 m1 ρ ωτ x y c.T_rep le_rfl).2 with
      | none => exact (firstDiff_eq_none_iff _ _).mp hf
      | some j =>
        exfalso
        obtain ⟨hpj, hmj, _⟩ := sim2_firstDiff_step hC hM m0 m1 _ _ hInv hf
        have hmem : j ∈ Finset.univ.filter fun i : Fin (C - 1) =>
            pos ≤ i.val ∧ sim2Mistake hC hM m0 m1 (s2RuleA c x ρ) (s2RuleB c y ρ) i = true :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpj, hmj⟩
        have hpos := Finset.card_pos.mpr ⟨j, hmem⟩
        dsimp only [allM] at hle; omega
  have h1 := funext fun i => sim2InvAt_eq_true hC hM m0 m1 (s2RuleA c x ρ) (s2RuleB c y ρ)
    hInv (C - 1) (fun j _ => congrFun hEq j) i i.isLt
  exact ⟨h1, hEq.symm.trans h1, (firstDiff_eq_none_iff _ _).mpr hEq⟩

/-- Verification-stage output option on candidate transcripts `(mA, mB)`. -/
noncomputable def s2VerifyOpt (c : Sim2Ctx hC hM p f α I) (x : X) (y : Y)
    (ηA : c.Ω_ηA) (ηB : c.Ω_ηB) (h : s2Hash c) (mA mB : Transcript M) : Option Bool :=
  if 0 < c.g₁ x mA ∧ c.accηA (x, mA) ηA = true then
    let hv := evalHash (s2H_pos c) h (Int.ceil (Real.logb 2 (c.g₁ x mA)))
    if 0 < c.g₂ y mB then
      let cands := (candZ (c.g₂ y mB) c.K_ratio).filter fun (z : ℤ) =>
        |(z : ℝ) + Real.logb 2 (c.g₂ y mB)| ≤ c.K_ratio ∧ evalHash (s2H_pos c) h z = hv
      if hcard : cands.card = 1 then
        let z0 := cands.min' (Finset.card_pos.mp (by omega))
        if c.accηB ((y, mB), z0) ηB = true then
          some (decide (condAdv c.q f mB < 0))
        else none
      else none
    else none
  else none

/-- Output option of the full `sim-2.tex` protocol. -/
noncomputable def s2OutOpt (c : Sim2Ctx hC hM p f α I) (x : X) (y : Y)
    (ω : s2Omega c) : Option Bool :=
  let m0 := ω.1
  let r1 := ω.2.1
  let ρ := ω.2.2.1
  let ωτ := ω.2.2.2.1
  let ηA := ω.2.2.2.2.1
  let ηB := ω.2.2.2.2.2.1
  let h := ω.2.2.2.2.2.2
  let m1A := c.pkg1.outA (x, m0) r1
  match c.pkg1.outB (y, m0) r1 (c.pkg1.sendA (x, m0) r1) with
  | none => none
  | some m1B =>
    let res := s2LoopEval c m0 m1A m1B ρ ωτ x y c.T_rep le_rfl
      (sim2Build hC hM m0 m1A (s2RuleA c x ρ)) (sim2Build hC hM m0 m1B (s2RuleB c y ρ))
    match res.2.2 with
    | some _ => none
    | none =>
      s2VerifyOpt c x y ηA ηB h
        (sim2TransOfBits hC hM m0 m1A res.1) (sim2TransOfBits hC hM m0 m1B res.2.1)

lemma s2Msg1_pos (c : Sim2Ctx hC hM p f α I) : 0 < Fintype.card c.pkg1.Msg := by
  obtain ⟨⟨x0, _, m⟩, _⟩ := p.support_nonempty
  obtain ⟨r0, _⟩ := c.pkg1.ρ.support_nonempty
  exact Fintype.card_pos_iff.mpr ⟨c.pkg1.sendA (x0, m 0) r0⟩

/-- Bob's verification code in `s2DetProto` (`2` = `true`, `1` = `false`, `0` = abort). -/
private noncomputable def s2BobAns (c : Sim2Ctx hC hM p f α I) (h : s2Hash c) (ηB : c.Ω_ηB)
    (hv : Fin c.H) (y : Y) (mB : Transcript M) : Fin 3 :=
  if 0 < c.g₂ y mB then
    let cands := (candZ (c.g₂ y mB) c.K_ratio).filter fun (z : ℤ) =>
      |(z : ℝ) + Real.logb 2 (c.g₂ y mB)| ≤ c.K_ratio ∧ evalHash (s2H_pos c) h z = hv
    if hcard : cands.card = 1 then
      let z0 := cands.min' (Finset.card_pos.mp (by omega))
      if c.accηB ((y, mB), z0) ηB = true then
        if condAdv c.q f mB < 0 then ⟨2, by omega⟩ else ⟨1, by omega⟩
      else ⟨0, by omega⟩
    else ⟨0, by omega⟩
  else ⟨0, by omega⟩

/-- Full deterministic protocol for `Sim2Ctx`. -/
noncomputable def s2DetProto (c : Sim2Ctx hC hM p f α I)
    (ω : s2Omega c) (b_rand : Bool) : Protocol X Y Bool :=
  let m0 := ω.1; let r1 := ω.2.1; let ρ := ω.2.2.1; let ωτ := ω.2.2.2.1
  let ηA := ω.2.2.2.2.1; let ηB := ω.2.2.2.2.2.1; let h := ω.2.2.2.2.2.2
  let eMsg := Fintype.equivFin c.pkg1.Msg
  aliceSendFin (s2Msg1_pos c) (fun x => eMsg (c.pkg1.sendA (x, m0) r1)) fun code =>
    let msg1 := eMsg.symm code
    bobSendFin (by norm_num : 0 < 2)
      (fun y => ⟨if (c.pkg1.outB (y, m0) r1 msg1).isSome then 1 else 0, by split_ifs <;> omega⟩)
      fun okCode =>
        if okCode.val = 0 then Protocol.output b_rand
        else
          let m1A : X → M ⟨1, by omega⟩ := fun x => c.pkg1.outA (x, m0) r1
          let m1B : Y → M ⟨1, by omega⟩ := fun y =>
            (c.pkg1.outB (y, m0) r1 msg1).getD (Classical.arbitrary _)
          s2LoopProto c m0 m1A m1B ρ ωτ c.T_rep le_rfl
            (fun x => sim2Build hC hM m0 (m1A x) (s2RuleA c x ρ))
            (fun y => sim2Build hC hM m0 (m1B y) (s2RuleB c y ρ))
            fun mA_f mB_f o =>
              match o with
              | some _ => Protocol.output b_rand
              | none =>
                aliceSendFin (by omega : 0 < c.H + 1)
                  (fun x =>
                    let mA := sim2TransOfBits hC hM m0 (m1A x) (mA_f x)
                    if 0 < c.g₁ x mA ∧ c.accηA (x, mA) ηA = true then
                      ⟨(evalHash (s2H_pos c) h (Int.ceil (Real.logb 2 (c.g₁ x mA)))).val + 1,
                        by omega⟩
                    else ⟨0, by omega⟩)
                  fun hCode =>
                    if h0 : hCode.val = 0 then Protocol.output b_rand
                    else
                      let hv : Fin c.H := ⟨hCode.val - 1, by omega⟩
                      bobSendFin (by norm_num : 0 < 3)
                        (fun y => s2BobAns c h ηB hv y (sim2TransOfBits hC hM m0 (m1B y) (mB_f y)))
                        fun ans =>
                          if ans.val = 2 then Protocol.output true
                          else if ans.val = 1 then Protocol.output false
                          else Protocol.output b_rand

lemma s2DetProto_run (c : Sim2Ctx hC hM p f α I) (ω : s2Omega c) (b_rand : Bool)
    (x : X) (y : Y) :
    (s2DetProto c ω b_rand).run x y = (s2OutOpt c x y ω).getD b_rand := by
  rcases ω with ⟨m0, r1, ρ, ωτ, ηA, ηB, h⟩
  dsimp only [s2DetProto, s2OutOpt]
  rw [run_aliceSendFin]; simp only [Equiv.symm_apply_apply]; rw [run_bobSendFin]
  dsimp only
  have hB1_or : c.pkg1.outB (y, m0) r1 (c.pkg1.sendA (x, m0) r1) = none ∨
      ∃ m1B, c.pkg1.outB (y, m0) r1 (c.pkg1.sendA (x, m0) r1) = some m1B := by
    cases c.pkg1.outB (y, m0) r1 (c.pkg1.sendA (x, m0) r1)
    · exact Or.inl rfl
    · exact Or.inr ⟨_, rfl⟩
  rcases hB1_or with hB1 | ⟨m1B, hB1⟩
  · simp [hB1]
  · simp only [hB1, Option.isSome_some, ↓reduceIte, one_ne_zero]
    rw [s2LoopProto_run]
    · dsimp only
      rw [hB1, Option.getD_some]
      set res := s2LoopEval c m0 (c.pkg1.outA (x, m0) r1) m1B ρ ωτ x y c.T_rep le_rfl
        (sim2Build hC hM m0 (c.pkg1.outA (x, m0) r1) (s2RuleA c x ρ))
        (sim2Build hC hM m0 m1B (s2RuleB c y ρ))
      cases res.2.2 with
      | some _ => simp
      | none =>
        dsimp only [s2VerifyOpt]; rw [run_aliceSendFin]
        by_cases hA : 0 < c.g₁ x (sim2TransOfBits hC hM m0 (c.pkg1.outA (x, m0) r1) res.1) ∧
            c.accηA (x, sim2TransOfBits hC hM m0 (c.pkg1.outA (x, m0) r1) res.1) ηA = true
        · simp only [hA, and_self, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
            ↓reduceDIte, Nat.add_sub_cancel, Fin.eta]
          rw [run_bobSendFin]
          rw [hB1, Option.getD_some]
          dsimp only [s2BobAns]
          by_cases hg2 : 0 < c.g₂ y (sim2TransOfBits hC hM m0 m1B res.2.1)
          · simp only [hg2, ↓reduceIte]
            by_cases hcard : ((candZ (c.g₂ y (sim2TransOfBits hC hM m0 m1B res.2.1))
                c.K_ratio).filter fun (z : ℤ) =>
                |(z : ℝ) + Real.logb 2 (c.g₂ y (sim2TransOfBits hC hM m0 m1B res.2.1))| ≤
                  c.K_ratio ∧
                evalHash (s2H_pos c) h z = evalHash (s2H_pos c) h
                  (Int.ceil (Real.logb 2 (c.g₁ x
                    (sim2TransOfBits hC hM m0 (c.pkg1.outA (x, m0) r1) res.1))))).card = 1
            · simp only [hcard, ↓reduceDIte]
              by_cases hηB : c.accηB ((y, sim2TransOfBits hC hM m0 m1B res.2.1),
                  ((candZ (c.g₂ y (sim2TransOfBits hC hM m0 m1B res.2.1))
                    c.K_ratio).filter fun (z : ℤ) =>
                    |(z : ℝ) + Real.logb 2 (c.g₂ y (sim2TransOfBits hC hM m0 m1B res.2.1))| ≤
                      c.K_ratio ∧
                    evalHash (s2H_pos c) h z = evalHash (s2H_pos c) h
                      (Int.ceil (Real.logb 2 (c.g₁ x
                        (sim2TransOfBits hC hM m0 (c.pkg1.outA (x, m0) r1) res.1))))).min'
                    (Finset.card_pos.mp (by omega))) ηB = true
              · simp only [hηB, ↓reduceIte]
                by_cases hadv : condAdv c.q f (sim2TransOfBits hC hM m0 m1B res.2.1) < 0 <;>
                  simp [hadv]
              · simp [hηB]
            · simp [hcard]
          · simp [hg2]
        · simp [hA]
    · intro mA₁ mA₂ mB₁ mB₂ o hmA hmB
      cases o with
      | some _ => rfl
      | none =>
        dsimp only; rw [run_aliceSendFin, run_aliceSendFin]
        simp only [hmA]
        by_cases hA' : 0 < c.g₁ x (sim2TransOfBits hC hM m0 (c.pkg1.outA (x, m0) r1) (mA₂ x)) ∧
            c.accηA (x, sim2TransOfBits hC hM m0 (c.pkg1.outA (x, m0) r1) (mA₂ x)) ηA = true
        · simp only [hA', and_self, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
            ↓reduceDIte]
          rw [run_bobSendFin, run_bobSendFin, hmB]
        · simp [hA']

private lemma nat_clog_two_le_logb_add_one {n : ℕ} (hn : 0 < n) :
    (Nat.clog 2 n : ℝ) ≤ Real.logb 2 (n : ℝ) + 1 := by
  by_cases h1 : n ≤ 1
  · have heq1 : n = 1 := by omega
    rw [heq1]; norm_num
  · have hgt1 : 1 < n := by omega
    have hgt : 0 < Nat.clog 2 n := Nat.clog_pos (by norm_num) hgt1
    have hlt : 2 ^ (Nat.clog 2 n - 1) < n := Nat.pow_pred_clog_lt_self 2 hgt1
    have hlt' : (2 : ℝ) ^ ((Nat.clog 2 n - 1 : ℕ) : ℝ) < (n : ℝ) := by
      rw [Real.rpow_natCast]; exact_mod_cast hlt
    have hlog := (Real.lt_logb_iff_rpow_lt (by norm_num) (by exact_mod_cast hn)).mpr hlt'
    have hcast : (Nat.clog 2 n : ℝ) = ((Nat.clog 2 n - 1 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (Nat.sub_add_cancel hgt).symm
    linarith

lemma s2DetProto_depth (c : Sim2Ctx hC hM p f α I) (ω : s2Omega c) (b_rand : Bool) :
    ((s2DetProto c ω b_rand).depth : ℝ) ≤
      (2 : ℝ) ^ (9 * α + 175) * (I + Real.sqrt ((C : ℝ) * I) * Real.logb 2 ((C : ℝ) * I)) := by
  have hI_pos : 0 < I := by linarith [c.hI]
  have ht_ge : 16 ≤ c.t := by
    dsimp [Sim2Ctx.t, Sim2Ctx.Mval]; rw [le_div_iff₀ hI_pos]; nlinarith [c.hα, c.hI]
  have ht_le : c.t ≤ α + 17 := by
    dsimp [Sim2Ctx.t, Sim2Ctx.Mval]; rw [div_le_iff₀ hI_pos]; nlinarith [c.hα, c.hI]
  have hMeff_eq : c.M_eff = c.t * I := by dsimp [Sim2Ctx.t, Sim2Ctx.M_eff]; field_simp
  have hC_ge2 : (2 : ℝ) ≤ (C : ℝ) := by exact_mod_cast hC
  have hC_pos : (0 : ℝ) < (C : ℝ) := by linarith
  have hMeff_ge : (16 : ℝ) ≤ c.M_eff := by
    dsimp [Sim2Ctx.M_eff, Sim2Ctx.Mval]; nlinarith [c.hα, c.hI]
  have hMeff_pos : (0 : ℝ) < c.M_eff := by linarith
  have hε0 : 0 < c.ε := s2Eps_pos c
  have hε1 : c.ε ≤ 1 / 2 := by
    dsimp [Sim2Ctx.ε]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have h1 : (2 : ℝ) ≤ (2 : ℝ) ^ (12 * c.t + 18) :=
      (Real.rpow_one 2).symm.trans_le
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
    have h2 : (1 : ℝ) ≤ Real.sqrt ((C : ℝ) * c.M_eff) := by
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt ((C : ℝ) * c.M_eff) := Real.sqrt_le_sqrt (by nlinarith)
    nlinarith
  have hε_inv : 1 / c.ε = (2 : ℝ) ^ (12 * c.t + 18) * Real.sqrt ((C : ℝ) * c.M_eff) := by
    dsimp [Sim2Ctx.ε]; rw [one_div_one_div]
  let d_psi : ℕ := Nat.clog 2 (Fintype.card c.pkg1.Msg)
  let d_tau : ℕ := Nat.floor (128 * (Real.logb 2 ((C : ℝ) + 2) + Real.logb 2 (1 / c.ε) + 4))
  have hd_le : (s2DetProto c ω b_rand).depth ≤
      d_psi + 1 + ((c.T_rep + 1) * d_tau + (Nat.clog 2 (c.H + 1) + 2)) := by
    dsimp only [s2DetProto]
    refine (depth_aliceSendFin_le _ _ _
      (d := 1 + ((c.T_rep + 1) * d_tau + (Nat.clog 2 (c.H + 1) + 2))) fun _ => ?_).trans
      (by dsimp only [d_psi]; omega)
    refine (depth_bobSendFin_le _ _ _
      (d := (c.T_rep + 1) * d_tau + (Nat.clog 2 (c.H + 1) + 2)) fun okCode => ?_).trans
      (by have : Nat.clog 2 2 = 1 := by decide
          omega)
    split_ifs
    · simp [Protocol.depth_output]
    · refine s2LoopProto_depth c _ _ _ _ _ c.T_rep le_rfl _ _ _ (fun ω' => ?_) (fun _ _ o => ?_)
      · refine Nat.le_floor ((c.hτ_depth ω').trans ?_)
        have hC1 : (((C - 1 : ℕ) : ℝ) + 2) ≤ (C : ℝ) + 2 := by
          have : ((C - 1 : ℕ) : ℝ) ≤ (C : ℝ) := by exact_mod_cast Nat.sub_le C 1
          linarith
        have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hC1
        dsimp only [Sim2Ctx.ε, Sim2Ctx.t, Sim2Ctx.M_eff, Sim2Ctx.Mval]; linarith
      · cases o with
        | some _ => simp [Protocol.depth_output]
        | none =>
          refine (depth_aliceSendFin_le _ _ _ (d := 2) fun hCode => ?_).trans (by omega)
          split_ifs
          · simp [Protocol.depth_output]
          · refine (depth_bobSendFin_le _ _ _ (d := 0) fun ans => ?_).trans (by
              have : Nat.clog 2 3 = 2 := by decide
              omega)
            split_ifs <;> simp [Protocol.depth_output]
  have hd_psi_le : (d_psi : ℝ) ≤
      6 * c.M_eff + Real.logb 2 (1 / c.ε) + Real.logb 2 (Real.logb 2 (1 / c.ε) + 4) + 14 := by
    have hcl := nat_clog_two_le_logb_add_one (s2Msg1_pos c)
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (by exact_mod_cast s2Msg1_pos c) c.pkg1.hcard
    rw [Real.logb_rpow (by norm_num) (by norm_num)] at hlog
    dsimp only [d_psi, Sim2Ctx.ε, Sim2Ctx.t, Sim2Ctx.M_eff, Sim2Ctx.Mval] at hcl hlog ⊢; linarith
  have hd_tau_le : (d_tau : ℝ) ≤
      128 * (Real.logb 2 ((C : ℝ) + 2) + Real.logb 2 (1 / c.ε) + 4) :=
    Nat.floor_le (by
      have h1 : 0 ≤ Real.logb 2 ((C : ℝ) + 2) := Real.logb_nonneg (by norm_num) (by linarith)
      have h2 : 0 ≤ Real.logb 2 (1 / c.ε) :=
        Real.logb_nonneg (by norm_num) (by rw [le_div_iff₀ hε0]; linarith)
      linarith)
  have hH_le : (c.H : ℝ) ≤ 1 / c.ε + 2 := by
    dsimp [Sim2Ctx.H]; push_cast
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 1 / c.ε by positivity)
    linarith
  have hT_le : (c.T_rep : ℝ) ≤ (2 : ℝ) ^ (7 * c.t) * Real.sqrt ((C : ℝ) * c.M_eff) + 1 := by
    dsimp [Sim2Ctx.T_rep]
    exact (Nat.ceil_lt_add_one (by positivity)).le
  have hclogH : (Nat.clog 2 (c.H + 1) : ℝ) ≤ Real.logb 2 ((c.H : ℝ) + 1) + 1 := by
    have := nat_clog_two_le_logb_add_one (show 0 < c.H + 1 by omega)
    push_cast at this; exact this
  have hd_fin : ((s2DetProto c ω b_rand).depth : ℝ) ≤
      (d_psi : ℝ) + ((c.T_rep : ℝ) + 1) * (d_tau : ℝ) + Real.logb 2 ((c.H : ℝ) + 1) + 4 := by
    have hcast : ((s2DetProto c ω b_rand).depth : ℝ) ≤
        ((d_psi + 1 + ((c.T_rep + 1) * d_tau + (Nat.clog 2 (c.H + 1) + 2)) : ℕ) : ℝ) := by
      exact_mod_cast hd_le
    push_cast at hcast; linarith
  exact sim2_depth_bound hC c.hI ht_ge ht_le hMeff_eq hε0 hε1 (le_of_eq hε_inv) hH_le hT_le
    hd_psi_le hd_tau_le hd_fin

/-! ### Events, randomness factorization, and bad-event bound -/

/-- Event `G`: the protocol reaches a non-aborting output. -/
@[expose] def s2G (c : Sim2Ctx hC hM p f α I) (x : X) (y : Y) (ω : s2Omega c) : Prop :=
  (s2OutOpt c x y ω).isSome = true

/-- Event `E`: round-1 matches and the `firstDiff` loop recovers the exact true transcript. -/
@[expose] def s2E (c : Sim2Ctx hC hM p f α I) (x : X) (y : Y) (ω : s2Omega c) : Prop :=
  let m0 := ω.1; let r1 := ω.2.1; let ρ := ω.2.2.1; let ωτ := ω.2.2.2.1
  let m1 := c.pkg1.outA (x, m0) r1
  c.pkg1.outB (y, m0) r1 (c.pkg1.sendA (x, m0) r1) = some m1 ∧
    let res := s2LoopEval c m0 m1 m1 ρ ωτ x y c.T_rep le_rfl
      (sim2Build hC hM m0 m1 (s2RuleA c x ρ)) (sim2Build hC hM m0 m1 (s2RuleB c y ρ))
    res.1 = sim2Build hC hM m0 m1 (sim2TrueRule (s2RuleA c x ρ) (s2RuleB c y ρ)) ∧
    res.2.1 = sim2Build hC hM m0 m1 (sim2TrueRule (s2RuleA c x ρ) (s2RuleB c y ρ)) ∧
    res.2.2 = none

/-- Event `Q`: both rejection-sampling thresholds succeed for `s2TrueM`. -/
@[expose] def s2Q (c : Sim2Ctx hC hM p f α I) (x : X) (y : Y) (ω : s2Omega c) : Prop :=
  let m := s2TrueM c x y ω.1 ω.2.1 ω.2.2.1
  0 < c.g₁ x m ∧ 0 < c.g₂ y m ∧
    c.accηA (x, m) ω.2.2.2.2.1 = true ∧
    c.accηB ((y, m), Int.ceil (Real.logb 2 (c.g₁ x m))) ω.2.2.2.2.2.1 = true

/-- Event `Z`: no hash collision among `candZ (g₂ y m) K_ratio`. -/
@[expose] def s2Z (c : Sim2Ctx hC hM p f α I) (x : X) (y : Y) (ω : s2Omega c) : Prop :=
  let m := s2TrueM c x y ω.1 ω.2.1 ω.2.2.1
  ∀ z ∈ candZ (c.g₂ y m) c.K_ratio, z ≠ Int.ceil (Real.logb 2 (c.g₁ x m)) →
    evalHash (s2H_pos c) ω.2.2.2.2.2.2 z ≠
      evalHash (s2H_pos c) ω.2.2.2.2.2.2 (Int.ceil (Real.logb 2 (c.g₁ x m)))

/-- Combined good event `E ∧ S ∧ Q ∧ Z`. -/
@[expose] def s2Good (c : Sim2Ctx hC hM p f α I) (x : X) (y : Y) (ω : s2Omega c) : Prop :=
  s2E c x y ω ∧ (x, y, s2TrueM c x y ω.1 ω.2.1 ω.2.2.1) ∈ setS c.g₁ c.g₂ I c.Mval 16 ∧
    s2Q c x y ω ∧ s2Z c x y ω

lemma s2OutOpt_of_E (c : Sim2Ctx hC hM p f α I) (x : X) (y : Y)
    (m0 : M 0) (r1 : c.pkg1.R) (ρ : s2Rho c) (ωτ : s2Tau c)
    (ηA : c.Ω_ηA) (ηB : c.Ω_ηB) (h : s2Hash c)
    (hE : s2E c x y (m0, r1, ρ, ωτ, ηA, ηB, h)) :
    s2OutOpt c x y (m0, r1, ρ, ωτ, ηA, ηB, h) =
      let m := s2TrueM c x y m0 r1 ρ
      s2VerifyOpt c x y ηA ηB h m m := by
  rcases hE with ⟨hB1, hr1, hr2, hrn⟩
  dsimp only [s2OutOpt, s2TrueM]
  rw [hB1]; dsimp only; rw [hrn]; dsimp only; rw [hr1, hr2]

theorem s2Good_ok (c : Sim2Ctx hC hM p f α I) (x : X) (y : Y) (ω : s2Omega c)
    (hGd : s2Good c x y ω) :
    s2OutOpt c x y ω = some (decide (condAdv c.q f (s2TrueM c x y ω.1 ω.2.1 ω.2.2.1) < 0)) := by
  rcases ω with ⟨m0, r1, ρ, ωτ, ηA, ηB, h⟩
  rcases hGd with ⟨hE, hS, ⟨hg1, hg2, hηA, hηB⟩, hZ⟩
  rw [s2OutOpt_of_E c x y m0 r1 ρ ωτ ηA ηB h hE]
  dsimp only [s2VerifyOpt]
  set m := s2TrueM c x y m0 r1 ρ
  simp only [hg1, hηA, hg2, and_self, ↓reduceIte]
  have hS_val : |(Int.ceil (Real.logb 2 (c.g₁ x m)) : ℝ) + Real.logb 2 (c.g₂ y m)| ≤
      c.K_ratio := by
    have hKr : c.K_ratio = 3 * (c.Mval + 16 * I) / I := by
      dsimp [Sim2Ctx.K_ratio, Sim2Ctx.t, Sim2Ctx.Mval]; ring
    rw [hKr]; exact hS
  have hcands : ((candZ (c.g₂ y m) c.K_ratio).filter fun (z : ℤ) =>
      |(z : ℝ) + Real.logb 2 (c.g₂ y m)| ≤ c.K_ratio ∧
      evalHash (s2H_pos c) h z = evalHash (s2H_pos c) h (Int.ceil (Real.logb 2 (c.g₁ x m)))) =
      {Int.ceil (Real.logb 2 (c.g₁ x m))} := by
    ext z; simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hz_c, _, hz_h⟩; by_contra hne; exact hZ z hz_c hne hz_h
    · rintro rfl; exact ⟨abs_le_implies_mem_candZ hS_val, hS_val, rfl⟩
  have hcard1 : ((candZ (c.g₂ y m) c.K_ratio).filter fun (z : ℤ) =>
      |(z : ℝ) + Real.logb 2 (c.g₂ y m)| ≤ c.K_ratio ∧
      evalHash (s2H_pos c) h z =
        evalHash (s2H_pos c) h (Int.ceil (Real.logb 2 (c.g₁ x m)))).card = 1 := by
    rw [hcands, Finset.card_singleton]
  simp only [hcard1, ↓reduceDIte]
  have hmin : ((candZ (c.g₂ y m) c.K_ratio).filter fun (z : ℤ) =>
      |(z : ℝ) + Real.logb 2 (c.g₂ y m)| ≤ c.K_ratio ∧
      evalHash (s2H_pos c) h z =
        evalHash (s2H_pos c) h (Int.ceil (Real.logb 2 (c.g₁ x m)))).min'
      (Finset.card_pos.mp (by omega)) = Int.ceil (Real.logb 2 (c.g₁ x m)) := by
    simp only [hcands, Finset.min'_singleton]
  rw [hmin]; simp only [hηB, ↓reduceIte]

theorem s2Nu_apply (c : Sim2Ctx hC hM p f α I)
    (m0 : M 0) (r1 : c.pkg1.R) (ρ : s2Rho c) (ωτ : s2Tau c)
    (ηA : c.Ω_ηA) (ηB : c.Ω_ηB) (h : s2Hash c) :
    (s2Nu c (m0, r1, ρ, ωτ, ηA, ηB, h)).toReal =
      (margM0 p m0).toReal * ((c.pkg1.ρ r1).toReal * ((s2NuRho c ρ).toReal *
        ((s2NuTau c ωτ).toReal * ((c.ν_ηA ηA).toReal * ((c.ν_ηB ηB).toReal *
          (s2NuHash c h).toReal))))) := by
  simp only [s2Nu, pmfProd_apply, ENNReal.toReal_mul]

theorem sum_s2Omega {β : Type*} [AddCommMonoid β] (c : Sim2Ctx hC hM p f α I)
    (F : s2Omega c → β) :
    ∑ ω : s2Omega c, F ω =
      ∑ m0 : M 0, ∑ r1 : c.pkg1.R, ∑ ρ : s2Rho c, ∑ ωτ : s2Tau c,
        ∑ ηA : c.Ω_ηA, ∑ ηB : c.Ω_ηB, ∑ h : s2Hash c, F (m0, r1, ρ, ωτ, ηA, ηB, h) := by
  simp_rw [Fintype.sum_prod_type]

theorem Sim2Ctx.Mval_eq (c : Sim2Ctx hC hM p f α I) : c.Mval = α * I + 1 := rfl

theorem Sim2Ctx.M_eff_eq (c : Sim2Ctx hC hM p f α I) : c.M_eff = c.Mval + 16 * I := rfl

theorem Sim2Ctx.t_eq (c : Sim2Ctx hC hM p f α I) : c.t = (c.Mval + 16 * I) / I := rfl

theorem Sim2Ctx.K_ratio_eq (c : Sim2Ctx hC hM p f α I) : c.K_ratio = 3 * c.t := rfl

theorem Sim2Ctx.ε_eq (c : Sim2Ctx hC hM p f α I) :
    c.ε = 1 / ((2 : ℝ) ^ (12 * c.t + 18) * Real.sqrt ((C : ℝ) * c.M_eff)) := rfl

theorem Sim2Ctx.H_eq (c : Sim2Ctx hC hM p f α I) : c.H = Nat.ceil (1 / c.ε) + 1 := rfl

theorem s2NuRho_eq (c : Sim2Ctx hC hM p f α I) : s2NuRho c = PMF.pi c.ν_ρ := rfl

theorem s2NuTau_eq (c : Sim2Ctx hC hM p f α I) : s2NuTau c = PMF.pi (fun _ => c.ν_τ) := rfl

theorem s2NuHash_eq (c : Sim2Ctx hC hM p f α I) :
    s2NuHash c = @PMF.uniformOfFintype (s2Hash c) _ ⟨fun _ => ⟨0, s2H_pos c⟩⟩ := rfl

theorem s2RuleA_apply (c : Sim2Ctx hC hM p f α I) (x : X) (ρ : s2Rho c) (i : Fin (C - 1))
    (pre : PrefixLT M ⟨i.val + 2,
      Nat.lt_of_lt_of_eq (Nat.add_lt_add_right i.isLt 2)
        (congrArg Nat.succ (Nat.sub_add_cancel (Nat.le_of_succ_le hC)))⟩) :
    s2RuleA c x ρ i pre = c.acc_ρ i (Sum.inl x, pre) (ρ i) := rfl

theorem s2RuleB_apply (c : Sim2Ctx hC hM p f α I) (y : Y) (ρ : s2Rho c) (i : Fin (C - 1))
    (pre : PrefixLT M ⟨i.val + 2,
      Nat.lt_of_lt_of_eq (Nat.add_lt_add_right i.isLt 2)
        (congrArg Nat.succ (Nat.sub_add_cancel (Nat.le_of_succ_le hC)))⟩) :
    s2RuleB c y ρ i pre = c.acc_ρ i (Sum.inr y, pre) (ρ i) := rfl

theorem s2TrueM_eq (c : Sim2Ctx hC hM p f α I) (x : X) (y : Y)
    (m0 : M 0) (r1 : c.pkg1.R) (ρ : s2Rho c) :
    s2TrueM c x y m0 r1 ρ =
      sim2TransOfBits hC hM m0 (c.pkg1.outA (x, m0) r1)
        (sim2Build hC hM m0 (c.pkg1.outA (x, m0) r1)
          (sim2TrueRule (s2RuleA c x ρ) (s2RuleB c y ρ))) := rfl

theorem s2Q_iff (c : Sim2Ctx hC hM p f α I) (x : X) (y : Y) (ω : s2Omega c) :
    s2Q c x y ω ↔
      let m := s2TrueM c x y ω.1 ω.2.1 ω.2.2.1
      0 < c.g₁ x m ∧ 0 < c.g₂ y m ∧
        c.accηA (x, m) ω.2.2.2.2.1 = true ∧
        c.accηB ((y, m), Int.ceil (Real.logb 2 (c.g₁ x m))) ω.2.2.2.2.2.1 = true := Iff.rfl

theorem s2Z_iff (c : Sim2Ctx hC hM p f α I) (x : X) (y : Y) (ω : s2Omega c) :
    s2Z c x y ω ↔
      let m := s2TrueM c x y ω.1 ω.2.1 ω.2.2.1
      ∀ z ∈ candZ (c.g₂ y m) c.K_ratio, z ≠ Int.ceil (Real.logb 2 (c.g₁ x m)) →
        evalHash (s2H_pos c) ω.2.2.2.2.2.2 z ≠
          evalHash (s2H_pos c) ω.2.2.2.2.2.2 (Int.ceil (Real.logb 2 (c.g₁ x m))) := Iff.rfl

theorem s2G_iff (c : Sim2Ctx hC hM p f α I) (x : X) (y : Y) (ω : s2Omega c) :
    s2G c x y ω ↔ (s2OutOpt c x y ω).isSome = true := Iff.rfl

theorem s2VerifyOpt_eq (c : Sim2Ctx hC hM p f α I) (x : X) (y : Y)
    (ηA : c.Ω_ηA) (ηB : c.Ω_ηB) (h : s2Hash c) (mA mB : Transcript M) :
    s2VerifyOpt c x y ηA ηB h mA mB =
      if 0 < c.g₁ x mA ∧ c.accηA (x, mA) ηA = true then
        let hv := evalHash (s2H_pos c) h (Int.ceil (Real.logb 2 (c.g₁ x mA)))
        if 0 < c.g₂ y mB then
          let cands := (candZ (c.g₂ y mB) c.K_ratio).filter fun (z : ℤ) =>
            |(z : ℝ) + Real.logb 2 (c.g₂ y mB)| ≤ c.K_ratio ∧ evalHash (s2H_pos c) h z = hv
          if hcard : cands.card = 1 then
            let z0 := cands.min' (Finset.card_pos.mp (by omega))
            if c.accηB ((y, mB), z0) ηB = true then
              some (decide (condAdv c.q f mB < 0))
            else none
          else none
        else none
      else none := by
  unfold s2VerifyOpt; rfl

theorem s2OutOpt_eq (c : Sim2Ctx hC hM p f α I) (x : X) (y : Y) (ω : s2Omega c) :
    s2OutOpt c x y ω =
      let m0 := ω.1; let r1 := ω.2.1; let ρ := ω.2.2.1; let ωτ := ω.2.2.2.1
      let ηA := ω.2.2.2.2.1; let ηB := ω.2.2.2.2.2.1; let h := ω.2.2.2.2.2.2
      let m1A := c.pkg1.outA (x, m0) r1
      match c.pkg1.outB (y, m0) r1 (c.pkg1.sendA (x, m0) r1) with
      | none => none
      | some m1B =>
        let res := s2LoopEval c m0 m1A m1B ρ ωτ x y c.T_rep le_rfl
          (sim2Build hC hM m0 m1A (s2RuleA c x ρ)) (sim2Build hC hM m0 m1B (s2RuleB c y ρ))
        match res.2.2 with
        | some _ => none
        | none =>
          s2VerifyOpt c x y ηA ηB h
            (sim2TransOfBits hC hM m0 m1A res.1) (sim2TransOfBits hC hM m0 m1B res.2.1) := by
  unfold s2OutOpt; rfl

end WithCtx

end SimGeneralProto

end Papers.arxiv_2312_03076
