module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Davies, "Uniting General-Graph and
   Geometric-Based Radio Networks via Independence Number Parametrization", arXiv:2303.16832,
   https://arxiv.org/abs/2303.16832. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_16832.CompeteCore
public import Papers.arxiv_2303_16832.IntraClusterProp
public import Papers.arxiv_2303_16832.LocalizedClustering

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Parameters & Asymptotic Inequalities for Large-Diameter `Compete(S)`

This module provides concrete parameter definitions (`CompeteParams`, `mkCompeteParams`,
`competeLargeDiamThresh`, `LargeDiamRegime`, `βFine_eq`) and verified asymptotic inequalities for
the large-diameter branch of **Algorithm `alg:CC`** + **Algorithm `alg:C-B`** (`arXiv:2303.16832`).
-/

public section

namespace Papers.arxiv_2303_16832

open Finset Set
open scoped ENNReal

section CompeteParameterDefinitions

/-- Base scaling unit `uBase n c = 200 * (c + 15) * (Nat.clog 2 n + 2)` governing the
large-diameter regime `competeLargeDiamThresh n c = (uBase n c) ^ 400`. -/
def uBase (n c : ℕ) : ℕ :=
  200 * (c + 15) * (Nat.clog 2 n + 2)

/-- Large-diameter dispatch threshold `D_thresh(n, c) = (uBase n c) ^ 400`. Below this threshold,
`SmallDiamMax.smallDiamMaxProtocol` achieves `O_c((log n) ^ 404) = O(log^{O(1)} n)` rounds. -/
def competeLargeDiamThresh (n c : ℕ) : ℕ :=
  (uBase n c) ^ 400

/-- Concrete protocol parameters for large-diameter `Compete(S)`, computed deterministically from
known upper estimates `(n, D, α, c, sBound)`. -/
structure CompeteParams where
  /-- Known upper bound on `|V|`. -/
  n : ℕ
  /-- Known graph diameter `D = G.diam`. -/
  D : ℕ
  /-- Known upper bound on `G.indepNum` (clamped at `n`). -/
  αEff : ℕ
  /-- Target high-probability exponent `c` (error `≤ n ^ (-c)`). -/
  c : ℕ
  /-- Known upper bound on `|S|`. -/
  sBound : ℕ
  /-- Bit-length `L = Nat.clog 2 n + 2` (`2 ≤ L`, `n ≤ 2 ^ L`). -/
  L : ℕ
  /-- Internal confidence exponent `cIn = c + 12`. -/
  cIn : ℕ
  /-- Decay repetitions `R = 16 * (cIn + 2) * L`. -/
  R : ℕ
  /-- Unique ID bit-length `B = 3 * (cIn + 2) * L`. -/
  B : ℕ
  /-- Schedule peeling epochs `K_peel = 32 * (cIn + 2) * L`. -/
  K_peel : ℕ
  /-- Integer upper bound `λ_α = max 1 ⌈log_D αEff⌉₊` on `log_D α`. -/
  lamAlpha : ℕ
  /-- Highest scale index `j_max = ⌊0.1 * log_2 D⌋₊`. -/
  jMax : ℕ
  /-- Lowest scale index `j_min = ⌈0.01 * log_2 D⌉₊`. -/
  jMin : ℕ
  /-- Integer upper bound `D_p1 = ⌈D ^ 0.1⌉₊`. -/
  Dp1 : ℕ
  /-- Integer upper bound `D_p5 = ⌈D ^ 0.5⌉₊`. -/
  Dp5 : ℕ
  /-- Fine clustering pool size per scale `K_fine = ⌈D ^ 0.2⌉₊`. -/
  K_fine : ℕ
  /-- Background clustering pool size `K_bg = ⌈D ^ 0.2⌉₊`. -/
  K_bg : ℕ
  /-- Background consecutive window length `K_win = 20 * (cIn + 2) * L`. -/
  K_win : ℕ

/-- Construct `CompeteParams` deterministically from `(n, D, α, c, sBound)`. -/
noncomputable def mkCompeteParams (n D α c sBound : ℕ) : CompeteParams :=
  let L := Nat.clog 2 n + 2
  let cIn := c + 12
  let αEff := min α n
  { n := n
    D := D
    αEff := αEff
    c := c
    sBound := sBound
    L := L
    cIn := cIn
    R := 16 * (cIn + 2) * L
    B := 3 * (cIn + 2) * L
    K_peel := 32 * (cIn + 2) * L
    lamAlpha := max 1 (Nat.ceil (Real.logb (D : ℝ) (αEff : ℝ)))
    jMax := Nat.floor (0.1 * Real.logb 2 (D : ℝ))
    jMin := Nat.ceil (0.01 * Real.logb 2 (D : ℝ))
    Dp1 := Nat.ceil ((D : ℝ) ^ (0.1 : ℝ))
    Dp5 := Nat.ceil ((D : ℝ) ^ (0.5 : ℝ))
    K_fine := Nat.ceil ((D : ℝ) ^ (0.2 : ℝ))
    K_bg := Nat.ceil ((D : ℝ) ^ (0.2 : ℝ))
    K_win := 20 * (cIn + 2) * L }

namespace CompeteParams

/-- Fine scale parameter `β_j = 2 ^ (-j)`. -/
noncomputable def βFine (j : ℕ) : ℝ := (2 : ℝ) ^ (-(j : ℝ))

/-- Fine truncation depth `T_j = 20 * (cIn + 2) * L * 2 ^ j`. -/
def TFine (p : CompeteParams) (j : ℕ) : ℕ := 20 * (p.cIn + 2) * p.L * 2 ^ j

/-- Fine interior ball radius `r_j = 2 ^ j / 20`. -/
def rFine (j : ℕ) : ℕ := 2 ^ j / 20

/-- Fine ICP cutoff `ℓ_j = 100002 * lamAlpha * 2 ^ j`. -/
def ℓFine (p : CompeteParams) (j : ℕ) : ℕ := 100002 * p.lamAlpha * 2 ^ j

/-- Fine ICP duration (in even-subprotocol rounds) `t_j = icpRounds L R (ℓ_j)`. -/
def tFine (p : CompeteParams) (j : ℕ) : ℕ := icpRounds p.L p.R (p.ℓFine j)

/-- Background scale parameter `β_bg = D ^ (-0.1)`. -/
noncomputable def βBg (p : CompeteParams) : ℝ := (p.D : ℝ) ^ (-(0.1 : ℝ))

/-- Background truncation depth `T_bg = 20 * (cIn + 2) * L * Dp1`. -/
def TBg (p : CompeteParams) : ℕ := 20 * (p.cIn + 2) * p.L * p.Dp1

/-- Uniform truncation bound `T_max = max (TFine jMax) TBg` shared by all fine/background
schedules after widening via `castScheduleNodeInfo`. -/
def TMax (p : CompeteParams) : ℕ := max (p.TFine p.jMax) p.TBg

/-- Background interior ball radius `r_bg = Dp1 / 20`. -/
def rBg (p : CompeteParams) : ℕ := p.Dp1 / 20

/-- Background ICP duration (in odd-subprotocol rounds) `t_bg = icpRounds L R (TBg + 1)`. -/
def tBg (p : CompeteParams) : ℕ := icpRounds p.L p.R (p.TBg + 1)

/-- Global rounds spanned by one full `K_win`-window of background ICP calls plus alignment. -/
def TBgWin (p : CompeteParams) : ℕ := 2 * (p.K_win + 1) * p.tBg

/-- Blocking radius `L_max = max (ℓFine jMax) (TBg + 1)` covering all fine & background centers. -/
def LMax (p : CompeteParams) : ℕ := max (p.ℓFine p.jMax) (p.TBg + 1)

/-- Maximum global rounds of a single main-process ICP step `2 * tFine jMax`. -/
def TStepMax (p : CompeteParams) : ℕ := 2 * p.tFine p.jMax

/-- Inner coarse-gap radius `R_inner = 2 * LMax + 4`. -/
def RInner (p : CompeteParams) : ℕ := 2 * p.LMax + 4

/-- Outer coarse-gap radius `R_outer = RInner + rBg`. -/
def ROuter (p : CompeteParams) : ℕ := p.RInner + p.rBg

/-- Coarse scale parameter `β_coarse = D ^ (-0.5)`. -/
noncomputable def βCoarse (p : CompeteParams) : ℝ := (p.D : ℝ) ^ (-(0.5 : ℝ))

/-- Coarse truncation depth `T_coarse = 20 * (cIn + 2) * L * Dp5`. -/
def TCoarse (p : CompeteParams) : ℕ := 20 * (p.cIn + 2) * p.L * p.Dp5

/-- Interior vertex weight `C_1 = 10 ^ 8 * lamAlpha = O(log_D α)`. -/
def C1 (p : CompeteParams) : ℝ := (10 ^ 8 : ℝ) * (p.lamAlpha : ℝ)

/-- Boundary vertex weight `C_bg = (TBgWin + TStepMax) / rBg + C1`. -/
noncomputable def CBg (p : CompeteParams) : ℝ :=
  ((p.TBgWin + p.TStepMax : ℕ) : ℝ) / (p.rBg : ℝ) + p.C1

/-- Base slack `T_base = D ^ 0.125`. -/
noncomputable def TBase (p : CompeteParams) : ℝ := (p.D : ℝ) ^ (0.125 : ℝ)

/-- Pipelining gap `Δ_pipe = TBase + TStepMax + CBg * LMax + 2`. -/
noncomputable def ΔPipe (p : CompeteParams) : ℝ :=
  p.TBase + (p.TStepMax : ℝ) + p.CBg * (p.LMax : ℝ) + 2

/-- Half-loop duration `T_half = ⌈((C1 + 1) * D + sBound * ΔPipe) / 2⌉₊ + 2`. -/
noncomputable def THalf (p : CompeteParams) : ℕ :=
  Nat.ceil (((p.C1 + 1) * (p.D : ℝ) + (p.sBound : ℝ) * p.ΔPipe) / 2) + 2

/-- Total multiplexed loop rounds `T_loop = 2 * THalf`. -/
noncomputable def TLoop (p : CompeteParams) : ℕ := 2 * p.THalf

/-- Length of per-coarse-cluster fine-step sequence `Q_seq = THalf / 2 ^ jMin + 2`. -/
noncomputable def QSeq (p : CompeteParams) : ℕ := p.THalf / 2 ^ p.jMin + 2

/-- Number of background ICP calls `Q_bg = THalf / tBg + 2`. -/
noncomputable def QBg (p : CompeteParams) : ℕ := p.THalf / p.tBg + 2

/-- Exponential supermartingale tilt `θ = 1 / (1000 * C1 * 2 ^ jMax)`. -/
noncomputable def theta (p : CompeteParams) : ℝ :=
  1 / (1000 * p.C1 * (2 : ℝ) ^ p.jMax)

/-- Static vertex weight induced by coarse shifts `g`: `C1` inside `HasClusterGap ... ROuter`,
`CBg` near coarse boundaries. -/
noncomputable def vertexWeight {V : Type*} (G : SimpleGraph V) (M : Finset V) (p : CompeteParams)
    (g : M → ℕ) (v : V) : ℝ := by
  classical
  exact if HasClusterGap G M g v p.ROuter then p.C1 else p.CBg

theorem βFine_eq (j : ℕ) : βFine j = (2 : ℝ) ^ (-(j : ℝ)) := by rfl
theorem TFine_eq (p : CompeteParams) (j : ℕ) :
    p.TFine j = 20 * (p.cIn + 2) * p.L * 2 ^ j := by rfl
theorem rFine_eq (j : ℕ) : rFine j = 2 ^ j / 20 := by rfl
theorem ℓFine_eq (p : CompeteParams) (j : ℕ) :
    p.ℓFine j = 100002 * p.lamAlpha * 2 ^ j := by rfl
theorem tFine_eq (p : CompeteParams) (j : ℕ) :
    p.tFine j = icpRounds p.L p.R (p.ℓFine j) := by rfl
theorem βBg_eq (p : CompeteParams) : p.βBg = (p.D : ℝ) ^ (-(0.1 : ℝ)) := by rfl
theorem TBg_eq (p : CompeteParams) : p.TBg = 20 * (p.cIn + 2) * p.L * p.Dp1 := by rfl
theorem TMax_eq (p : CompeteParams) : p.TMax = max (p.TFine p.jMax) p.TBg := by rfl
theorem rBg_eq (p : CompeteParams) : p.rBg = p.Dp1 / 20 := by rfl
theorem tBg_eq (p : CompeteParams) : p.tBg = icpRounds p.L p.R (p.TBg + 1) := by rfl
theorem TBgWin_eq (p : CompeteParams) : p.TBgWin = 2 * (p.K_win + 1) * p.tBg := by rfl
theorem LMax_eq (p : CompeteParams) : p.LMax = max (p.ℓFine p.jMax) (p.TBg + 1) := by rfl
theorem TStepMax_eq (p : CompeteParams) : p.TStepMax = 2 * p.tFine p.jMax := by rfl
theorem RInner_eq (p : CompeteParams) : p.RInner = 2 * p.LMax + 4 := by rfl
theorem ROuter_eq (p : CompeteParams) : p.ROuter = p.RInner + p.rBg := by rfl
theorem βCoarse_eq (p : CompeteParams) : p.βCoarse = (p.D : ℝ) ^ (-(0.5 : ℝ)) := by rfl
theorem TCoarse_eq (p : CompeteParams) : p.TCoarse = 20 * (p.cIn + 2) * p.L * p.Dp5 := by rfl
theorem C1_eq (p : CompeteParams) : p.C1 = (10 ^ 8 : ℝ) * (p.lamAlpha : ℝ) := by rfl
theorem CBg_eq (p : CompeteParams) :
    p.CBg = ((p.TBgWin + p.TStepMax : ℕ) : ℝ) / (p.rBg : ℝ) + p.C1 := by rfl
theorem TBase_eq (p : CompeteParams) : p.TBase = (p.D : ℝ) ^ (0.125 : ℝ) := by rfl
theorem ΔPipe_eq (p : CompeteParams) :
    p.ΔPipe = p.TBase + (p.TStepMax : ℝ) + p.CBg * (p.LMax : ℝ) + 2 := by rfl
theorem THalf_eq (p : CompeteParams) :
    p.THalf = Nat.ceil (((p.C1 + 1) * (p.D : ℝ) + (p.sBound : ℝ) * p.ΔPipe) / 2) + 2 := by rfl
theorem TLoop_eq (p : CompeteParams) : p.TLoop = 2 * p.THalf := by rfl
theorem QSeq_eq (p : CompeteParams) : p.QSeq = p.THalf / 2 ^ p.jMin + 2 := by rfl
theorem QBg_eq (p : CompeteParams) : p.QBg = p.THalf / p.tBg + 2 := by rfl
theorem theta_eq (p : CompeteParams) : p.theta = 1 / (1000 * p.C1 * (2 : ℝ) ^ p.jMax) := by rfl
theorem vertexWeight_eq {V : Type*} (G : SimpleGraph V) (M : Finset V) (p : CompeteParams)
    (g : M → ℕ) (v : V) :
    p.vertexWeight G M g v =
      (by classical exact if HasClusterGap G M g v p.ROuter then p.C1 else p.CBg) := by
  rfl

end CompeteParams

theorem uBase_eq (n c : ℕ) : uBase n c = 200 * (c + 15) * (Nat.clog 2 n + 2) := by rfl
theorem competeLargeDiamThresh_eq (n c : ℕ) :
    competeLargeDiamThresh n c = (uBase n c) ^ 400 := by rfl
theorem mkCompeteParams_n (n D α c sBound : ℕ) :
    (mkCompeteParams n D α c sBound).n = n := by rfl
theorem mkCompeteParams_D (n D α c sBound : ℕ) :
    (mkCompeteParams n D α c sBound).D = D := by rfl
theorem mkCompeteParams_αEff (n D α c sBound : ℕ) :
    (mkCompeteParams n D α c sBound).αEff = min α n := by rfl
theorem mkCompeteParams_c (n D α c sBound : ℕ) :
    (mkCompeteParams n D α c sBound).c = c := by rfl
theorem mkCompeteParams_sBound (n D α c sBound : ℕ) :
    (mkCompeteParams n D α c sBound).sBound = sBound := by rfl
theorem mkCompeteParams_L (n D α c sBound : ℕ) :
    (mkCompeteParams n D α c sBound).L = Nat.clog 2 n + 2 := by rfl
theorem mkCompeteParams_cIn (n D α c sBound : ℕ) :
    (mkCompeteParams n D α c sBound).cIn = c + 12 := by rfl
theorem mkCompeteParams_R (n D α c sBound : ℕ) :
    (mkCompeteParams n D α c sBound).R = 16 * (c + 12 + 2) * (Nat.clog 2 n + 2) := by rfl
theorem mkCompeteParams_B (n D α c sBound : ℕ) :
    (mkCompeteParams n D α c sBound).B = 3 * (c + 12 + 2) * (Nat.clog 2 n + 2) := by rfl
theorem mkCompeteParams_K_peel (n D α c sBound : ℕ) :
    (mkCompeteParams n D α c sBound).K_peel = 32 * (c + 12 + 2) * (Nat.clog 2 n + 2) := by rfl
theorem mkCompeteParams_lamAlpha (n D α c sBound : ℕ) :
    (mkCompeteParams n D α c sBound).lamAlpha =
      max 1 (Nat.ceil (Real.logb (D : ℝ) ((min α n : ℕ) : ℝ))) := by rfl
theorem mkCompeteParams_jMax (n D α c sBound : ℕ) :
    (mkCompeteParams n D α c sBound).jMax = Nat.floor (0.1 * Real.logb 2 (D : ℝ)) := by rfl
theorem mkCompeteParams_jMin (n D α c sBound : ℕ) :
    (mkCompeteParams n D α c sBound).jMin = Nat.ceil (0.01 * Real.logb 2 (D : ℝ)) := by rfl
theorem mkCompeteParams_Dp1 (n D α c sBound : ℕ) :
    (mkCompeteParams n D α c sBound).Dp1 = Nat.ceil ((D : ℝ) ^ (0.1 : ℝ)) := by rfl
theorem mkCompeteParams_Dp5 (n D α c sBound : ℕ) :
    (mkCompeteParams n D α c sBound).Dp5 = Nat.ceil ((D : ℝ) ^ (0.5 : ℝ)) := by rfl
theorem mkCompeteParams_K_fine (n D α c sBound : ℕ) :
    (mkCompeteParams n D α c sBound).K_fine = Nat.ceil ((D : ℝ) ^ (0.2 : ℝ)) := by rfl
theorem mkCompeteParams_K_bg (n D α c sBound : ℕ) :
    (mkCompeteParams n D α c sBound).K_bg = Nat.ceil ((D : ℝ) ^ (0.2 : ℝ)) := by rfl
theorem mkCompeteParams_K_win (n D α c sBound : ℕ) :
    (mkCompeteParams n D α c sBound).K_win = 20 * (c + 12 + 2) * (Nat.clog 2 n + 2) := by rfl

/-- Standing hypothesis bundle for the large-diameter branch of `Compete(S)`:
`D ≥ (uBase n c) ^ 400`, `sBound ^ 100 ≤ D ^ 92`, `2 ≤ n`, and `D ≤ n`. -/
structure LargeDiamRegime (n D c sBound : ℕ) : Prop where
  /-- Diameter exceeds the polylogarithmic threshold `(uBase n c) ^ 400`. -/
  hD_ge : competeLargeDiamThresh n c ≤ D
  /-- Candidate set bound satisfies `sBound ≤ D ^ 0.92`. -/
  hsBound : sBound ^ 100 ≤ D ^ 92
  /-- Non-trivial network size `n ≥ 2`. -/
  hn : 2 ≤ n
  /-- Diameter cannot exceed `n`. -/
  hD_le : D ≤ n

end CompeteParameterDefinitions

section AsymptoticInequalities

theorem uBase_ge_6000 (n c : ℕ) : 6000 ≤ uBase n c := by
  unfold uBase
  have : 15 ≤ c + 15 := by omega
  have : 2 ≤ Nat.clog 2 n + 2 := by omega
  nlinarith

theorem uBase_pow_le_rpow {n D c sBound : ℕ} (h : LargeDiamRegime n D c sBound) (k : ℕ) :
    ((uBase n c : ℝ) ^ k) ≤ (D : ℝ) ^ ((k : ℝ) / 400) := by
  have hu0 : (0 : ℝ) ≤ (uBase n c : ℝ) := Nat.cast_nonneg _
  have hD_le : ((uBase n c : ℝ) ^ (400 : ℕ)) ≤ (D : ℝ) := by exact_mod_cast h.hD_ge
  have hpow := Real.rpow_le_rpow (by positivity) hD_le (by positivity : (0 : ℝ) ≤ (k : ℝ) / 400)
  rw [← Real.rpow_natCast (uBase n c : ℝ) 400, ← Real.rpow_mul hu0] at hpow
  have hexp : ((400 : ℕ) : ℝ) * ((k : ℝ) / 400) = (k : ℝ) := by push_cast; ring
  rw [hexp, Real.rpow_natCast] at hpow
  exact hpow

theorem largeDiam_D_ge_1024 {n D c sBound : ℕ} (h : LargeDiamRegime n D c sBound) :
    1024 ≤ D := by
  have hu : (1024 : ℝ) ≤ (uBase n c : ℝ) := by
    exact_mod_cast le_trans (by norm_num) (uBase_ge_6000 n c)
  have h1 : ((uBase n c : ℝ) ^ (400 : ℕ)) ≤ (D : ℝ) := by
    have h400 := uBase_pow_le_rpow h 400
    rw [show ((400 : ℕ) : ℝ) / 400 = (1 : ℝ) by norm_num, Real.rpow_one] at h400
    exact h400
  have h2 : (uBase n c : ℝ) ≤ (uBase n c : ℝ) ^ (400 : ℕ) :=
    le_self_pow₀ (by linarith) (by omega)
  exact_mod_cast hu.trans (h2.trans h1)

theorem largeDiam_logb2_D_ge_4000 {n D c sBound : ℕ} (h : LargeDiamRegime n D c sBound) :
    (4000 : ℝ) ≤ Real.logb 2 (D : ℝ) := by
  have hu : (1024 : ℝ) ≤ (uBase n c : ℝ) := by
    exact_mod_cast le_trans (by norm_num) (uBase_ge_6000 n c)
  have hD_u : ((uBase n c : ℝ) ^ (400 : ℕ)) ≤ (D : ℝ) := by exact_mod_cast h.hD_ge
  have hD : (1024 : ℝ) ^ (400 : ℕ) ≤ (D : ℝ) :=
    (pow_le_pow_left₀ (by norm_num) hu 400).trans hD_u
  have h1024 : (1024 : ℝ) = (2 : ℝ) ^ (10 : ℕ) := by norm_num
  rw [h1024] at hD
  have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hD
  rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at h1
  push_cast at h1; linarith

theorem real_log_le_L (n : ℕ) (hn : 2 ≤ n) :
    Real.log (n : ℝ) ≤ ((Nat.clog 2 n + 2 : ℕ) : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hle : (n : ℝ) ≤ (2 : ℝ) ^ (Nat.clog 2 n) := by
    exact_mod_cast Nat.le_pow_clog (by norm_num : 1 < 2) n
  have hlog : Real.log (n : ℝ) ≤ (Nat.clog 2 n : ℝ) * Real.log 2 := by
    calc Real.log (n : ℝ) ≤ Real.log ((2 : ℝ) ^ (Nat.clog 2 n)) := Real.log_le_log hn_pos hle
      _ = (Nat.clog 2 n : ℝ) * Real.log 2 := Real.log_pow 2 _
  have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hclog_nn : (0 : ℝ) ≤ (Nat.clog 2 n : ℝ) := Nat.cast_nonneg _
  push_cast
  nlinarith

theorem lamAlpha_le_L {n D α c sBound : ℕ} (h : LargeDiamRegime n D c sBound) :
    (mkCompeteParams n D α c sBound).lamAlpha ≤ (mkCompeteParams n D α c sBound).L := by
  have hD1024 := largeDiam_D_ge_1024 h
  have hn := h.hn
  dsimp only [mkCompeteParams]
  refine max_le (by omega) ?_
  rw [Nat.ceil_le]
  have hmin_le : (min α n : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.min_le_right α n
  have hD_ge2 : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast (by omega : 2 ≤ D)
  have hlogD_ge : Real.log 2 ≤ Real.log (D : ℝ) := Real.log_le_log (by norm_num) hD_ge2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogD_pos : 0 < Real.log (D : ℝ) := lt_of_lt_of_le hlog2_pos hlogD_ge
  by_cases hα0 : min α n = 0
  · simp only [hα0, Nat.cast_zero, Real.logb_zero]; positivity
  · have hα_pos : (0 : ℝ) < (min α n : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero hα0
    have hlogα_le : Real.log (min α n : ℝ) ≤ Real.log (n : ℝ) :=
      Real.log_le_log hα_pos hmin_le
    have hlogb_le : Real.logb (D : ℝ) (min α n : ℝ) ≤ Real.logb 2 (n : ℝ) := by
      rw [Real.logb, Real.logb]
      have h1 : Real.log (min α n : ℝ) / Real.log (D : ℝ) ≤
          Real.log (n : ℝ) / Real.log (D : ℝ) :=
        div_le_div_of_nonneg_right hlogα_le (le_of_lt hlogD_pos)
      have h2 : Real.log (n : ℝ) / Real.log (D : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 := by
        have hln0 : 0 ≤ Real.log (n : ℝ) :=
          Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
        exact div_le_div_of_nonneg_left hln0 hlog2_pos hlogD_ge
      exact h1.trans h2
    have hlogb2_le : Real.logb 2 (n : ℝ) ≤ (Nat.clog 2 n : ℝ) := by
      have hle : (n : ℝ) ≤ (2 : ℝ) ^ (Nat.clog 2 n) := by
        exact_mod_cast Nat.le_pow_clog (by norm_num : 1 < 2) n
      have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
        (by exact_mod_cast (by omega : 0 < n)) hle
      rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h1
    push_cast
    linarith

theorem scaleRange_nonempty_of_largeDiam {n D c sBound : ℕ} (h : LargeDiamRegime n D c sBound) :
    (scaleRange D).Nonempty := by
  have hlog := largeDiam_logb2_D_ge_4000 h
  let j0 : ℕ := Nat.ceil (0.01 * Real.logb 2 (D : ℝ))
  have hj0_ge : 0.01 * Real.logb 2 (D : ℝ) ≤ (j0 : ℝ) := Nat.le_ceil _
  have hj0_lt : (j0 : ℝ) < 0.01 * Real.logb 2 (D : ℝ) + 1 :=
    Nat.ceil_lt_add_one (by linarith)
  have hj0_le_hi : (j0 : ℝ) ≤ 0.1 * Real.logb 2 (D : ℝ) := by linarith
  have hj0_lt_D : j0 < D + 1 := by
    have hD1 : (j0 : ℝ) < (D : ℝ) := by
      have hlog_le : Real.logb 2 (D : ℝ) ≤ (D : ℝ) := by
        have hDpos : (0 : ℝ) < (D : ℝ) := by
          have := largeDiam_D_ge_1024 h; positivity
        have h1 : Real.log (D : ℝ) ≤ (D : ℝ) :=
          (Real.log_le_sub_one_of_pos hDpos).trans (by linarith)
        rw [Real.logb]
        have hl2 : (0.5 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
        have hD2 : Real.log (D : ℝ) / Real.log 2 ≤ Real.log (D : ℝ) / 0.5 :=
          div_le_div_of_nonneg_left (Real.log_nonneg (by
            have := largeDiam_D_ge_1024 h; exact_mod_cast (by omega : 1 ≤ D)))
            (by norm_num) hl2
        have h3 : Real.log (D : ℝ) ≤ (D : ℝ) / 2 := by
          have h2 : Real.log ((D : ℝ) / 2) ≤ (D : ℝ) / 2 - 1 :=
            Real.log_le_sub_one_of_pos (by linarith)
          rw [Real.log_div (ne_of_gt hDpos) (by norm_num)] at h2
          linarith [Real.log_two_lt_d9]
        have hdiv_eq : Real.log (D : ℝ) / 0.5 = 2 * Real.log (D : ℝ) := by ring
        linarith
      linarith
    have : j0 < D := by exact_mod_cast hD1
    omega
  exact ⟨j0, mem_scaleRange_iff.mpr ⟨hj0_lt_D, hj0_ge, hj0_le_hi⟩⟩

theorem mem_scaleRange_le_jMax {n D α c sBound j : ℕ} (hj : j ∈ scaleRange D) :
    j ≤ (mkCompeteParams n D α c sBound).jMax := by
  have hhi := (mem_scaleRange_iff.mp hj).2.2
  exact Nat.le_floor hhi

theorem mem_scaleRange_ge_jMin {n D α c sBound j : ℕ} (hj : j ∈ scaleRange D) :
    (mkCompeteParams n D α c sBound).jMin ≤ j := by
  have hlo := (mem_scaleRange_iff.mp hj).2.1
  exact Nat.ceil_le.mpr hlo

theorem pow_two_jMin_ge_rpow {n D α c sBound : ℕ} (h : LargeDiamRegime n D c sBound) :
    (D : ℝ) ^ (0.01 : ℝ) ≤ (2 : ℝ) ^ (mkCompeteParams n D α c sBound).jMin := by
  have hDpos : (0 : ℝ) < (D : ℝ) := by have := largeDiam_D_ge_1024 h; positivity
  have hge : 0.01 * Real.logb 2 (D : ℝ) ≤ ((mkCompeteParams n D α c sBound).jMin : ℝ) :=
    Nat.le_ceil _
  rw [← Real.rpow_natCast (2 : ℝ)]
  calc (D : ℝ) ^ (0.01 : ℝ)
      = ((2 : ℝ) ^ Real.logb 2 (D : ℝ)) ^ (0.01 : ℝ) := by
        rw [Real.rpow_logb (by norm_num) (by norm_num) hDpos]
    _ = (2 : ℝ) ^ (Real.logb 2 (D : ℝ) * 0.01) := by
        rw [← Real.rpow_mul (by norm_num)]
    _ ≤ (2 : ℝ) ^ ((mkCompeteParams n D α c sBound).jMin : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

theorem pow_two_jMax_le_rpow {n D α c sBound : ℕ} (h : LargeDiamRegime n D c sBound) :
    (2 : ℝ) ^ (mkCompeteParams n D α c sBound).jMax ≤ (D : ℝ) ^ (0.1 : ℝ) := by
  have hDpos : (0 : ℝ) < (D : ℝ) := by have := largeDiam_D_ge_1024 h; positivity
  have hlog := largeDiam_logb2_D_ge_4000 h
  have hle : ((mkCompeteParams n D α c sBound).jMax : ℝ) ≤ 0.1 * Real.logb 2 (D : ℝ) :=
    Nat.floor_le (by linarith)
  rw [← Real.rpow_natCast (2 : ℝ)]
  calc (2 : ℝ) ^ ((mkCompeteParams n D α c sBound).jMax : ℝ)
      ≤ (2 : ℝ) ^ (Real.logb 2 (D : ℝ) * 0.1) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    _ = ((2 : ℝ) ^ Real.logb 2 (D : ℝ)) ^ (0.1 : ℝ) := by
        rw [Real.rpow_mul (by norm_num)]
    _ = (D : ℝ) ^ (0.1 : ℝ) := by
        rw [Real.rpow_logb (by norm_num) (by norm_num) hDpos]

theorem mem_scaleRange_pow_two_bounds {n D c sBound j : ℕ}
    (h : LargeDiamRegime n D c sBound) (hj : j ∈ scaleRange D) :
    (D : ℝ) ^ (0.01 : ℝ) ≤ (2 : ℝ) ^ j ∧ (2 : ℝ) ^ j ≤ (D : ℝ) ^ (0.1 : ℝ) := by
  have hlo : (mkCompeteParams n D 0 c sBound).jMin ≤ j := mem_scaleRange_ge_jMin hj
  have hhi : j ≤ (mkCompeteParams n D 0 c sBound).jMax := mem_scaleRange_le_jMax hj
  exact ⟨(pow_two_jMin_ge_rpow (α := 0) h).trans (pow_le_pow_right₀ (by norm_num) hlo),
    (pow_le_pow_right₀ (by norm_num) hhi).trans (pow_two_jMax_le_rpow (α := 0) h)⟩

theorem scaleRange_card_le_L {n D c sBound : ℕ} (h : LargeDiamRegime n D c sBound) :
    (scaleRange D).card ≤ Nat.clog 2 n + 2 := by
  have hsub : scaleRange D ⊆ Finset.range (Nat.clog 2 n + 2) := by
    intro j hj
    refine Finset.mem_range.mpr ?_
    have hhi := (mem_scaleRange_iff.mp hj).2.2
    have hD_le : (D : ℝ) ≤ (2 : ℝ) ^ (Nat.clog 2 n) := by
      have h1 : D ≤ n := h.hD_le
      have h2 : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by norm_num) n
      exact_mod_cast h1.trans h2
    have hDpos : (0 : ℝ) < (D : ℝ) := by have := largeDiam_D_ge_1024 h; positivity
    have hlogD : Real.logb 2 (D : ℝ) ≤ (Nat.clog 2 n : ℝ) := by
      have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hDpos hD_le
      rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h1
    have hj_lt : (j : ℝ) < (Nat.clog 2 n + 2 : ℕ) := by push_cast; linarith
    exact_mod_cast hj_lt
  exact (Finset.card_le_card hsub).trans (by simp)

/-- Elementary `exp (-k * L) ≤ n ^ (-k)` helper using `Real.log n ≤ L`. -/
theorem exp_neg_mul_L_le_rpow {n : ℕ} (hn : 2 ≤ n) {k : ℝ} (hk : 0 ≤ k) :
    Real.exp (-k * ((Nat.clog 2 n + 2 : ℕ) : ℝ)) ≤ (n : ℝ) ^ (-k) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog := real_log_le_L n hn
  rw [Real.rpow_def_of_pos hn_pos]
  refine Real.exp_le_exp.mpr ?_
  nlinarith

/-- Convenient bound on `icpRounds L R ℓ`: `icpRounds L R ℓ ≤ 6 * ℓ + 48 * R * L ^ 2`. -/
theorem icpRounds_le {L R ℓ : ℕ} (hL : 1 ≤ L) (hR : 1 ≤ R) :
    icpRounds L R ℓ ≤ 6 * ℓ + 48 * R * L ^ 2 := by
  have hphase : icpPhaseRounds L R ℓ ≤ 2 * ℓ + 16 * R * L ^ 2 := by
    rw [icpPhaseRounds_eq, icpNumBlocks_eq, icpGap_eq]
    have hdiv : ((ℓ + L * (2 * (R * L) + 4)) / (R * L)) * (R * L) ≤
        ℓ + L * (2 * (R * L) + 4) := Nat.div_mul_le_self _ _
    have hmul : ((ℓ + L * (2 * (R * L) + 4)) / (R * L) + 2) * (2 * (R * L)) =
        2 * (((ℓ + L * (2 * (R * L) + 4)) / (R * L)) * (R * L)) + 4 * (R * L) := by ring
    rw [hmul]
    have hL1 : L ≤ R * L ^ 2 := by nlinarith
    have hRL1 : R * L ≤ R * L ^ 2 := by nlinarith
    nlinarith
  rw [icpRounds_eq]
  linarith

/-- Lower bound on `icpRounds L R ℓ`: `2 * ℓ ≤ icpRounds L R ℓ` whenever `0 < R * L`. -/
theorem icpRounds_ge {L R ℓ : ℕ} (hRL : 0 < R * L) :
    2 * ℓ ≤ icpRounds L R ℓ := by
  have hphase : 2 * ℓ ≤ icpPhaseRounds L R ℓ := by
    rw [icpPhaseRounds_eq, icpNumBlocks_eq]
    have hdiv := Nat.lt_mul_div_succ (ℓ + L * icpGap L R) hRL
    have h1 : ℓ ≤ ((ℓ + L * icpGap L R) / (R * L) + 1) * (R * L) := by
      rw [Nat.mul_comm (R * L)] at hdiv; omega
    nlinarith
  rw [icpRounds_eq]
  linarith

/-- Helper bound: under `LargeDiamRegime`, `48 * p.R * p.L ^ 2 ≤ D ^ 0.01`. -/
theorem largeDiam_48RL_le {n D α c sBound : ℕ} (h : LargeDiamRegime n D c sBound) :
    let p := mkCompeteParams n D α c sBound
    (48 * p.R * p.L ^ 2 : ℝ) ≤ (D : ℝ) ^ (0.01 : ℝ) := by
  intro p
  have hu4 : (uBase n c : ℝ) ^ 4 ≤ (D : ℝ) ^ (0.01 : ℝ) := by
    simpa [show (4 : ℝ) / 400 = (0.01 : ℝ) by norm_num] using uBase_pow_le_rpow h 4
  have hu6000 : (6000 : ℝ) ≤ (uBase n c : ℝ) := by exact_mod_cast uBase_ge_6000 n c
  have hL_u : 200 * ((p.cIn : ℝ) + 3) * (p.L : ℝ) = (uBase n c : ℝ) := by
    change 200 * (((c + 12 : ℕ) : ℝ) + 3) * ((Nat.clog 2 n + 2 : ℕ) : ℝ) = (uBase n c : ℝ)
    unfold uBase; push_cast; ring
  have h1 : (48 * p.R * p.L ^ 2 : ℝ) = 768 * ((p.cIn : ℝ) + 2) * (p.L : ℝ) ^ 3 := by
    have hpR : p.R = 16 * (p.cIn + 2) * p.L := rfl
    rw [hpR]; push_cast; ring
  rw [h1]
  have h2 : 768 * ((p.cIn : ℝ) + 2) * (p.L : ℝ) ^ 3 ≤ (uBase n c : ℝ) ^ 4 := by
    have hc : (1 : ℝ) ≤ (p.cIn : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) p.cIn]
    have hl : (2 : ℝ) ≤ (p.L : ℝ) := by exact_mod_cast Nat.le_add_left 2 (Nat.clog 2 n)
    have h3 : (p.L : ℝ) ≤ (uBase n c : ℝ) / 200 := by nlinarith
    have h4 : ((p.cIn : ℝ) + 2) * (p.L : ℝ) ≤ (uBase n c : ℝ) / 200 := by nlinarith
    have hL2 : (p.L : ℝ) ^ 2 ≤ ((uBase n c : ℝ) / 200) ^ 2 := by nlinarith
    have hprod : ((p.cIn : ℝ) + 2) * (p.L : ℝ) ^ 3 ≤ ((uBase n c : ℝ) / 200) ^ 3 := by
      have hstep := mul_le_mul h4 hL2 (by positivity) (by positivity)
      linarith
    have hu3 : (uBase n c : ℝ) ^ 3 ≤ (uBase n c : ℝ) ^ 4 := by
      have hu1 : (1 : ℝ) ≤ (uBase n c : ℝ) := by linarith
      have h3nn : (0 : ℝ) ≤ (uBase n c : ℝ) ^ 3 := by positivity
      nlinarith [show (uBase n c : ℝ) ^ 4 = (uBase n c : ℝ) * (uBase n c : ℝ) ^ 3 by ring]
    have hscale : 768 * ((uBase n c : ℝ) / 200) ^ 3 =
        (768 / 8000000 : ℝ) * (uBase n c : ℝ) ^ 3 := by ring
    nlinarith [show (0 : ℝ) ≤ (uBase n c : ℝ) ^ 3 by positivity]
  exact h2.trans hu4

/-- Under `LargeDiamRegime`, every fine scale `j ∈ scaleRange D` satisfies
`2 ^ j ≤ p.tFine j ≤ 700014 * p.lamAlpha * 2 ^ j`. -/
theorem largeDiam_tFine_bounds {n D α c sBound : ℕ} (h : LargeDiamRegime n D c sBound) :
    let p := mkCompeteParams n D α c sBound
    ∀ j ∈ scaleRange D, p.tFine j ≤ 700014 * p.lamAlpha * 2 ^ j ∧ 2 ^ j ≤ p.tFine j := by
  intro p j hj
  have hL_ge2 : 2 ≤ p.L := Nat.le_add_left 2 (Nat.clog 2 n)
  have hR_ge1 : 1 ≤ p.R := by
    change 1 ≤ 16 * (c + 12 + 2) * (Nat.clog 2 n + 2)
    exact Nat.succ_le_of_lt (by positivity)
  have hlam_ge1 : 1 ≤ p.lamAlpha := le_max_left 1 _
  have h48_le : 48 * p.R * p.L ^ 2 ≤ 2 ^ j := by
    have : (48 * p.R * p.L ^ 2 : ℝ) ≤ (2 : ℝ) ^ j :=
      (largeDiam_48RL_le (α := α) h).trans (mem_scaleRange_pow_two_bounds h hj).1
    exact_mod_cast this
  have hub := icpRounds_le (L := p.L) (R := p.R) (ℓ := p.ℓFine j) (by omega) hR_ge1
  have hlb := icpRounds_ge (L := p.L) (R := p.R) (ℓ := p.ℓFine j) (Nat.mul_pos hR_ge1 (by omega))
  refine ⟨?_, ?_⟩
  · unfold CompeteParams.tFine CompeteParams.ℓFine at hub ⊢
    have h2le : 2 ^ j ≤ p.lamAlpha * 2 ^ j := Nat.le_mul_of_pos_left _ (by omega)
    nlinarith
  · unfold CompeteParams.tFine CompeteParams.ℓFine at hlb ⊢
    have h2le : 2 ^ j ≤ p.lamAlpha * 2 ^ j := Nat.le_mul_of_pos_left _ (by omega)
    nlinarith

private lemma largeDiam_real_setup {n D α c sBound : ℕ} (h : LargeDiamRegime n D c sBound) :
    let p := mkCompeteParams n D α c sBound
    (0 : ℝ) < (D : ℝ) ∧ (1 : ℝ) ≤ (D : ℝ) ∧
    (uBase n c : ℝ) ^ 2 ≤ (D : ℝ) ^ (0.005 : ℝ) ∧
    (6000 : ℝ) ≤ (uBase n c : ℝ) ∧
    (36 * 10 ^ 6 : ℝ) ≤ (D : ℝ) ^ (0.005 : ℝ) ∧
    200 * ((p.cIn : ℝ) + 3) * (p.L : ℝ) = (uBase n c : ℝ) := by
  intro p
  have hDpos : (0 : ℝ) < (D : ℝ) := by have := largeDiam_D_ge_1024 h; positivity
  have hD1 : (1 : ℝ) ≤ (D : ℝ) := by
    have := largeDiam_D_ge_1024 h; exact_mod_cast (by omega : 1 ≤ D)
  have hu2 : (uBase n c : ℝ) ^ 2 ≤ (D : ℝ) ^ (0.005 : ℝ) := by
    simpa [show (2 : ℝ) / 400 = (0.005 : ℝ) by norm_num] using uBase_pow_le_rpow h 2
  have hu6000 : (6000 : ℝ) ≤ (uBase n c : ℝ) := by exact_mod_cast uBase_ge_6000 n c
  have hD005 : (36 * 10 ^ 6 : ℝ) ≤ (D : ℝ) ^ (0.005 : ℝ) :=
    (by nlinarith : (36 * 10 ^ 6 : ℝ) ≤ (uBase n c : ℝ) ^ 2).trans hu2
  have hL_u : 200 * ((p.cIn : ℝ) + 3) * (p.L : ℝ) = (uBase n c : ℝ) := by
    change 200 * (((c + 12 : ℕ) : ℝ) + 3) * ((Nat.clog 2 n + 2 : ℕ) : ℝ) = (uBase n c : ℝ)
    unfold uBase; push_cast; ring
  exact ⟨hDpos, hD1, hu2, hu6000, hD005, hL_u⟩

/-- Under `LargeDiamRegime`, `p.ℓFine p.jMax ≤ D ^ 0.105` and `p.LMax ≤ D ^ 0.105`. -/
theorem largeDiam_LMax_le {n D α c sBound : ℕ} (h : LargeDiamRegime n D c sBound) :
    let p := mkCompeteParams n D α c sBound
    (p.ℓFine p.jMax : ℝ) ≤ (D : ℝ) ^ (0.105 : ℝ) ∧
    (p.LMax : ℝ) ≤ (D : ℝ) ^ (0.105 : ℝ) := by
  intro p
  obtain ⟨hDpos, hD1, hu2, hu6000, _, hL_u⟩ := largeDiam_real_setup (α := α) h
  have hDp1_hi : (p.Dp1 : ℝ) ≤ 2 * (D : ℝ) ^ (0.1 : ℝ) := by
    have hlt : (p.Dp1 : ℝ) < (D : ℝ) ^ (0.1 : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    have hge1 : (1 : ℝ) ≤ (D : ℝ) ^ (0.1 : ℝ) := Real.one_le_rpow hD1 (by norm_num)
    linarith
  have hjMax_le : (2 : ℝ) ^ p.jMax ≤ (D : ℝ) ^ (0.1 : ℝ) := pow_two_jMax_le_rpow h
  have hmul : (D : ℝ) ^ (0.005 : ℝ) * (D : ℝ) ^ (0.1 : ℝ) = (D : ℝ) ^ (0.105 : ℝ) := by
    rw [← Real.rpow_add hDpos]; norm_num
  have hℓMax_le : (p.ℓFine p.jMax : ℝ) ≤ (D : ℝ) ^ (0.105 : ℝ) := by
    have hdef : (p.ℓFine p.jMax : ℝ) = 100002 * (p.lamAlpha : ℝ) * (2 : ℝ) ^ p.jMax := by
      simp only [CompeteParams.ℓFine]; push_cast; rfl
    rw [hdef]
    have h1 : 100002 * (p.lamAlpha : ℝ) ≤ (uBase n c : ℝ) ^ 2 := by
      have hl : (p.lamAlpha : ℝ) ≤ (p.L : ℝ) := by exact_mod_cast lamAlpha_le_L (α := α) h
      have hc : (1 : ℝ) ≤ (p.cIn : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) p.cIn]
      have hLu : (p.L : ℝ) ≤ (uBase n c : ℝ) / 200 := by nlinarith
      nlinarith
    calc 100002 * (p.lamAlpha : ℝ) * (2 : ℝ) ^ p.jMax
        ≤ (D : ℝ) ^ (0.005 : ℝ) * (D : ℝ) ^ (0.1 : ℝ) :=
          mul_le_mul (h1.trans hu2) hjMax_le (by positivity) (by positivity)
      _ = (D : ℝ) ^ (0.105 : ℝ) := hmul
  have hTBg_le : ((p.TBg + 1 : ℕ) : ℝ) ≤ (D : ℝ) ^ (0.105 : ℝ) := by
    have hdef : ((p.TBg + 1 : ℕ) : ℝ) =
        20 * ((p.cIn : ℝ) + 2) * (p.L : ℝ) * (p.Dp1 : ℝ) + 1 := by
      simp only [CompeteParams.TBg]; push_cast; ring
    rw [hdef]
    have h1 : 40 * ((p.cIn : ℝ) + 2) * (p.L : ℝ) + 1 ≤ (uBase n c : ℝ) ^ 2 := by nlinarith
    have hge1 : (1 : ℝ) ≤ (D : ℝ) ^ (0.1 : ℝ) := Real.one_le_rpow hD1 (by norm_num)
    calc 20 * ((p.cIn : ℝ) + 2) * (p.L : ℝ) * (p.Dp1 : ℝ) + 1
        ≤ (40 * ((p.cIn : ℝ) + 2) * (p.L : ℝ) + 1) * (D : ℝ) ^ (0.1 : ℝ) := by
          have : 0 ≤ 20 * ((p.cIn : ℝ) + 2) * (p.L : ℝ) := by positivity
          nlinarith
      _ ≤ (D : ℝ) ^ (0.005 : ℝ) * (D : ℝ) ^ (0.1 : ℝ) :=
          mul_le_mul_of_nonneg_right (h1.trans hu2) (by positivity)
      _ = (D : ℝ) ^ (0.105 : ℝ) := hmul
  refine ⟨hℓMax_le, ?_⟩
  unfold CompeteParams.LMax
  rw [Nat.cast_max]
  exact max_le hℓMax_le hTBg_le

/-- Under `LargeDiamRegime`, `p.TStepMax ≤ 14 * D ^ 0.105 ≤ D ^ 0.11` and `p.TBgWin ≤ D ^ 0.105`. -/
theorem largeDiam_TStepMax_TBgWin_le {n D α c sBound : ℕ} (h : LargeDiamRegime n D c sBound) :
    let p := mkCompeteParams n D α c sBound
    (p.TStepMax : ℝ) ≤ 14 * (D : ℝ) ^ (0.105 : ℝ) ∧
    (p.TStepMax : ℝ) ≤ (D : ℝ) ^ (0.11 : ℝ) ∧
    (p.TBgWin : ℝ) ≤ (D : ℝ) ^ (0.105 : ℝ) := by
  intro p
  obtain ⟨hDpos, hD1, hu2, hu6000, hD005, hL_u⟩ := largeDiam_real_setup (α := α) h
  have hL_ge2 : 2 ≤ p.L := Nat.le_add_left 2 (Nat.clog 2 n)
  have hR_ge1 : 1 ≤ p.R := by
    change 1 ≤ 16 * (c + 12 + 2) * (Nat.clog 2 n + 2)
    exact Nat.succ_le_of_lt (by positivity)
  have h48RL := largeDiam_48RL_le (α := α) h
  have hℓMax_le := (largeDiam_LMax_le (α := α) h).1
  have hStep14 : (p.TStepMax : ℝ) ≤ 14 * (D : ℝ) ^ (0.105 : ℝ) := by
    have hub := icpRounds_le (L := p.L) (R := p.R) (ℓ := p.ℓFine p.jMax) (by omega) hR_ge1
    have hdef : (p.TStepMax : ℝ) = 2 * (p.tFine p.jMax : ℝ) := by
      simp only [CompeteParams.TStepMax]; push_cast; ring
    rw [hdef]
    have htf : (p.tFine p.jMax : ℝ) ≤ 6 * (p.ℓFine p.jMax : ℝ) + (48 * p.R * p.L ^ 2 : ℝ) := by
      exact_mod_cast hub
    have h01_105 : (D : ℝ) ^ (0.01 : ℝ) ≤ (D : ℝ) ^ (0.105 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)
    linarith
  have hTStepMax_le : (p.TStepMax : ℝ) ≤ (D : ℝ) ^ (0.11 : ℝ) := by
    have hmul : (D : ℝ) ^ (0.105 : ℝ) * (D : ℝ) ^ (0.005 : ℝ) = (D : ℝ) ^ (0.11 : ℝ) := by
      rw [← Real.rpow_add hDpos]; norm_num
    have h14 : (14 : ℝ) ≤ (D : ℝ) ^ (0.005 : ℝ) := by linarith
    nlinarith [Real.rpow_pos_of_pos hDpos (0.105 : ℝ)]
  have hTBgWin_le : (p.TBgWin : ℝ) ≤ (D : ℝ) ^ (0.105 : ℝ) := by
    have hub := icpRounds_le (L := p.L) (R := p.R) (ℓ := p.TBg + 1) (by omega) hR_ge1
    have htbg : (p.tBg : ℝ) ≤ 6 * ((p.TBg + 1 : ℕ) : ℝ) + (48 * p.R * p.L ^ 2 : ℝ) := by
      exact_mod_cast hub
    have hDp1_hi : (p.Dp1 : ℝ) ≤ 2 * (D : ℝ) ^ (0.1 : ℝ) := by
      have hlt : (p.Dp1 : ℝ) < (D : ℝ) ^ (0.1 : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
      have hge1 : (1 : ℝ) ≤ (D : ℝ) ^ (0.1 : ℝ) := Real.one_le_rpow hD1 (by norm_num)
      linarith
    have hTBg_u : ((p.TBg + 1 : ℕ) : ℝ) ≤ (uBase n c : ℝ) / 4 * (D : ℝ) ^ (0.1 : ℝ) := by
      have hdef : ((p.TBg + 1 : ℕ) : ℝ) =
          20 * ((p.cIn : ℝ) + 2) * (p.L : ℝ) * (p.Dp1 : ℝ) + 1 := by
        simp only [CompeteParams.TBg]; push_cast; ring
      rw [hdef]
      have hge1 : (1 : ℝ) ≤ (D : ℝ) ^ (0.1 : ℝ) := Real.one_le_rpow hD1 (by norm_num)
      have h0 : 0 ≤ 20 * ((p.cIn : ℝ) + 2) * (p.L : ℝ) := by positivity
      have h1 : 40 * ((p.cIn : ℝ) + 2) * (p.L : ℝ) + 1 ≤ (uBase n c : ℝ) / 4 := by nlinarith
      nlinarith
    have h48_u : (48 * p.R * p.L ^ 2 : ℝ) ≤ (uBase n c : ℝ) / 4 * (D : ℝ) ^ (0.1 : ℝ) := by
      have h1 : (D : ℝ) ^ (0.01 : ℝ) ≤ (D : ℝ) ^ (0.1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)
      have h2 : (1 : ℝ) ≤ (uBase n c : ℝ) / 4 := by linarith
      nlinarith [Real.rpow_pos_of_pos hDpos (0.1 : ℝ)]
    have hKw : ((p.K_win + 1 : ℕ) : ℝ) ≤ (uBase n c : ℝ) / 4 := by
      have hpK : ((p.K_win + 1 : ℕ) : ℝ) = 20 * ((p.cIn : ℝ) + 2) * (p.L : ℝ) + 1 := by
        change (((20 * (c + 12 + 2) * (Nat.clog 2 n + 2) + 1 : ℕ) : ℝ)) = _
        have hpc : (p.cIn : ℝ) = ((c + 12 : ℕ) : ℝ) := rfl
        have hpL : (p.L : ℝ) = ((Nat.clog 2 n + 2 : ℕ) : ℝ) := rfl
        rw [hpc, hpL]; push_cast; ring
      rw [hpK]
      have hl : (2 : ℝ) ≤ (p.L : ℝ) := by exact_mod_cast hL_ge2
      have hcnn : (0 : ℝ) ≤ (p.cIn : ℝ) := Nat.cast_nonneg _
      nlinarith only [hL_u, hl, hcnn]
    have hdef : (p.TBgWin : ℝ) = 2 * ((p.K_win + 1 : ℕ) : ℝ) * (p.tBg : ℝ) := by
      simp only [CompeteParams.TBgWin]; push_cast; ring
    rw [hdef]
    have hmul : (D : ℝ) ^ (0.005 : ℝ) * (D : ℝ) ^ (0.1 : ℝ) = (D : ℝ) ^ (0.105 : ℝ) := by
      rw [← Real.rpow_add hDpos]; norm_num
    have htbg2 : (p.tBg : ℝ) ≤ 2 * (uBase n c : ℝ) * (D : ℝ) ^ (0.1 : ℝ) := by
      nlinarith [Real.rpow_pos_of_pos hDpos (0.1 : ℝ)]
    calc 2 * ((p.K_win + 1 : ℕ) : ℝ) * (p.tBg : ℝ)
        ≤ 2 * ((uBase n c : ℝ) / 4) * (2 * (uBase n c : ℝ) * (D : ℝ) ^ (0.1 : ℝ)) := by gcongr
      _ = (uBase n c : ℝ) ^ 2 * (D : ℝ) ^ (0.1 : ℝ) := by ring
      _ ≤ (D : ℝ) ^ (0.005 : ℝ) * (D : ℝ) ^ (0.1 : ℝ) := by gcongr
      _ = (D : ℝ) ^ (0.105 : ℝ) := hmul
  exact ⟨hStep14, hTStepMax_le, hTBgWin_le⟩

/-- Under `LargeDiamRegime`, `p.CBg ≤ D ^ 0.01`, `p.ΔPipe ≤ 2 * D ^ 0.125`, and
`p.ROuter ≤ D ^ 0.11`. -/
theorem largeDiam_CBg_ΔPipe_ROuter_le {n D α c sBound : ℕ} (h : LargeDiamRegime n D c sBound) :
    let p := mkCompeteParams n D α c sBound
    p.CBg ≤ (D : ℝ) ^ (0.01 : ℝ) ∧
    p.ΔPipe ≤ 2 * (D : ℝ) ^ (0.125 : ℝ) ∧
    (p.ROuter : ℝ) ≤ (D : ℝ) ^ (0.11 : ℝ) := by
  intro p
  obtain ⟨hDpos, hD1, hu2, hu6000, hD005, hL_u⟩ := largeDiam_real_setup (α := α) h
  have hu4 : (uBase n c : ℝ) ^ 4 ≤ (D : ℝ) ^ (0.01 : ℝ) := by
    simpa [show (4 : ℝ) / 400 = (0.01 : ℝ) by norm_num] using uBase_pow_le_rpow h 4
  have hu_sq : (36 * 10 ^ 6 : ℝ) ≤ (uBase n c : ℝ) ^ 2 := by nlinarith
  have hu_4 : (10 ^ 12 : ℝ) ≤ (uBase n c : ℝ) ^ 4 := by nlinarith
  have hD001 : (10 ^ 12 : ℝ) ≤ (D : ℝ) ^ (0.01 : ℝ) := hu_4.trans hu4
  have hDp1_lo : (D : ℝ) ^ (0.1 : ℝ) ≤ (p.Dp1 : ℝ) := Nat.le_ceil _
  have hDp1_hi : (p.Dp1 : ℝ) ≤ 2 * (D : ℝ) ^ (0.1 : ℝ) := by
    have hlt : (p.Dp1 : ℝ) < (D : ℝ) ^ (0.1 : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    have hge1 : (1 : ℝ) ≤ (D : ℝ) ^ (0.1 : ℝ) := Real.one_le_rpow hD1 (by norm_num)
    linarith
  have hLMax_le := (largeDiam_LMax_le (α := α) h).2
  have ⟨hStep14, hTStepMax_le, hTBgWin_le⟩ := largeDiam_TStepMax_TBgWin_le (α := α) h
  have hrBg_lo : (D : ℝ) ^ (0.1 : ℝ) / 21 ≤ (p.rBg : ℝ) := by
    have h20 : (p.Dp1 : ℝ) - 20 ≤ 20 * (p.rBg : ℝ) := by
      unfold CompeteParams.rBg
      have hmod := Nat.div_add_mod p.Dp1 20
      have hlt := Nat.mod_lt p.Dp1 (by norm_num : 0 < 20)
      have : p.Dp1 ≤ 20 * (p.Dp1 / 20) + 20 := by omega
      have hR : (p.Dp1 : ℝ) ≤ 20 * ((p.Dp1 / 20 : ℕ) : ℝ) + 20 := by exact_mod_cast this
      linarith
    have hD1000 : (1000 : ℝ) ≤ (D : ℝ) ^ (0.1 : ℝ) := by
      have h1 : (D : ℝ) ^ (0.01 : ℝ) ≤ (D : ℝ) ^ (0.1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)
      linarith
    linarith
  have hCBg_le : p.CBg ≤ (D : ℝ) ^ (0.01 : ℝ) := by
    unfold CompeteParams.CBg
    have hnum : ((p.TBgWin + p.TStepMax : ℕ) : ℝ) ≤ 15 * (D : ℝ) ^ (0.105 : ℝ) := by
      push_cast; linarith
    have hrBg_pos : 0 < (p.rBg : ℝ) := lt_of_lt_of_le (by positivity) hrBg_lo
    have hdiv_le : ((p.TBgWin + p.TStepMax : ℕ) : ℝ) / (p.rBg : ℝ) ≤
        315 * (D : ℝ) ^ (0.005 : ℝ) := by
      rw [div_le_iff₀ hrBg_pos]
      have hmul : (D : ℝ) ^ (0.005 : ℝ) * (D : ℝ) ^ (0.1 : ℝ) = (D : ℝ) ^ (0.105 : ℝ) := by
        rw [← Real.rpow_add hDpos]; norm_num
      nlinarith [Real.rpow_pos_of_pos hDpos (0.005 : ℝ)]
    have hC1_le : p.C1 ≤ (D : ℝ) ^ (0.01 : ℝ) / 2 := by
      unfold CompeteParams.C1
      have hl : (p.lamAlpha : ℝ) ≤ (p.L : ℝ) := by exact_mod_cast lamAlpha_le_L (α := α) h
      have hLu : (p.L : ℝ) ≤ (uBase n c : ℝ) := by
        have : (1 : ℝ) ≤ 200 * ((p.cIn : ℝ) + 3) := by linarith [Nat.cast_nonneg (α := ℝ) p.cIn]
        nlinarith
      have hcube : (2 * 10 ^ 8 : ℝ) ≤ (uBase n c : ℝ) ^ 3 := by
        have : (uBase n c : ℝ) ^ 3 = (uBase n c : ℝ) * (uBase n c : ℝ) ^ 2 := by ring
        nlinarith
      have h4 : (10 ^ 8 : ℝ) * (p.lamAlpha : ℝ) ≤ (uBase n c : ℝ) ^ 4 / 2 := by
        have : (uBase n c : ℝ) ^ 4 = (uBase n c : ℝ) * (uBase n c : ℝ) ^ 3 := by ring
        nlinarith
      linarith
    have h315 : 315 * (D : ℝ) ^ (0.005 : ℝ) ≤ (D : ℝ) ^ (0.01 : ℝ) / 2 := by
      have hmul : (D : ℝ) ^ (0.005 : ℝ) * (D : ℝ) ^ (0.005 : ℝ) = (D : ℝ) ^ (0.01 : ℝ) := by
        rw [← Real.rpow_add hDpos]; norm_num
      have h630 : (630 : ℝ) ≤ (D : ℝ) ^ (0.005 : ℝ) := by linarith
      nlinarith [Real.rpow_pos_of_pos hDpos (0.005 : ℝ)]
    linarith
  have hΔPipe_le : p.ΔPipe ≤ 2 * (D : ℝ) ^ (0.125 : ℝ) := by
    unfold CompeteParams.ΔPipe CompeteParams.TBase
    have hpD : p.D = D := rfl
    rw [hpD]
    have hCL : p.CBg * (p.LMax : ℝ) ≤ (D : ℝ) ^ (0.115 : ℝ) := by
      have hmul : (D : ℝ) ^ (0.01 : ℝ) * (D : ℝ) ^ (0.105 : ℝ) = (D : ℝ) ^ (0.115 : ℝ) := by
        rw [← Real.rpow_add hDpos]; norm_num
      calc p.CBg * (p.LMax : ℝ)
          ≤ (D : ℝ) ^ (0.01 : ℝ) * (D : ℝ) ^ (0.105 : ℝ) :=
            mul_le_mul hCBg_le hLMax_le (by positivity) (by positivity)
        _ = (D : ℝ) ^ (0.115 : ℝ) := hmul
    have h11_115 : (D : ℝ) ^ (0.11 : ℝ) ≤ (D : ℝ) ^ (0.115 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)
    have h115_125 : (D : ℝ) ^ (0.115 : ℝ) ≤ (D : ℝ) ^ (0.125 : ℝ) / 4 := by
      have hmul : (D : ℝ) ^ (0.115 : ℝ) * (D : ℝ) ^ (0.01 : ℝ) = (D : ℝ) ^ (0.125 : ℝ) := by
        rw [← Real.rpow_add hDpos]; norm_num
      have h4 : (4 : ℝ) ≤ (D : ℝ) ^ (0.01 : ℝ) := by linarith only [hD001]
      rw [le_div_iff₀ (by norm_num)]
      nlinarith only [hmul, h4, Real.rpow_pos_of_pos hDpos (0.115 : ℝ)]
    have h2_le : (2 : ℝ) ≤ (D : ℝ) ^ (0.125 : ℝ) / 2 := by
      have h1 : (D : ℝ) ^ (0.01 : ℝ) ≤ (D : ℝ) ^ (0.125 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)
      linarith only [hD001, h1]
    linarith only [hCL, hTStepMax_le, h11_115, h115_125, h2_le]
  have hROuter_le : (p.ROuter : ℝ) ≤ (D : ℝ) ^ (0.11 : ℝ) := by
    unfold CompeteParams.ROuter CompeteParams.RInner CompeteParams.rBg
    have hrBg_le : ((p.Dp1 / 20 : ℕ) : ℝ) ≤ (p.Dp1 : ℝ) := by
      exact_mod_cast Nat.div_le_self p.Dp1 20
    have h01_105 : (D : ℝ) ^ (0.1 : ℝ) ≤ (D : ℝ) ^ (0.105 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)
    have h105_11 : (D : ℝ) ^ (0.105 : ℝ) ≤ (D : ℝ) ^ (0.11 : ℝ) / 10 := by
      have hmul : (D : ℝ) ^ (0.105 : ℝ) * (D : ℝ) ^ (0.005 : ℝ) = (D : ℝ) ^ (0.11 : ℝ) := by
        rw [← Real.rpow_add hDpos]; norm_num
      have h10 : (10 : ℝ) ≤ (D : ℝ) ^ (0.005 : ℝ) := by linarith only [hD005]
      rw [le_div_iff₀ (by norm_num)]
      nlinarith only [hmul, h10, Real.rpow_pos_of_pos hDpos (0.105 : ℝ)]
    have h4_le : (4 : ℝ) ≤ (D : ℝ) ^ (0.105 : ℝ) := by
      have h1 : (D : ℝ) ^ (0.01 : ℝ) ≤ (D : ℝ) ^ (0.105 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)
      linarith only [hD001, h1]
    push_cast
    linarith only [hLMax_le, hrBg_le, hDp1_hi, h01_105, h105_11, h4_le]
  exact ⟨hCBg_le, hΔPipe_le, hROuter_le⟩

/-- Under `LargeDiamRegime`, `exp (-p.theta * p.TBase) ≤ n ^ (-(p.cIn + 10))`. -/
theorem largeDiam_exp_neg_theta_TBase_le {n D α c sBound : ℕ}
    (h : LargeDiamRegime n D c sBound) :
    let p := mkCompeteParams n D α c sBound
    Real.exp (-p.theta * p.TBase) ≤ (n : ℝ) ^ (-((p.cIn : ℝ) + 10)) := by
  intro p
  have hDpos : (0 : ℝ) < (D : ℝ) := by have := largeDiam_D_ge_1024 h; positivity
  have hu5 : (uBase n c : ℝ) ^ 5 ≤ (D : ℝ) ^ (0.0125 : ℝ) := by
    simpa [show (5 : ℝ) / 400 = (0.0125 : ℝ) by norm_num] using uBase_pow_le_rpow h 5
  have hu6000 : (6000 : ℝ) ≤ (uBase n c : ℝ) := by exact_mod_cast uBase_ge_6000 n c
  have hu_sq : (36 * 10 ^ 6 : ℝ) ≤ (uBase n c : ℝ) ^ 2 := by nlinarith
  have hu_4 : (10 ^ 12 : ℝ) ≤ (uBase n c : ℝ) ^ 4 := by nlinarith
  have hL_ge2 : 2 ≤ p.L := Nat.le_add_left 2 (Nat.clog 2 n)
  have hL_u : 200 * ((p.cIn : ℝ) + 3) * (p.L : ℝ) = (uBase n c : ℝ) := by
    change 200 * (((c + 12 : ℕ) : ℝ) + 3) * ((Nat.clog 2 n + 2 : ℕ) : ℝ) = (uBase n c : ℝ)
    unfold uBase; push_cast; ring
  have hjMax_le : (2 : ℝ) ^ p.jMax ≤ (D : ℝ) ^ (0.1 : ℝ) := pow_two_jMax_le_rpow h
  have hden_le : 1000 * p.C1 * (2 : ℝ) ^ p.jMax ≤ (D : ℝ) ^ (0.1125 : ℝ) := by
    unfold CompeteParams.C1
    have hl : (p.lamAlpha : ℝ) ≤ (p.L : ℝ) := by exact_mod_cast lamAlpha_le_L (α := α) h
    have hLu : (p.L : ℝ) ≤ (uBase n c : ℝ) := by
      have : (1 : ℝ) ≤ 200 * ((p.cIn : ℝ) + 3) := by linarith [Nat.cast_nonneg (α := ℝ) p.cIn]
      nlinarith
    have h1 : 1000 * ((10 ^ 8 : ℝ) * (p.lamAlpha : ℝ)) ≤ (uBase n c : ℝ) ^ 5 := by
      have h4 : (10 ^ 11 : ℝ) ≤ (uBase n c : ℝ) ^ 4 := by linarith
      have h5 : (10 ^ 11 : ℝ) * (uBase n c : ℝ) ≤ (uBase n c : ℝ) ^ 5 := by
        have : (uBase n c : ℝ) ^ 5 = (uBase n c : ℝ) ^ 4 * (uBase n c : ℝ) := by ring
        rw [this]; nlinarith
      nlinarith
    have hmul : (D : ℝ) ^ (0.0125 : ℝ) * (D : ℝ) ^ (0.1 : ℝ) = (D : ℝ) ^ (0.1125 : ℝ) := by
      rw [← Real.rpow_add hDpos]; norm_num
    calc 1000 * ((10 ^ 8 : ℝ) * (p.lamAlpha : ℝ)) * (2 : ℝ) ^ p.jMax
        ≤ (D : ℝ) ^ (0.0125 : ℝ) * (D : ℝ) ^ (0.1 : ℝ) :=
          mul_le_mul (h1.trans hu5) hjMax_le (by positivity) (by positivity)
      _ = (D : ℝ) ^ (0.1125 : ℝ) := hmul
  have hden_pos : 0 < 1000 * p.C1 * (2 : ℝ) ^ p.jMax := by
    have hlam_pos : (0 : ℝ) < (p.lamAlpha : ℝ) := by
      exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)
    unfold CompeteParams.C1; positivity
  have hprod_ge : ((p.cIn : ℝ) + 10) * (p.L : ℝ) ≤ p.theta * p.TBase := by
    unfold CompeteParams.theta CompeteParams.TBase
    have hpD : p.D = D := rfl
    rw [hpD, one_div, inv_mul_eq_div, le_div_iff₀ hden_pos]
    have hmul : (D : ℝ) ^ (0.0125 : ℝ) * (D : ℝ) ^ (0.1125 : ℝ) = (D : ℝ) ^ (0.125 : ℝ) := by
      rw [← Real.rpow_add hDpos]; norm_num
    have h1 : ((p.cIn : ℝ) + 10) * (p.L : ℝ) ≤ (D : ℝ) ^ (0.0125 : ℝ) := by
      have h2 : ((p.cIn : ℝ) + 10) * (p.L : ℝ) ≤ (uBase n c : ℝ) := by
        have : (p.L : ℝ) ≥ 2 := by exact_mod_cast hL_ge2
        nlinarith
      have h3 : (uBase n c : ℝ) ≤ (uBase n c : ℝ) ^ 5 := by
        have : (uBase n c : ℝ) ^ 5 = (uBase n c : ℝ) * (uBase n c : ℝ) ^ 4 := by ring
        nlinarith
      exact (h2.trans h3).trans hu5
    calc ((p.cIn : ℝ) + 10) * (p.L : ℝ) * (1000 * p.C1 * (2 : ℝ) ^ p.jMax)
        ≤ (D : ℝ) ^ (0.0125 : ℝ) * (D : ℝ) ^ (0.1125 : ℝ) :=
          mul_le_mul h1 hden_le (le_of_lt hden_pos) (by positivity)
      _ = (D : ℝ) ^ (0.125 : ℝ) := hmul
  have hexp_le : Real.exp (-p.theta * p.TBase) ≤
      Real.exp (-((p.cIn : ℝ) + 10) * (p.L : ℝ)) := by
    refine Real.exp_le_exp.mpr ?_
    linarith
  have hpL : p.L = Nat.clog 2 n + 2 := rfl
  rw [hpL] at hexp_le
  exact hexp_le.trans (exp_neg_mul_L_le_rpow h.hn (k := (p.cIn : ℝ) + 10) (by positivity))

private lemma exp_neg_le_rpow_of_cIn_L {n D α c sBound : ℕ} (h : LargeDiamRegime n D c sBound)
    {β x : ℝ} (hbx : 9 * (((mkCompeteParams n D α c sBound).cIn : ℝ) + 2) *
      ((mkCompeteParams n D α c sBound).L : ℝ) ≤ β * x) :
    Real.exp (-β * x) ≤ (n : ℝ) ^ (-(9 * (((mkCompeteParams n D α c sBound).cIn : ℝ) + 2))) := by
  let p := mkCompeteParams n D α c sBound
  have hpL : p.L = Nat.clog 2 n + 2 := rfl
  calc Real.exp (-β * x)
      ≤ Real.exp (-(9 * ((p.cIn : ℝ) + 2)) * ((Nat.clog 2 n + 2 : ℕ) : ℝ)) := by
        refine Real.exp_le_exp.mpr ?_
        rw [← hpL]; linarith
    _ ≤ (n : ℝ) ^ (-(9 * ((p.cIn : ℝ) + 2))) :=
        exp_neg_mul_L_le_rpow h.hn (k := 9 * ((p.cIn : ℝ) + 2)) (by positivity)

/-- Verify that under `LargeDiamRegime`, every fine scale `j ∈ scaleRange D` satisfies all three
truncation tail hypotheses of `thm_cprop_geom_of_mis` AND has `HasClusterGap` probability `≥ 0.85`
at radius `rFine j = 2 ^ j / 20`. -/
theorem largeDiam_fine_gap_and_tails {V : Type*} [Fintype V] {G : SimpleGraph V}
    {M : Finset V} (hM : Maximal G.IsIndepSet (M : Set V))
    {n D α c sBound : ℕ} (h : LargeDiamRegime n D c sBound) (hcard : Fintype.card V ≤ n) :
    let p := mkCompeteParams n D α c sBound
    (∀ j ∈ scaleRange D, 4 ≤ p.TFine j) ∧
    (∀ j ∈ scaleRange D,
      (M.card : ℝ) * Real.exp (-((2 : ℝ) ^ (-(j : ℝ))) * ((p.TFine j / 2 - 2 : ℕ) : ℝ)) ≤
        1 / 2) ∧
    (∀ j ∈ scaleRange D,
      ((p.TFine j + 1 : ℕ) : ℝ) * (M.card : ℝ) *
        Real.exp (-((2 : ℝ) ^ (-(j : ℝ))) * ((p.TFine j / 2 - 1 : ℕ) : ℝ)) ≤ 1) ∧
    (∀ j ∈ scaleRange D, ∀ v : V,
      (0.85 : ℝ) ≤ ((geomShiftTruncPMF M (CompeteParams.βFine j) (p.TFine j)).toOuterMeasure
        {g | HasClusterGap G M (fun w ↦ (g w).1) v (CompeteParams.rFine j)}).toReal) := by
  intro p
  have hDpos : (0 : ℝ) < (D : ℝ) := by have := largeDiam_D_ge_1024 h; positivity
  have hM_le : (M.card : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (Finset.card_le_univ M).trans hcard
  have hu4 : (uBase n c : ℝ) ^ 4 ≤ (D : ℝ) ^ (0.01 : ℝ) := by
    have := uBase_pow_le_rpow h 4
    simpa [show (4 : ℝ) / 400 = (0.01 : ℝ) by norm_num] using this
  have hu6000 : (6000 : ℝ) ≤ (uBase n c : ℝ) := by exact_mod_cast uBase_ge_6000 n c
  have hu_sq : (36 * 10 ^ 6 : ℝ) ≤ (uBase n c : ℝ) ^ 2 := by nlinarith
  have hu_4 : (10 ^ 12 : ℝ) ≤ (uBase n c : ℝ) ^ 4 := by nlinarith
  have hD001 : (10 ^ 12 : ℝ) ≤ (D : ℝ) ^ (0.01 : ℝ) := hu_4.trans hu4
  have hL_ge2 : 2 ≤ p.L := Nat.le_add_left 2 (Nat.clog 2 n)
  have hpL : p.L = Nat.clog 2 n + 2 := rfl
  have hpcIn : p.cIn = c + 12 := rfl
  have hL_u : 200 * ((p.cIn : ℝ) + 3) * (p.L : ℝ) = (uBase n c : ℝ) := by
    rw [hpcIn, hpL]; unfold uBase; push_cast; ring
  have hpow_ge : ∀ j ∈ scaleRange D, (1000 : ℝ) ≤ (2 : ℝ) ^ j := fun j hj ↦ by
    have h1 := (mem_scaleRange_pow_two_bounds h hj).1
    linarith
  have hT_half_ge : ∀ j ∈ scaleRange D,
      9 * ((p.cIn : ℝ) + 2) * (p.L : ℝ) ≤
        ((2 : ℝ) ^ (-(j : ℝ))) *
          (((p.TFine j - (2 * CompeteParams.rFine j + 6)) / 2 : ℕ) : ℝ) := by
    intro j hj
    have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
    have h2j_ge : 1000 ≤ 2 ^ j := by exact_mod_cast hpow_ge j hj
    have hnat : 9 * (p.cIn + 2) * p.L * 2 ^ j ≤
        (p.TFine j - (2 * CompeteParams.rFine j + 6)) / 2 := by
      unfold CompeteParams.TFine CompeteParams.rFine
      have hc14 : 14 ≤ p.cIn + 2 := by omega
      have h1 : 2 * (2 ^ j / 20) + 6 ≤ 2 ^ j := by omega
      have hA : 1 ≤ (p.cIn + 2) * p.L := by nlinarith
      have h2 : 19 * (p.cIn + 2) * p.L * 2 ^ j ≤
          20 * (p.cIn + 2) * p.L * 2 ^ j - (2 * (2 ^ j / 20) + 6) :=
        Nat.le_sub_of_add_le (by nlinarith)
      have h18 : 9 * (p.cIn + 2) * p.L * 2 ^ j * 2 ≤ 19 * (p.cIn + 2) * p.L * 2 ^ j := by
        rw [show 9 * (p.cIn + 2) * p.L * 2 ^ j * 2 = 18 * ((p.cIn + 2) * p.L * 2 ^ j) by ring,
          show 19 * (p.cIn + 2) * p.L * 2 ^ j = 19 * ((p.cIn + 2) * p.L * 2 ^ j) by ring]
        exact Nat.mul_le_mul_right ((p.cIn + 2) * p.L * 2 ^ j) (by omega)
      exact (Nat.le_div_iff_mul_le (by norm_num)).mpr (h18.trans h2)
    have hR : (9 * ((p.cIn : ℝ) + 2) * (p.L : ℝ)) * (2 : ℝ) ^ j ≤
        (((p.TFine j - (2 * CompeteParams.rFine j + 6)) / 2 : ℕ) : ℝ) := by
      have h1 : ((9 * (p.cIn + 2) * p.L * 2 ^ j : ℕ) : ℝ) ≤
          (((p.TFine j - (2 * CompeteParams.rFine j + 6)) / 2 : ℕ) : ℝ) := by
        exact_mod_cast hnat
      push_cast at h1; linarith only [h1]
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, inv_mul_eq_div, le_div_iff₀ h2j_pos]
    exact hR
  have hexp_tiny : ∀ j ∈ scaleRange D,
      ((p.TFine j + 1 : ℕ) : ℝ) * (M.card : ℝ) *
        Real.exp (-((2 : ℝ) ^ (-(j : ℝ))) *
          (((p.TFine j - (2 * CompeteParams.rFine j + 6)) / 2 : ℕ) : ℝ)) ≤ 1 / 100 := by
    intro j hj
    have h1 := hT_half_ge j hj
    have hexp1 : Real.exp (-((2 : ℝ) ^ (-(j : ℝ))) *
          (((p.TFine j - (2 * CompeteParams.rFine j + 6)) / 2 : ℕ) : ℝ)) ≤
        (n : ℝ) ^ (-(9 * ((p.cIn : ℝ) + 2))) :=
      exp_neg_le_rpow_of_cIn_L (α := α) h h1
    have hT_le_n2 : ((p.TFine j + 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ (2 : ℕ) := by
      have h2j_le : (2 : ℝ) ^ j ≤ (D : ℝ) ^ (0.1 : ℝ) := (mem_scaleRange_pow_two_bounds h hj).2
      have hD_le_n : (D : ℝ) ≤ (n : ℝ) := by exact_mod_cast h.hD_le
      have hD1 : (1 : ℝ) ≤ (D : ℝ) := by
        have := largeDiam_D_ge_1024 h; exact_mod_cast (by omega : 1 ≤ D)
      have h20 : 20 * ((p.cIn : ℝ) + 2) * (p.L : ℝ) ≤ (D : ℝ) ^ (0.01 : ℝ) := by
        have h20u : 20 * ((p.cIn : ℝ) + 2) * (p.L : ℝ) ≤ (uBase n c : ℝ) := by nlinarith
        have hu14 : (uBase n c : ℝ) ≤ (uBase n c : ℝ) ^ 4 := by
          have : (uBase n c : ℝ) ^ 4 = (uBase n c : ℝ) ^ 2 * (uBase n c : ℝ) ^ 2 := by ring
          nlinarith
        exact (h20u.trans hu14).trans hu4
      have hprod : (D : ℝ) ^ (0.01 : ℝ) * (D : ℝ) ^ (0.1 : ℝ) ≤ (D : ℝ) := by
        rw [← Real.rpow_add hDpos]
        calc (D : ℝ) ^ ((0.01 : ℝ) + 0.1) ≤ (D : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)
          _ = (D : ℝ) := Real.rpow_one _
      have hdef : ((p.TFine j + 1 : ℕ) : ℝ) =
          20 * ((p.cIn : ℝ) + 2) * (p.L : ℝ) * (2 : ℝ) ^ j + 1 := by
        simp only [CompeteParams.TFine]; push_cast; ring
      rw [hdef]
      have hprod2 : 20 * ((p.cIn : ℝ) + 2) * (p.L : ℝ) * (2 : ℝ) ^ j ≤ (D : ℝ) :=
        (mul_le_mul h20 h2j_le (by positivity) (by positivity)).trans hprod
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h.hn
      nlinarith
    have hprod_n : ((p.TFine j + 1 : ℕ) : ℝ) * (M.card : ℝ) *
        (n : ℝ) ^ (-(9 * ((p.cIn : ℝ) + 2))) ≤ (n : ℝ) ^ (-(10 : ℝ)) := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := by have := h.hn; positivity
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by have := h.hn; omega : 1 ≤ n)
      calc ((p.TFine j + 1 : ℕ) : ℝ) * (M.card : ℝ) * (n : ℝ) ^ (-(9 * ((p.cIn : ℝ) + 2)))
          ≤ (n : ℝ) ^ (2 : ℕ) * (n : ℝ) * (n : ℝ) ^ (-(9 * ((p.cIn : ℝ) + 2))) := by gcongr
        _ = (n : ℝ) ^ (3 - 9 * ((p.cIn : ℝ) + 2)) := by
            have h3 : (n : ℝ) ^ (2 : ℕ) * (n : ℝ) = (n : ℝ) ^ (3 : ℝ) := by
              rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
            rw [h3, ← Real.rpow_add hn_pos]; congr 1
        _ ≤ (n : ℝ) ^ (-(10 : ℝ)) := by
            refine Real.rpow_le_rpow_of_exponent_le hn1 ?_
            have : (12 : ℝ) ≤ (p.cIn : ℝ) := by rw [hpcIn]; push_cast; linarith
            linarith
    have hn10 : (n : ℝ) ^ (-(10 : ℝ)) ≤ 1 / 100 := by
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h.hn
      have h1 : (n : ℝ) ^ (-(10 : ℝ)) = ((n : ℝ) ^ (10 : ℕ))⁻¹ := by
        rw [Real.rpow_neg (by positivity), show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast]
      rw [h1, inv_eq_one_div]
      refine one_div_le_one_div_of_le (by norm_num) ?_
      have : (2 : ℝ) ^ (10 : ℕ) ≤ (n : ℝ) ^ (10 : ℕ) :=
        pow_le_pow_left₀ (by norm_num) hn2 10
      norm_num at this; linarith
    calc ((p.TFine j + 1 : ℕ) : ℝ) * (M.card : ℝ) *
          Real.exp (-((2 : ℝ) ^ (-(j : ℝ))) *
            (((p.TFine j - (2 * CompeteParams.rFine j + 6)) / 2 : ℕ) : ℝ))
        ≤ ((p.TFine j + 1 : ℕ) : ℝ) * (M.card : ℝ) *
            (n : ℝ) ^ (-(9 * ((p.cIn : ℝ) + 2))) := by gcongr
      _ ≤ (n : ℝ) ^ (-(10 : ℝ)) := hprod_n
      _ ≤ 1 / 100 := hn10
  refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_, fun j hj ↦ ?_, fun j hj v ↦ ?_⟩
  · unfold CompeteParams.TFine
    have h1 : 1 ≤ 2 ^ j := Nat.one_le_pow _ _ (by norm_num)
    have hc : 1 ≤ p.cIn + 2 := by omega
    have hA : 1 ≤ (p.cIn + 2) * p.L := by nlinarith
    nlinarith
  · have hle_idx : (p.TFine j - (2 * CompeteParams.rFine j + 6)) / 2 ≤ p.TFine j / 2 - 2 := by
      omega
    have hexp_mono :
        Real.exp (-((2 : ℝ) ^ (-(j : ℝ))) * ((p.TFine j / 2 - 2 : ℕ) : ℝ)) ≤
          Real.exp (-((2 : ℝ) ^ (-(j : ℝ))) *
            (((p.TFine j - (2 * CompeteParams.rFine j + 6)) / 2 : ℕ) : ℝ)) := by
      refine Real.exp_le_exp.mpr ?_
      have h2j : (0 : ℝ) ≤ (2 : ℝ) ^ (-(j : ℝ)) := by positivity
      have hcast : (((p.TFine j - (2 * CompeteParams.rFine j + 6)) / 2 : ℕ) : ℝ) ≤
          ((p.TFine j / 2 - 2 : ℕ) : ℝ) := by exact_mod_cast hle_idx
      nlinarith
    have h1leT : (1 : ℝ) ≤ ((p.TFine j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
    have ht := hexp_tiny j hj
    have hM0 : (0 : ℝ) ≤ (M.card : ℝ) := Nat.cast_nonneg _
    have he0 : 0 ≤ Real.exp (-((2 : ℝ) ^ (-(j : ℝ))) *
        (((p.TFine j - (2 * CompeteParams.rFine j + 6)) / 2 : ℕ) : ℝ)) :=
      le_of_lt (Real.exp_pos _)
    nlinarith [mul_le_mul_of_nonneg_left hexp_mono hM0]
  · have hle_idx : (p.TFine j - (2 * CompeteParams.rFine j + 6)) / 2 ≤ p.TFine j / 2 - 1 := by
      omega
    have hexp_mono :
        Real.exp (-((2 : ℝ) ^ (-(j : ℝ))) * ((p.TFine j / 2 - 1 : ℕ) : ℝ)) ≤
          Real.exp (-((2 : ℝ) ^ (-(j : ℝ))) *
            (((p.TFine j - (2 * CompeteParams.rFine j + 6)) / 2 : ℕ) : ℝ)) := by
      refine Real.exp_le_exp.mpr ?_
      have h2j : (0 : ℝ) ≤ (2 : ℝ) ^ (-(j : ℝ)) := by positivity
      have hcast : (((p.TFine j - (2 * CompeteParams.rFine j + 6)) / 2 : ℕ) : ℝ) ≤
          ((p.TFine j / 2 - 1 : ℕ) : ℝ) := by exact_mod_cast hle_idx
      nlinarith
    have ht := hexp_tiny j hj
    have hnn : 0 ≤ ((p.TFine j + 1 : ℕ) : ℝ) * (M.card : ℝ) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hexp_mono hnn]
  · have h2r6 : 2 * CompeteParams.rFine j + 6 ≤ p.TFine j := by
      unfold CompeteParams.TFine CompeteParams.rFine
      have h2j_ge : 1000 ≤ 2 ^ j := by exact_mod_cast hpow_ge j hj
      have hc : 1 ≤ p.cIn + 2 := by omega
      have hA : 1 ≤ (p.cIn + 2) * p.L := by nlinarith
      have hdiv : 2 * (2 ^ j / 20) + 6 ≤ 2 ^ j := by omega
      nlinarith
    have hgap := geomShiftTrunc_hasGap_prob_ge_of_mis hM (β := CompeteParams.βFine j)
      (by unfold CompeteParams.βFine; positivity) (p.TFine j) (CompeteParams.rFine j) h2r6 v
    have harg : CompeteParams.βFine j * ((2 * CompeteParams.rFine j + 3 : ℕ) : ℝ) ≤ 0.11 := by
      unfold CompeteParams.βFine CompeteParams.rFine
      rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]
      have h2j_ge := hpow_ge j hj
      have hdiv : ((2 ^ j / 20 : ℕ) : ℝ) ≤ (2 : ℝ) ^ j / 20 := by
        rw [le_div_iff₀ (by norm_num)]
        exact_mod_cast Nat.div_mul_le_self (2 ^ j) 20
      have h2r : ((2 * (2 ^ j / 20) + 3 : ℕ) : ℝ) ≤ 0.11 * (2 : ℝ) ^ j := by
        push_cast; linarith
      rw [inv_mul_eq_div, div_le_iff₀ (by positivity)]
      linarith
    have hexp_main : (0.89 : ℝ) ≤
        Real.exp (-CompeteParams.βFine j * ((2 * CompeteParams.rFine j + 3 : ℕ) : ℝ)) := by
      have h1 : Real.exp (-0.11) ≤
          Real.exp (-CompeteParams.βFine j * ((2 * CompeteParams.rFine j + 3 : ℕ) : ℝ)) :=
        Real.exp_le_exp.mpr (by linarith)
      have h2 : (0.89 : ℝ) ≤ Real.exp (-0.11) := by
        have := Real.add_one_le_exp (-0.11 : ℝ)
        linarith
      exact h2.trans h1
    have htail_le : (M.card : ℝ) * Real.exp (-CompeteParams.βFine j *
        (((p.TFine j - (2 * CompeteParams.rFine j + 6)) / 2 : ℕ) : ℝ)) ≤ 1 / 100 := by
      have ht := hexp_tiny j hj
      have h1leT : (1 : ℝ) ≤ ((p.TFine j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
      have hM0 : (0 : ℝ) ≤ (M.card : ℝ) := Nat.cast_nonneg _
      have he0 : 0 ≤ Real.exp (-((2 : ℝ) ^ (-(j : ℝ))) *
          (((p.TFine j - (2 * CompeteParams.rFine j + 6)) / 2 : ℕ) : ℝ)) :=
        le_of_lt (Real.exp_pos _)
      unfold CompeteParams.βFine
      nlinarith
    linarith

/-- Under `LargeDiamRegime`, every background clustering (`βBg = D ^ (-0.1)`, `TBg`) has
`HasClusterGap` probability `≥ 0.85` at radius `rBg`. -/
theorem largeDiam_bg_hasGap_prob_ge {V : Type*} [Fintype V] {G : SimpleGraph V}
    {M : Finset V} (hM : Maximal G.IsIndepSet (M : Set V))
    {n D α c sBound : ℕ} (h : LargeDiamRegime n D c sBound) (hcard : Fintype.card V ≤ n) :
    let p := mkCompeteParams n D α c sBound
    ∀ v : V,
      (0.85 : ℝ) ≤ ((geomShiftTruncPMF M p.βBg p.TBg).toOuterMeasure
        {g | HasClusterGap G M (fun w ↦ (g w).1) v p.rBg}).toReal := by
  intro p v
  have hDpos : (0 : ℝ) < (D : ℝ) := by have := largeDiam_D_ge_1024 h; positivity
  have hD1 : (1 : ℝ) ≤ (D : ℝ) := by
    have := largeDiam_D_ge_1024 h; exact_mod_cast (by omega : 1 ≤ D)
  have hM_le : (M.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.card_le_univ M).trans hcard
  have hu4 : (uBase n c : ℝ) ^ 4 ≤ (D : ℝ) ^ (0.01 : ℝ) := by
    simpa [show (4 : ℝ) / 400 = (0.01 : ℝ) by norm_num] using uBase_pow_le_rpow h 4
  have hu6000 : (6000 : ℝ) ≤ (uBase n c : ℝ) := by exact_mod_cast uBase_ge_6000 n c
  have hu_sq : (36 * 10 ^ 6 : ℝ) ≤ (uBase n c : ℝ) ^ 2 := by nlinarith
  have hD001 : (10 ^ 12 : ℝ) ≤ (D : ℝ) ^ (0.01 : ℝ) :=
    (by nlinarith : (10 ^ 12 : ℝ) ≤ (uBase n c : ℝ) ^ 4).trans hu4
  have hL_ge2 : 2 ≤ p.L := Nat.le_add_left 2 (Nat.clog 2 n)
  have hpL : p.L = Nat.clog 2 n + 2 := rfl
  have hpcIn : p.cIn = c + 12 := rfl
  have hpD : p.D = D := rfl
  have hDp1_lo : (D : ℝ) ^ (0.1 : ℝ) ≤ (p.Dp1 : ℝ) := Nat.le_ceil _
  have hD01_ge : (1000 : ℝ) ≤ (D : ℝ) ^ (0.1 : ℝ) := by
    have h1 : (D : ℝ) ^ (0.01 : ℝ) ≤ (D : ℝ) ^ (0.1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)
    linarith
  have hDp1_ge1000 : 1000 ≤ p.Dp1 := by exact_mod_cast hD01_ge.trans hDp1_lo
  have h2r6 : 2 * p.rBg + 6 ≤ p.TBg := by
    unfold CompeteParams.TBg CompeteParams.rBg
    have hc : 1 ≤ p.cIn + 2 := by omega
    have hA : 1 ≤ (p.cIn + 2) * p.L := by nlinarith
    have hdiv : 2 * (p.Dp1 / 20) + 6 ≤ p.Dp1 := by omega
    nlinarith
  have hβBg_pos : 0 < p.βBg := by unfold CompeteParams.βBg; rw [hpD]; positivity
  have hgap := geomShiftTrunc_hasGap_prob_ge_of_mis hM (β := p.βBg)
    hβBg_pos p.TBg p.rBg h2r6 v
  have harg : p.βBg * ((2 * p.rBg + 3 : ℕ) : ℝ) ≤ 0.11 := by
    unfold CompeteParams.βBg CompeteParams.rBg
    rw [hpD]
    have hdiv : ((p.Dp1 / 20 : ℕ) : ℝ) ≤ (p.Dp1 : ℝ) / 20 := by
      rw [le_div_iff₀ (by norm_num)]
      exact_mod_cast Nat.div_mul_le_self p.Dp1 20
    have hDp1_tight : (p.Dp1 : ℝ) ≤ (D : ℝ) ^ (0.1 : ℝ) + 1 := by
      have hlt : (p.Dp1 : ℝ) < (D : ℝ) ^ (0.1 : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
      linarith
    have h2r : ((2 * (p.Dp1 / 20) + 3 : ℕ) : ℝ) ≤ 0.11 * (D : ℝ) ^ (0.1 : ℝ) := by
      push_cast; linarith
    rw [Real.rpow_neg (le_of_lt hDpos), inv_mul_eq_div, div_le_iff₀ (by positivity)]
    linarith
  have hexp_main : (0.89 : ℝ) ≤ Real.exp (-p.βBg * ((2 * p.rBg + 3 : ℕ) : ℝ)) :=
    (by linarith [Real.add_one_le_exp (-0.11 : ℝ)] : (0.89 : ℝ) ≤ Real.exp (-0.11)).trans
      (Real.exp_le_exp.mpr (by linarith))
  have htail : (M.card : ℝ) *
      Real.exp (-p.βBg * (((p.TBg - (2 * p.rBg + 6)) / 2 : ℕ) : ℝ)) ≤ 1 / 100 := by
    have hnat : 9 * (p.cIn + 2) * p.L * p.Dp1 ≤ (p.TBg - (2 * p.rBg + 6)) / 2 := by
      unfold CompeteParams.TBg CompeteParams.rBg
      have hc : 14 ≤ p.cIn + 2 := by omega
      have h1 : 2 * (p.Dp1 / 20) + 6 ≤ p.Dp1 := by omega
      have hA : 1 ≤ (p.cIn + 2) * p.L := by nlinarith
      have h2 : 19 * (p.cIn + 2) * p.L * p.Dp1 ≤
          20 * (p.cIn + 2) * p.L * p.Dp1 - (2 * (p.Dp1 / 20) + 6) :=
        Nat.le_sub_of_add_le (by nlinarith)
      have h18 : 9 * (p.cIn + 2) * p.L * p.Dp1 * 2 ≤ 19 * (p.cIn + 2) * p.L * p.Dp1 := by
        rw [show 9 * (p.cIn + 2) * p.L * p.Dp1 * 2 = 18 * ((p.cIn + 2) * p.L * p.Dp1) by ring,
          show 19 * (p.cIn + 2) * p.L * p.Dp1 = 19 * ((p.cIn + 2) * p.L * p.Dp1) by ring]
        exact Nat.mul_le_mul_right ((p.cIn + 2) * p.L * p.Dp1) (by omega)
      exact (Nat.le_div_iff_mul_le (by norm_num)).mpr (h18.trans h2)
    have hR : 9 * ((p.cIn : ℝ) + 2) * (p.L : ℝ) ≤
        p.βBg * (((p.TBg - (2 * p.rBg + 6)) / 2 : ℕ) : ℝ) := by
      unfold CompeteParams.βBg
      rw [hpD, Real.rpow_neg (le_of_lt hDpos), inv_mul_eq_div, le_div_iff₀ (by positivity)]
      have h1 : ((9 * (p.cIn + 2) * p.L * p.Dp1 : ℕ) : ℝ) ≤
          (((p.TBg - (2 * p.rBg + 6)) / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
      push_cast at h1
      have hnn : 0 ≤ 9 * ((p.cIn : ℝ) + 2) * (p.L : ℝ) := by positivity
      nlinarith only [h1, hDp1_lo, hnn]
    have hexp1 : Real.exp (-p.βBg * (((p.TBg - (2 * p.rBg + 6)) / 2 : ℕ) : ℝ)) ≤
        (n : ℝ) ^ (-(9 * ((p.cIn : ℝ) + 2))) :=
      exp_neg_le_rpow_of_cIn_L (α := α) h hR
    have hn_pos : (0 : ℝ) < (n : ℝ) := by have := h.hn; positivity
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by have := h.hn; omega : 1 ≤ n)
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h.hn
    calc (M.card : ℝ) * Real.exp (-p.βBg * (((p.TBg - (2 * p.rBg + 6)) / 2 : ℕ) : ℝ))
        ≤ (n : ℝ) * (n : ℝ) ^ (-(9 * ((p.cIn : ℝ) + 2))) := by gcongr
      _ = (n : ℝ) ^ ((1 : ℝ) + -(9 * ((p.cIn : ℝ) + 2))) := by
          conv_lhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
          rw [← Real.rpow_add hn_pos]
      _ ≤ (n : ℝ) ^ (-(10 : ℝ)) := by
          refine Real.rpow_le_rpow_of_exponent_le hn1 ?_
          have hc12 : (12 : ℝ) ≤ (p.cIn : ℝ) := by
            have : 12 ≤ p.cIn := by rw [hpcIn]; omega
            exact_mod_cast this
          linarith only [hc12]
      _ ≤ 1 / 100 := by
          rw [Real.rpow_neg (by positivity), show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num,
            Real.rpow_natCast, inv_eq_one_div]
          refine one_div_le_one_div_of_le (by norm_num) ?_
          have : (2 : ℝ) ^ (10 : ℕ) ≤ (n : ℝ) ^ (10 : ℕ) :=
            pow_le_pow_left₀ (by norm_num) hn2 10
          norm_num at this; linarith
  linarith

/-- Under `LargeDiamRegime`, every coarse clustering (`βCoarse = D ^ (-0.5)`, `TCoarse`) has
`¬ HasClusterGap` probability `≤ D ^ (-0.1)` at radius `ROuter`. -/
theorem largeDiam_coarse_bad_prob_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    {M : Finset V} (hM : Maximal G.IsIndepSet (M : Set V))
    {n D α c sBound : ℕ} (h : LargeDiamRegime n D c sBound) (hcard : Fintype.card V ≤ n) :
    let p := mkCompeteParams n D α c sBound
    ∀ v : V,
      ((geomShiftTruncPMF M p.βCoarse p.TCoarse).toOuterMeasure
        {g | ¬ HasClusterGap G M (fun w ↦ (g w).1) v p.ROuter}).toReal ≤
          (D : ℝ) ^ (-(0.1 : ℝ)) := by
  intro p v
  have hDpos : (0 : ℝ) < (D : ℝ) := by have := largeDiam_D_ge_1024 h; positivity
  have hD1 : (1 : ℝ) ≤ (D : ℝ) := by
    have := largeDiam_D_ge_1024 h; exact_mod_cast (by omega : 1 ≤ D)
  have hM_le : (M.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.card_le_univ M).trans hcard
  have hu4 : (uBase n c : ℝ) ^ 4 ≤ (D : ℝ) ^ (0.01 : ℝ) := by
    simpa [show (4 : ℝ) / 400 = (0.01 : ℝ) by norm_num] using uBase_pow_le_rpow h 4
  have hu6000 : (6000 : ℝ) ≤ (uBase n c : ℝ) := by exact_mod_cast uBase_ge_6000 n c
  have hu_sq : (36 * 10 ^ 6 : ℝ) ≤ (uBase n c : ℝ) ^ 2 := by nlinarith
  have hD001 : (10 ^ 12 : ℝ) ≤ (D : ℝ) ^ (0.01 : ℝ) :=
    (by nlinarith : (10 ^ 12 : ℝ) ≤ (uBase n c : ℝ) ^ 4).trans hu4
  have hL_ge2 : 2 ≤ p.L := Nat.le_add_left 2 (Nat.clog 2 n)
  have hpL : p.L = Nat.clog 2 n + 2 := rfl
  have hpcIn : p.cIn = c + 12 := rfl
  have hpD : p.D = D := rfl
  have hDp5_lo : (D : ℝ) ^ (0.5 : ℝ) ≤ (p.Dp5 : ℝ) := Nat.le_ceil _
  have hROuter : (p.ROuter : ℝ) ≤ (D : ℝ) ^ (0.11 : ℝ) :=
    (largeDiam_CBg_ΔPipe_ROuter_le (α := α) h).2.2
  have h2r6_R : ((2 * p.ROuter + 6 : ℕ) : ℝ) ≤ (p.Dp5 : ℝ) := by
    have h11_5 : (D : ℝ) ^ (0.11 : ℝ) ≤ (D : ℝ) ^ (0.5 : ℝ) / 10 := by
      have hmul : (D : ℝ) ^ (0.11 : ℝ) * (D : ℝ) ^ (0.39 : ℝ) = (D : ℝ) ^ (0.5 : ℝ) := by
        rw [← Real.rpow_add hDpos]; norm_num
      have h10 : (10 : ℝ) ≤ (D : ℝ) ^ (0.39 : ℝ) := by
        have h1 : (D : ℝ) ^ (0.01 : ℝ) ≤ (D : ℝ) ^ (0.39 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)
        linarith
      rw [le_div_iff₀ (by norm_num)]
      nlinarith [Real.rpow_pos_of_pos hDpos (0.11 : ℝ)]
    have h6_le : (6 : ℝ) ≤ (D : ℝ) ^ (0.5 : ℝ) / 2 := by
      have h1 : (D : ℝ) ^ (0.01 : ℝ) ≤ (D : ℝ) ^ (0.5 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)
      linarith
    push_cast; linarith
  have h2r6 : 2 * p.ROuter + 6 ≤ p.TCoarse := by
    have h1 : 2 * p.ROuter + 6 ≤ p.Dp5 := by exact_mod_cast h2r6_R
    unfold CompeteParams.TCoarse
    have hc : 1 ≤ p.cIn + 2 := by omega
    have hA : 1 ≤ (p.cIn + 2) * p.L := by nlinarith
    nlinarith
  have hβC_pos : 0 < p.βCoarse := by unfold CompeteParams.βCoarse; rw [hpD]; positivity
  have hgap := geomShiftTrunc_hasGap_prob_ge_of_mis hM (β := p.βCoarse)
    hβC_pos p.TCoarse p.ROuter h2r6 v
  have hcompl :
      ((geomShiftTruncPMF M p.βCoarse p.TCoarse).toOuterMeasure
        {g | ¬ HasClusterGap G M (fun w ↦ (g w).1) v p.ROuter}).toReal =
      1 - ((geomShiftTruncPMF M p.βCoarse p.TCoarse).toOuterMeasure
        {g | HasClusterGap G M (fun w ↦ (g w).1) v p.ROuter}).toReal := by
    let μ := geomShiftTruncPMF M p.βCoarse p.TCoarse
    let E : Set (M → Fin (p.TCoarse + 1)) :=
      {g | HasClusterGap G M (fun w ↦ (g w).1) v p.ROuter}
    have hadd : μ.toOuterMeasure E + μ.toOuterMeasure Eᶜ = 1 := by
      rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply,
        ← Summable.tsum_add CompleteLattice.summable CompleteLattice.summable]
      have hpt : ∀ g, E.indicator (⇑μ) g + Eᶜ.indicator (⇑μ) g = μ g := fun g ↦ by
        by_cases hg : g ∈ E <;> simp [hg]
      simp_rw [hpt]
      exact μ.tsum_coe
    have hne : ∀ s, μ.toOuterMeasure s ≠ ⊤ := fun s ↦
      ne_of_lt (lt_of_le_of_lt (by
        calc μ.toOuterMeasure s ≤ μ.toOuterMeasure Set.univ :=
              MeasureTheory.OuterMeasure.mono _ (Set.subset_univ s)
          _ = 1 := by rw [PMF.toOuterMeasure_apply]; simp [μ.tsum_coe]) ENNReal.one_lt_top)
    have htr := congrArg ENNReal.toReal hadd
    rw [ENNReal.toReal_add (hne E) (hne Eᶜ), ENNReal.toReal_one] at htr
    have hce : Eᶜ = {g | ¬ HasClusterGap G M (fun w ↦ (g w).1) v p.ROuter} := rfl
    rw [hce] at htr; linarith
  rw [hcompl]
  have h1sub : 1 - Real.exp (-p.βCoarse * ((2 * p.ROuter + 3 : ℕ) : ℝ)) ≤
      p.βCoarse * ((2 * p.ROuter + 3 : ℕ) : ℝ) := by
    linarith [Real.add_one_le_exp (-p.βCoarse * ((2 * p.ROuter + 3 : ℕ) : ℝ))]
  have hmain_le : p.βCoarse * ((2 * p.ROuter + 3 : ℕ) : ℝ) ≤ (D : ℝ) ^ (-(0.1 : ℝ)) / 2 := by
    unfold CompeteParams.βCoarse
    rw [hpD, Real.rpow_neg (le_of_lt hDpos), inv_mul_eq_div,
      Real.rpow_neg (le_of_lt hDpos), inv_eq_one_div, div_div,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have h3_le : (3 : ℝ) ≤ (D : ℝ) ^ (0.11 : ℝ) := by
      have h1 : (D : ℝ) ^ (0.01 : ℝ) ≤ (D : ℝ) ^ (0.11 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)
      linarith only [hD001, h1]
    have h2r3 : ((2 * p.ROuter + 3 : ℕ) : ℝ) ≤ 3 * (D : ℝ) ^ (0.11 : ℝ) := by
      push_cast; linarith only [hROuter, h3_le]
    have hmul : (D : ℝ) ^ (0.11 : ℝ) * (D : ℝ) ^ (0.1 : ℝ) = (D : ℝ) ^ (0.21 : ℝ) := by
      rw [← Real.rpow_add hDpos]; norm_num
    have h21_5 : 6 * (D : ℝ) ^ (0.21 : ℝ) ≤ (D : ℝ) ^ (0.5 : ℝ) := by
      have hmul2 : (D : ℝ) ^ (0.21 : ℝ) * (D : ℝ) ^ (0.29 : ℝ) = (D : ℝ) ^ (0.5 : ℝ) := by
        rw [← Real.rpow_add hDpos]; norm_num
      have h6 : (6 : ℝ) ≤ (D : ℝ) ^ (0.29 : ℝ) := by
        have h1 : (D : ℝ) ^ (0.01 : ℝ) ≤ (D : ℝ) ^ (0.29 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)
        linarith only [hD001, h1]
      nlinarith only [hmul2, h6, Real.rpow_pos_of_pos hDpos (0.21 : ℝ)]
    have hprod : ((2 * p.ROuter + 3 : ℕ) : ℝ) * ((D : ℝ) ^ (0.1 : ℝ) * 2) ≤
        6 * ((D : ℝ) ^ (0.11 : ℝ) * (D : ℝ) ^ (0.1 : ℝ)) := by
      have h0 : 0 ≤ (D : ℝ) ^ (0.1 : ℝ) := by positivity
      nlinarith only [h2r3, h0]
    linarith only [hprod, hmul, h21_5]
  have htail_le : (M.card : ℝ) *
      Real.exp (-p.βCoarse * (((p.TCoarse - (2 * p.ROuter + 6)) / 2 : ℕ) : ℝ)) ≤
      (D : ℝ) ^ (-(0.1 : ℝ)) / 2 := by
    have h1 : 2 * p.ROuter + 6 ≤ p.Dp5 := by exact_mod_cast h2r6_R
    have hnat : 9 * (p.cIn + 2) * p.L * p.Dp5 ≤ (p.TCoarse - (2 * p.ROuter + 6)) / 2 := by
      unfold CompeteParams.TCoarse
      have hc : 14 ≤ p.cIn + 2 := by omega
      have hA : 1 ≤ (p.cIn + 2) * p.L := by nlinarith
      have h2 : 19 * (p.cIn + 2) * p.L * p.Dp5 ≤
          20 * (p.cIn + 2) * p.L * p.Dp5 - (2 * p.ROuter + 6) :=
        Nat.le_sub_of_add_le (by nlinarith)
      have h18 : 9 * (p.cIn + 2) * p.L * p.Dp5 * 2 ≤ 19 * (p.cIn + 2) * p.L * p.Dp5 := by
        rw [show 9 * (p.cIn + 2) * p.L * p.Dp5 * 2 = 18 * ((p.cIn + 2) * p.L * p.Dp5) by ring,
          show 19 * (p.cIn + 2) * p.L * p.Dp5 = 19 * ((p.cIn + 2) * p.L * p.Dp5) by ring]
        exact Nat.mul_le_mul_right ((p.cIn + 2) * p.L * p.Dp5) (by omega)
      exact (Nat.le_div_iff_mul_le (by norm_num)).mpr (h18.trans h2)
    have hR : 9 * ((p.cIn : ℝ) + 2) * (p.L : ℝ) ≤
        p.βCoarse * (((p.TCoarse - (2 * p.ROuter + 6)) / 2 : ℕ) : ℝ) := by
      unfold CompeteParams.βCoarse
      rw [hpD, Real.rpow_neg (le_of_lt hDpos), inv_mul_eq_div, le_div_iff₀ (by positivity)]
      have h1' : ((9 * (p.cIn + 2) * p.L * p.Dp5 : ℕ) : ℝ) ≤
          (((p.TCoarse - (2 * p.ROuter + 6)) / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
      push_cast at h1'
      have hnn : 0 ≤ 9 * ((p.cIn : ℝ) + 2) * (p.L : ℝ) := by positivity
      nlinarith only [h1', hDp5_lo, hnn]
    have hexp1 : Real.exp (-p.βCoarse * (((p.TCoarse - (2 * p.ROuter + 6)) / 2 : ℕ) : ℝ)) ≤
        (n : ℝ) ^ (-(9 * ((p.cIn : ℝ) + 2))) :=
      exp_neg_le_rpow_of_cIn_L (α := α) h hR
    have hn_pos : (0 : ℝ) < (n : ℝ) := by have := h.hn; positivity
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by have := h.hn; omega : 1 ≤ n)
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h.hn
    have hD_le_n : (D : ℝ) ≤ (n : ℝ) := by exact_mod_cast h.hD_le
    have hD_inv : (n : ℝ) ^ (-(2 : ℝ)) ≤ (D : ℝ) ^ (-(0.1 : ℝ)) / 2 := by
      rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity), inv_eq_one_div,
        inv_eq_one_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have hD1_le : (D : ℝ) ^ (0.1 : ℝ) ≤ (D : ℝ) := by
        calc (D : ℝ) ^ (0.1 : ℝ) ≤ (D : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)
          _ = (D : ℝ) := Real.rpow_one _
      rw [show (n : ℝ) ^ (2 : ℝ) = (n : ℝ) ^ (2 : ℕ) by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]]
      nlinarith
    calc (M.card : ℝ) *
          Real.exp (-p.βCoarse * (((p.TCoarse - (2 * p.ROuter + 6)) / 2 : ℕ) : ℝ))
        ≤ (n : ℝ) * (n : ℝ) ^ (-(9 * ((p.cIn : ℝ) + 2))) := by gcongr
      _ = (n : ℝ) ^ ((1 : ℝ) + -(9 * ((p.cIn : ℝ) + 2))) := by
          conv_lhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
          rw [← Real.rpow_add hn_pos]
      _ ≤ (n : ℝ) ^ (-(2 : ℝ)) := by
          refine Real.rpow_le_rpow_of_exponent_le hn1 ?_
          have hc12 : (12 : ℝ) ≤ (p.cIn : ℝ) := by
            have : 12 ≤ p.cIn := by rw [hpcIn]; omega
            exact_mod_cast this
          linarith only [hc12]
      _ ≤ (D : ℝ) ^ (-(0.1 : ℝ)) / 2 := hD_inv
  linarith only [hgap, h1sub, hmain_le, htail_le]

/-- Under `LargeDiamRegime`, the coarse shift cap satisfies `(p.TCoarse : ℝ) ≤ D ^ 0.505` and
`4 * p.TCoarse + 4 * p.ROuter + 7 ≤ D ^ 0.51`. -/
theorem largeDiam_TCoarse_le {n D α c sBound : ℕ} (h : LargeDiamRegime n D c sBound) :
    let p := mkCompeteParams n D α c sBound
    (p.TCoarse : ℝ) ≤ (D : ℝ) ^ (0.505 : ℝ) ∧
    ((4 * p.TCoarse + 4 * p.ROuter + 7 : ℕ) : ℝ) ≤ (D : ℝ) ^ (0.51 : ℝ) := by
  intro p
  obtain ⟨hDpos, hD1, hu2, hu6000, hD005, hL_u⟩ := largeDiam_real_setup (α := α) h
  have hDp5_hi : (p.Dp5 : ℝ) ≤ 2 * (D : ℝ) ^ (0.5 : ℝ) := by
    have hlt : (p.Dp5 : ℝ) < (D : ℝ) ^ (0.5 : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    have hge1 : (1 : ℝ) ≤ (D : ℝ) ^ (0.5 : ℝ) := Real.one_le_rpow hD1 (by norm_num)
    linarith
  have hTC : (p.TCoarse : ℝ) ≤ (D : ℝ) ^ (0.505 : ℝ) := by
    have hdef : (p.TCoarse : ℝ) = 20 * ((p.cIn : ℝ) + 2) * (p.L : ℝ) * (p.Dp5 : ℝ) := by
      simp only [CompeteParams.TCoarse]; push_cast; ring
    rw [hdef]
    have h1 : 40 * ((p.cIn : ℝ) + 2) * (p.L : ℝ) ≤ (uBase n c : ℝ) ^ 2 := by
      have hL2 : (2 : ℝ) ≤ (p.L : ℝ) := by exact_mod_cast Nat.le_add_left 2 (Nat.clog 2 n)
      have hcnn : (0 : ℝ) ≤ (p.cIn : ℝ) := Nat.cast_nonneg _
      nlinarith only [hL_u, hu6000, hL2, hcnn]
    have hmul : (D : ℝ) ^ (0.005 : ℝ) * (D : ℝ) ^ (0.5 : ℝ) = (D : ℝ) ^ (0.505 : ℝ) := by
      rw [← Real.rpow_add hDpos]; norm_num
    have hnn : 0 ≤ 20 * ((p.cIn : ℝ) + 2) * (p.L : ℝ) := by positivity
    calc 20 * ((p.cIn : ℝ) + 2) * (p.L : ℝ) * (p.Dp5 : ℝ)
        ≤ (40 * ((p.cIn : ℝ) + 2) * (p.L : ℝ)) * (D : ℝ) ^ (0.5 : ℝ) := by
          nlinarith only [hDp5_hi, hnn]
      _ ≤ (D : ℝ) ^ (0.005 : ℝ) * (D : ℝ) ^ (0.5 : ℝ) :=
          mul_le_mul_of_nonneg_right (h1.trans hu2) (by positivity)
      _ = (D : ℝ) ^ (0.505 : ℝ) := hmul
  refine ⟨hTC, ?_⟩
  have hROuter : (p.ROuter : ℝ) ≤ (D : ℝ) ^ (0.11 : ℝ) :=
    (largeDiam_CBg_ΔPipe_ROuter_le (α := α) h).2.2
  have h11_505 : (D : ℝ) ^ (0.11 : ℝ) ≤ (D : ℝ) ^ (0.505 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)
  have h7_le : (7 : ℝ) ≤ (D : ℝ) ^ (0.505 : ℝ) := by
    have h1 : (D : ℝ) ^ (0.005 : ℝ) ≤ (D : ℝ) ^ (0.505 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)
    linarith only [hD005, h1]
  have hmul : (D : ℝ) ^ (0.505 : ℝ) * (D : ℝ) ^ (0.005 : ℝ) = (D : ℝ) ^ (0.51 : ℝ) := by
    rw [← Real.rpow_add hDpos]; norm_num
  have h9 : (9 : ℝ) ≤ (D : ℝ) ^ (0.005 : ℝ) := by linarith only [hD005]
  push_cast
  nlinarith only [hTC, hROuter, h11_505, h7_le, hmul, h9, Real.rpow_pos_of_pos hDpos (0.505 : ℝ)]

end AsymptoticInequalities

end Papers.arxiv_2303_16832
