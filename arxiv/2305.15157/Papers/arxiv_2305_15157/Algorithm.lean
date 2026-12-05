/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yifan Shi, Yingqi Liu, Yan Sun, Zihao Lin,
   Li Shen, Xueqian Wang, Dacheng Tao, "Towards More Suitable Personalization in Federated
   Learning via Decentralized Partial Model Training", arXiv:2305.15157 (v1),
   https://arxiv.org/abs/2305.15157v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.MeasurableSpace.Defs
public import Papers.arxiv_2305_15157.GossipMatrix

import Mathlib.Tactic.Ring

/-!
# DFedAlt / DFedSalt Algorithms and Causal Block Index Sets

Formalizes Algorithm 1 for both DFedAlt (`useSAM = false`) and DFedSalt
(`useSAM = true`), together with the network-averaged shared model `dfedUBar` and the causal
sample index sets used with `TauCeti.Probability.blockSigma`.
-/

public section

noncomputable section

open MeasureTheory Finset
open scoped BigOperators

namespace Papers.arxiv_2305_15157

section Algorithm

/-- SAM adversarial perturbation `ε(g) = ρ * g / ‖g‖` (`0` when `g = 0`) from Algorithm 1,
Option II. -/
def samPerturb {U : Type*} [NormedAddCommGroup U] [SMul ℝ U] (ρ : ℝ) (g : U) : U :=
  (ρ / ‖g‖) • g

theorem samPerturb_def {U : Type*} [NormedAddCommGroup U] [SMul ℝ U] (ρ : ℝ) (g : U) :
    samPerturb ρ g = (ρ / ‖g‖) • g := by
  rfl

@[simp]
theorem samPerturb_zero_radius {U : Type*} [NormedAddCommGroup U] [Module ℝ U] (g : U) :
    samPerturb 0 g = 0 := by
  simp [samPerturb_def]

@[simp]
theorem samPerturb_zero_vec {U : Type*} [NormedAddCommGroup U] [Module ℝ U] (ρ : ℝ) :
    samPerturb ρ (0 : U) = 0 := by
  simp [samPerturb_def]

theorem norm_samPerturb_le {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {ρ : ℝ} (hρ : 0 ≤ ρ) (g : U) : ‖samPerturb ρ g‖ ≤ ρ := by
  rw [samPerturb_def, norm_smul, Real.norm_of_nonneg (div_nonneg hρ (norm_nonneg g))]
  by_cases hg : ‖g‖ = 0
  · simp [hg, hρ]
  · rw [div_mul_cancel₀ _ hg]

theorem norm_samPerturb_eq_of_ne_zero {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {ρ : ℝ} (hρ : 0 ≤ ρ) {g : U} (hg : g ≠ 0) : ‖samPerturb ρ g‖ = ρ := by
  rw [samPerturb_def, norm_smul, Real.norm_of_nonneg (div_nonneg hρ (norm_nonneg g)),
    div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hg)]

/-- Inner `v`-update SGD loop from Algorithm 1 (lines 4–7). -/
def vLocalIter {m : ℕ} {U : Type*} {V : Fin m → Type*}
    [∀ i, Sub (V i)] [∀ i, SMul ℝ (V i)] {Ωs : Fin m → Type*} {Ω : Type*}
    (stocGradV : (i : Fin m) → U → V i → Ωs i → V i)
    (ηv : ℝ) (uInit : Fin m → Ω → U) (vInit : (i : Fin m) → Ω → V i)
    (ξV : ℕ → (i : Fin m) → Ω → Ωs i) : ℕ → (i : Fin m) → Ω → V i
  | 0 => vInit
  | k + 1 => fun i ω ↦
      vLocalIter stocGradV ηv uInit vInit ξV k i ω -
        ηv • stocGradV i (uInit i ω) (vLocalIter stocGradV ηv uInit vInit ξV k i ω) (ξV k i ω)

@[simp]
theorem vLocalIter_zero {m : ℕ} {U : Type*} {V : Fin m → Type*}
    [∀ i, Sub (V i)] [∀ i, SMul ℝ (V i)] {Ωs : Fin m → Type*} {Ω : Type*}
    (stocGradV : (i : Fin m) → U → V i → Ωs i → V i)
    (ηv : ℝ) (uInit : Fin m → Ω → U) (vInit : (i : Fin m) → Ω → V i)
    (ξV : ℕ → (i : Fin m) → Ω → Ωs i) :
    vLocalIter stocGradV ηv uInit vInit ξV 0 = vInit := by
  rfl

theorem vLocalIter_succ {m : ℕ} {U : Type*} {V : Fin m → Type*}
    [∀ i, Sub (V i)] [∀ i, SMul ℝ (V i)] {Ωs : Fin m → Type*} {Ω : Type*}
    (stocGradV : (i : Fin m) → U → V i → Ωs i → V i)
    (ηv : ℝ) (uInit : Fin m → Ω → U) (vInit : (i : Fin m) → Ω → V i)
    (ξV : ℕ → (i : Fin m) → Ω → Ωs i) (k : ℕ) (i : Fin m) (ω : Ω) :
    vLocalIter stocGradV ηv uInit vInit ξV (k + 1) i ω =
      vLocalIter stocGradV ηv uInit vInit ξV k i ω -
        ηv • stocGradV i (uInit i ω) (vLocalIter stocGradV ηv uInit vInit ξV k i ω)
          (ξV k i ω) := by
  rfl

theorem vLocalIter_succ_fun {m : ℕ} {U : Type*} {V : Fin m → Type*}
    [∀ i, Sub (V i)] [∀ i, SMul ℝ (V i)] {Ωs : Fin m → Type*} {Ω : Type*}
    (stocGradV : (i : Fin m) → U → V i → Ωs i → V i)
    (ηv : ℝ) (uInit : Fin m → Ω → U) (vInit : (i : Fin m) → Ω → V i)
    (ξV : ℕ → (i : Fin m) → Ω → Ωs i) (k : ℕ) (i : Fin m) :
    vLocalIter stocGradV ηv uInit vInit ξV (k + 1) i = fun ω ↦
      vLocalIter stocGradV ηv uInit vInit ξV k i ω -
        ηv • stocGradV i (uInit i ω) (vLocalIter stocGradV ηv uInit vInit ξV k i ω)
          (ξV k i ω) := by
  rfl

/-- Single local `u`-update step for Option I (SGD, `useSAM = false`) or Option II (SAM,
`useSAM = true`) in Algorithm 1. -/
def uLocalStep {U V Ωs : Type*} [NormedAddCommGroup U] [SMul ℝ U]
    (useSAM : Bool) (ρ ηu : ℝ) (stocGradU : U → V → Ωs → U)
    (u : U) (v : V) (ξ : Ωs) : U :=
  let g := stocGradU u v ξ
  if useSAM then u - ηu • stocGradU (u + samPerturb ρ g) v ξ else u - ηu • g

theorem uLocalStep_def {U V Ωs : Type*} [NormedAddCommGroup U] [SMul ℝ U]
    (useSAM : Bool) (ρ ηu : ℝ) (stocGradU : U → V → Ωs → U)
    (u : U) (v : V) (ξ : Ωs) :
    uLocalStep useSAM ρ ηu stocGradU u v ξ =
      let g := stocGradU u v ξ
      if useSAM then u - ηu • stocGradU (u + samPerturb ρ g) v ξ else u - ηu • g := by
  rfl

@[simp]
theorem uLocalStep_false {U V Ωs : Type*} [NormedAddCommGroup U] [SMul ℝ U]
    (ρ ηu : ℝ) (stocGradU : U → V → Ωs → U) (u : U) (v : V) (ξ : Ωs) :
    uLocalStep false ρ ηu stocGradU u v ξ = u - ηu • stocGradU u v ξ := by
  rfl

@[simp]
theorem uLocalStep_true {U V Ωs : Type*} [NormedAddCommGroup U] [SMul ℝ U]
    (ρ ηu : ℝ) (stocGradU : U → V → Ωs → U) (u : U) (v : V) (ξ : Ωs) :
    uLocalStep true ρ ηu stocGradU u v ξ =
      u - ηu • stocGradU (u + samPerturb ρ (stocGradU u v ξ)) v ξ := by
  rfl

/-- Inner `u`-update loop from Algorithm 1 (lines 8–10). -/
def uLocalIter {m : ℕ} {U : Type*} [NormedAddCommGroup U] [SMul ℝ U]
    {V : Fin m → Type*} {Ωs : Fin m → Type*} {Ω : Type*}
    (useSAM : Bool) (ρ ηu : ℝ) (stocGradU : (i : Fin m) → U → V i → Ωs i → U)
    (uInit : Fin m → Ω → U) (vFixed : (i : Fin m) → Ω → V i)
    (ξU : ℕ → (i : Fin m) → Ω → Ωs i) : ℕ → Fin m → Ω → U
  | 0 => uInit
  | k + 1 => fun i ω ↦
      uLocalStep useSAM ρ ηu (stocGradU i)
        (uLocalIter useSAM ρ ηu stocGradU uInit vFixed ξU k i ω) (vFixed i ω) (ξU k i ω)

@[simp]
theorem uLocalIter_zero {m : ℕ} {U : Type*} [NormedAddCommGroup U] [SMul ℝ U]
    {V : Fin m → Type*} {Ωs : Fin m → Type*} {Ω : Type*}
    (useSAM : Bool) (ρ ηu : ℝ) (stocGradU : (i : Fin m) → U → V i → Ωs i → U)
    (uInit : Fin m → Ω → U) (vFixed : (i : Fin m) → Ω → V i)
    (ξU : ℕ → (i : Fin m) → Ω → Ωs i) :
    uLocalIter useSAM ρ ηu stocGradU uInit vFixed ξU 0 = uInit := by
  rfl

theorem uLocalIter_succ {m : ℕ} {U : Type*} [NormedAddCommGroup U] [SMul ℝ U]
    {V : Fin m → Type*} {Ωs : Fin m → Type*} {Ω : Type*}
    (useSAM : Bool) (ρ ηu : ℝ) (stocGradU : (i : Fin m) → U → V i → Ωs i → U)
    (uInit : Fin m → Ω → U) (vFixed : (i : Fin m) → Ω → V i)
    (ξU : ℕ → (i : Fin m) → Ω → Ωs i) (k : ℕ) (i : Fin m) (ω : Ω) :
    uLocalIter useSAM ρ ηu stocGradU uInit vFixed ξU (k + 1) i ω =
      uLocalStep useSAM ρ ηu (stocGradU i)
        (uLocalIter useSAM ρ ηu stocGradU uInit vFixed ξU k i ω) (vFixed i ω) (ξU k i ω) := by
  rfl

theorem uLocalIter_succ_false {m : ℕ} {U : Type*} [NormedAddCommGroup U] [SMul ℝ U]
    {V : Fin m → Type*} {Ωs : Fin m → Type*} {Ω : Type*}
    (ρ ηu : ℝ) (stocGradU : (i : Fin m) → U → V i → Ωs i → U)
    (uInit : Fin m → Ω → U) (vFixed : (i : Fin m) → Ω → V i)
    (ξU : ℕ → (i : Fin m) → Ω → Ωs i) (k : ℕ) (i : Fin m) :
    uLocalIter false ρ ηu stocGradU uInit vFixed ξU (k + 1) i = fun ω ↦
      uLocalIter false ρ ηu stocGradU uInit vFixed ξU k i ω -
        ηu • stocGradU i
          (uLocalIter false ρ ηu stocGradU uInit vFixed ξU k i ω) (vFixed i ω) (ξU k i ω) := by
  rfl

theorem uLocalIter_succ_true {m : ℕ} {U : Type*} [NormedAddCommGroup U] [SMul ℝ U]
    {V : Fin m → Type*} {Ωs : Fin m → Type*} {Ω : Type*}
    (ρ ηu : ℝ) (stocGradU : (i : Fin m) → U → V i → Ωs i → U)
    (uInit : Fin m → Ω → U) (vFixed : (i : Fin m) → Ω → V i)
    (ξU : ℕ → (i : Fin m) → Ω → Ωs i) (k : ℕ) (i : Fin m) :
    uLocalIter true ρ ηu stocGradU uInit vFixed ξU (k + 1) i = fun ω ↦
      let uCur := uLocalIter true ρ ηu stocGradU uInit vFixed ξU k i ω
      let g := stocGradU i uCur (vFixed i ω) (ξU k i ω)
      uCur - ηu • stocGradU i (uCur + samPerturb ρ g) (vFixed i ω) (ξU k i ω) := by
  rfl

/-- Outer communication-round recursion for Algorithm 1 (`DFedAlt` when `useSAM = false`,
`DFedSalt` when `useSAM = true`), returning `(u^t, v^t)`. Note the gossip sum in line 13
averages `W_{i,j} z^t_j` across neighbors (fixing the `z^t_i` typo in `05_algorithm.tex:53`). -/
def dfedRound {m : ℕ} {U : Type*} [NormedAddCommGroup U] [Module ℝ U]
    {V : Fin m → Type*} [∀ i, Sub (V i)] [∀ i, SMul ℝ (V i)]
    {Ωs : Fin m → Type*} {Ω : Type*}
    (useSAM : Bool) (ρ ηu ηv : ℝ) (Ku Kv : ℕ) (W : Matrix (Fin m) (Fin m) ℝ)
    (stocGradU : (i : Fin m) → U → V i → Ωs i → U)
    (stocGradV : (i : Fin m) → U → V i → Ωs i → V i)
    (u0 : Fin m → U) (v0 : (i : Fin m) → V i)
    (ξ : ∀ idx : ℕ × Bool × ℕ × Fin m, Ω → Ωs idx.2.2.2) :
    ℕ → (Fin m → Ω → U) × ((i : Fin m) → Ω → V i)
  | 0 => (fun i _ ↦ u0 i, fun i _ ↦ v0 i)
  | t + 1 =>
      let prev := dfedRound useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t
      let vNext := vLocalIter stocGradV ηv prev.1 prev.2 (fun k i ω ↦ ξ (t, false, k, i) ω) Kv
      let z := uLocalIter useSAM ρ ηu stocGradU prev.1 vNext (fun k i ω ↦ ξ (t, true, k, i) ω) Ku
      (fun i ω ↦ ∑ j : Fin m, W i j • z j ω, vNext)

theorem dfedRound_zero {m : ℕ} {U : Type*} [NormedAddCommGroup U] [Module ℝ U]
    {V : Fin m → Type*} [∀ i, Sub (V i)] [∀ i, SMul ℝ (V i)]
    {Ωs : Fin m → Type*} {Ω : Type*}
    (useSAM : Bool) (ρ ηu ηv : ℝ) (Ku Kv : ℕ) (W : Matrix (Fin m) (Fin m) ℝ)
    (stocGradU : (i : Fin m) → U → V i → Ωs i → U)
    (stocGradV : (i : Fin m) → U → V i → Ωs i → V i)
    (u0 : Fin m → U) (v0 : (i : Fin m) → V i)
    (ξ : ∀ idx : ℕ × Bool × ℕ × Fin m, Ω → Ωs idx.2.2.2) :
    dfedRound useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ 0 =
      (fun i _ ↦ u0 i, fun i _ ↦ v0 i) := by
  rfl

theorem dfedRound_succ {m : ℕ} {U : Type*} [NormedAddCommGroup U] [Module ℝ U]
    {V : Fin m → Type*} [∀ i, Sub (V i)] [∀ i, SMul ℝ (V i)]
    {Ωs : Fin m → Type*} {Ω : Type*}
    (useSAM : Bool) (ρ ηu ηv : ℝ) (Ku Kv : ℕ) (W : Matrix (Fin m) (Fin m) ℝ)
    (stocGradU : (i : Fin m) → U → V i → Ωs i → U)
    (stocGradV : (i : Fin m) → U → V i → Ωs i → V i)
    (u0 : Fin m → U) (v0 : (i : Fin m) → V i)
    (ξ : ∀ idx : ℕ × Bool × ℕ × Fin m, Ω → Ωs idx.2.2.2) (t : ℕ) :
    dfedRound useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) =
      let prev := dfedRound useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t
      let vNext := vLocalIter stocGradV ηv prev.1 prev.2 (fun k i ω ↦ ξ (t, false, k, i) ω) Kv
      let z := uLocalIter useSAM ρ ηu stocGradU prev.1 vNext
        (fun k i ω ↦ ξ (t, true, k, i) ω) Ku
      (fun i ω ↦ ∑ j : Fin m, W i j • z j ω, vNext) := by
  rfl

/-- Round-`t` shared model `uᵢᵗ` for client `i`. -/
def dfedU {m : ℕ} {U : Type*} [NormedAddCommGroup U] [Module ℝ U]
    {V : Fin m → Type*} [∀ i, Sub (V i)] [∀ i, SMul ℝ (V i)]
    {Ωs : Fin m → Type*} {Ω : Type*}
    (useSAM : Bool) (ρ ηu ηv : ℝ) (Ku Kv : ℕ) (W : Matrix (Fin m) (Fin m) ℝ)
    (stocGradU : (i : Fin m) → U → V i → Ωs i → U)
    (stocGradV : (i : Fin m) → U → V i → Ωs i → V i)
    (u0 : Fin m → U) (v0 : (i : Fin m) → V i)
    (ξ : ∀ idx : ℕ × Bool × ℕ × Fin m, Ω → Ωs idx.2.2.2) (t : ℕ) : Fin m → Ω → U :=
  (dfedRound useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t).1

/-- Round-`t` personal model `vᵢᵗ` for client `i`. -/
def dfedV {m : ℕ} {U : Type*} [NormedAddCommGroup U] [Module ℝ U]
    {V : Fin m → Type*} [∀ i, Sub (V i)] [∀ i, SMul ℝ (V i)]
    {Ωs : Fin m → Type*} {Ω : Type*}
    (useSAM : Bool) (ρ ηu ηv : ℝ) (Ku Kv : ℕ) (W : Matrix (Fin m) (Fin m) ℝ)
    (stocGradU : (i : Fin m) → U → V i → Ωs i → U)
    (stocGradV : (i : Fin m) → U → V i → Ωs i → V i)
    (u0 : Fin m → U) (v0 : (i : Fin m) → V i)
    (ξ : ∀ idx : ℕ × Bool × ℕ × Fin m, Ω → Ωs idx.2.2.2) (t : ℕ) : (i : Fin m) → Ω → V i :=
  (dfedRound useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t).2

/-- Local personal iterate `vᵢ^{t,k}` during round `t`. -/
def dfedVLocal {m : ℕ} {U : Type*} [NormedAddCommGroup U] [Module ℝ U]
    {V : Fin m → Type*} [∀ i, Sub (V i)] [∀ i, SMul ℝ (V i)]
    {Ωs : Fin m → Type*} {Ω : Type*}
    (useSAM : Bool) (ρ ηu ηv : ℝ) (Ku Kv : ℕ) (W : Matrix (Fin m) (Fin m) ℝ)
    (stocGradU : (i : Fin m) → U → V i → Ωs i → U)
    (stocGradV : (i : Fin m) → U → V i → Ωs i → V i)
    (u0 : Fin m → U) (v0 : (i : Fin m) → V i)
    (ξ : ∀ idx : ℕ × Bool × ℕ × Fin m, Ω → Ωs idx.2.2.2) (t k : ℕ) : (i : Fin m) → Ω → V i :=
  vLocalIter stocGradV ηv
    (dfedU useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t)
    (dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t)
    (fun s i ω ↦ ξ (t, false, s, i) ω) k

/-- Local shared iterate `uᵢ^{t,k}` during round `t`. -/
def dfedULocal {m : ℕ} {U : Type*} [NormedAddCommGroup U] [Module ℝ U]
    {V : Fin m → Type*} [∀ i, Sub (V i)] [∀ i, SMul ℝ (V i)]
    {Ωs : Fin m → Type*} {Ω : Type*}
    (useSAM : Bool) (ρ ηu ηv : ℝ) (Ku Kv : ℕ) (W : Matrix (Fin m) (Fin m) ℝ)
    (stocGradU : (i : Fin m) → U → V i → Ωs i → U)
    (stocGradV : (i : Fin m) → U → V i → Ωs i → V i)
    (u0 : Fin m → U) (v0 : (i : Fin m) → V i)
    (ξ : ∀ idx : ℕ × Bool × ℕ × Fin m, Ω → Ωs idx.2.2.2) (t k : ℕ) : Fin m → Ω → U :=
  uLocalIter useSAM ρ ηu stocGradU
    (dfedU useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t)
    (dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1))
    (fun s i ω ↦ ξ (t, true, s, i) ω) k

/-- Round-`t` network-averaged shared model `ūᵗ = (1/m) ∑ᵢ uᵢᵗ`. -/
def dfedUBar {m : ℕ} {U : Type*} [NormedAddCommGroup U] [Module ℝ U]
    {V : Fin m → Type*} [∀ i, Sub (V i)] [∀ i, SMul ℝ (V i)]
    {Ωs : Fin m → Type*} {Ω : Type*}
    (useSAM : Bool) (ρ ηu ηv : ℝ) (Ku Kv : ℕ) (W : Matrix (Fin m) (Fin m) ℝ)
    (stocGradU : (i : Fin m) → U → V i → Ωs i → U)
    (stocGradV : (i : Fin m) → U → V i → Ωs i → V i)
    (u0 : Fin m → U) (v0 : (i : Fin m) → V i)
    (ξ : ∀ idx : ℕ × Bool × ℕ × Fin m, Ω → Ωs idx.2.2.2) (t : ℕ) (ω : Ω) : U :=
  (m : ℝ)⁻¹ • ∑ i : Fin m, dfedU useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω

section AlgorithmAPI

variable {m : ℕ} {U : Type*} [NormedAddCommGroup U] [Module ℝ U]
  {V : Fin m → Type*} [∀ i, Sub (V i)] [∀ i, SMul ℝ (V i)]
  {Ωs : Fin m → Type*} {Ω : Type*}
  {useSAM : Bool} {ρ ηu ηv : ℝ} {Ku Kv : ℕ} {W : Matrix (Fin m) (Fin m) ℝ}
  {stocGradU : (i : Fin m) → U → V i → Ωs i → U}
  {stocGradV : (i : Fin m) → U → V i → Ωs i → V i}
  {u0 : Fin m → U} {v0 : (i : Fin m) → V i}
  {ξ : ∀ idx : ℕ × Bool × ℕ × Fin m, Ω → Ωs idx.2.2.2}

theorem dfedU_zero (i : Fin m) (ω : Ω) :
    dfedU useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ 0 i ω = u0 i := by
  rfl

theorem dfedU_zero_fun (i : Fin m) :
    dfedU useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ 0 i = fun _ ↦ u0 i := by
  rfl

theorem dfedV_zero (i : Fin m) (ω : Ω) :
    dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ 0 i ω = v0 i := by
  rfl

theorem dfedV_zero_fun (i : Fin m) :
    dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ 0 i = fun _ ↦ v0 i := by
  rfl

theorem dfedV_succ (t : ℕ) :
    dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) =
      dfedVLocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t Kv := by
  rfl

theorem dfedU_succ (t : ℕ) (i : Fin m) (ω : Ω) :
    dfedU useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) i ω =
      ∑ j : Fin m, W i j •
        dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t Ku j ω := by
  rfl

theorem dfedU_succ_fun (t : ℕ) (i : Fin m) :
    dfedU useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) i = fun ω ↦
      ∑ j : Fin m, W i j •
        dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t Ku j ω := by
  rfl

theorem dfedVLocal_def (t k : ℕ) :
    dfedVLocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t k =
      vLocalIter stocGradV ηv
        (dfedU useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t)
        (dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t)
        (fun s i ω ↦ ξ (t, false, s, i) ω) k := by
  rfl

theorem dfedVLocal_zero (t : ℕ) :
    dfedVLocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t 0 =
      dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t := by
  rfl

theorem dfedVLocal_succ (t k : ℕ) (i : Fin m) (ω : Ω) :
    dfedVLocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t (k + 1) i ω =
      dfedVLocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t k i ω -
        ηv • stocGradV i
          (dfedU useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω)
          (dfedVLocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t k i ω)
          (ξ (t, false, k, i) ω) := by
  rfl

theorem dfedULocal_def (t k : ℕ) :
    dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t k =
      uLocalIter useSAM ρ ηu stocGradU
        (dfedU useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t)
        (dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1))
        (fun s i ω ↦ ξ (t, true, s, i) ω) k := by
  rfl

theorem dfedULocal_zero (t : ℕ) :
    dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t 0 =
      dfedU useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t := by
  rfl

theorem dfedULocal_succ (t k : ℕ) (i : Fin m) (ω : Ω) :
    dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t (k + 1) i ω =
      uLocalStep useSAM ρ ηu (stocGradU i)
        (dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t k i ω)
        (dfedV useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) i ω)
        (ξ (t, true, k, i) ω) := by
  rfl

theorem dfedUBar_def (t : ℕ) (ω : Ω) :
    dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t ω =
      (m : ℝ)⁻¹ • ∑ i : Fin m,
        dfedU useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω := by
  rfl

theorem dfedUBar_fun (t : ℕ) :
    dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t = fun ω ↦
      (m : ℝ)⁻¹ • ∑ i : Fin m,
        dfedU useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t i ω := by
  rfl

theorem dfedUBar_zero [NeZero m] (hconst : ∀ i j : Fin m, u0 i = u0 j) (i0 : Fin m) (ω : Ω) :
    dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ 0 ω = u0 i0 := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  rw [dfedUBar_def]
  have hsum : ∑ i : Fin m, dfedU useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ 0 i ω =
      (m : ℝ) • u0 i0 := by
    calc ∑ i : Fin m, dfedU useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ 0 i ω
        = ∑ _i : Fin m, u0 i0 := Finset.sum_congr rfl fun i _ ↦ by
            rw [dfedU_zero]; exact hconst i i0
      _ = m • u0 i0 := by rw [Finset.sum_const, Finset.card_fin]
      _ = (m : ℝ) • u0 i0 := (Nat.cast_smul_eq_nsmul ℝ m (u0 i0)).symm
  rw [hsum, smul_smul, inv_mul_cancel₀ hm_ne, one_smul]

theorem dfedUBar_succ {G : SimpleGraph (Fin m)} (hW : IsPaperGossipMatrix G W)
    (t : ℕ) (ω : Ω) :
    dfedUBar useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) ω =
      (m : ℝ)⁻¹ • ∑ j : Fin m,
        dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t Ku j ω := by
  rw [dfedUBar_def]
  congr 1
  calc ∑ i : Fin m, dfedU useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ (t + 1) i ω
      = ∑ i : Fin m, ∑ j : Fin m, W i j •
          dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t Ku j ω := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          exact dfedU_succ t i ω
    _ = ∑ j : Fin m, ∑ i : Fin m, W i j •
          dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t Ku j ω :=
        Finset.sum_comm
    _ = ∑ j : Fin m, (∑ i : Fin m, W i j) •
          dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t Ku j ω := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Finset.sum_smul]
    _ = ∑ j : Fin m,
          dfedULocal useSAM ρ ηu ηv Ku Kv W stocGradU stocGradV u0 v0 ξ t Ku j ω := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hW.col_sum j, one_smul]

end AlgorithmAPI

end Algorithm

section FiltrationBlocks

/-- Causal sample index set strictly before communication round `t`. -/
def beforeRound (m t : ℕ) : Set (ℕ × Bool × ℕ × Fin m) :=
  {idx | idx.1 < t}

theorem beforeRound_def (m t : ℕ) :
    beforeRound m t = {idx : ℕ × Bool × ℕ × Fin m | idx.1 < t} := by
  rfl

/-- Causal sample index set strictly before local `v`-step `k` of round `t`. -/
def beforeVStep (m t k : ℕ) : Set (ℕ × Bool × ℕ × Fin m) :=
  {idx | idx.1 < t ∨ (idx.1 = t ∧ idx.2.1 = false ∧ idx.2.2.1 < k)}

theorem beforeVStep_def (m t k : ℕ) :
    beforeVStep m t k =
      {idx : ℕ × Bool × ℕ × Fin m | idx.1 < t ∨ (idx.1 = t ∧ idx.2.1 = false ∧ idx.2.2.1 < k)} := by
  rfl

/-- Causal sample index set after the entire local `v`-phase of round `t`. -/
def afterVPhase (m t : ℕ) : Set (ℕ × Bool × ℕ × Fin m) :=
  {idx | idx.1 < t ∨ (idx.1 = t ∧ idx.2.1 = false)}

theorem afterVPhase_def (m t : ℕ) :
    afterVPhase m t =
      {idx : ℕ × Bool × ℕ × Fin m | idx.1 < t ∨ (idx.1 = t ∧ idx.2.1 = false)} := by
  rfl

/-- Causal sample index set strictly before local `u`-step `k` of round `t`. -/
def beforeUStep (m t k : ℕ) : Set (ℕ × Bool × ℕ × Fin m) :=
  {idx | idx.1 < t ∨ (idx.1 = t ∧ (idx.2.1 = false ∨ idx.2.2.1 < k))}

theorem beforeUStep_def (m t k : ℕ) :
    beforeUStep m t k =
      {idx : ℕ × Bool × ℕ × Fin m |
        idx.1 < t ∨ (idx.1 = t ∧ (idx.2.1 = false ∨ idx.2.2.1 < k))} := by
  rfl

theorem beforeRound_subset_beforeVStep (m t k : ℕ) : beforeRound m t ⊆ beforeVStep m t k := by
  intro idx h
  exact Or.inl h

theorem beforeVStep_zero (m t : ℕ) : beforeVStep m t 0 = beforeRound m t := by
  ext idx
  simp [beforeVStep_def, beforeRound_def]

theorem beforeVStep_subset_succ (m t k : ℕ) : beforeVStep m t k ⊆ beforeVStep m t (k + 1) := by
  rintro idx (h | ⟨ht, hf, hk⟩)
  · exact Or.inl h
  · exact Or.inr ⟨ht, hf, Nat.lt_succ_of_lt hk⟩

theorem beforeVStep_subset_afterVPhase (m t k : ℕ) :
    beforeVStep m t k ⊆ afterVPhase m t := by
  rintro idx (h | ⟨ht, hf, _⟩)
  · exact Or.inl h
  · exact Or.inr ⟨ht, hf⟩

theorem afterVPhase_subset_beforeUStep (m t k : ℕ) :
    afterVPhase m t ⊆ beforeUStep m t k := by
  rintro idx (h | ⟨ht, hf⟩)
  · exact Or.inl h
  · exact Or.inr ⟨ht, Or.inl hf⟩

theorem beforeUStep_zero (m t : ℕ) : beforeUStep m t 0 = afterVPhase m t := by
  ext idx
  simp [beforeUStep_def, afterVPhase_def]

theorem beforeUStep_subset_succ (m t k : ℕ) : beforeUStep m t k ⊆ beforeUStep m t (k + 1) := by
  rintro idx (h | ⟨ht, hk⟩)
  · exact Or.inl h
  · rcases hk with hf | hk'
    · exact Or.inr ⟨ht, Or.inl hf⟩
    · exact Or.inr ⟨ht, Or.inr (Nat.lt_succ_of_lt hk')⟩

theorem beforeUStep_subset_beforeRound_succ (m t k : ℕ) :
    beforeUStep m t k ⊆ beforeRound m (t + 1) := by
  rintro idx (h | ⟨ht, _⟩)
  · exact Nat.lt_succ_of_lt h
  · change idx.1 < t + 1
    rw [ht]
    exact Nat.lt_succ_self t

theorem mem_beforeVStep_succ_of_vStep (m t k : ℕ) (i : Fin m) :
    (t, false, k, i) ∈ beforeVStep m t (k + 1) :=
  Or.inr ⟨rfl, rfl, Nat.lt_succ_self k⟩

theorem mem_beforeUStep_succ_of_uStep (m t k : ℕ) (i : Fin m) :
    (t, true, k, i) ∈ beforeUStep m t (k + 1) :=
  Or.inr ⟨rfl, Or.inr (Nat.lt_succ_self k)⟩

theorem disjoint_beforeVStep_singleton (m t k : ℕ) (i : Fin m) :
    Disjoint (beforeVStep m t k) {(t, false, k, i)} := by
  rw [Set.disjoint_singleton_right]
  rintro (h | ⟨_, _, hk⟩) <;> dsimp only at * <;> omega

theorem disjoint_beforeUStep_singleton (m t k : ℕ) (i : Fin m) :
    Disjoint (beforeUStep m t k) {(t, true, k, i)} := by
  rw [Set.disjoint_singleton_right]
  rintro (h | ⟨_, hf | hk⟩) <;> dsimp only at *
  · omega
  · contradiction
  · omega

end FiltrationBlocks

end Papers.arxiv_2305_15157
