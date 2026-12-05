module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexandre Magueresse and Santiago Badia, "Adaptive quadratures for nonlinear approximation of
low-dimensional PDEs using smooth neural networks", arXiv:2303.11617,
https://arxiv.org/abs/2303.11617. Original paper copyright (c) 2023 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Papers.arxiv_2303_11617.CPWLisation

import PaperLib.Topology.PL.Lipschitz

/-!
# CPWL Approximation Space `\mathcal{A}_n(\rho)` (`arXiv:2303.11617`, §4.2, §4.4)

Formalization of the CPWL tangent-approximation space `\mathcal{A}_n(\rho)`, best `L^p`
approximant predicate `\pi_{n,p}[\rho]`, piecewise-affine / Lipschitz regularity of
`cpwlFromNodes`, and concrete memberships
`\mathrm{ReLU} \in \mathcal{A}_2(\mathrm{ReLU}_\varepsilon)` and
`hardTanh \in \mathcal{A}_3(\tanh)`.

## Main declarations

- **Nodes & piecewise-affine gluing**: `TangentNodes`, `TangentNodes.knot`,
  `TangentNodes.pieceInterval`, `cpwlFromNodes`, `cpwlFromNodes_eq_on_pieceInterval`,
  `isPiecewiseAffineOn_cpwlFromNodes`, `continuous_cpwlFromNodes`, `lipschitzWith_cpwlFromNodes`,
  `cpwlFromNodes_eq_twoTangentApprox`.
- **Approximation space & examples**: `cpwlApproxSpace`, `IsBestLpApprox`, `hardTanh`,
  `relu_mem_cpwlApproxSpace_reluSmoothSqrt`, `hardTanh_mem_cpwlApproxSpace_tanh`.

## Source correspondence

- `src/4.cpwlisation.tex`: lines 42–54, 95–99
  (`\mathcal{S}_n(\rho)`, `\mathcal{A}_n(\rho)`, `\pi_{n, p}[\rho]`,
  `ReLU ∈ \mathcal{A}_2(\mathrm{ReLU}_\varepsilon)`, `hardTanh ∈ \mathcal{A}_3(\tanh)`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2303_11617

open Filter MeasureTheory Set
open scoped ENNReal

/-! ### Approximation Space `\mathcal{A}_n(\rho)` and Tangent Node Sequences -/

section ApproxSpace

/-- Increasing tangent-node sequence `S : Fin n → EReal` (`n ≥ 2`) with `S 0 = -∞`,
`S (last) = +∞`, containing all extended boundary zeros `Z(ρ)`
(Definition 1 / `\mathcal{S}_n(\rho)`). -/
structure TangentNodes (ρ : ℝ → ℝ) (n : ℕ) where
  /-- At least two nodes (`-∞` and `+∞`). -/
  two_le : 2 ≤ n
  /-- Strictly increasing extended nodes. -/
  nodes : Fin n → EReal
  /-- Strict monotonicity of `nodes`. -/
  strictMono_nodes : StrictMono nodes
  /-- First endpoint is `-∞`. -/
  nodes_zero : nodes ⟨0, by omega⟩ = ⊥
  /-- Last endpoint is `+∞`. -/
  nodes_last : nodes ⟨n - 1, Nat.sub_lt (by omega) zero_lt_one⟩ = ⊤
  /-- `nodes` contains `Z(ρ) = extZeroSet ρ`. -/
  extZeroSet_subset : extZeroSet ρ ⊆ Set.range nodes

namespace TangentNodes

lemma disjoint_erealIoo_zeroFrontier {ρ : ℝ → ℝ} {n : ℕ} (S : TangentNodes ρ n)
    (k : Fin (n - 1)) :
    Disjoint (erealIoo (S.nodes ⟨k, by have := S.two_le; omega⟩)
      (S.nodes ⟨k + 1, by have := S.two_le; omega⟩)) (zeroFrontier ρ) := by
  refine Set.disjoint_left.mpr fun z hz hzF ↦ ?_
  have hzZ : (z : EReal) ∈ extZeroSet ρ := (coe_mem_extZeroSet_iff ρ z).mpr hzF
  obtain ⟨m, hm⟩ := S.extZeroSet_subset hzZ
  have hlt1 : (⟨k, by have := S.two_le; omega⟩ : Fin n) < m :=
    S.strictMono_nodes.lt_iff_lt.mp (hm ▸ hz.1)
  have hlt2 : m < (⟨k + 1, by have := S.two_le; omega⟩ : Fin n) :=
    S.strictMono_nodes.lt_iff_lt.mp (hm ▸ hz.2)
  change (k : ℕ) < m.1 at hlt1
  change m.1 < (k : ℕ) + 1 at hlt2
  omega

/-- The `k`-th tangent breakpoint `c_k = safeTangentCross ρ S_k S_{k+1}` (`0 ≤ k < n - 1`). -/
def knot {ρ : ℝ → ℝ} {n : ℕ} (S : TangentNodes ρ n) (k : Fin (n - 1)) : ℝ :=
  safeTangentCross ρ (S.nodes ⟨k, by have := S.two_le; omega⟩)
    (S.nodes ⟨k + 1, by have := S.two_le; omega⟩)

lemma knot_mem_erealIoo {α : ℝ} {ρ : ℝ → ℝ} (hα : 0 < α) (hρ : InAsymptoticClass α ρ)
    {n : ℕ} (S : TangentNodes ρ n) (k : Fin (n - 1)) :
    S.knot k ∈ erealIoo (S.nodes ⟨k, by have := S.two_le; omega⟩)
      (S.nodes ⟨k + 1, by have := S.two_le; omega⟩) :=
  safeTangentCross_mem_erealIoo hα hρ
    (S.strictMono_nodes (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k)))
    (S.disjoint_erealIoo_zeroFrontier k)

lemma strictMono_knot {α : ℝ} {ρ : ℝ → ℝ} (hα : 0 < α) (hρ : InAsymptoticClass α ρ)
    {n : ℕ} (S : TangentNodes ρ n) : StrictMono S.knot := by
  intro i j hij
  have hi := S.knot_mem_erealIoo hα hρ i
  have hj := S.knot_mem_erealIoo hα hρ j
  have hle : S.nodes ⟨i + 1, by have := S.two_le; omega⟩ ≤
      S.nodes ⟨j, by have := S.two_le; omega⟩ :=
    S.strictMono_nodes.le_iff_le.mpr (Fin.mk_le_mk.mpr hij)
  exact EReal.coe_lt_coe_iff.mp (lt_trans (lt_of_lt_of_le hi.2 hle) hj.1)

/-- Closed polyhedral interval `I_i` on which piece `i : Fin n` of `cpwlFromNodes S` equals
`extTangent ρ (S.nodes i)`. -/
def pieceInterval {ρ : ℝ → ℝ} {n : ℕ} (S : TangentNodes ρ n) (i : Fin n) : Set ℝ :=
  if _ : i.1 = 0 then Set.Iic (S.knot ⟨0, by have := S.two_le; omega⟩)
  else if _ : i.1 = n - 1 then Set.Ici (S.knot ⟨n - 2, by have := S.two_le; omega⟩)
  else Set.Icc (S.knot ⟨i.1 - 1, by omega⟩) (S.knot ⟨i.1, by omega⟩)

lemma isConvexPolyhedron_pieceInterval {ρ : ℝ → ℝ} {n : ℕ} (S : TangentNodes ρ n) (i : Fin n) :
    TauCeti.IsConvexPolyhedron (S.pieceInterval i) := by
  dsimp [pieceInterval]
  split_ifs
  · exact TauCeti.isConvexPolyhedron_Iic _
  · exact TauCeti.isConvexPolyhedron_Ici _
  · exact TauCeti.isConvexPolyhedron_Icc _ _

lemma pieceInterval_of_zero {ρ : ℝ → ℝ} {n : ℕ} (S : TangentNodes ρ n) {i : Fin n} (hi : i.1 = 0) :
    S.pieceInterval i = Set.Iic (S.knot ⟨0, by have := S.two_le; omega⟩) := by
  dsimp [pieceInterval]
  split_ifs
  rfl

lemma pieceInterval_of_last {ρ : ℝ → ℝ} {n : ℕ} (S : TangentNodes ρ n) {i : Fin n}
    (hi : i.1 = n - 1) :
    S.pieceInterval i = Set.Ici (S.knot ⟨n - 2, by have := S.two_le; omega⟩) := by
  have := S.two_le
  dsimp [pieceInterval]
  split_ifs <;> first | rfl | omega

lemma pieceInterval_of_mid {ρ : ℝ → ℝ} {n : ℕ} (S : TangentNodes ρ n) {i : Fin n}
    (hi0 : i.1 ≠ 0) (hilast : i.1 ≠ n - 1) :
    S.pieceInterval i =
      Set.Icc (S.knot ⟨i.1 - 1, by have := S.two_le; have := i.isLt; omega⟩)
        (S.knot ⟨i.1, by have := S.two_le; have := i.isLt; omega⟩) := by
  dsimp [pieceInterval]
  split_ifs <;> first | rfl | omega

end TangentNodes

/-- CPWL tangent-interpolating function `ℝ → ℝ` built from a node tuple `S : TangentNodes ρ n`,
matching `T[ρ, S_k]` on `[c_{k-1}, c_k]`. -/
def cpwlFromNodes {ρ : ℝ → ℝ} {n : ℕ} (S : TangentNodes ρ n) (t : ℝ) : ℝ :=
  let idx : ℕ := (Finset.univ.filter fun k : Fin (n - 1) ↦ S.knot k < t).card
  have hidx : idx < n := by
    have hle := Finset.card_filter_le (Finset.univ : Finset (Fin (n - 1))) (fun k ↦ S.knot k < t)
    rw [Finset.card_fin] at hle
    have := S.two_le
    omega
  extTangent ρ (S.nodes ⟨idx, hidx⟩) t

private lemma card_fin_lt_eq {N m : ℕ} (hm : m ≤ N) :
    (Finset.univ.filter fun j : Fin N ↦ j.1 < m).card = m := by
  have hmap : (Finset.univ.filter fun j : Fin N ↦ j.1 < m) =
      (Finset.range m).attach.map ⟨fun j ↦ ⟨j.1, by have := Finset.mem_range.mp j.2; omega⟩,
        fun a b hab ↦ Subtype.ext (Fin.mk.injEq _ _ _ _ |>.mp hab)⟩ := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Finset.mem_attach,
      Subtype.exists, Finset.mem_range]
    exact ⟨fun hk ↦ ⟨k.1, hk, Fin.ext rfl⟩, by rintro ⟨j, hj, rfl⟩; exact hj⟩
  rw [hmap, Finset.card_map, Finset.card_attach, Finset.card_range]

private lemma card_knot_lt_eq_of_bounds {ρ : ℝ → ℝ} {n : ℕ} (S : TangentNodes ρ n)
    {t : ℝ} {m : ℕ} (hm : m ≤ n - 1)
    (hlt : ∀ k : Fin (n - 1), k.1 < m → S.knot k < t)
    (hge : ∀ k : Fin (n - 1), m ≤ k.1 → t ≤ S.knot k) :
    (Finset.univ.filter fun k : Fin (n - 1) ↦ S.knot k < t).card = m := by
  have heq : (Finset.univ.filter fun k : Fin (n - 1) ↦ S.knot k < t) =
      Finset.univ.filter fun k : Fin (n - 1) ↦ k.1 < m := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hk ↦ by by_contra hge_k; exact (not_lt.mpr (hge k (not_lt.mp hge_k))) hk, hlt k⟩
  rw [heq]
  exact card_fin_lt_eq hm

private lemma card_knot_lt_eq_of_mem_pieceInterval {α : ℝ} {ρ : ℝ → ℝ} (hα : 0 < α)
    (hρ : InAsymptoticClass α ρ) {n : ℕ} (S : TangentNodes ρ n) {i : Fin n} {t : ℝ}
    (ht : t ∈ S.pieceInterval i) :
    ((Finset.univ.filter fun k : Fin (n - 1) ↦ S.knot k < t).card = i.1) ∨
    (0 < i.1 ∧ t = S.knot ⟨i.1 - 1, by have := i.isLt; have := S.two_le; omega⟩ ∧
      (Finset.univ.filter fun k : Fin (n - 1) ↦ S.knot k < t).card = i.1 - 1) := by
  have hm := S.strictMono_knot hα hρ
  have h2 := S.two_le
  dsimp [TangentNodes.pieceInterval] at ht
  split_ifs at ht with h0 hlast
  · left
    rw [h0]
    refine card_knot_lt_eq_of_bounds S (Nat.zero_le _)
      (fun k hk ↦ absurd hk (Nat.not_lt_zero _))
      (fun k _ ↦ ht.trans (hm.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _))))
  · rcases eq_or_lt_of_le (Set.mem_Ici.mp ht) with hteq | htgt
    · right
      have hidx_eq : (⟨n - 2, by omega⟩ : Fin (n - 1)) = ⟨i.1 - 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      refine ⟨by omega, by rw [← hidx_eq, hteq], ?_⟩
      rw [hlast]
      have heq_sub : n - 1 - 1 = n - 2 := by omega
      rw [heq_sub]
      refine card_knot_lt_eq_of_bounds S (by omega) (fun k hk ↦ ?_) (fun k hk ↦ ?_)
      · rw [← hteq]; exact hm (Fin.mk_lt_mk.mpr hk)
      · rw [← hteq]; exact hm.monotone (Fin.mk_le_mk.mpr hk)
    · left
      rw [hlast]
      refine card_knot_lt_eq_of_bounds S le_rfl (fun k _ ↦ ?_)
        (fun k hk ↦ absurd hk (not_le_of_gt k.isLt))
      exact (hm.monotone (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt k.isLt))).trans_lt htgt
  · rcases eq_or_lt_of_le ht.1 with hteq | htgt
    · right
      refine ⟨by omega, hteq.symm, ?_⟩
      refine card_knot_lt_eq_of_bounds S (by omega) (fun k hk ↦ ?_) (fun k hk ↦ ?_)
      · rw [← hteq]; exact hm (Fin.mk_lt_mk.mpr hk)
      · rw [← hteq]; exact hm.monotone (Fin.mk_le_mk.mpr hk)
    · left
      refine card_knot_lt_eq_of_bounds S (by omega) (fun k hk ↦ ?_) (fun k hk ↦ ?_)
      · have hle : k.1 ≤ i.1 - 1 := Nat.le_sub_one_of_lt hk
        exact (hm.monotone (Fin.mk_le_mk.mpr hle)).trans_lt htgt
      · exact ht.2.trans (hm.monotone (Fin.mk_le_mk.mpr hk))

theorem cpwlFromNodes_eq_on_pieceInterval {α : ℝ} {ρ : ℝ → ℝ} (hα : 0 < α)
    (hρ : InAsymptoticClass α ρ) {n : ℕ} (S : TangentNodes ρ n) {i : Fin n} {t : ℝ}
    (ht : t ∈ S.pieceInterval i) :
    cpwlFromNodes S t = extTangent ρ (S.nodes i) t := by
  rcases card_knot_lt_eq_of_mem_pieceInterval hα hρ S ht with hcard | ⟨hi0, rfl, hcard⟩
  · dsimp only [cpwlFromNodes]; simp only [hcard, Fin.eta]
  · dsimp only [cpwlFromNodes]
    simp only [hcard]
    have hi_eq : (⟨i.1 - 1 + 1, by have := S.two_le; omega⟩ : Fin n) = i :=
      Fin.ext (by dsimp; omega)
    have htan := extTangent_safeTangentCross_eq hα hρ
      (S.strictMono_nodes (Fin.mk_lt_mk.mpr (show i.1 - 1 < i.1 - 1 + 1 by omega)))
      (S.disjoint_erealIoo_zeroFrontier ⟨i.1 - 1, by have := S.two_le; omega⟩)
    dsimp only [TangentNodes.knot]
    rw [hi_eq] at htan ⊢
    exact htan

lemma pieceInterval_cover {α : ℝ} {ρ : ℝ → ℝ} (hα : 0 < α) (hρ : InAsymptoticClass α ρ)
    {n : ℕ} (S : TangentNodes ρ n) (t : ℝ) : ∃ i : Fin n, t ∈ S.pieceInterval i := by
  let idx : ℕ := (Finset.univ.filter fun k : Fin (n - 1) ↦ S.knot k < t).card
  have h2 := S.two_le
  have hidx_le : idx ≤ n - 1 := by
    simpa [idx] using Finset.card_filter_le (Finset.univ : Finset (Fin (n - 1)))
      (fun k ↦ S.knot k < t)
  refine ⟨⟨idx, by omega⟩, ?_⟩
  have hm := S.strictMono_knot hα hρ
  have hno : ∀ k : Fin (n - 1), ¬ S.knot k < t → idx ≤ k.1 := by
    intro k hk
    have hsub : (Finset.univ.filter fun j : Fin (n - 1) ↦ S.knot j < t) ⊆
        Finset.univ.filter fun j : Fin (n - 1) ↦ j.1 < k.1 := by
      intro j hj
      rw [Finset.mem_filter] at hj ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      by_contra hkj
      exact hk ((hm.monotone (Fin.mk_le_mk.mpr (not_lt.mp hkj))).trans_lt hj.2)
    exact (Finset.card_le_card hsub).trans_eq (card_fin_lt_eq (Nat.le_of_lt k.isLt))
  have hyes : ∀ k : Fin (n - 1), S.knot k < t → k.1 + 1 ≤ idx := by
    intro k hk
    have hsub : Finset.Iic k ⊆ Finset.univ.filter fun j : Fin (n - 1) ↦ S.knot j < t := by
      intro j hj
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, (hm.monotone (Finset.mem_Iic.mp hj)).trans_lt hk⟩
    simpa [idx, Fin.card_Iic] using Finset.card_le_card hsub
  dsimp [TangentNodes.pieceInterval]
  split_ifs with h0 hlast
  · by_contra hgt
    have h1 := hyes ⟨0, by omega⟩ (not_le.mp hgt)
    dsimp at h1; omega
  · by_contra hlt
    have h1 := hno ⟨n - 2, by omega⟩ (not_lt.mpr (not_le.mp hlt).le)
    dsimp at h1; omega
  · refine ⟨?_, ?_⟩
    · by_contra hlt
      have h1 := hno ⟨idx - 1, by omega⟩ (not_lt.mpr (not_le.mp hlt).le)
      dsimp at h1; omega
    · by_contra hgt
      have h1 := hyes ⟨idx, by omega⟩ (not_le.mp hgt)
      dsimp at h1; omega

theorem isPiecewiseAffineOn_cpwlFromNodes {α : ℝ} {ρ : ℝ → ℝ} (hα : 0 < α)
    (hρ : InAsymptoticClass α ρ) {n : ℕ} (S : TangentNodes ρ n) :
    TauCeti.IsPiecewiseAffineOn (cpwlFromNodes S) Set.univ := by
  refine TauCeti.isPiecewiseAffineOn_of_finite_isConvexPolyhedron_cover
    (P := S.pieceInterval) S.isConvexPolyhedron_pieceInterval
    (fun t _ ↦ Set.mem_iUnion.mpr (pieceInterval_cover hα hρ S t)) (fun i ↦ ?_)
  refine (TauCeti.isPiecewiseAffineOn_continuousAffineMap
    ((extSlope ρ (S.nodes i) • ContinuousLinearMap.id ℝ ℝ).toContinuousAffineMap +
      ContinuousAffineMap.const ℝ ℝ (extIntercept ρ (S.nodes i)))
    (Set.univ ∩ S.pieceInterval i)).congr fun t ⟨_, ht⟩ ↦ ?_
  rw [cpwlFromNodes_eq_on_pieceInterval hα hρ S ht, extTangent_def]; rfl

theorem continuous_cpwlFromNodes {α : ℝ} {ρ : ℝ → ℝ} (hα : 0 < α)
    (hρ : InAsymptoticClass α ρ) {n : ℕ} (S : TangentNodes ρ n) :
    Continuous (cpwlFromNodes S) :=
  continuousOn_univ.mp (isPiecewiseAffineOn_cpwlFromNodes hα hρ S).continuousOn

theorem lipschitzWith_cpwlFromNodes {α : ℝ} {ρ : ℝ → ℝ} (hα : 0 < α)
    (hρ : InAsymptoticClass α ρ) {n : ℕ} (S : TangentNodes ρ n) :
    LipschitzWith (Finset.univ.sup fun i : Fin n ↦ ‖extSlope ρ (S.nodes i)‖₊)
      (cpwlFromNodes S) := by
  rw [← lipschitzOnWith_univ]
  let A : Fin n → (ℝ →ᴬ[ℝ] ℝ) := fun i ↦
    (extSlope ρ (S.nodes i) • ContinuousLinearMap.id ℝ ℝ).toContinuousAffineMap +
      ContinuousAffineMap.const ℝ ℝ (extIntercept ρ (S.nodes i))
  have hlip := TauCeti.lipschitzOnWith_univ_sup_of_isConvexPolyhedron_cover (A := A)
    (f := cpwlFromNodes S) convex_univ S.isConvexPolyhedron_pieceInterval
    (fun t _ ↦ Set.mem_iUnion.mpr (pieceInterval_cover hα hρ S t))
    (fun i t ⟨_, ht⟩ ↦ by
      rw [cpwlFromNodes_eq_on_pieceInterval hα hρ S ht, extTangent_def]; rfl)
  have hsup : (Finset.univ.sup fun i : Fin n ↦ ‖(A i).contLinear‖₊) =
      Finset.univ.sup fun i : Fin n ↦ ‖extSlope ρ (S.nodes i)‖₊ := by
    refine congr_arg _ (funext fun i ↦ ?_)
    have hcl : (A i).contLinear = extSlope ρ (S.nodes i) • ContinuousLinearMap.id ℝ ℝ := by
      ext; simp [A]
    rw [hcl, nnNorm_smul, ContinuousLinearMap.nnNorm_id, mul_one]
  rwa [hsup] at hlip

theorem cpwlFromNodes_eq_twoTangentApprox {α : ℝ} {ρ : ℝ → ℝ} (hα : 0 < α)
    (hρ : InAsymptoticClass α ρ) {n : ℕ} (S : TangentNodes ρ n) (k : Fin (n - 1))
    {t : ℝ} (ht : t ∈ erealIcc (S.nodes ⟨k, by have := S.two_le; omega⟩)
      (S.nodes ⟨k + 1, by have := S.two_le; omega⟩))
    (hne : extSlope ρ (S.nodes ⟨k, by have := S.two_le; omega⟩) ≠
      extSlope ρ (S.nodes ⟨k + 1, by have := S.two_le; omega⟩)) :
    cpwlFromNodes S t = twoTangentApprox ρ (S.nodes ⟨k, by have := S.two_le; omega⟩)
      (S.nodes ⟨k + 1, by have := S.two_le; omega⟩) t := by
  have h2 := S.two_le
  have hc_eq : tangentCross ρ (S.nodes ⟨k, by omega⟩) (S.nodes ⟨k + 1, by omega⟩) = S.knot k :=
    (safeTangentCross_eq_of_ne hne).symm
  rw [twoTangentApprox_def, hc_eq]
  by_cases htc : t ≤ S.knot k
  · simp only [htc, ↓reduceIte]
    refine cpwlFromNodes_eq_on_pieceInterval hα hρ S (i := ⟨k, by omega⟩) ?_
    by_cases h0 : (⟨k.1, by omega⟩ : Fin n).1 = 0
    · rw [S.pieceInterval_of_zero h0]
      have hk0 : k = ⟨0, by omega⟩ := Fin.ext h0
      simpa [hk0] using htc
    · have hne_last : (⟨k.1, by omega⟩ : Fin n).1 ≠ n - 1 := by dsimp; omega
      rw [S.pieceInterval_of_mid h0 hne_last]
      refine ⟨?_, htc⟩
      have hk0 : 0 < k.1 := Nat.pos_of_ne_zero h0
      have hk1 := S.knot_mem_erealIoo hα hρ ⟨k.1 - 1, by omega⟩
      have heq_idx : (⟨k.1 - 1 + 1, by omega⟩ : Fin n) = ⟨k, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [heq_idx] at hk1
      exact EReal.coe_le_coe_iff.mp (hk1.2.le.trans ht.1)
  · simp only [htc, ↓reduceIte]
    have hgt : S.knot k < t := not_le.mp htc
    refine cpwlFromNodes_eq_on_pieceInterval hα hρ S (i := ⟨k + 1, by omega⟩) ?_
    have hne0 : (⟨k.1 + 1, by omega⟩ : Fin n).1 ≠ 0 := by simp
    by_cases hlast : (⟨k.1 + 1, by omega⟩ : Fin n).1 = n - 1
    · rw [S.pieceInterval_of_last hlast]
      have hk_last : k = ⟨n - 2, by omega⟩ := Fin.ext (by dsimp at hlast ⊢; omega)
      simpa [hk_last] using hgt.le
    · rw [S.pieceInterval_of_mid hne0 hlast]
      refine ⟨?_, ?_⟩
      · have hk_eq : (⟨(⟨k.1 + 1, by omega⟩ : Fin n).1 - 1, by omega⟩ : Fin (n - 1)) = k :=
          Fin.ext (by simp)
        rw [hk_eq]
        exact hgt.le
      · dsimp at hlast
        have hk1 := S.knot_mem_erealIoo hα hρ ⟨k.1 + 1, by omega⟩
        exact EReal.coe_le_coe_iff.mp (ht.2.trans hk1.1.le)

/-- Approximation space `\mathcal{A}_n(\rho)` of `n`-piece tangent-interpolating CPWL functions
for `ρ` (Section 4.2). -/
def cpwlApproxSpace (ρ : ℝ → ℝ) (n : ℕ) : Set (ℝ → ℝ) :=
  {f : ℝ → ℝ | ∃ S : TangentNodes ρ n, f = cpwlFromNodes S}

lemma mem_cpwlApproxSpace_iff {ρ : ℝ → ℝ} {n : ℕ} {f : ℝ → ℝ} :
    f ∈ cpwlApproxSpace ρ n ↔ ∃ S : TangentNodes ρ n, f = cpwlFromNodes S := Iff.rfl

/-- Best `L^p` approximant predicate `\pi_{n, p}[\rho]` in `\mathcal{A}_n(\rho)` (Section 4.3). -/
def IsBestLpApprox (ρ : ℝ → ℝ) (n : ℕ) (p : ℝ≥0∞) (π : ℝ → ℝ) : Prop :=
  π ∈ cpwlApproxSpace ρ n ∧
    ∀ f ∈ cpwlApproxSpace ρ n,
      eLpNorm (fun t ↦ ρ t - π t) p volume ≤ eLpNorm (fun t ↦ ρ t - f t) p volume

/-- Hard-tanh CPWL activation `x ↦ max (-1) (min 1 x)`. -/
def hardTanh (x : ℝ) : ℝ := max (-1) (min 1 x)

lemma hardTanh_def (x : ℝ) : hardTanh x = max (-1) (min 1 x) := rfl

lemma hardTanh_of_le_neg_one {x : ℝ} (hx : x ≤ -1) : hardTanh x = -1 := by
  simp [hardTanh, show min 1 x ≤ -1 by exact min_le_of_right_le hx]

lemma hardTanh_of_mem_Icc {x : ℝ} (hx₁ : -1 ≤ x) (hx₂ : x ≤ 1) : hardTanh x = x := by
  simp [hardTanh, min_eq_right hx₂, max_eq_right hx₁]

lemma hardTanh_of_one_le {x : ℝ} (hx : 1 ≤ x) : hardTanh x = 1 := by
  simp [hardTanh, min_eq_left hx]

/-- `\mathrm{ReLU} \in \mathcal{A}_2(\mathrm{ReLU}_\varepsilon)` for any `ε > 0`
(Section 4.4). -/
theorem relu_mem_cpwlApproxSpace_reluSmoothSqrt {ε : ℝ} (hε : 0 < ε) :
    NeuralNetwork.relu ∈ cpwlApproxSpace (reluSmoothSqrt ε) 2 := by
  let P := compatiblePartition_reluSmoothSqrt hε
  let S : TangentNodes (reluSmoothSqrt ε) 2 :=
    { two_le := le_rfl
      nodes := P.nodes
      strictMono_nodes := P.strictMono_nodes
      nodes_zero := P.nodes_zero
      nodes_last := P.nodes_last
      extZeroSet_subset := P.range_nodes ▸ Subset.rfl }
  refine ⟨S, funext fun t ↦ ?_⟩
  have hbot : extSlope (reluSmoothSqrt ε) ⊥ = 0 ∧ extIntercept (reluSmoothSqrt ε) ⊥ = 0 := by
    have h1 := slantAsymptoteNeg_reluSmoothSqrt hε 1
    have h0 := slantAsymptoteNeg_reluSmoothSqrt hε 0
    rw [slantAsymptoteNeg_apply] at h0 h1
    rw [extSlope_bot, extIntercept_bot]
    exact ⟨by linarith, by linarith⟩
  have htop : extSlope (reluSmoothSqrt ε) ⊤ = 1 ∧ extIntercept (reluSmoothSqrt ε) ⊤ = 0 := by
    have h1 := slantAsymptotePos_reluSmoothSqrt hε 1
    have h0 := slantAsymptotePos_reluSmoothSqrt hε 0
    rw [slantAsymptotePos_apply] at h0 h1
    rw [extSlope_top, extIntercept_top]
    exact ⟨by linarith, by linarith⟩
  have hknot : S.knot 0 = 0 := by
    have hne : extSlope (reluSmoothSqrt ε) ⊥ ≠ extSlope (reluSmoothSqrt ε) ⊤ := by
      rw [hbot.1, htop.1]; norm_num
    change safeTangentCross (reluSmoothSqrt ε) ⊥ ⊤ = 0
    rw [safeTangentCross_eq_of_ne hne, tangentCross_def, hbot.1, hbot.2, htop.1, htop.2]
    norm_num
  have hn0 : S.nodes 0 = ⊥ := rfl
  have hn1 : S.nodes 1 = ⊤ := rfl
  by_cases ht : t ≤ 0
  · rw [NeuralNetwork.relu_eq_zero_of_nonpos ht, cpwlFromNodes_eq_on_pieceInterval zero_lt_one
      (inAsymptoticClass_reluSmoothSqrt hε) S (i := 0)]
    · rw [extTangent_def, hn0, hbot.1, hbot.2]; ring
    · rw [S.pieceInterval_of_zero rfl]
      change t ≤ S.knot 0
      rwa [hknot]
  · have ht0 : 0 ≤ t := (not_le.mp ht).le
    rw [NeuralNetwork.relu_eq_self_of_nonneg ht0, cpwlFromNodes_eq_on_pieceInterval zero_lt_one
      (inAsymptoticClass_reluSmoothSqrt hε) S (i := 1)]
    · rw [extTangent_def, hn1, htop.1, htop.2]; ring
    · rw [S.pieceInterval_of_last rfl]
      change S.knot 0 ≤ t
      rwa [hknot]

/-- `hardTanh \in \mathcal{A}_3(\tanh)` (Section 4.4). -/
theorem hardTanh_mem_cpwlApproxSpace_tanh :
    hardTanh ∈ cpwlApproxSpace Real.tanh 3 := by
  let P := compatiblePartition_tanh
  let S : TangentNodes Real.tanh 3 :=
    { two_le := by norm_num
      nodes := P.nodes
      strictMono_nodes := P.strictMono_nodes
      nodes_zero := P.nodes_zero
      nodes_last := P.nodes_last
      extZeroSet_subset := P.range_nodes ▸ Subset.rfl }
  refine ⟨S, funext fun t ↦ ?_⟩
  have hbot : extSlope Real.tanh ⊥ = 0 ∧ extIntercept Real.tanh ⊥ = -1 := by
    have h1 := slantAsymptoteNeg_tanh 1
    have h0 := slantAsymptoteNeg_tanh 0
    rw [slantAsymptoteNeg_apply] at h0 h1
    rw [extSlope_bot, extIntercept_bot]
    exact ⟨by linarith, by linarith⟩
  have htop : extSlope Real.tanh ⊤ = 0 ∧ extIntercept Real.tanh ⊤ = 1 := by
    have h1 := slantAsymptotePos_tanh 1
    have h0 := slantAsymptotePos_tanh 0
    rw [slantAsymptotePos_apply] at h0 h1
    rw [extSlope_top, extIntercept_top]
    exact ⟨by linarith, by linarith⟩
  have hzero :
      extSlope Real.tanh ((0 : ℝ) : EReal) = 1 ∧ extIntercept Real.tanh ((0 : ℝ) : EReal) = 0 := by
    rw [extSlope_coe, extIntercept_coe, deriv_tanh, Real.tanh_zero]
    norm_num
  have hn0 : S.nodes 0 = ⊥ := rfl
  have hn1 : S.nodes 1 = ((0 : ℝ) : EReal) := rfl
  have hn2 : S.nodes 2 = ⊤ := rfl
  have hknot0 : S.knot 0 = -1 := by
    have hne : extSlope Real.tanh ⊥ ≠ extSlope Real.tanh ((0 : ℝ) : EReal) := by
      rw [hbot.1, hzero.1]; norm_num
    change safeTangentCross Real.tanh (S.nodes 0) (S.nodes 1) = -1
    rw [hn0, hn1, safeTangentCross_eq_of_ne hne, tangentCross_def, hbot.1, hbot.2, hzero.1, hzero.2]
    norm_num
  have hknot1 : S.knot 1 = 1 := by
    have hne : extSlope Real.tanh ((0 : ℝ) : EReal) ≠ extSlope Real.tanh ⊤ := by
      rw [hzero.1, htop.1]; norm_num
    change safeTangentCross Real.tanh (S.nodes 1) (S.nodes 2) = 1
    rw [hn1, hn2, safeTangentCross_eq_of_ne hne, tangentCross_def, hzero.1, hzero.2, htop.1, htop.2]
    norm_num
  rcases le_total t (-1) with htl | htg
  · rw [hardTanh_of_le_neg_one htl, cpwlFromNodes_eq_on_pieceInterval zero_lt_one
      (inAsymptoticClass_tanh zero_lt_one) S (i := 0)]
    · rw [extTangent_def, hn0, hbot.1, hbot.2]; ring
    · rw [S.pieceInterval_of_zero rfl]
      change t ≤ S.knot 0
      rwa [hknot0]
  · rcases le_total t 1 with htm | htr
    · rw [hardTanh_of_mem_Icc htg htm, cpwlFromNodes_eq_on_pieceInterval zero_lt_one
        (inAsymptoticClass_tanh zero_lt_one) S (i := 1)]
      · rw [extTangent_def, hn1, hzero.1, hzero.2]; ring
      · rw [S.pieceInterval_of_mid (by decide) (by decide)]
        change S.knot 0 ≤ t ∧ t ≤ S.knot 1
        rw [hknot0, hknot1]; exact ⟨htg, htm⟩
    · rw [hardTanh_of_one_le htr, cpwlFromNodes_eq_on_pieceInterval zero_lt_one
        (inAsymptoticClass_tanh zero_lt_one) S (i := 2)]
      · rw [extTangent_def, hn2, htop.1, htop.2]; ring
      · rw [S.pieceInterval_of_last rfl]
        change S.knot 1 ≤ t
        rwa [hknot1]

end ApproxSpace

end Papers.arxiv_2303_11617
