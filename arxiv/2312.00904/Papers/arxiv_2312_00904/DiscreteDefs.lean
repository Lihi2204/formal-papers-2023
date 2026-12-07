module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christoph Kühn, Christopher Lorenz,
   "Insider trading in discrete time Kyle games", arXiv:2312.00904 (v2),
   https://arxiv.org/abs/2312.00904v2, DOI: https://doi.org/10.1007/s11579-024-00376-w. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Data.Finset.Image
public import Mathlib.Order.Partition.Finpartition

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Discrete-Time Kyle Games: Extensive Form, Strategies, Beliefs, and Equilibria

This file formalizes Sections 2.1–2.3 and the perturbed-game correspondence setup of Section 2.4
from Kühn and Lorenz, *Insider trading in discrete time Kyle games* (`arXiv:2312.00904v2`):

- `DiscreteKyleGame`: `T ≥ 1` trading rounds, `N ≥ 1` states with `v¹ ≥ ... ≥ vᴺ`, finite
  nonempty action sets `E_X, E_Z ⊆ ℝ`, refining private information partitions `(ℐₜ)_{t=1}^T`
  (extended to `ℐ_{T+1} = ⊥`), strictly positive prior `ν ∈ ΔI`, and strictly positive noise
  distribution `ζ ∈ ΔE_Z`.
- Game tree `(𝕋, E)`, node partitions `𝕋_V, 𝕋_X, 𝕋_Z`, terminal nodes `Ω`, nature probability
  assignments `p_V, p_Z`.
- Behaviour strategies `Ξ`, completely mixed strategies `Ξ⁰`, `ε`-perturbed strategies `Ξ^ε`,
  realisation probabilities `p^ξ`, market-maker order-flow probabilities `p_Y^ξ`, pricing systems
  `𝒮`, expected utility `u(ξ, S)`, rational pricing, and `IsKyleEquilibrium`.
- Systems of beliefs `ℳ`, belief-induced pricing `S^μ`, rational beliefs, consistent beliefs,
  subgame expected utility `u_τ(ξ, S)`, subgame optimality, `IsSequentialKyleEquilibrium`, and the
  perturbed best-reply/consistent-belief correspondence `F^ε`.
-/

public section

noncomputable section

open Filter Finset
open scoped Topology

namespace Papers.arxiv_2312_00904

section ProbSimplex

/-- Standard probability simplex `Δα := { p : α → ℝ | (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1 }`. -/
def probSimplex (α : Type*) [Fintype α] : Set (α → ℝ) :=
  { p | (∀ x : α, 0 ≤ p x) ∧ ∑ x : α, p x = 1 }

lemma mem_probSimplex_iff {α : Type*} [Fintype α] {p : α → ℝ} :
    p ∈ probSimplex α ↔ (∀ x : α, 0 ≤ p x) ∧ ∑ x : α, p x = 1 := by rfl

lemma le_one_of_mem_probSimplex {α : Type*} [Fintype α] {p : α → ℝ}
    (hp : p ∈ probSimplex α) (x : α) : p x ≤ 1 := by
  calc
    p x ≤ ∑ y : α, p y := Finset.single_le_sum (fun y _ ↦ hp.1 y) (Finset.mem_univ x)
    _ = 1 := hp.2

lemma isCompact_probSimplex {α : Type*} [Fintype α] : IsCompact (probSimplex α) := by
  have heq : probSimplex α =
      (Set.pi Set.univ fun _ : α ↦ Set.Icc (0 : ℝ) 1) ∩ { p : α → ℝ | ∑ x : α, p x = 1 } := by
    ext p
    refine ⟨fun hp ↦ ⟨fun x _ ↦ ⟨hp.1 x, le_one_of_mem_probSimplex hp x⟩, hp.2⟩,
      fun ⟨hI, h1⟩ ↦ ⟨fun x ↦ (hI x trivial).1, h1⟩⟩
  rw [heq]
  have hcomp : IsCompact (Set.pi Set.univ fun _ : α ↦ Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  classical
  have hcont_sum : ∀ s : Finset α, Continuous (fun p : α → ℝ ↦ ∑ x ∈ s, p x) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (continuous_apply a).add ih
  have hclosed : IsClosed { p : α → ℝ | ∑ x : α, p x = 1 } :=
    isClosed_eq (hcont_sum Finset.univ) continuous_const
  exact hcomp.inter_right hclosed

lemma convex_probSimplex {α : Type*} [Fintype α] : Convex ℝ (probSimplex α) := by
  intro p hp q hq a b ha hb hab
  refine ⟨fun x ↦ add_nonneg (mul_nonneg ha (hp.1 x)) (mul_nonneg hb (hq.1 x)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    hp.2, hq.2, mul_one, hab]

lemma nonempty_probSimplex {α : Type*} [Fintype α] [Nonempty α] : (probSimplex α).Nonempty := by
  classical
  let a₀ : α := Classical.arbitrary α
  refine ⟨fun a ↦ if a = a₀ then 1 else 0, fun a ↦ by dsimp; split_ifs <;> norm_num, ?_⟩
  simp

/-- Point mass `δ_a ∈ Δα`. -/
def diracSimplex {α : Type*} [DecidableEq α] (a : α) : α → ℝ :=
  fun x ↦ if x = a then 1 else 0

@[simp]
lemma diracSimplex_apply {α : Type*} [DecidableEq α] (a x : α) :
    diracSimplex a x = if x = a then 1 else 0 := by rfl

lemma diracSimplex_mem_probSimplex {α : Type*} [Fintype α] [DecidableEq α] (a : α) :
    diracSimplex a ∈ probSimplex α := by
  refine ⟨fun x ↦ by rw [diracSimplex_apply]; split_ifs <;> norm_num, ?_⟩
  simp [diracSimplex]

end ProbSimplex

/-- **Discrete-time discrete-state Kyle game** (Section 2.1): `T ≥ 1` rounds, `N ≥ 1` states with
antitone asset values `v¹ ≥ ... ≥ vᴺ`, finite nonempty trade grids `E_X, E_Z`, refining insider
information partitions `infoPart`, strictly positive prior `nu`, and strictly positive noise
`zeta`. -/
structure DiscreteKyleGame where
  /-- Number of trading rounds `T ≥ 1`. -/
  T : ℕ
  /-- Positivity of the trading horizon. -/
  T_pos : 0 < T
  /-- Number of fundamental information states `N ≥ 1`. -/
  N : ℕ
  /-- Positivity of the state-space size. -/
  N_pos : 0 < N
  /-- Fundamental asset value `v : Fin N → ℝ`, ordered decreasingly `v¹ ≥ ... ≥ vᴺ`. -/
  v : Fin N → ℝ
  /-- Decreasing ordering `v¹ ≥ v² ≥ ... ≥ vᴺ`. -/
  v_antitone : Antitone v
  /-- Finite nonempty set of insider trade sizes `E_X`. -/
  EX : Finset ℝ
  /-- Nonemptiness of `E_X`. -/
  EX_nonempty : EX.Nonempty
  /-- Finite nonempty set of noise trader demand sizes `E_Z`. -/
  EZ : Finset ℝ
  /-- Nonemptiness of `E_Z`. -/
  EZ_nonempty : EZ.Nonempty
  /-- Refining partitions `(ℐₜ)_{t=1}^T` of `I = Fin N` (`t₁ ≤ t₂ → ℐ_{t₂} ≤ ℐ_{t₁}`). -/
  infoPart : Fin T → Finpartition (Finset.univ : Finset (Fin N))
  /-- Partition refinement property (`P ≤ Q` in `Finpartition` means `P` refines `Q`). -/
  infoPart_antitone : Antitone infoPart
  /-- Strictly positive prior distribution `ν` on `I`. -/
  nu : Fin N → ℝ
  /-- Strict positivity of `ν`. -/
  nu_pos : ∀ i, 0 < nu i
  /-- Unit mass of `ν`. -/
  nu_sum : ∑ i, nu i = 1
  /-- Strictly positive distribution `ζ` on `E_Z`. -/
  zeta : ↥EZ → ℝ
  /-- Strict positivity of `ζ`. -/
  zeta_pos : ∀ z, 0 < zeta z
  /-- Unit mass of `ζ`. -/
  zeta_sum : ∑ z, zeta z = 1

namespace DiscreteKyleGame

section BasicGameData

variable (G : DiscreteKyleGame)

instance instNonemptyEX : Nonempty ↥G.EX := G.EX_nonempty.to_subtype
instance instNonemptyEZ : Nonempty ↥G.EZ := G.EZ_nonempty.to_subtype
instance instNeZeroT : NeZero G.T := ⟨Nat.ne_of_gt G.T_pos⟩
instance instNeZeroN : NeZero G.N := ⟨Nat.ne_of_gt G.N_pos⟩

/-- Total order-flow grid `E_Y := E_X + E_Z`. -/
def EY : Finset ℝ := Finset.image₂ (· + ·) G.EX G.EZ

lemma EY_def : G.EY = Finset.image₂ (· + ·) G.EX G.EZ := by rfl

lemma EY_nonempty : G.EY.Nonempty := G.EX_nonempty.image₂ G.EZ_nonempty

instance instNonemptyEY : Nonempty ↥G.EY := G.EY_nonempty.to_subtype

/-- Inclusion of `x + z` into `E_Y` for `x : G.EX` and `z : G.EZ`. -/
def addEY (x : ↥G.EX) (z : ↥G.EZ) : ↥G.EY :=
  ⟨x.1 + z.1, Finset.mem_image₂_of_mem x.2 z.2⟩

@[simp]
lemma coe_addEY (x : ↥G.EX) (z : ↥G.EZ) : (G.addEY x z : ℝ) = x.1 + z.1 := by rfl

/-- Minimal true value `v^N`. -/
def vMin : ℝ := G.v ⟨G.N - 1, Nat.sub_lt G.N_pos zero_lt_one⟩

lemma vMin_def : G.vMin = G.v ⟨G.N - 1, Nat.sub_lt G.N_pos zero_lt_one⟩ := by rfl

/-- Maximal true value `v^1`. -/
def vMax : ℝ := G.v ⟨0, G.N_pos⟩

lemma vMax_def : G.vMax = G.v ⟨0, G.N_pos⟩ := by rfl

lemma v_le_vMax (i : Fin G.N) : G.v i ≤ G.vMax :=
  G.v_antitone (Fin.zero_le i)

lemma vMin_le_v (i : Fin G.N) : G.vMin ≤ G.v i :=
  G.v_antitone (show (i : ℕ) ≤ G.N - 1 from Nat.le_pred_of_lt i.isLt)

lemma vMin_le_vMax : G.vMin ≤ G.vMax :=
  G.vMin_le_v ⟨0, G.N_pos⟩

lemma v_mem_Icc (i : Fin G.N) : G.v i ∈ Set.Icc G.vMin G.vMax :=
  ⟨G.vMin_le_v i, G.v_le_vMax i⟩

/-- Information partition `ℐₜ` extended to `t ≥ T` by the discrete partition `ℐ_{T+1} = ⊥`. -/
def partAt (t : ℕ) : Finpartition (Finset.univ : Finset (Fin G.N)) :=
  if ht : t < G.T then G.infoPart ⟨t, ht⟩ else ⊥

lemma partAt_lt {t : ℕ} (ht : t < G.T) : G.partAt t = G.infoPart ⟨t, ht⟩ := by
  rw [partAt]; exact dite_eq_left ht

lemma partAt_ge {t : ℕ} (ht : G.T ≤ t) : G.partAt t = ⊥ := by
  rw [partAt]; exact dite_eq_right (Nat.not_lt.2 ht)

lemma partAt_antitone : Antitone G.partAt := by
  intro s t hst
  by_cases ht : t < G.T
  · have hs : s < G.T := lt_of_le_of_lt hst ht
    rw [G.partAt_lt hs, G.partAt_lt ht]
    exact G.infoPart_antitone hst
  · rw [G.partAt_ge (Nat.not_lt.1 ht)]
    exact bot_le

lemma partAt_part_subset_of_le {s t : ℕ} (hst : s ≤ t) (i : Fin G.N) :
    (G.partAt t).part i ⊆ (G.partAt s).part i := by
  have hle : G.partAt t ≤ G.partAt s := G.partAt_antitone hst
  have hi : i ∈ (G.partAt t).part i := (Finpartition.mem_part_self _).2 (Finset.mem_univ i)
  have hmem : (G.partAt t).part i ∈ (G.partAt t).parts :=
    (Finpartition.part_mem _).2 (Finset.mem_univ i)
  obtain ⟨b, hb_parts, hsub⟩ := hle hmem
  have hib : i ∈ b := hsub hi
  have hbeq : (G.partAt s).part i = b := Finpartition.part_eq_of_mem _ hb_parts hib
  simpa [hbeq] using hsub

lemma partAt_T_part (i : Fin G.N) : (G.partAt G.T).part i = {i} := by
  rw [G.partAt_ge le_rfl]
  exact Finpartition.part_eq_of_mem ⊥ (Finpartition.mem_bot_iff.2 ⟨i, Finset.mem_univ i, rfl⟩)
    (Finset.mem_singleton_self i)

lemma nu_pos_of_mem_part (t : ℕ) {c : Finset (Fin G.N)} (hc : c ∈ (G.partAt t).parts) :
    0 < ∑ i ∈ c, G.nu i :=
  Finset.sum_pos (fun i _ ↦ G.nu_pos i) ((G.partAt t).nonempty_of_mem_parts hc)

end BasicGameData

/-! ### Game tree, information chains, and probability assignments (Definitions 2.1–2.2) -/

section GameTree

/-- Refining chain of information cells `(I₁, ..., I_k)` with `I₁ ⊇ ... ⊇ I_k`. -/
@[ext]
structure InfoChain (G : DiscreteKyleGame) (k : ℕ) where
  /-- Cell `I_{s+1} ∈ ℐ_{s+1}` at round `s : Fin k`. -/
  cell : Fin k → Finset (Fin G.N)
  /-- Membership of each cell in the corresponding partition. -/
  mem_part : ∀ s : Fin k, cell s ∈ (G.partAt s.1).parts
  /-- Nested inclusion `I_{s+2} ⊆ I_{s+1}`. -/
  sub : ∀ s : Fin k, ∀ h : s.1 + 1 < k, cell ⟨s.1 + 1, h⟩ ⊆ cell s

instance instDecidableEqInfoChain (G : DiscreteKyleGame) (k : ℕ) :
    DecidableEq (InfoChain G k) := fun a b ↦
  if h : a.cell = b.cell then isTrue (InfoChain.ext h) else isFalse (fun hab ↦ h (congrArg _ hab))

/-- Canonical equivalence between `InfoChain G k` and its cell-map subtype. -/
def infoChainSubtypeEquiv (G : DiscreteKyleGame) (k : ℕ) :
    InfoChain G k ≃
      { f : Fin k → Finset (Fin G.N) //
        (∀ s : Fin k, f s ∈ (G.partAt s.1).parts) ∧
        (∀ s : Fin k, ∀ h : s.1 + 1 < k, f ⟨s.1 + 1, h⟩ ⊆ f s) } where
  toFun c := ⟨c.cell, c.mem_part, c.sub⟩
  invFun f := ⟨f.1, f.2.1, f.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintypeInfoChain (G : DiscreteKyleGame) (k : ℕ) : Fintype (InfoChain G k) :=
  Fintype.ofEquiv _ (infoChainSubtypeEquiv G k).symm

/-- Canonical information chain `(I_{1,i}, ..., I_{k,i})` determined by a state `i : Fin G.N`. -/
def InfoChain.ofState (G : DiscreteKyleGame) (k : ℕ) (i : Fin G.N) : InfoChain G k where
  cell s := (G.partAt s.1).part i
  mem_part _ := (Finpartition.part_mem _).2 (Finset.mem_univ i)
  sub _ _ := G.partAt_part_subset_of_le (Nat.le_succ _) i

@[simp]
lemma InfoChain.ofState_cell (G : DiscreteKyleGame) (k : ℕ) (i : Fin G.N) (s : Fin k) :
    (InfoChain.ofState G k i).cell s = (G.partAt s.1).part i := by rfl

lemma InfoChain.last_nonempty {G : DiscreteKyleGame} {k : ℕ} (hk : 0 < k)
    (c : InfoChain G k) : (c.cell ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩).Nonempty :=
  (G.partAt (k - 1)).nonempty_of_mem_parts (c.mem_part _)

lemma InfoChain.subset_of_le {G : DiscreteKyleGame} {k : ℕ} (c : InfoChain G k) :
    ∀ {a b : ℕ} (ha : a < k) (hb : b < k), a ≤ b → c.cell ⟨b, hb⟩ ⊆ c.cell ⟨a, ha⟩ := by
  intro a b ha hb hab
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => exact Subset.rfl
  | succ d ih =>
    have hd : a + d < k := Nat.lt_of_succ_lt hb
    exact (c.sub ⟨a + d, hd⟩ hb).trans (ih hd (Nat.le_add_right a d))

lemma InfoChain.eq_ofState_of_mem {G : DiscreteKyleGame} {k : ℕ} (hk : 0 < k)
    (c : InfoChain G k) {i : Fin G.N}
    (hi : i ∈ c.cell ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩) :
    c = InfoChain.ofState G k i := by
  ext s x
  have hs_le : s.1 ≤ k - 1 := Nat.le_pred_of_lt s.2
  have his : i ∈ c.cell s := c.subset_of_le s.2 (Nat.sub_lt hk zero_lt_one) hs_le hi
  have hpart : (G.partAt s.1).part i = c.cell s := Finpartition.part_eq_of_mem _ (c.mem_part s) his
  simp [InfoChain.ofState, hpart]

/-- Truncate a chain of length `k + 1` to its prefix of length `k`. -/
def InfoChain.take {G : DiscreteKyleGame} {k m : ℕ} (hm : m ≤ k) (c : InfoChain G k) :
    InfoChain G m where
  cell s := c.cell ⟨s.1, lt_of_lt_of_le s.2 hm⟩
  mem_part s := c.mem_part ⟨s.1, lt_of_lt_of_le s.2 hm⟩
  sub s h := c.sub ⟨s.1, lt_of_lt_of_le s.2 hm⟩ (lt_of_lt_of_le h hm)

@[simp]
lemma InfoChain.take_cell {G : DiscreteKyleGame} {k m : ℕ} (hm : m ≤ k) (c : InfoChain G k)
    (s : Fin m) : (c.take hm).cell s = c.cell ⟨s.1, lt_of_lt_of_le s.2 hm⟩ := by rfl

/-- Extend a chain of length `k` by a refined cell `next ∈ (G.partAt k).parts`. -/
def InfoChain.extend {G : DiscreteKyleGame} {k : ℕ} (hk : 0 < k) (c : InfoChain G k)
    (next : Finset (Fin G.N)) (hmem : next ∈ (G.partAt k).parts)
    (hsub : next ⊆ c.cell ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩) : InfoChain G (k + 1) where
  cell s := if hs : s.1 < k then c.cell ⟨s.1, hs⟩ else next
  mem_part s := by
    by_cases hs : s.1 < k
    · simpa [hs] using c.mem_part ⟨s.1, hs⟩
    · have hsk : s.1 = k := by omega
      simpa [hs, hsk] using hmem
  sub s h := by
    by_cases hs1 : s.1 + 1 < k
    · have hs0 : s.1 < k := Nat.lt_of_succ_lt hs1
      simpa [hs0, hs1] using c.sub ⟨s.1, hs0⟩ hs1
    · have hsk : s.1 = k - 1 := by omega
      have hs0 : s.1 < k := by omega
      simp only [hs0, ↓reduceDIte, hs1]
      convert hsub using 2
      exact Fin.ext hsk

lemma InfoChain.extend_cell {G : DiscreteKyleGame} {k : ℕ} (hk : 0 < k) (c : InfoChain G k)
    (next : Finset (Fin G.N)) (hmem : next ∈ (G.partAt k).parts)
    (hsub : next ⊆ c.cell ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩) (s : Fin (k + 1)) :
    (c.extend hk next hmem hsub).cell s =
      if hs : s.1 < k then c.cell ⟨s.1, hs⟩ else next := by rfl

/-- Extend a chain of length `k = G.T` by a terminal cell `next ∈ (G.partAt G.T).parts`. -/
def InfoChain.extendLast {G : DiscreteKyleGame} {k : ℕ} (hk : 0 < k) (hkT : k = G.T)
    (c : InfoChain G k) (next : Finset (Fin G.N)) (hmem : next ∈ (G.partAt G.T).parts)
    (hsub : next ⊆ c.cell ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩) : InfoChain G (G.T + 1) where
  cell s := if hs : s.1 < k then c.cell ⟨s.1, hs⟩ else next
  mem_part s := by
    by_cases hs : s.1 < k
    · simpa [hs] using c.mem_part ⟨s.1, hs⟩
    · have hsk : s.1 = G.T := by omega
      have hnk : ¬ G.T < k := by omega
      simpa [hs, hsk, hnk] using hmem
  sub s h := by
    by_cases hs1 : s.1 + 1 < k
    · have hs0 : s.1 < k := Nat.lt_of_succ_lt hs1
      simpa [hs0, hs1] using c.sub ⟨s.1, hs0⟩ hs1
    · have hsk : s.1 = k - 1 := by omega
      have hs0 : s.1 < k := by omega
      simp only [hs0, ↓reduceDIte, hs1]
      convert hsub using 2
      exact Fin.ext hsk

lemma InfoChain.extendLast_cell {G : DiscreteKyleGame} {k : ℕ} (hk : 0 < k) (hkT : k = G.T)
    (c : InfoChain G k) (next : Finset (Fin G.N)) (hmem : next ∈ (G.partAt G.T).parts)
    (hsub : next ⊆ c.cell ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩) (s : Fin (G.T + 1)) :
    (c.extendLast hk hkT next hmem hsub).cell s =
      if hs : s.1 < k then c.cell ⟨s.1, hs⟩ else next := by rfl

/-- **Game tree nodes `𝕋`** (Definition 2.1): root, post-information insider nodes, post-insider
noise nodes, post-noise nature nodes, and terminal nodes. -/
inductive GameTreeNode (G : DiscreteKyleGame) where
  /-- Root node `r`. -/
  | root : GameTreeNode G
  /-- Insider decision node `(I_{1,i₁}, x₁, z₁, ..., I_{t,iₜ})` for round `t.1 + 1`. -/
  | info (t : Fin G.T) (hist : Fin t.1 → ↥G.EX × ↥G.EZ) (chain : InfoChain G (t.1 + 1)) :
      GameTreeNode G
  /-- Noise-trader node `(I_{1,i₁}, x₁, z₁, ..., I_{t,iₜ}, xₜ)` after insider action `x`. -/
  | insiderAct (t : Fin G.T) (hist : Fin t.1 → ↥G.EX × ↥G.EZ)
      (chain : InfoChain G (t.1 + 1)) (x : ↥G.EX) : GameTreeNode G
  /-- Nature information-revelation node `(I_{1,i₁}, x₁, z₁, ..., I_{t,iₜ}, xₜ, zₜ)`. -/
  | noiseAct (t : Fin G.T) (hist : Fin (t.1 + 1) → ↥G.EX × ↥G.EZ)
      (chain : InfoChain G (t.1 + 1)) : GameTreeNode G
  /-- Terminal node `(I_{1,i₁}, x₁, z₁, ..., I_{T+1,i}) ∈ Ω`. -/
  | terminal (hist : Fin G.T → ↥G.EX × ↥G.EZ) (chain : InfoChain G (G.T + 1)) :
      GameTreeNode G
  deriving DecidableEq

/-- Canonical directed edge relation `E ⊆ 𝕋 × 𝕋` of the game tree (Definition 2.1). -/
inductive GameTreeEdge (G : DiscreteKyleGame) : GameTreeNode G → GameTreeNode G → Prop where
  /-- Root `r` branches to initial information cells `I_{1,i₁}`. -/
  | ofRoot (hist : Fin 0 → ↥G.EX × ↥G.EZ) (chain : InfoChain G 1) :
      GameTreeEdge G .root (.info ⟨0, G.T_pos⟩ hist chain)
  /-- Insider moves from `(..., Iₜ)` to `(..., Iₜ, xₜ)`. -/
  | ofInfo (t : Fin G.T) (hist : Fin t.1 → ↥G.EX × ↥G.EZ) (chain : InfoChain G (t.1 + 1))
      (x : ↥G.EX) :
      GameTreeEdge G (.info t hist chain) (.insiderAct t hist chain x)
  /-- Noise trader moves from `(..., xₜ)` to `(..., xₜ, zₜ)`. -/
  | ofInsiderAct (t : Fin G.T) (hist : Fin t.1 → ↥G.EX × ↥G.EZ) (chain : InfoChain G (t.1 + 1))
      (x : ↥G.EX) (z : ↥G.EZ) :
      GameTreeEdge G (.insiderAct t hist chain x) (.noiseAct t (Fin.snoc hist (x, z)) chain)
  /-- Nature reveals next-round information `I_{t+1}` when `t + 1 < T`. -/
  | ofNoiseActNext (t : Fin G.T) (ht : t.1 + 1 < G.T)
      (hist : Fin (t.1 + 1) → ↥G.EX × ↥G.EZ) (chain : InfoChain G (t.1 + 1))
      (next : Finset (Fin G.N)) (hmem : next ∈ (G.partAt (t.1 + 1)).parts)
      (hsub : next ⊆ chain.cell ⟨t.1, Nat.lt_succ_self t.1⟩) :
      GameTreeEdge G (.noiseAct t hist chain)
        (.info ⟨t.1 + 1, ht⟩ hist (chain.extend (Nat.succ_pos _) next hmem hsub))
  /-- Nature reveals final state `I_{T+1} = {i}` after round `T` (`t.1 + 1 = G.T`). -/
  | ofNoiseActLast (t : Fin G.T) (ht : t.1 + 1 = G.T)
      (hist : Fin (t.1 + 1) → ↥G.EX × ↥G.EZ) (chain : InfoChain G (t.1 + 1))
      (next : Finset (Fin G.N)) (hmem : next ∈ (G.partAt G.T).parts)
      (hsub : next ⊆ chain.cell ⟨t.1, Nat.lt_succ_self t.1⟩) :
      GameTreeEdge G (.noiseAct t hist chain)
        (.terminal (fun s ↦ hist ⟨s.1, Nat.lt_of_lt_of_eq s.2 ht.symm⟩)
          (chain.extendLast (Nat.succ_pos _) ht next hmem hsub))

/-- Insider decision nodes `𝕋_X` (Definition 2.1). -/
@[ext]
structure TXNode (G : DiscreteKyleGame) where
  /-- Round index `t ∈ Fin T` (zero-indexed). -/
  t : Fin G.T
  /-- Past insider and noise orders `(xₛ, zₛ)_{s < t}`. -/
  hist : Fin t.1 → ↥G.EX × ↥G.EZ
  /-- Refining chain `(I_{1,i₁}, ..., I_{t+1,i_{t+1}})`. -/
  chain : InfoChain G (t.1 + 1)

/-- Canonical sigma equivalence for `TXNode G`. -/
def txNodeSigmaEquiv (G : DiscreteKyleGame) :
    TXNode G ≃ (t : Fin G.T) × ((Fin t.1 → ↥G.EX × ↥G.EZ) × InfoChain G (t.1 + 1)) where
  toFun τ := ⟨τ.t, τ.hist, τ.chain⟩
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instDecidableEqTXNode (G : DiscreteKyleGame) : DecidableEq (TXNode G) :=
  Equiv.decidableEq (txNodeSigmaEquiv G)

instance instFintypeTXNode (G : DiscreteKyleGame) : Fintype (TXNode G) :=
  Fintype.ofEquiv _ (txNodeSigmaEquiv G).symm

instance instNonemptyTXNode (G : DiscreteKyleGame) : Nonempty (TXNode G) :=
  ⟨⟨⟨0, G.T_pos⟩, finZeroElim, InfoChain.ofState G 1 ⟨0, G.N_pos⟩⟩⟩

/-- Canonical injection `𝕋_X → 𝕋`. -/
def TXNode.toTreeNode {G : DiscreteKyleGame} (τ : TXNode G) : GameTreeNode G :=
  .info τ.t τ.hist τ.chain

/-- Nature information-revelation nodes `𝕋_V` (Section 2.1 & 2.3). -/
inductive TVNode (G : DiscreteKyleGame) where
  /-- Root node `r ∈ 𝕋_V`. -/
  | root : TVNode G
  /-- Node `(I_{1,i₁}, x₁, z₁, ..., I_{t,iₜ}, xₜ, zₜ)` after round `t.1 + 1`. -/
  | afterNoise (t : Fin G.T) (hist : Fin (t.1 + 1) → ↥G.EX × ↥G.EZ)
      (chain : InfoChain G (t.1 + 1)) : TVNode G
  deriving DecidableEq

/-- Canonical injection `𝕋_V → 𝕋`. -/
def TVNode.toTreeNode {G : DiscreteKyleGame} : TVNode G → GameTreeNode G
  | .root => .root
  | .afterNoise t hist chain => .noiseAct t hist chain

/-- Terminal nodes `Ω ⊆ 𝕋` (Section 2.1). -/
@[ext]
structure Omega (G : DiscreteKyleGame) where
  /-- Realized action pairs `(xₛ, zₛ)_{s < T}`. -/
  hist : Fin G.T → ↥G.EX × ↥G.EZ
  /-- Full refining chain `(I_{1,i₁}, ..., I_{T+1,i})`. -/
  chain : InfoChain G (G.T + 1)

instance instDecidableEqOmega (G : DiscreteKyleGame) : DecidableEq (Omega G) := fun a b ↦
  if hh : a.hist = b.hist then
    if hc : a.chain = b.chain then isTrue (Omega.ext hh hc)
    else isFalse (fun h ↦ hc (congrArg Omega.chain h))
  else isFalse (fun h ↦ hh (congrArg Omega.hist h))

/-- Product equivalence for `Omega G`. -/
def omegaProdEquiv (G : DiscreteKyleGame) :
    Omega G ≃ (Fin G.T → ↥G.EX × ↥G.EZ) × InfoChain G (G.T + 1) where
  toFun ω := ⟨ω.hist, ω.chain⟩
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintypeOmega (G : DiscreteKyleGame) : Fintype (Omega G) :=
  Fintype.ofEquiv _ (omegaProdEquiv G).symm

/-- Canonical injection `Ω → 𝕋`. -/
def Omega.toTreeNode {G : DiscreteKyleGame} (ω : Omega G) : GameTreeNode G :=
  .terminal ω.hist ω.chain

/-- Unique fundamental state `i ∈ Fin N` determined by a terminal chain `(I₁, ..., I_{T+1})`. -/
def InfoChain.terminalState {G : DiscreteKyleGame} (c : InfoChain G (G.T + 1)) : Fin G.N :=
  (c.last_nonempty (Nat.succ_pos G.T)).choose

lemma InfoChain.terminalState_mem {G : DiscreteKyleGame} (c : InfoChain G (G.T + 1)) :
    c.terminalState ∈ c.cell ⟨G.T, Nat.lt_succ_self G.T⟩ :=
  (c.last_nonempty (Nat.succ_pos G.T)).choose_spec

lemma InfoChain.eq_ofState_terminalState {G : DiscreteKyleGame} (c : InfoChain G (G.T + 1)) :
    c = InfoChain.ofState G (G.T + 1) c.terminalState :=
  c.eq_ofState_of_mem (Nat.succ_pos G.T) c.terminalState_mem

lemma InfoChain.terminalState_ofState (G : DiscreteKyleGame) (i : Fin G.N) :
    (InfoChain.ofState G (G.T + 1) i).terminalState = i := by
  have hmem := (InfoChain.ofState G (G.T + 1) i).terminalState_mem
  change _ ∈ (G.partAt G.T).part i at hmem
  rw [G.partAt_T_part i, Finset.mem_singleton] at hmem
  exact hmem

/-- Fundamental state `i ∈ Fin N` realized at terminal node `ω ∈ Ω`. -/
def Omega.state {G : DiscreteKyleGame} (ω : Omega G) : Fin G.N :=
  ω.chain.terminalState

/-- Construct a terminal node `ω ∈ Ω` from a state `i` and realized path `hist`. -/
def Omega.ofStateHist (G : DiscreteKyleGame) (i : Fin G.N) (hist : Fin G.T → ↥G.EX × ↥G.EZ) :
    Omega G :=
  ⟨hist, InfoChain.ofState G (G.T + 1) i⟩

@[simp]
lemma Omega.state_ofStateHist (G : DiscreteKyleGame) (i : Fin G.N)
    (hist : Fin G.T → ↥G.EX × ↥G.EZ) : (Omega.ofStateHist G i hist).state = i :=
  InfoChain.terminalState_ofState G i

@[simp]
lemma Omega.hist_ofStateHist (G : DiscreteKyleGame) (i : Fin G.N)
    (hist : Fin G.T → ↥G.EX × ↥G.EZ) : (Omega.ofStateHist G i hist).hist = hist := by rfl

@[simp]
lemma Omega.chain_ofStateHist (G : DiscreteKyleGame) (i : Fin G.N)
    (hist : Fin G.T → ↥G.EX × ↥G.EZ) :
    (Omega.ofStateHist G i hist).chain = InfoChain.ofState G (G.T + 1) i := by rfl

lemma Omega.chain_eq_ofState {G : DiscreteKyleGame} (ω : Omega G) :
    ω.chain = InfoChain.ofState G (G.T + 1) ω.state :=
  ω.chain.eq_ofState_terminalState

lemma Omega.eq_ofStateHist_state {G : DiscreteKyleGame} (ω : Omega G) :
    ω = Omega.ofStateHist G ω.state ω.hist := by
  ext1
  · rfl
  · exact ω.chain.eq_ofState_terminalState

/-- Equivalence `Ω ≃ Fin N × (Fin T → E_X × E_Z)` reflecting uniqueness of `I₁ ⊇ ... ⊇ I_{T+1}`. -/
def omegaEquivStateHist (G : DiscreteKyleGame) :
    Omega G ≃ Fin G.N × (Fin G.T → ↥G.EX × ↥G.EZ) where
  toFun ω := (ω.state, ω.hist)
  invFun p := Omega.ofStateHist G p.1 p.2
  left_inv ω := (Omega.eq_ofStateHist_state ω).symm
  right_inv p := by simp

@[simp]
lemma omegaEquivStateHist_apply (G : DiscreteKyleGame) (ω : Omega G) :
    omegaEquivStateHist G ω = (ω.state, ω.hist) := by rfl

@[simp]
lemma omegaEquivStateHist_symm_apply (G : DiscreteKyleGame)
    (p : Fin G.N × (Fin G.T → ↥G.EX × ↥G.EZ)) :
    (omegaEquivStateHist G).symm p = Omega.ofStateHist G p.1 p.2 := by rfl

/-- Insider decision node visited by terminal path `ω ∈ Ω` at round `s : Fin G.T`. -/
def Omega.txNodeAt {G : DiscreteKyleGame} (ω : Omega G) (s : Fin G.T) : TXNode G where
  t := s
  hist k := ω.hist ⟨k.1, lt_trans k.2 s.2⟩
  chain := ω.chain.take (Nat.succ_le_of_lt (Nat.lt_succ_of_lt s.2))

lemma Omega.txNodeAt_eq {G : DiscreteKyleGame} (ω : Omega G) (s : Fin G.T) :
    ω.txNodeAt s =
      ⟨s, fun k ↦ ω.hist ⟨k.1, lt_trans k.2 s.2⟩,
        ω.chain.take (Nat.succ_le_of_lt (Nat.lt_succ_of_lt s.2))⟩ := by rfl

@[simp]
lemma Omega.txNodeAt_t {G : DiscreteKyleGame} (ω : Omega G) (s : Fin G.T) :
    (ω.txNodeAt s).t = s := by rfl

lemma Omega.txNodeAt_hist {G : DiscreteKyleGame} (ω : Omega G) (s : Fin G.T) (k : Fin s.1) :
    (ω.txNodeAt s).hist (k.cast (congrArg Fin.val (ω.txNodeAt_t s)).symm) =
      ω.hist ⟨k.1, lt_trans k.2 s.2⟩ := by rfl

lemma Omega.txNodeAt_chain_cell {G : DiscreteKyleGame} (ω : Omega G) (s : Fin G.T)
    (k : Fin (s.1 + 1)) :
    (ω.txNodeAt s).chain.cell
        (k.cast (congrArg (fun x : Fin G.T ↦ x.1 + 1) (ω.txNodeAt_t s)).symm) =
      ω.chain.cell ⟨k.1, lt_trans k.2 (Nat.succ_lt_succ s.2)⟩ := by rfl

/-- Nature transition probability `p_V(τ, next)` (Definition 2.2). -/
def probV (G : DiscreteKyleGame) : TVNode G → Finset (Fin G.N) → ℝ
  | .root, next => ∑ i ∈ next, G.nu i
  | .afterNoise t _ chain, next =>
    (∑ i ∈ next, G.nu i) / (∑ j ∈ chain.cell ⟨t.1, Nat.lt_succ_self t.1⟩, G.nu j)

lemma probV_root (G : DiscreteKyleGame) (next : Finset (Fin G.N)) :
    G.probV .root next = ∑ i ∈ next, G.nu i := by rfl

lemma probV_afterNoise (G : DiscreteKyleGame) (t : Fin G.T)
    (hist : Fin (t.1 + 1) → ↥G.EX × ↥G.EZ) (chain : InfoChain G (t.1 + 1))
    (next : Finset (Fin G.N)) :
    G.probV (.afterNoise t hist chain) next =
      (∑ i ∈ next, G.nu i) / (∑ j ∈ chain.cell ⟨t.1, Nat.lt_succ_self t.1⟩, G.nu j) := by rfl

lemma probV_pos_of_mem (G : DiscreteKyleGame) (τ : TVNode G) (next : Finset (Fin G.N))
    (hnext : next.Nonempty) : 0 < G.probV τ next := by
  cases τ with
  | root => rw [probV_root]; exact Finset.sum_pos (fun i _ ↦ G.nu_pos i) hnext
  | afterNoise t hist chain =>
    rw [probV_afterNoise]
    exact div_pos (Finset.sum_pos (fun i _ ↦ G.nu_pos i) hnext)
      (G.nu_pos_of_mem_part t.1 (chain.mem_part ⟨t.1, Nat.lt_succ_self t.1⟩))

/-- Noise-trader probability assignment `p_Z(τ, z) = ζ({z})` (Equation (2.1)). -/
def probZ (G : DiscreteKyleGame) (_ : GameTreeNode G) (z : ↥G.EZ) : ℝ := G.zeta z

@[simp]
lemma probZ_apply (G : DiscreteKyleGame) (τ : GameTreeNode G) (z : ↥G.EZ) :
    G.probZ τ z = G.zeta z := by rfl

end GameTree

/-! ### Strategies, beliefs, pricing systems, payoffs, and equilibria (Sections 2.1–2.4) -/

section StrategiesAndEquilibria

/-- Ambient Euclidean space for behaviour strategies `𝕋_X → E_X → ℝ`. -/
abbrev BehaviourStrategySpace (G : DiscreteKyleGame) : Type := TXNode G → ↥G.EX → ℝ

/-- Set of behaviour strategies `Ξ := {ξ : 𝕋_X → ΔE_X}` (Definition 2.3). -/
def Xi (G : DiscreteKyleGame) : Set (BehaviourStrategySpace G) :=
  Set.pi Set.univ fun _ ↦ probSimplex ↥G.EX

lemma mem_Xi_iff {G : DiscreteKyleGame} {ξ : BehaviourStrategySpace G} :
    ξ ∈ Xi G ↔ ∀ τ : TXNode G, ξ τ ∈ probSimplex ↥G.EX := by
  simp [Xi]

lemma mem_Xi_iff_forall {G : DiscreteKyleGame} {ξ : BehaviourStrategySpace G} :
    ξ ∈ Xi G ↔ ∀ τ : TXNode G, (∀ x : ↥G.EX, 0 ≤ ξ τ x) ∧ ∑ x : ↥G.EX, ξ τ x = 1 := by
  simp [Xi, mem_probSimplex_iff]

lemma isCompact_Xi (G : DiscreteKyleGame) : IsCompact (Xi G) :=
  isCompact_univ_pi fun _ ↦ isCompact_probSimplex

lemma convex_Xi (G : DiscreteKyleGame) : Convex ℝ (Xi G) :=
  convex_pi fun _ _ ↦ convex_probSimplex

lemma nonempty_Xi (G : DiscreteKyleGame) : (Xi G).Nonempty := by
  obtain ⟨p, hp⟩ := nonempty_probSimplex (α := ↥G.EX)
  exact ⟨fun _ ↦ p, mem_Xi_iff.2 fun _ ↦ hp⟩

/-- Completely mixed behaviour strategies `Ξ⁰` (Definition 2.8). -/
def XiZero (G : DiscreteKyleGame) : Set (BehaviourStrategySpace G) :=
  { ξ ∈ Xi G | ∀ τ : TXNode G, ∀ x : ↥G.EX, 0 < ξ τ x }

lemma mem_XiZero_iff {G : DiscreteKyleGame} {ξ : BehaviourStrategySpace G} :
    ξ ∈ XiZero G ↔ ξ ∈ Xi G ∧ ∀ τ : TXNode G, ∀ x : ↥G.EX, 0 < ξ τ x := by rfl

/-- `ε`-perturbed behaviour strategies `Ξ^ε` (Section 2.4). -/
def XiEps (G : DiscreteKyleGame) (ε : ℝ) : Set (BehaviourStrategySpace G) :=
  { ξ ∈ Xi G | ∀ τ : TXNode G, ∀ x : ↥G.EX, ε ≤ ξ τ x }

lemma mem_XiEps_iff {G : DiscreteKyleGame} {ε : ℝ} {ξ : BehaviourStrategySpace G} :
    ξ ∈ XiEps G ε ↔ ξ ∈ Xi G ∧ ∀ τ : TXNode G, ∀ x : ↥G.EX, ε ≤ ξ τ x := by rfl

lemma XiEps_subset_Xi (G : DiscreteKyleGame) (ε : ℝ) : XiEps G ε ⊆ Xi G :=
  fun _ h ↦ h.1

lemma XiEps_subset_XiZero {G : DiscreteKyleGame} {ε : ℝ} (hε : 0 < ε) :
    XiEps G ε ⊆ XiZero G :=
  fun _ ⟨hξ, hlb⟩ ↦ ⟨hξ, fun τ x ↦ lt_of_lt_of_le hε (hlb τ x)⟩

lemma isCompact_XiEps (G : DiscreteKyleGame) (ε : ℝ) : IsCompact (XiEps G ε) := by
  have heq : XiEps G ε =
      Xi G ∩ ⋂ (τ : TXNode G) (x : ↥G.EX), {ξ : BehaviourStrategySpace G | ε ≤ ξ τ x} := by
    ext ξ; simp [mem_XiEps_iff]
  rw [heq]
  exact (isCompact_Xi G).inter_right
    (isClosed_iInter fun τ ↦ isClosed_iInter fun x ↦
      isClosed_le continuous_const ((continuous_apply x).comp (continuous_apply τ)))

lemma convex_XiEps (G : DiscreteKyleGame) (ε : ℝ) : Convex ℝ (XiEps G ε) := by
  intro ξ₁ h₁ ξ₂ h₂ a b ha hb hab
  refine ⟨convex_Xi G h₁.1 h₂.1 ha hb hab, fun τ x ↦ ?_⟩
  have ha1 : a * ε ≤ a * ξ₁ τ x := mul_le_mul_of_nonneg_left (h₁.2 τ x) ha
  have hb1 : b * ε ≤ b * ξ₂ τ x := mul_le_mul_of_nonneg_left (h₂.2 τ x) hb
  calc
    ε = (a + b) * ε := by rw [hab, one_mul]
    _ = a * ε + b * ε := add_mul a b ε
    _ ≤ a * ξ₁ τ x + b * ξ₂ τ x := add_le_add ha1 hb1

lemma nonempty_XiEps {G : DiscreteKyleGame} {ε : ℝ}
    (hε : ε * (Fintype.card ↥G.EX : ℝ) ≤ 1) (hε0 : 0 ≤ ε) :
    (XiEps G ε).Nonempty := by
  let x₀ : ↥G.EX := Classical.arbitrary ↥G.EX
  let K : ℝ := (Fintype.card ↥G.EX : ℝ)
  let p : ↥G.EX → ℝ := fun x ↦ ε + if x = x₀ then 1 - ε * K else 0
  have hp_mem : p ∈ probSimplex ↥G.EX := by
    refine ⟨fun x ↦ ?_, ?_⟩
    · dsimp [p]
      split_ifs <;> linarith
    · simp only [p, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      change K * ε + (1 - ε * K) = 1
      ring
  refine ⟨fun _ ↦ p, mem_Xi_iff.2 fun _ ↦ hp_mem, fun _ x ↦ ?_⟩
  dsimp [p]
  split_ifs <;> linarith

/-- Ambient Euclidean space for market-maker pricing systems `S = (Sₜ)_{t=1}^T`. -/
abbrev PricingSpace (G : DiscreteKyleGame) : Type :=
  (t : Fin G.T) → (Fin (t.1 + 1) → ↥G.EY) → ℝ

/-- Admissible pricing systems `𝒮` taking values in `[v^N, v^1]` (Definition 2.4). -/
def PricingSet (G : DiscreteKyleGame) : Set (PricingSpace G) :=
  { S | ∀ (t : Fin G.T) (y : Fin (t.1 + 1) → ↥G.EY), S t y ∈ Set.Icc G.vMin G.vMax }

lemma mem_PricingSet_iff {G : DiscreteKyleGame} {S : PricingSpace G} :
    S ∈ PricingSet G ↔
      ∀ (t : Fin G.T) (y : Fin (t.1 + 1) → ↥G.EY), S t y ∈ Set.Icc G.vMin G.vMax := by rfl

/-- Ambient Euclidean space for market-maker belief systems `μ = (μₜ)_{t=1}^T`. -/
abbrev BeliefSpace (G : DiscreteKyleGame) : Type :=
  (t : Fin G.T) → (Fin (t.1 + 1) → ↥G.EY) → Fin G.N → ℝ

/-- Set of belief systems `ℳ` (Definition 2.6). -/
def BeliefSet (G : DiscreteKyleGame) : Set (BeliefSpace G) :=
  Set.pi Set.univ fun _ ↦ Set.pi Set.univ fun _ ↦ probSimplex (Fin G.N)

lemma mem_BeliefSet_iff {G : DiscreteKyleGame} {μ : BeliefSpace G} :
    μ ∈ BeliefSet G ↔
      ∀ (t : Fin G.T) (y : Fin (t.1 + 1) → ↥G.EY), μ t y ∈ probSimplex (Fin G.N) := by
  simp [BeliefSet]

lemma isCompact_BeliefSet (G : DiscreteKyleGame) : IsCompact (BeliefSet G) :=
  isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_probSimplex

lemma convex_BeliefSet (G : DiscreteKyleGame) : Convex ℝ (BeliefSet G) :=
  convex_pi fun _ _ ↦ convex_pi fun _ _ ↦ convex_probSimplex

lemma nonempty_BeliefSet (G : DiscreteKyleGame) : (BeliefSet G).Nonempty := by
  obtain ⟨p, hp⟩ := nonempty_probSimplex (α := Fin G.N)
  exact ⟨fun _ _ ↦ p, mem_BeliefSet_iff.2 fun _ _ ↦ hp⟩

/-- Pricing system `S^μ ∈ 𝒮` induced by a belief system `μ` (Definition 2.7). -/
def pricingOfBelief (G : DiscreteKyleGame) (μ : BeliefSpace G) : PricingSpace G :=
  fun t y ↦ ∑ i : Fin G.N, μ t y i * G.v i

@[simp]
lemma pricingOfBelief_apply (G : DiscreteKyleGame) (μ : BeliefSpace G)
    (t : Fin G.T) (y : Fin (t.1 + 1) → ↥G.EY) :
    G.pricingOfBelief μ t y = ∑ i : Fin G.N, μ t y i * G.v i := by rfl

lemma pricingOfBelief_mem_PricingSet {G : DiscreteKyleGame} {μ : BeliefSpace G}
    (hμ : μ ∈ BeliefSet G) : G.pricingOfBelief μ ∈ PricingSet G := by
  intro t y
  have hsim := (mem_BeliefSet_iff.1 hμ) t y
  have h0 : ∀ i, 0 ≤ μ t y i := hsim.1
  have h1 : ∑ i, μ t y i = 1 := hsim.2
  rw [pricingOfBelief_apply]
  constructor
  · calc
      G.vMin = ∑ i, μ t y i * G.vMin := by rw [← Finset.sum_mul, h1, one_mul]
      _ ≤ ∑ i, μ t y i * G.v i :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (G.vMin_le_v i) (h0 i)
  · calc
      ∑ i, μ t y i * G.v i ≤ ∑ i, μ t y i * G.vMax :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (G.v_le_vMax i) (h0 i)
      _ = G.vMax := by rw [← Finset.sum_mul, h1, one_mul]

/-- Realisation probability `p^ξ(ω)` of terminal node `ω ∈ Ω` under `ξ` (Equation (2.2)). -/
def realisationProb (G : DiscreteKyleGame) (ξ : BehaviourStrategySpace G) (ω : Omega G) : ℝ :=
  G.nu ω.state * ∏ s : Fin G.T, ξ (ω.txNodeAt s) (ω.hist s).1 * G.zeta (ω.hist s).2

lemma realisationProb_def (G : DiscreteKyleGame) (ξ : BehaviourStrategySpace G) (ω : Omega G) :
    G.realisationProb ξ ω =
      G.nu ω.state * ∏ s : Fin G.T, ξ (ω.txNodeAt s) (ω.hist s).1 * G.zeta (ω.hist s).2 := by
  rfl

/-- Total order-flow prefix `y_1, ..., y_{t+1}` realized along terminal path `ω`. -/
def Omega.orderFlowPrefix {G : DiscreteKyleGame} (ω : Omega G) (t : Fin G.T) :
    Fin (t.1 + 1) → ↥G.EY :=
  fun s ↦ G.addEY (ω.hist ⟨s.1, lt_of_lt_of_le s.2 t.2⟩).1
    (ω.hist ⟨s.1, lt_of_lt_of_le s.2 t.2⟩).2

@[simp]
lemma Omega.orderFlowPrefix_apply {G : DiscreteKyleGame} (ω : Omega G) (t : Fin G.T)
    (s : Fin (t.1 + 1)) :
    ω.orderFlowPrefix t s =
      G.addEY (ω.hist ⟨s.1, lt_of_lt_of_le s.2 t.2⟩).1
        (ω.hist ⟨s.1, lt_of_lt_of_le s.2 t.2⟩).2 := by rfl

/-- Insider's path payoff `U(ω, S)` along terminal node `ω` (Section 2.2). -/
def payoff (G : DiscreteKyleGame) (S : PricingSpace G) (ω : Omega G) : ℝ :=
  ∑ t : Fin G.T, (G.v ω.state - S t (ω.orderFlowPrefix t)) * (ω.hist t).1.1

lemma payoff_def (G : DiscreteKyleGame) (S : PricingSpace G) (ω : Omega G) :
    G.payoff S ω =
      ∑ t : Fin G.T, (G.v ω.state - S t (ω.orderFlowPrefix t)) * (ω.hist t).1.1 := by rfl

/-- Insider's expected utility `u(ξ, S)` (Equation (2.3)). -/
def expectedUtility (G : DiscreteKyleGame) (ξ : BehaviourStrategySpace G)
    (S : PricingSpace G) : ℝ :=
  ∑ ω : Omega G, G.realisationProb ξ ω * G.payoff S ω

lemma expectedUtility_def (G : DiscreteKyleGame) (ξ : BehaviourStrategySpace G)
    (S : PricingSpace G) :
    G.expectedUtility ξ S = ∑ ω : Omega G, G.realisationProb ξ ω * G.payoff S ω := by rfl

/-- Joint probability `p_Y^ξ(i, y_1, ..., y_{t+1})` (Equation (2.4)). -/
def orderFlowJointProb (G : DiscreteKyleGame) (ξ : BehaviourStrategySpace G)
    (t : Fin G.T) (i : Fin G.N) (y : Fin (t.1 + 1) → ↥G.EY) : ℝ :=
  ∑ ω : Omega G with ω.state = i ∧ ω.orderFlowPrefix t = y, G.realisationProb ξ ω

lemma orderFlowJointProb_def (G : DiscreteKyleGame) (ξ : BehaviourStrategySpace G)
    (t : Fin G.T) (i : Fin G.N) (y : Fin (t.1 + 1) → ↥G.EY) :
    G.orderFlowJointProb ξ t i y =
      ∑ ω : Omega G with ω.state = i ∧ ω.orderFlowPrefix t = y, G.realisationProb ξ ω := by rfl

/-- Marginal probability `p_Y^ξ(y_1, ..., y_{t+1})` of observed order flow up to round `t+1`. -/
def orderFlowMarginalProb (G : DiscreteKyleGame) (ξ : BehaviourStrategySpace G)
    (t : Fin G.T) (y : Fin (t.1 + 1) → ↥G.EY) : ℝ :=
  ∑ i : Fin G.N, G.orderFlowJointProb ξ t i y

lemma orderFlowMarginalProb_def (G : DiscreteKyleGame) (ξ : BehaviourStrategySpace G)
    (t : Fin G.T) (y : Fin (t.1 + 1) → ↥G.EY) :
    G.orderFlowMarginalProb ξ t y = ∑ i : Fin G.N, G.orderFlowJointProb ξ t i y := by rfl

/-- Conditional probability `p_Y^ξ(i ∣ y_1, ..., y_{t+1})` by Bayes' rule (Equation (2.5)). -/
def condBeliefProb (G : DiscreteKyleGame) (ξ : BehaviourStrategySpace G)
    (t : Fin G.T) (i : Fin G.N) (y : Fin (t.1 + 1) → ↥G.EY) : ℝ :=
  G.orderFlowJointProb ξ t i y / G.orderFlowMarginalProb ξ t y

lemma condBeliefProb_def (G : DiscreteKyleGame) (ξ : BehaviourStrategySpace G)
    (t : Fin G.T) (i : Fin G.N) (y : Fin (t.1 + 1) → ↥G.EY) :
    G.condBeliefProb ξ t i y =
      G.orderFlowJointProb ξ t i y / G.orderFlowMarginalProb ξ t y := by rfl

/-- **Rational pricing** `S ∈ 𝒮` assuming `ξ ∈ Ξ` (Definition 2.4 / Equation (2.6)). -/
def IsRationalPricing (G : DiscreteKyleGame) (ξ : BehaviourStrategySpace G)
    (S : PricingSpace G) : Prop :=
  S ∈ PricingSet G ∧
    ∀ (t : Fin G.T) (y : Fin (t.1 + 1) → ↥G.EY),
      0 < G.orderFlowMarginalProb ξ t y →
      S t y = ∑ i : Fin G.N, G.condBeliefProb ξ t i y * G.v i

lemma isRationalPricing_iff {G : DiscreteKyleGame} {ξ : BehaviourStrategySpace G}
    {S : PricingSpace G} :
    G.IsRationalPricing ξ S ↔
      S ∈ PricingSet G ∧
        ∀ (t : Fin G.T) (y : Fin (t.1 + 1) → ↥G.EY),
          0 < G.orderFlowMarginalProb ξ t y →
          S t y = ∑ i : Fin G.N, G.condBeliefProb ξ t i y * G.v i := by rfl

/-- **Kyle equilibrium** `(ξ⋆, S⋆) ∈ Ξ × 𝒮` (Definition 2.5). -/
def IsKyleEquilibrium (G : DiscreteKyleGame) (ξ : BehaviourStrategySpace G)
    (S : PricingSpace G) : Prop :=
  ξ ∈ Xi G ∧ S ∈ PricingSet G ∧
    (∀ ξ' ∈ Xi G, G.expectedUtility ξ' S ≤ G.expectedUtility ξ S) ∧
    G.IsRationalPricing ξ S

lemma isKyleEquilibrium_iff {G : DiscreteKyleGame} {ξ : BehaviourStrategySpace G}
    {S : PricingSpace G} :
    G.IsKyleEquilibrium ξ S ↔
      ξ ∈ Xi G ∧ S ∈ PricingSet G ∧
        (∀ ξ' ∈ Xi G, G.expectedUtility ξ' S ≤ G.expectedUtility ξ S) ∧
        G.IsRationalPricing ξ S := by rfl

/-- **Rational beliefs** `μ ∈ ℳ` assuming `ξ` (Definition 2.7 / Equation (2.7)). -/
def IsRationalBelief (G : DiscreteKyleGame) (ξ : BehaviourStrategySpace G)
    (μ : BeliefSpace G) : Prop :=
  μ ∈ BeliefSet G ∧
    ∀ (t : Fin G.T) (y : Fin (t.1 + 1) → ↥G.EY) (i : Fin G.N),
      0 < G.orderFlowMarginalProb ξ t y →
      μ t y i = G.condBeliefProb ξ t i y

lemma isRationalBelief_iff {G : DiscreteKyleGame} {ξ : BehaviourStrategySpace G}
    {μ : BeliefSpace G} :
    G.IsRationalBelief ξ μ ↔
      μ ∈ BeliefSet G ∧
        ∀ (t : Fin G.T) (y : Fin (t.1 + 1) → ↥G.EY) (i : Fin G.N),
          0 < G.orderFlowMarginalProb ξ t y →
          μ t y i = G.condBeliefProb ξ t i y := by rfl

/-- **Consistent beliefs** `(ξ, μ)` (Definition 2.9): `μ` is a limit of rational beliefs
`μₙ` along a sequence `ξₙ ∈ Ξ⁰` converging to `ξ`. -/
def IsConsistentBelief (G : DiscreteKyleGame) (ξ : BehaviourStrategySpace G)
    (μ : BeliefSpace G) : Prop :=
  ξ ∈ Xi G ∧ μ ∈ BeliefSet G ∧
    ∃ (ξs : ℕ → BehaviourStrategySpace G) (μs : ℕ → BeliefSpace G),
      (∀ n, ξs n ∈ XiZero G) ∧
      (∀ n, G.IsRationalBelief (ξs n) (μs n)) ∧
      Tendsto (fun n ↦ (ξs n, μs n)) atTop (𝓝 (ξ, μ))

lemma isConsistentBelief_iff {G : DiscreteKyleGame} {ξ : BehaviourStrategySpace G}
    {μ : BeliefSpace G} :
    G.IsConsistentBelief ξ μ ↔
      ξ ∈ Xi G ∧ μ ∈ BeliefSet G ∧
        ∃ (ξs : ℕ → BehaviourStrategySpace G) (μs : ℕ → BeliefSpace G),
          (∀ n, ξs n ∈ XiZero G) ∧
          (∀ n, G.IsRationalBelief (ξs n) (μs n)) ∧
          Tendsto (fun n ↦ (ξs n, μs n)) atTop (𝓝 (ξ, μ)) := by rfl

/-- Predicate asserting a terminal path `ω ∈ Ω` passes through a `𝕋_V` node `τ`. -/
def Omega.AfterTV {G : DiscreteKyleGame} (ω : Omega G) : TVNode G → Prop
  | .root => True
  | .afterNoise t hist chain =>
    (∀ s : Fin (t.1 + 1), ω.hist ⟨s.1, Nat.lt_of_lt_of_le s.2 t.2⟩ = hist s) ∧
    (∀ s : Fin (t.1 + 1),
      ω.chain.cell ⟨s.1, lt_trans s.2 (Nat.succ_lt_succ t.2)⟩ = chain.cell s)

@[simp]
lemma Omega.afterTV_root {G : DiscreteKyleGame} (ω : Omega G) : ω.AfterTV .root ↔ True := by rfl

lemma Omega.afterTV_afterNoise {G : DiscreteKyleGame} (ω : Omega G) (t : Fin G.T)
    (hist : Fin (t.1 + 1) → ↥G.EX × ↥G.EZ) (chain : InfoChain G (t.1 + 1)) :
    ω.AfterTV (.afterNoise t hist chain) ↔
      (∀ s : Fin (t.1 + 1), ω.hist ⟨s.1, Nat.lt_of_lt_of_le s.2 t.2⟩ = hist s) ∧
      (∀ s : Fin (t.1 + 1),
        ω.chain.cell ⟨s.1, lt_trans s.2 (Nat.succ_lt_succ t.2)⟩ = chain.cell s) := by rfl

instance instDecidableOmegaAfterTV (G : DiscreteKyleGame) (ω : Omega G) (τ : TVNode G) :
    Decidable (ω.AfterTV τ) :=
  match τ with
  | .root => decidable_of_iff True (Omega.afterTV_root ω).symm
  | .afterNoise t hist chain => decidable_of_iff
      ((∀ s : Fin (t.1 + 1), ω.hist ⟨s.1, Nat.lt_of_lt_of_le s.2 t.2⟩ = hist s) ∧
       (∀ s : Fin (t.1 + 1),
         ω.chain.cell ⟨s.1, lt_trans s.2 (Nat.succ_lt_succ t.2)⟩ = chain.cell s))
      (Omega.afterTV_afterNoise ω t hist chain).symm

/-- Predicate asserting a terminal path `ω ∈ Ω` passes through a `𝕋_X` node `τ`. -/
def Omega.AfterTX {G : DiscreteKyleGame} (ω : Omega G) (τ : TXNode G) : Prop :=
  (∀ s : Fin τ.t.1, ω.hist ⟨s.1, lt_trans s.2 τ.t.2⟩ = τ.hist s) ∧
  (∀ s : Fin (τ.t.1 + 1),
    ω.chain.cell ⟨s.1, lt_trans s.2 (Nat.succ_lt_succ τ.t.2)⟩ = τ.chain.cell s)

lemma Omega.afterTX_iff {G : DiscreteKyleGame} (ω : Omega G) (τ : TXNode G) :
    ω.AfterTX τ ↔
      (∀ s : Fin τ.t.1, ω.hist ⟨s.1, lt_trans s.2 τ.t.2⟩ = τ.hist s) ∧
      (∀ s : Fin (τ.t.1 + 1),
        ω.chain.cell ⟨s.1, lt_trans s.2 (Nat.succ_lt_succ τ.t.2)⟩ = τ.chain.cell s) := by rfl

instance instDecidableOmegaAfterTX (G : DiscreteKyleGame) (ω : Omega G) (τ : TXNode G) :
    Decidable (ω.AfterTX τ) :=
  decidable_of_iff
    ((∀ s : Fin τ.t.1, ω.hist ⟨s.1, lt_trans s.2 τ.t.2⟩ = τ.hist s) ∧
     (∀ s : Fin (τ.t.1 + 1),
       ω.chain.cell ⟨s.1, lt_trans s.2 (Nat.succ_lt_succ τ.t.2)⟩ = τ.chain.cell s))
    (Omega.afterTX_iff ω τ).symm

/-- Subgame conditional probability `p_τ^ξ(ω)` starting at nature node `τ ∈ 𝕋_V`
(Equation (2.8)). -/
def subgameRealisationProbV (G : DiscreteKyleGame) (τ : TVNode G)
    (ξ : BehaviourStrategySpace G) (ω : Omega G) : ℝ :=
  match τ with
  | .root => G.realisationProb ξ ω
  | .afterNoise t _ chain =>
    (G.nu ω.state / ∑ j ∈ chain.cell ⟨t.1, Nat.lt_succ_self t.1⟩, G.nu j) *
      ∏ s : Fin G.T with t.1 < s.1, ξ (ω.txNodeAt s) (ω.hist s).1 * G.zeta (ω.hist s).2

@[simp]
lemma subgameRealisationProbV_root (G : DiscreteKyleGame) (ξ : BehaviourStrategySpace G)
    (ω : Omega G) : G.subgameRealisationProbV .root ξ ω = G.realisationProb ξ ω := by rfl

lemma subgameRealisationProbV_afterNoise (G : DiscreteKyleGame) (t : Fin G.T)
    (hist : Fin (t.1 + 1) → ↥G.EX × ↥G.EZ) (chain : InfoChain G (t.1 + 1))
    (ξ : BehaviourStrategySpace G) (ω : Omega G) :
    G.subgameRealisationProbV (.afterNoise t hist chain) ξ ω =
      (G.nu ω.state / ∑ j ∈ chain.cell ⟨t.1, Nat.lt_succ_self t.1⟩, G.nu j) *
        ∏ s : Fin G.T with t.1 < s.1, ξ (ω.txNodeAt s) (ω.hist s).1 * G.zeta (ω.hist s).2 := by
  rfl

/-- Subgame expected utility `u_τ(ξ, S)` starting at `τ ∈ 𝕋_V` (Section 2.3). -/
def subgameUtilityV (G : DiscreteKyleGame) (τ : TVNode G)
    (ξ : BehaviourStrategySpace G) (S : PricingSpace G) : ℝ :=
  ∑ ω : Omega G with ω.AfterTV τ, G.subgameRealisationProbV τ ξ ω * G.payoff S ω

lemma subgameUtilityV_def (G : DiscreteKyleGame) (τ : TVNode G)
    (ξ : BehaviourStrategySpace G) (S : PricingSpace G) :
    G.subgameUtilityV τ ξ S =
      ∑ ω : Omega G with ω.AfterTV τ, G.subgameRealisationProbV τ ξ ω * G.payoff S ω := by rfl

@[simp]
lemma subgameUtilityV_root (G : DiscreteKyleGame) (ξ : BehaviourStrategySpace G)
    (S : PricingSpace G) :
    G.subgameUtilityV .root ξ S = G.expectedUtility ξ S := by
  simp [subgameUtilityV_def, subgameRealisationProbV_root, expectedUtility_def]

/-- **Subgame optimality** of `ξ⋆` in a subset `Ξ'` (Definition 2.10). -/
def IsSubgameOptimalOn (G : DiscreteKyleGame) (Ξ' : Set (BehaviourStrategySpace G))
    (ξ : BehaviourStrategySpace G) (S : PricingSpace G) : Prop :=
  ξ ∈ Ξ' ∧ ∀ τ : TVNode G, ∀ ξ' ∈ Ξ', G.subgameUtilityV τ ξ' S ≤ G.subgameUtilityV τ ξ S

lemma isSubgameOptimalOn_iff {G : DiscreteKyleGame} {Ξ' : Set (BehaviourStrategySpace G)}
    {ξ : BehaviourStrategySpace G} {S : PricingSpace G} :
    G.IsSubgameOptimalOn Ξ' ξ S ↔
      ξ ∈ Ξ' ∧ ∀ τ : TVNode G, ∀ ξ' ∈ Ξ', G.subgameUtilityV τ ξ' S ≤ G.subgameUtilityV τ ξ S := by
  rfl

/-- **Subgame optimality** of `ξ⋆ ∈ Ξ` given `S` (Definition 2.10). -/
def IsSubgameOptimal (G : DiscreteKyleGame) (ξ : BehaviourStrategySpace G)
    (S : PricingSpace G) : Prop :=
  G.IsSubgameOptimalOn (Xi G) ξ S

lemma isSubgameOptimal_iff {G : DiscreteKyleGame} {ξ : BehaviourStrategySpace G}
    {S : PricingSpace G} :
    G.IsSubgameOptimal ξ S ↔ G.IsSubgameOptimalOn (Xi G) ξ S := by rfl

/-- **Sequential Kyle equilibrium** `(ξ⋆, μ⋆) ∈ Ξ × ℳ` (Definition 2.11). -/
def IsSequentialKyleEquilibrium (G : DiscreteKyleGame) (ξ : BehaviourStrategySpace G)
    (μ : BeliefSpace G) : Prop :=
  ξ ∈ Xi G ∧ μ ∈ BeliefSet G ∧
    G.IsSubgameOptimal ξ (G.pricingOfBelief μ) ∧
    G.IsConsistentBelief ξ μ

lemma isSequentialKyleEquilibrium_iff {G : DiscreteKyleGame} {ξ : BehaviourStrategySpace G}
    {μ : BeliefSpace G} :
    G.IsSequentialKyleEquilibrium ξ μ ↔
      ξ ∈ Xi G ∧ μ ∈ BeliefSet G ∧
        G.IsSubgameOptimal ξ (G.pricingOfBelief μ) ∧
        G.IsConsistentBelief ξ μ := by rfl

/-- Subgame conditional probability `p_τ^ξ(ω)` starting at insider node `τ ∈ 𝕋_X`
(Section 2.4). -/
def subgameRealisationProbX (G : DiscreteKyleGame) (τ : TXNode G)
    (ξ : BehaviourStrategySpace G) (ω : Omega G) : ℝ :=
  (G.nu ω.state / ∑ j ∈ τ.chain.cell ⟨τ.t.1, Nat.lt_succ_self τ.t.1⟩, G.nu j) *
    ∏ s : Fin G.T with τ.t.1 ≤ s.1, ξ (ω.txNodeAt s) (ω.hist s).1 * G.zeta (ω.hist s).2

lemma subgameRealisationProbX_def (G : DiscreteKyleGame) (τ : TXNode G)
    (ξ : BehaviourStrategySpace G) (ω : Omega G) :
    G.subgameRealisationProbX τ ξ ω =
      (G.nu ω.state / ∑ j ∈ τ.chain.cell ⟨τ.t.1, Nat.lt_succ_self τ.t.1⟩, G.nu j) *
        ∏ s : Fin G.T with τ.t.1 ≤ s.1, ξ (ω.txNodeAt s) (ω.hist s).1 * G.zeta (ω.hist s).2 := by
  rfl

/-- Subgame expected utility `u_τ(ξ, S)` starting at `τ ∈ 𝕋_X` (Section 2.4). -/
def subgameUtilityX (G : DiscreteKyleGame) (τ : TXNode G)
    (ξ : BehaviourStrategySpace G) (S : PricingSpace G) : ℝ :=
  ∑ ω : Omega G with ω.AfterTX τ, G.subgameRealisationProbX τ ξ ω * G.payoff S ω

lemma subgameUtilityX_def (G : DiscreteKyleGame) (τ : TXNode G)
    (ξ : BehaviourStrategySpace G) (S : PricingSpace G) :
    G.subgameUtilityX τ ξ S =
      ∑ ω : Omega G with ω.AfterTX τ, G.subgameRealisationProbX τ ξ ω * G.payoff S ω := by rfl

/-- Single-node deviation `(ξ_{-τ}, p)` replacing `ξ τ` by `p : G.EX → ℝ`. -/
def updateAtNode {G : DiscreteKyleGame} (ξ : BehaviourStrategySpace G) (τ : TXNode G)
    (p : ↥G.EX → ℝ) : BehaviourStrategySpace G :=
  fun τ' ↦ if τ' = τ then p else ξ τ'

lemma updateAtNode_def {G : DiscreteKyleGame} (ξ : BehaviourStrategySpace G) (τ : TXNode G)
    (p : ↥G.EX → ℝ) : updateAtNode ξ τ p = fun τ' ↦ if τ' = τ then p else ξ τ' := by rfl

@[simp]
lemma updateAtNode_self {G : DiscreteKyleGame} (ξ : BehaviourStrategySpace G) (τ : TXNode G)
    (p : ↥G.EX → ℝ) : updateAtNode ξ τ p τ = p := by
  simp [updateAtNode]

@[simp]
lemma updateAtNode_ne {G : DiscreteKyleGame} (ξ : BehaviourStrategySpace G) {τ τ' : TXNode G}
    (h : τ' ≠ τ) (p : ↥G.EX → ℝ) : updateAtNode ξ τ p τ' = ξ τ' := by
  simp [updateAtNode, h]

lemma updateAtNode_mem_Xi {G : DiscreteKyleGame} {ξ : BehaviourStrategySpace G} (hξ : ξ ∈ Xi G)
    (τ : TXNode G) {p : ↥G.EX → ℝ} (hp : p ∈ probSimplex ↥G.EX) :
    updateAtNode ξ τ p ∈ Xi G := by
  refine mem_Xi_iff.2 fun τ' ↦ ?_
  by_cases h : τ' = τ
  · subst h; simpa using hp
  · simpa [h] using mem_Xi_iff.1 hξ τ'

/-- Restricted `ε`-perturbed simplex `ΔE_X^ε := {p ∈ ΔE_X : ∀ x, ε ≤ p x}`. -/
def simplexEps (G : DiscreteKyleGame) (ε : ℝ) : Set (↥G.EX → ℝ) :=
  { p ∈ probSimplex ↥G.EX | ∀ x : ↥G.EX, ε ≤ p x }

lemma mem_simplexEps_iff {G : DiscreteKyleGame} {ε : ℝ} {p : ↥G.EX → ℝ} :
    p ∈ simplexEps G ε ↔ p ∈ probSimplex ↥G.EX ∧ ∀ x : ↥G.EX, ε ≤ p x := by rfl

lemma isCompact_simplexEps (G : DiscreteKyleGame) (ε : ℝ) : IsCompact (simplexEps G ε) := by
  have heq : simplexEps G ε =
      probSimplex ↥G.EX ∩ ⋂ x : ↥G.EX, {p : ↥G.EX → ℝ | ε ≤ p x} := by
    ext p; simp [mem_simplexEps_iff]
  rw [heq]
  exact isCompact_probSimplex.inter_right
    (isClosed_iInter fun x ↦ isClosed_le continuous_const (continuous_apply x))

lemma convex_simplexEps (G : DiscreteKyleGame) (ε : ℝ) : Convex ℝ (simplexEps G ε) := by
  intro p hp q hq a b ha hb hab
  refine ⟨convex_probSimplex hp.1 hq.1 ha hb hab, fun x ↦ ?_⟩
  have ha1 : a * ε ≤ a * p x := mul_le_mul_of_nonneg_left (hp.2 x) ha
  have hb1 : b * ε ≤ b * q x := mul_le_mul_of_nonneg_left (hq.2 x) hb
  calc
    ε = (a + b) * ε := by rw [hab, one_mul]
    _ = a * ε + b * ε := add_mul a b ε
    _ ≤ a * p x + b * q x := add_le_add ha1 hb1

lemma nonempty_simplexEps {G : DiscreteKyleGame} {ε : ℝ}
    (hε : ε * (Fintype.card ↥G.EX : ℝ) ≤ 1) (hε0 : 0 ≤ ε) :
    (simplexEps G ε).Nonempty := by
  obtain ⟨ξ, hξ⟩ := nonempty_XiEps hε hε0
  let τ₀ : TXNode G := Classical.arbitrary (TXNode G)
  exact ⟨ξ τ₀, (mem_Xi_iff.1 hξ.1) τ₀, hξ.2 τ₀⟩

lemma updateAtNode_mem_XiEps {G : DiscreteKyleGame} {ε : ℝ} {ξ : BehaviourStrategySpace G}
    (hξ : ξ ∈ XiEps G ε) (τ : TXNode G) {p : ↥G.EX → ℝ} (hp : p ∈ simplexEps G ε) :
    updateAtNode ξ τ p ∈ XiEps G ε := by
  refine ⟨updateAtNode_mem_Xi hξ.1 τ hp.1, fun τ' x ↦ ?_⟩
  by_cases h : τ' = τ
  · subst h; simpa using hp.2 x
  · simpa [h] using hξ.2 τ' x

/-- Local best-reply correspondence `f_τ^ε(ξ, μ)` in the `ε`-perturbed game (Equation (2.9)). -/
def bestReplyNode (G : DiscreteKyleGame) (ε : ℝ) (τ : TXNode G)
    (p : BehaviourStrategySpace G × BeliefSpace G) : Set (↥G.EX → ℝ) :=
  { q ∈ simplexEps G ε |
    ∀ q' ∈ simplexEps G ε,
      G.subgameUtilityX τ (updateAtNode p.1 τ q') (G.pricingOfBelief p.2) ≤
        G.subgameUtilityX τ (updateAtNode p.1 τ q) (G.pricingOfBelief p.2) }

lemma mem_bestReplyNode_iff {G : DiscreteKyleGame} {ε : ℝ} {τ : TXNode G}
    {p : BehaviourStrategySpace G × BeliefSpace G} {q : ↥G.EX → ℝ} :
    q ∈ G.bestReplyNode ε τ p ↔
      q ∈ simplexEps G ε ∧
        ∀ q' ∈ simplexEps G ε,
          G.subgameUtilityX τ (updateAtNode p.1 τ q') (G.pricingOfBelief p.2) ≤
            G.subgameUtilityX τ (updateAtNode p.1 τ q) (G.pricingOfBelief p.2) := by rfl

/-- Consistent belief correspondence `f_0^ε(ξ)` (Equation (2.9)). -/
def consistentBeliefSet (G : DiscreteKyleGame) (ξ : BehaviourStrategySpace G) :
    Set (BeliefSpace G) :=
  { μ ∈ BeliefSet G | G.IsConsistentBelief ξ μ }

lemma mem_consistentBeliefSet_iff {G : DiscreteKyleGame} {ξ : BehaviourStrategySpace G}
    {μ : BeliefSpace G} :
    μ ∈ G.consistentBeliefSet ξ ↔ μ ∈ BeliefSet G ∧ G.IsConsistentBelief ξ μ := by rfl

/-- Product self-correspondence `F^ε : Ξ^ε × ℳ ⇉ Ξ^ε × ℳ` (Equation (2.9)). -/
def perturbedCorr (G : DiscreteKyleGame) (ε : ℝ) :
    BehaviourStrategySpace G × BeliefSpace G → Set (BehaviourStrategySpace G × BeliefSpace G) :=
  fun p ↦ (Set.pi Set.univ fun τ ↦ G.bestReplyNode ε τ p) ×ˢ G.consistentBeliefSet p.1

lemma mem_perturbedCorr_iff {G : DiscreteKyleGame} {ε : ℝ}
    {p p' : BehaviourStrategySpace G × BeliefSpace G} :
    p' ∈ G.perturbedCorr ε p ↔
      (∀ τ : TXNode G, p'.1 τ ∈ G.bestReplyNode ε τ p) ∧ p'.2 ∈ G.consistentBeliefSet p.1 := by
  simp [perturbedCorr]

end StrategiesAndEquilibria

end DiscreteKyleGame

end Papers.arxiv_2312_00904
