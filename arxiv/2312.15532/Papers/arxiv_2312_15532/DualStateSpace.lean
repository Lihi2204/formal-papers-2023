module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Casini, Rouven Frassek, Cristian
   Giardinà, "Duality for the multispecies stirring process with open boundaries",
   arXiv:2312.15532 (v1), https://arxiv.org/abs/2312.15532. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Nat.Factorial.Basic
public import PaperLib.Probability.MarkovProcess.MatrixUniformization
public import Papers.arxiv_2312_15532.IntegrableChain
public import Papers.arxiv_2312_15532.ReversibleMeasures

/-!
# Enlarged Dual State Spaces, Conservation Sectors, and Duality Functions

Formalizes the enlarged graph $\widetilde{G} = (\widetilde{V}, \widetilde{\mathcal{E}})$, dual
configuration spaces $\widetilde{\Omega}$ and $\widetilde{\Omega}_L$, single-site and multi-site
duality functions $D(\mathbf{n}, \boldsymbol{\xi})$, and finite particle-number conservation
sectors for Sections 3.2, 3.4, and 5 of Francesco Casini, Rouven Frassek, and Cristian Giardinà,
*Duality for the multispecies stirring process with open boundaries* (`arXiv:2312.15532v1`),
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2312_15532.EnlargedVertex`, `Papers.arxiv_2312_15532.enlargedGraph`:
  enlarged vertex type $\widetilde{V} = V \sqcup V$ and graph $\widetilde{G}$ attaching an
  absorbing extra-site $u(x)$ to each vertex $x \in V$.
- `Papers.arxiv_2312_15532.DualConfig`, `Papers.arxiv_2312_15532.DualSector`:
  countable graph dual configuration space $\widetilde{\Omega} = \prod_{x \in V} (\Omega_x \times
  \mathbb{N}_0^{N-1})$, elementary dual transitions, absorbing-configuration predicate, and finite
  (`Fintype`) per-species particle-conservation sectors.
- `Papers.arxiv_2312_15532.ChainDualConfig`, `Papers.arxiv_2312_15532.ChainDualSector`,
  `Papers.arxiv_2312_15532.ChainDualTotalSector`: chain dual configuration space
  $\widetilde{\Omega}_L = \mathbb{N}_0^{N-1} \times \Omega_L \times \mathbb{N}_0^{N-1}$ with
  absorbing boundary extra-sites $0$ and $L + 1$, finite per-species and total-particle sectors,
  and canonical embedding into `DualConfig (Fin L) N ν` for $L \ge 2$.
- `Papers.arxiv_2312_15532.singleSiteDualityFactor`,
  `Papers.arxiv_2312_15532.stirringDualityFunc`,
  `Papers.arxiv_2312_15532.chainDualityFunc`: falling-factorial duality kernel
  (`Nat.descFactorial`) guarding $\xi_a^x > n_a^x$ with exact factorial-ratio and $\nu = 1$
  indicator characterizations.
- `Papers.arxiv_2312_15532.sectorJumpGenerator`: finite-sector `Matrix.IsMarkovGenerator`
  restriction of jump rate kernels preserving an invariant subtype.

## Source correspondence

- Section 3.2: `\eqref{dualStateSpace}`,
  `\eqref{row-dual-vectors}`, `\eqref{dualityElements}`.
- Section 3.4: `\eqref{ElementsDualityMatrixChain_1}`.
- Section 5: `\eqref{dualSpace-chain}`, Proposition 1, and Proposition 2.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_15532

open Finset BigOperators Matrix ProbabilityTheory

/-! ### 1. Enlarged graph $\widetilde{G} = (\widetilde{V}, \widetilde{\mathcal{E}})$ -/

/-- Enlarged vertex set $\widetilde{V} = V \sqcup V$, where `Sum.inl x` represents bulk vertex
$x \in V$ and `Sum.inr x` represents its attached absorbing extra-site $u(x)$ (Section 3.2). -/
abbrev EnlargedVertex (V : Type*) : Type _ := V ⊕ V

/-- Injection $u : V \to \widetilde{V}$ sending a bulk vertex $x \in V$ to its extra-site $u(x)$. -/
def extraSite {V : Type*} (x : V) : EnlargedVertex V := Sum.inr x

theorem extraSite_def {V : Type*} (x : V) : extraSite x = Sum.inr x := by rfl

theorem extraSite_injective {V : Type*} : Function.Injective (extraSite (V := V)) :=
  Sum.inr_injective

/-- Enlarged undirected graph $\widetilde{G} = (\widetilde{V}, \widetilde{\mathcal{E}})$ with edge
set $\widetilde{\mathcal{E}} = \mathcal{E} \cup \{(x, u(x)) : x \in V\}$ (Section 3.2). -/
def enlargedGraph {V : Type*} (G : SimpleGraph V) : SimpleGraph (EnlargedVertex V) where
  Adj u v :=
    match u, v with
    | Sum.inl x, Sum.inl y => G.Adj x y
    | Sum.inl x, Sum.inr y => x = y
    | Sum.inr x, Sum.inl y => x = y
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨by
    intro u v h
    cases u <;> cases v <;> simp_all [SimpleGraph.adj_comm]⟩
  loopless := ⟨by intro u; cases u <;> simp [SimpleGraph.irrefl]⟩

@[simp]
theorem enlargedGraph_adj_inl_inl {V : Type*} (G : SimpleGraph V) (x y : V) :
    (enlargedGraph G).Adj (Sum.inl x) (Sum.inl y) ↔ G.Adj x y := by rfl

@[simp]
theorem enlargedGraph_adj_inl_extraSite {V : Type*} (G : SimpleGraph V) (x y : V) :
    (enlargedGraph G).Adj (Sum.inl x) (extraSite y) ↔ x = y := by rfl

@[simp]
theorem enlargedGraph_adj_extraSite_extraSite {V : Type*} (G : SimpleGraph V) (x y : V) :
    ¬ (enlargedGraph G).Adj (extraSite x) (extraSite y) := by simp [enlargedGraph, extraSite]

/-! ### 2. Graph dual configuration space $\widetilde{\Omega}$ and finite sectors -/

/-- Enlarged dual configuration space
$\widetilde{\Omega} = \prod_{x \in V} (\Omega_x \times \mathbb{N}_0^{N-1})$
(`\eqref{dualStateSpace}`). -/
@[ext]
structure DualConfig (V : Type*) (N ν : ℕ) where
  /-- Dual particle/hole configuration $\xi^x \in \Omega_x$ on bulk vertices $x \in V$. -/
  bulk : StirringConfig V N ν
  /-- Unbounded dual particle counts $\xi^{u(x)} \in \mathbb{N}_0^{N-1}$ at extra-sites $u(x)$. -/
  extra : V → Fin (N - 1) → ℕ

/-- Canonical equivalence of `DualConfig V N ν` with the product of bulk and extra-site spaces. -/
def dualConfigEquivProd (V : Type*) (N ν : ℕ) :
    DualConfig V N ν ≃ StirringConfig V N ν × (V → Fin (N - 1) → ℕ) where
  toFun ξ := (ξ.bulk, ξ.extra)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := by ext <;> rfl
  right_inv _ := by ext <;> rfl

instance instDecidableEqDualConfig (V : Type*) [Fintype V] (N ν : ℕ) :
    DecidableEq (DualConfig V N ν) :=
  Equiv.decidableEq (dualConfigEquivProd V N ν)

instance instCountableDualConfig (V : Type*) [Finite V] (N ν : ℕ) :
    Countable (DualConfig V N ν) :=
  Countable.of_equiv _ (dualConfigEquivProd V N ν).symm

/-- Bulk swap transition on `DualConfig` exchanging label $A$ at $x$ with label $B$ at $y$ while
leaving all extra-site counts unchanged. -/
def dualSwapSites {V : Type*} [DecidableEq V] {N ν : ℕ} (ξ : DualConfig V N ν)
    (x y : V) (A B : Fin N) : DualConfig V N ν where
  bulk := swapSites ξ.bulk x y A B
  extra := ξ.extra

@[simp, grind =]
theorem dualSwapSites_bulk {V : Type*} [DecidableEq V] {N ν : ℕ} (ξ : DualConfig V N ν)
    (x y : V) (A B : Fin N) : (dualSwapSites ξ x y A B).bulk = swapSites ξ.bulk x y A B := by rfl

@[simp, grind =]
theorem dualSwapSites_extra {V : Type*} [DecidableEq V] {N ν : ℕ} (ξ : DualConfig V N ν)
    (x y : V) (A B : Fin N) : (dualSwapSites ξ x y A B).extra = ξ.extra := by rfl

theorem dualSwapSites_comm {V : Type*} [DecidableEq V] {N ν : ℕ} (ξ : DualConfig V N ν)
    (x y : V) (A B : Fin N) : dualSwapSites ξ x y A B = dualSwapSites ξ y x B A := by
  ext z a <;> simp [dualSwapSites, swapSites_comm]

/-- Absorbing site transition $\boldsymbol{\xi} - \boldsymbol{\delta}_a^x + \boldsymbol{\delta}_N^x
+ \boldsymbol{\delta}_a^{u(x)}$ (`\eqref{siteDualGenerator}`): when $\xi_a^x > 0$, replaces one
dual particle of species $a$ at bulk site $x$ with a hole $N$ and increments species $a$ at
extra-site $u(x)$; when $\xi_a^x = 0$, leaves $\boldsymbol{\xi}$ unchanged. -/
def dualAbsorbSite {V : Type*} [DecidableEq V] {N ν : ℕ} [NeZero N] (ξ : DualConfig V N ν)
    (x : V) (a : Fin (N - 1)) : DualConfig V N ν :=
  if 0 < ξ.bulk x (speciesIdx a) then
    { bulk := replaceSite ξ.bulk x (holeIdx N) (speciesIdx a)
      extra := Function.update ξ.extra x
        (Function.update (ξ.extra x) a (ξ.extra x a + 1)) }
  else ξ

theorem dualAbsorbSite_of_eq_zero {V : Type*} [DecidableEq V] {N ν : ℕ} [NeZero N]
    {ξ : DualConfig V N ν} {x : V} {a : Fin (N - 1)} (h : ξ.bulk x (speciesIdx a) = 0) :
    dualAbsorbSite ξ x a = ξ := by
  simp [dualAbsorbSite, h]

theorem dualAbsorbSite_bulk_of_pos {V : Type*} [DecidableEq V] {N ν : ℕ} [NeZero N]
    {ξ : DualConfig V N ν} {x : V} {a : Fin (N - 1)} (h : 0 < ξ.bulk x (speciesIdx a)) :
    (dualAbsorbSite ξ x a).bulk = replaceSite ξ.bulk x (holeIdx N) (speciesIdx a) := by
  simp [dualAbsorbSite, h]

theorem dualAbsorbSite_extra_of_pos {V : Type*} [DecidableEq V] {N ν : ℕ} [NeZero N]
    {ξ : DualConfig V N ν} {x : V} {a : Fin (N - 1)} (h : 0 < ξ.bulk x (speciesIdx a)) :
    (dualAbsorbSite ξ x a).extra =
      Function.update ξ.extra x (Function.update (ξ.extra x) a (ξ.extra x a + 1)) := by
  simp [dualAbsorbSite, h]

/-- Predicate characterizing bulk-voided (absorbed) graph dual configurations in which every bulk
vertex hosts only holes (`allHolesOccupation N ν`). -/
def IsDualAbsorbed {V : Type*} {N ν : ℕ} [NeZero N] (ξ : DualConfig V N ν) : Prop :=
  ∀ x : V, ξ.bulk x = allHolesOccupation N ν

theorem siteOccupation_eq_allHolesOccupation_iff {N ν : ℕ} [NeZero N]
    (ξx : SiteOccupation N ν) :
    ξx = allHolesOccupation N ν ↔ ∀ a : Fin (N - 1), ξx (speciesIdx a) = 0 := by
  constructor
  · rintro rfl a
    simp
  · intro h0
    ext A
    rcases eq_speciesIdx_or_eq_holeIdx A with ⟨a, rfl⟩ | rfl
    · simp [h0 a]
    · rw [siteOccupation_hole_eq, allHolesOccupation_apply]
      simp [sum_eq_zero fun a _ ↦ h0 a]

@[simp, grind =]
theorem isDualAbsorbed_iff {V : Type*} {N ν : ℕ} [NeZero N] (ξ : DualConfig V N ν) :
    IsDualAbsorbed ξ ↔ ∀ (x : V) (a : Fin (N - 1)), ξ.bulk x (speciesIdx a) = 0 := by
  simp [IsDualAbsorbed, siteOccupation_eq_allHolesOccupation_iff]

instance instDecidablePredIsDualAbsorbed {V : Type*} [Fintype V] {N ν : ℕ} [NeZero N] :
    DecidablePred (IsDualAbsorbed (V := V) (N := N) (ν := ν)) :=
  fun ξ ↦ decidable_of_iff (∀ x : V, ξ.bulk x = allHolesOccupation N ν) (by rfl)

/-- Total count $\sum_{x \in V} \xi_a^x + \sum_{x \in V} \xi_a^{u(x)}$ of dual particles of
species $a$ across the enlarged graph. -/
def dualTotalSpeciesCount {V : Type*} [Fintype V] {N ν : ℕ} (ξ : DualConfig V N ν)
    (a : Fin (N - 1)) : ℕ :=
  (∑ x : V, ξ.bulk x (speciesIdx a)) + ∑ x : V, ξ.extra x a

@[simp, grind =]
theorem dualTotalSpeciesCount_apply {V : Type*} [Fintype V] {N ν : ℕ} (ξ : DualConfig V N ν)
    (a : Fin (N - 1)) :
    dualTotalSpeciesCount ξ a =
      (∑ x : V, ξ.bulk x (speciesIdx a)) + ∑ x : V, ξ.extra x a := by rfl

/-- Any active bulk swap (`0 < n x A` and `0 < n y B`) conserves the total count of every label
$C \in \{1, \dots, N\}$ across the graph. -/
theorem sum_swapSites_eq_of_pos {V : Type*} [Fintype V] [DecidableEq V] {N ν : ℕ}
    {n : StirringConfig V N ν} {x y : V} {A B : Fin N}
    (hxA : 0 < n x A) (hyB : 0 < n y B) (C : Fin N) :
    (∑ z : V, swapSites n x y A B z C) = ∑ z : V, n z C := by
  by_cases hxy : x = y
  · subst hxy; simp
  · set rest : Finset V := (univ.erase x).erase y
    have hsplit : ∀ m : StirringConfig V N ν,
        (∑ z : V, m z C) = m x C + m y C + ∑ z ∈ rest, m z C := fun m ↦ by
      rw [← add_sum_erase univ (fun z ↦ m z C) (mem_univ x),
        ← add_sum_erase (univ.erase x) (fun z ↦ m z C)
          (mem_erase.mpr ⟨Ne.symm hxy, mem_univ y⟩), add_assoc]
    rw [hsplit (swapSites n x y A B), hsplit n, swapSites_left n hxy, swapSites_right n hxy]
    have hrest : (∑ z ∈ rest, swapSites n x y A B z C) = ∑ z ∈ rest, n z C :=
      sum_congr rfl fun z hz ↦ by
        rw [swapSites_other n (mem_erase.mp (mem_of_mem_erase hz)).1 (mem_erase.mp hz).1]
    rw [hrest, siteTransfer_apply_of_pos hxA, siteTransfer_apply_of_pos hyB]
    by_cases hCA : C = A <;> by_cases hCB : C = B <;> simp_all <;> omega

theorem dualTotalSpeciesCount_dualSwapSites {V : Type*} [Fintype V] [DecidableEq V] {N ν : ℕ}
    {ξ : DualConfig V N ν} {x y : V} {A B : Fin N}
    (hxA : 0 < ξ.bulk x A) (hyB : 0 < ξ.bulk y B) (a : Fin (N - 1)) :
    dualTotalSpeciesCount (dualSwapSites ξ x y A B) a = dualTotalSpeciesCount ξ a := by
  simp [dualTotalSpeciesCount_apply, sum_swapSites_eq_of_pos hxA hyB]

theorem dualTotalSpeciesCount_dualAbsorbSite {V : Type*} [Fintype V] [DecidableEq V] {N ν : ℕ}
    [NeZero N] (ξ : DualConfig V N ν) (x : V) (a b : Fin (N - 1)) :
    dualTotalSpeciesCount (dualAbsorbSite ξ x a) b = dualTotalSpeciesCount ξ b := by
  by_cases hpos : 0 < ξ.bulk x (speciesIdx a)
  · simp only [dualTotalSpeciesCount_apply, dualAbsorbSite_bulk_of_pos hpos,
      dualAbsorbSite_extra_of_pos hpos]
    rw [← add_sum_erase univ (fun z ↦ replaceSite ξ.bulk x (holeIdx N) (speciesIdx a) z
        (speciesIdx b)) (mem_univ x),
      ← add_sum_erase univ (fun z ↦ ξ.bulk z (speciesIdx b)) (mem_univ x),
      ← add_sum_erase univ (fun z ↦ Function.update ξ.extra x
        (Function.update (ξ.extra x) a (ξ.extra x a + 1)) z b) (mem_univ x),
      ← add_sum_erase univ (fun z ↦ ξ.extra z b) (mem_univ x)]
    have hrb : ∑ z ∈ univ.erase x,
        replaceSite ξ.bulk x (holeIdx N) (speciesIdx a) z (speciesIdx b) =
        ∑ z ∈ univ.erase x, ξ.bulk z (speciesIdx b) :=
      sum_congr rfl fun z hz ↦ by rw [replaceSite_of_ne _ (ne_of_mem_erase hz)]
    have hre : ∑ z ∈ univ.erase x, Function.update ξ.extra x
        (Function.update (ξ.extra x) a (ξ.extra x a + 1)) z b =
        ∑ z ∈ univ.erase x, ξ.extra z b :=
      sum_congr rfl fun z hz ↦ by rw [Function.update_of_ne (ne_of_mem_erase hz)]
    rw [hrb, hre, replaceSite_same, siteTransfer_apply_of_pos hpos, Function.update_self]
    by_cases hba : b = a
    · subst hba; simp; omega
    · have hne : speciesIdx b ≠ speciesIdx a := fun h ↦ hba (speciesIdx_injective h)
      simp [hba, hne]
  · rw [dualAbsorbSite_of_eq_zero (Nat.eq_zero_of_not_pos hpos)]

/-- Finite particle-number conservation sector
$\widetilde{\Omega}_{\mathbf{c}} = \{\boldsymbol{\xi} \in \widetilde{\Omega} :
\forall a,\; \sum_x \xi_a^x + \sum_x \xi_a^{u(x)} = c_a\}$. -/
abbrev DualSector (V : Type*) [Fintype V] (N ν : ℕ) (c : Fin (N - 1) → ℕ) : Type _ :=
  { ξ : DualConfig V N ν // ∀ a : Fin (N - 1), dualTotalSpeciesCount ξ a = c a }

noncomputable instance instFintypeDualSector (V : Type*) [Fintype V] [DecidableEq V] (N ν : ℕ)
    (c : Fin (N - 1) → ℕ) : Fintype (DualSector V N ν c) :=
  Fintype.ofInjective
    (fun (u : DualSector V N ν c) ↦
      (u.1.bulk, fun (x : V) (a : Fin (N - 1)) ↦
        (⟨u.1.extra x a, by
          have hle : u.1.extra x a ≤ ∑ z : V, u.1.extra z a :=
            single_le_sum (f := fun z : V ↦ u.1.extra z a) (fun _ _ ↦ Nat.zero_le _) (mem_univ x)
          have htot := u.2 a
          rw [dualTotalSpeciesCount_apply] at htot
          omega⟩ : Fin (c a + 1))))
    (by
      intro u v h
      refine Subtype.ext (DualConfig.ext ?_ ?_)
      · exact congrArg Prod.fst h
      · funext x a
        exact congrArg Fin.val (congrFun (congrFun (congrArg Prod.snd h) x) a))

/-! ### 3. Chain dual configuration space $\widetilde{\Omega}_L$ and finite sectors -/

/-- Chain dual configuration space $\widetilde{\Omega}_L = \mathbb{N}_0^{N-1} \times \Omega_L
\times \mathbb{N}_0^{N-1}$ (`\eqref{dualSpace-chain}`), hosting unbounded dual particle counts
$\xi^0$ at left extra-site $0$, bulk dual occupancies $\xi^x \in \Omega_x$ on `Fin L`, and
unbounded dual particle counts $\xi^{L+1}$ at right extra-site $L + 1$. -/
@[ext]
structure ChainDualConfig (L N ν : ℕ) where
  /-- Dual particle counts $\xi^0 \in \mathbb{N}_0^{N-1}$ absorbed at extra-site $0$. -/
  left : Fin (N - 1) → ℕ
  /-- Dual particle/hole occupancies $\xi^x \in \Omega_x$ along the bulk chain `Fin L`. -/
  bulk : StirringConfig (Fin L) N ν
  /-- Dual particle counts $\xi^{L+1} \in \mathbb{N}_0^{N-1}$ absorbed at extra-site $L + 1$. -/
  right : Fin (N - 1) → ℕ

/-- Canonical equivalence of `ChainDualConfig L N ν` with $\mathbb{N}_0^{N-1} \times \Omega_L
\times \mathbb{N}_0^{N-1}$. -/
def chainDualConfigEquivProd (L N ν : ℕ) :
    ChainDualConfig L N ν ≃
      (Fin (N - 1) → ℕ) × StirringConfig (Fin L) N ν × (Fin (N - 1) → ℕ) where
  toFun ξ := (ξ.left, ξ.bulk, ξ.right)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := by ext <;> rfl
  right_inv _ := by ext <;> rfl

instance instDecidableEqChainDualConfig (L N ν : ℕ) : DecidableEq (ChainDualConfig L N ν) :=
  Equiv.decidableEq (chainDualConfigEquivProd L N ν)

instance instCountableChainDualConfig (L N ν : ℕ) : Countable (ChainDualConfig L N ν) :=
  Countable.of_equiv _ (chainDualConfigEquivProd L N ν).symm

/-- Embedding of `ChainDualConfig L N ν` into `DualConfig (Fin L) N ν` placing `ξ.left` at
extra-site $u(0)$, `ξ.right` at extra-site $u(L - 1)$, and $0$ at interior extra-sites. -/
def ChainDualConfig.toDualConfig {L N ν : ℕ} (ξ : ChainDualConfig L N ν) :
    DualConfig (Fin L) N ν where
  bulk := ξ.bulk
  extra x := if x.1 = 0 then ξ.left else if x.1 + 1 = L then ξ.right else 0

@[simp, grind =]
theorem ChainDualConfig.toDualConfig_bulk {L N ν : ℕ} (ξ : ChainDualConfig L N ν) :
    ξ.toDualConfig.bulk = ξ.bulk := by rfl

@[simp, grind =]
theorem ChainDualConfig.toDualConfig_extra {L N ν : ℕ} (ξ : ChainDualConfig L N ν)
    (x : Fin L) (a : Fin (N - 1)) :
    ξ.toDualConfig.extra x a =
      if x.1 = 0 then ξ.left a else if x.1 + 1 = L then ξ.right a else 0 := by
  simp only [ChainDualConfig.toDualConfig]; split_ifs <;> rfl

/-- Bulk swap transition on `ChainDualConfig` leaving boundary extra-sites $0$ and $L + 1$ fixed. -/
def chainDualSwapSites {L N ν : ℕ} (ξ : ChainDualConfig L N ν)
    (x y : Fin L) (A B : Fin N) : ChainDualConfig L N ν where
  left := ξ.left
  bulk := swapSites ξ.bulk x y A B
  right := ξ.right

@[simp, grind =]
theorem chainDualSwapSites_left {L N ν : ℕ} (ξ : ChainDualConfig L N ν)
    (x y : Fin L) (A B : Fin N) : (chainDualSwapSites ξ x y A B).left = ξ.left := by rfl

@[simp, grind =]
theorem chainDualSwapSites_bulk {L N ν : ℕ} (ξ : ChainDualConfig L N ν)
    (x y : Fin L) (A B : Fin N) :
    (chainDualSwapSites ξ x y A B).bulk = swapSites ξ.bulk x y A B := by rfl

@[simp, grind =]
theorem chainDualSwapSites_right {L N ν : ℕ} (ξ : ChainDualConfig L N ν)
    (x y : Fin L) (A B : Fin N) : (chainDualSwapSites ξ x y A B).right = ξ.right := by rfl

theorem chainDualSwapSites_comm {L N ν : ℕ} (ξ : ChainDualConfig L N ν)
    (x y : Fin L) (A B : Fin N) : chainDualSwapSites ξ x y A B = chainDualSwapSites ξ y x B A := by
  refine ChainDualConfig.ext rfl ?_ rfl
  exact swapSites_comm ξ.bulk x y A B

/-- Single-particle left absorption at site `0 : Fin L` (`L ≥ 1`), moving one dual particle of
species $a$ from bulk site $0$ to extra-site $0$ and replacing it by a hole $N$. -/
def chainDualAbsorbLeft {L N ν : ℕ} [NeZero L] [NeZero N] (ξ : ChainDualConfig L N ν)
    (a : Fin (N - 1)) : ChainDualConfig L N ν :=
  if 0 < ξ.bulk 0 (speciesIdx a) then
    { left := Function.update ξ.left a (ξ.left a + 1)
      bulk := replaceSite ξ.bulk 0 (holeIdx N) (speciesIdx a)
      right := ξ.right }
  else ξ

theorem chainDualAbsorbLeft_of_eq_zero {L N ν : ℕ} [NeZero L] [NeZero N]
    {ξ : ChainDualConfig L N ν} {a : Fin (N - 1)}
    (h : ξ.bulk 0 (speciesIdx a) = 0) :
    chainDualAbsorbLeft ξ a = ξ := by
  simp [chainDualAbsorbLeft, h]

theorem chainDualAbsorbLeft_of_pos {L N ν : ℕ} [NeZero L] [NeZero N]
    {ξ : ChainDualConfig L N ν} {a : Fin (N - 1)}
    (h : 0 < ξ.bulk 0 (speciesIdx a)) :
    chainDualAbsorbLeft ξ a =
      { left := Function.update ξ.left a (ξ.left a + 1)
        bulk := replaceSite ξ.bulk 0 (holeIdx N) (speciesIdx a)
        right := ξ.right } := by
  simp [chainDualAbsorbLeft, h]

/-- Single-particle right absorption at site `L - 1 : Fin L` (`L ≥ 1`), moving one dual particle of
species $a$ from bulk site $L - 1$ to extra-site $L + 1$ and replacing it by a hole $N$. -/
def chainDualAbsorbRight {L N ν : ℕ} [NeZero L] [NeZero N] (ξ : ChainDualConfig L N ν)
    (a : Fin (N - 1)) : ChainDualConfig L N ν :=
  let xL : Fin L := ⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.one_pos⟩
  if 0 < ξ.bulk xL (speciesIdx a) then
    { left := ξ.left
      bulk := replaceSite ξ.bulk xL (holeIdx N) (speciesIdx a)
      right := Function.update ξ.right a (ξ.right a + 1) }
  else ξ

theorem chainDualAbsorbRight_of_eq_zero {L N ν : ℕ} [NeZero L] [NeZero N]
    {ξ : ChainDualConfig L N ν} {a : Fin (N - 1)}
    (h : ξ.bulk ⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.one_pos⟩ (speciesIdx a) = 0) :
    chainDualAbsorbRight ξ a = ξ := by
  simp [chainDualAbsorbRight, h]

theorem chainDualAbsorbRight_of_pos {L N ν : ℕ} [NeZero L] [NeZero N]
    {ξ : ChainDualConfig L N ν} {a : Fin (N - 1)}
    (h : 0 < ξ.bulk ⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.one_pos⟩ (speciesIdx a)) :
    chainDualAbsorbRight ξ a =
      { left := ξ.left
        bulk := replaceSite ξ.bulk ⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.one_pos⟩
          (holeIdx N) (speciesIdx a)
        right := Function.update ξ.right a (ξ.right a + 1) } := by
  simp [chainDualAbsorbRight, h]

/-- Predicate characterizing bulk-voided (absorbed) chain dual configurations in which every chain
site hosts only holes (`allHolesOccupation N ν`). -/
def IsChainDualAbsorbed {L N ν : ℕ} [NeZero N] (ξ : ChainDualConfig L N ν) : Prop :=
  ∀ x : Fin L, ξ.bulk x = allHolesOccupation N ν

@[simp, grind =]
theorem isChainDualAbsorbed_iff {L N ν : ℕ} [NeZero N] (ξ : ChainDualConfig L N ν) :
    IsChainDualAbsorbed ξ ↔ ∀ (x : Fin L) (a : Fin (N - 1)), ξ.bulk x (speciesIdx a) = 0 := by
  simp [IsChainDualAbsorbed, siteOccupation_eq_allHolesOccupation_iff]

instance instDecidablePredIsChainDualAbsorbed {L N ν : ℕ} [NeZero N] :
    DecidablePred (IsChainDualAbsorbed (L := L) (N := N) (ν := ν)) :=
  fun ξ ↦ decidable_of_iff (∀ x : Fin L, ξ.bulk x = allHolesOccupation N ν) (by rfl)

/-- Total count $\xi_a^0 + \sum_{x=1}^L \xi_a^x + \xi_a^{L+1}$ of dual particles of species $a$
across the enlarged chain. -/
def chainDualTotalSpeciesCount {L N ν : ℕ} (ξ : ChainDualConfig L N ν) (a : Fin (N - 1)) : ℕ :=
  ξ.left a + (∑ x : Fin L, ξ.bulk x (speciesIdx a)) + ξ.right a

@[simp, grind =]
theorem chainDualTotalSpeciesCount_apply {L N ν : ℕ} (ξ : ChainDualConfig L N ν)
    (a : Fin (N - 1)) :
    chainDualTotalSpeciesCount ξ a =
      ξ.left a + (∑ x : Fin L, ξ.bulk x (speciesIdx a)) + ξ.right a := by rfl

theorem chainDualTotalSpeciesCount_chainDualSwapSites {L N ν : ℕ} {ξ : ChainDualConfig L N ν}
    {x y : Fin L} {A B : Fin N} (hxA : 0 < ξ.bulk x A) (hyB : 0 < ξ.bulk y B)
    (a : Fin (N - 1)) :
    chainDualTotalSpeciesCount (chainDualSwapSites ξ x y A B) a =
      chainDualTotalSpeciesCount ξ a := by
  simp [chainDualTotalSpeciesCount_apply, sum_swapSites_eq_of_pos hxA hyB]

theorem chainDualTotalSpeciesCount_chainDualAbsorbLeft {L N ν : ℕ} [NeZero L] [NeZero N]
    (ξ : ChainDualConfig L N ν) (a b : Fin (N - 1)) :
    chainDualTotalSpeciesCount (chainDualAbsorbLeft ξ a) b = chainDualTotalSpeciesCount ξ b := by
  by_cases hpos : 0 < ξ.bulk 0 (speciesIdx a)
  · rw [chainDualAbsorbLeft_of_pos hpos, chainDualTotalSpeciesCount_apply,
      chainDualTotalSpeciesCount_apply]
    dsimp only
    rw [← add_sum_erase univ (fun z ↦ replaceSite ξ.bulk 0 (holeIdx N) (speciesIdx a) z
        (speciesIdx b)) (mem_univ (0 : Fin L)),
      ← add_sum_erase univ (fun z ↦ ξ.bulk z (speciesIdx b)) (mem_univ (0 : Fin L))]
    have hrb : ∑ z ∈ univ.erase (0 : Fin L),
        replaceSite ξ.bulk 0 (holeIdx N) (speciesIdx a) z (speciesIdx b) =
        ∑ z ∈ univ.erase (0 : Fin L), ξ.bulk z (speciesIdx b) :=
      sum_congr rfl fun z hz ↦ by rw [replaceSite_of_ne _ (ne_of_mem_erase hz)]
    rw [hrb, replaceSite_same, siteTransfer_apply_of_pos hpos]
    by_cases hba : b = a
    · subst hba; simp; omega
    · have hne : speciesIdx b ≠ speciesIdx a := fun h ↦ hba (speciesIdx_injective h)
      simp [hba, hne]
  · rw [chainDualAbsorbLeft_of_eq_zero (Nat.eq_zero_of_not_pos hpos)]

theorem chainDualTotalSpeciesCount_chainDualAbsorbRight {L N ν : ℕ} [NeZero L] [NeZero N]
    (ξ : ChainDualConfig L N ν) (a b : Fin (N - 1)) :
    chainDualTotalSpeciesCount (chainDualAbsorbRight ξ a) b = chainDualTotalSpeciesCount ξ b := by
  set xL : Fin L := ⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.one_pos⟩
  by_cases hpos : 0 < ξ.bulk xL (speciesIdx a)
  · rw [chainDualAbsorbRight_of_pos hpos, chainDualTotalSpeciesCount_apply,
      chainDualTotalSpeciesCount_apply]
    dsimp only
    rw [← add_sum_erase univ (fun z ↦ replaceSite ξ.bulk xL (holeIdx N) (speciesIdx a) z
        (speciesIdx b)) (mem_univ xL),
      ← add_sum_erase univ (fun z ↦ ξ.bulk z (speciesIdx b)) (mem_univ xL)]
    have hrb : ∑ z ∈ univ.erase xL,
        replaceSite ξ.bulk xL (holeIdx N) (speciesIdx a) z (speciesIdx b) =
        ∑ z ∈ univ.erase xL, ξ.bulk z (speciesIdx b) :=
      sum_congr rfl fun z hz ↦ by rw [replaceSite_of_ne _ (ne_of_mem_erase hz)]
    rw [hrb, replaceSite_same, siteTransfer_apply_of_pos hpos]
    by_cases hba : b = a
    · subst hba; simp; omega
    · have hne : speciesIdx b ≠ speciesIdx a := fun h ↦ hba (speciesIdx_injective h)
      simp [hba, hne]
  · rw [chainDualAbsorbRight_of_eq_zero (Nat.eq_zero_of_not_pos hpos)]

/-- Finite per-species conservation sector on the enlarged chain:
$\widetilde{\Omega}_{L,\mathbf{c}} = \{\boldsymbol{\xi} \in \widetilde{\Omega}_L :
\forall a,\; \xi_a^0 + \sum_x \xi_a^x + \xi_a^{L+1} = c_a\}$. -/
abbrev ChainDualSector (L N ν : ℕ) (c : Fin (N - 1) → ℕ) : Type :=
  { ξ : ChainDualConfig L N ν // ∀ a : Fin (N - 1), chainDualTotalSpeciesCount ξ a = c a }

noncomputable instance instFintypeChainDualSector (L N ν : ℕ) (c : Fin (N - 1) → ℕ) :
    Fintype (ChainDualSector L N ν c) :=
  Fintype.ofInjective
    (fun (u : ChainDualSector L N ν c) ↦
      ((fun a : Fin (N - 1) ↦
          (⟨u.1.left a, by
            have h := u.2 a
            rw [chainDualTotalSpeciesCount_apply] at h
            omega⟩ : Fin (c a + 1))),
       u.1.bulk,
       (fun a : Fin (N - 1) ↦
          (⟨u.1.right a, by
            have h := u.2 a
            rw [chainDualTotalSpeciesCount_apply] at h
            omega⟩ : Fin (c a + 1)))))
    (by
      intro u v h
      refine Subtype.ext (ChainDualConfig.ext ?_ ?_ ?_)
      · funext a; exact congrArg Fin.val (congrFun (congrArg Prod.fst h) a)
      · exact congrArg (Prod.fst ∘ Prod.snd) h
      · funext a; exact congrArg Fin.val (congrFun (congrArg (Prod.snd ∘ Prod.snd) h) a))

/-- Finite total-particle conservation sector on the enlarged chain (conserved under species
mutation in Section 5.3):
$\widetilde{\Omega}_{L,K}^{\mathrm{tot}} = \{\boldsymbol{\xi} \in \widetilde{\Omega}_L :
\sum_{a=1}^{N-1} (\xi_a^0 + \sum_x \xi_a^x + \xi_a^{L+1}) = K\}$. -/
abbrev ChainDualTotalSector (L N ν K : ℕ) : Type :=
  { ξ : ChainDualConfig L N ν // ∑ a : Fin (N - 1), chainDualTotalSpeciesCount ξ a = K }

noncomputable instance instFintypeChainDualTotalSector (L N ν K : ℕ) :
    Fintype (ChainDualTotalSector L N ν K) :=
  Fintype.ofInjective
    (fun (u : ChainDualTotalSector L N ν K) ↦
      ((fun a : Fin (N - 1) ↦
          (⟨u.1.left a, by
            have hle : chainDualTotalSpeciesCount u.1 a ≤ K :=
              (single_le_sum (f := fun b : Fin (N - 1) ↦ chainDualTotalSpeciesCount u.1 b)
                (fun _ _ ↦ Nat.zero_le _) (mem_univ a)).trans_eq u.2
            rw [chainDualTotalSpeciesCount_apply] at hle
            omega⟩ : Fin (K + 1))),
       u.1.bulk,
       (fun a : Fin (N - 1) ↦
          (⟨u.1.right a, by
            have hle : chainDualTotalSpeciesCount u.1 a ≤ K :=
              (single_le_sum (f := fun b : Fin (N - 1) ↦ chainDualTotalSpeciesCount u.1 b)
                (fun _ _ ↦ Nat.zero_le _) (mem_univ a)).trans_eq u.2
            rw [chainDualTotalSpeciesCount_apply] at hle
            omega⟩ : Fin (K + 1)))))
    (by
      intro u v h
      refine Subtype.ext (ChainDualConfig.ext ?_ ?_ ?_)
      · funext a; exact congrArg Fin.val (congrFun (congrArg Prod.fst h) a)
      · exact congrArg (Prod.fst ∘ Prod.snd) h
      · funext a; exact congrArg Fin.val (congrFun (congrArg (Prod.snd ∘ Prod.snd) h) a))

/-! ### 4. Falling-factorial duality functions -/

/-- Single-site bulk duality factor
$\frac{(\nu - \sum_{a=1}^{N-1} \xi_a^x)!}{\nu!} \prod_{a=1}^{N-1} \frac{n_a^x!}{(n_a^x - \xi_a^x)!}$
(`\eqref{dualityElements}`), using `Nat.descFactorial` so $\xi_a^x > n_a^x$ cleanly evaluates to
$0$. -/
noncomputable def singleSiteDualityFactor {N ν : ℕ} (nx ξx : SiteOccupation N ν) : ℝ :=
  (((ν - ∑ a : Fin (N - 1), ξx (speciesIdx a)).factorial : ℝ) / (ν.factorial : ℝ)) *
    ∏ a : Fin (N - 1), (Nat.descFactorial (nx (speciesIdx a)) (ξx (speciesIdx a)) : ℝ)

@[grind =]
theorem singleSiteDualityFactor_apply {N ν : ℕ} (nx ξx : SiteOccupation N ν) :
    singleSiteDualityFactor nx ξx =
      (((ν - ∑ a : Fin (N - 1), ξx (speciesIdx a)).factorial : ℝ) / (ν.factorial : ℝ)) *
        ∏ a : Fin (N - 1), (Nat.descFactorial (nx (speciesIdx a)) (ξx (speciesIdx a)) : ℝ) := by
  rfl

theorem singleSiteDualityFactor_eq_hole_factorial {N ν : ℕ} [NeZero N]
    (nx ξx : SiteOccupation N ν) :
    singleSiteDualityFactor nx ξx =
      (((ξx (holeIdx N)).factorial : ℝ) / (ν.factorial : ℝ)) *
        ∏ a : Fin (N - 1), (Nat.descFactorial (nx (speciesIdx a)) (ξx (speciesIdx a)) : ℝ) := by
  rw [singleSiteDualityFactor_apply, siteOccupation_hole_eq]

/-- When $\xi_a^x \le n_a^x$ for every particle species $a$, `singleSiteDualityFactor` equals the
exact factorial ratio
$\frac{(\nu - \sum_a \xi_a^x)!}{\nu!} \prod_a \frac{n_a^x!}{(n_a^x - \xi_a^x)!}$
of `\eqref{dualityElements}`. -/
theorem singleSiteDualityFactor_eq_factorial_ratio {N ν : ℕ} {nx ξx : SiteOccupation N ν}
    (hle : ∀ a : Fin (N - 1), ξx (speciesIdx a) ≤ nx (speciesIdx a)) :
    singleSiteDualityFactor nx ξx =
      (((ν - ∑ a : Fin (N - 1), ξx (speciesIdx a)).factorial : ℝ) / (ν.factorial : ℝ)) *
        ∏ a : Fin (N - 1),
          (((nx (speciesIdx a)).factorial : ℝ) /
            ((nx (speciesIdx a) - ξx (speciesIdx a)).factorial : ℝ)) := by
  rw [singleSiteDualityFactor_apply]
  congr 1
  refine prod_congr rfl fun a _ ↦ ?_
  have hmul : (Nat.descFactorial (nx (speciesIdx a)) (ξx (speciesIdx a)) *
      (nx (speciesIdx a) - ξx (speciesIdx a)).factorial : ℕ) =
      (nx (speciesIdx a)).factorial := by
    rw [mul_comm]
    exact Nat.factorial_mul_descFactorial (hle a)
  have hcast : (Nat.descFactorial (nx (speciesIdx a)) (ξx (speciesIdx a)) : ℝ) *
      ((nx (speciesIdx a) - ξx (speciesIdx a)).factorial : ℝ) =
      ((nx (speciesIdx a)).factorial : ℝ) := by exact_mod_cast hmul
  have hpos : (((nx (speciesIdx a) - ξx (speciesIdx a)).factorial : ℝ)) ≠ 0 := by positivity
  exact eq_div_of_mul_eq hpos hcast

theorem singleSiteDualityFactor_eq_zero_of_lt {N ν : ℕ} {nx ξx : SiteOccupation N ν}
    {a : Fin (N - 1)} (hlt : nx (speciesIdx a) < ξx (speciesIdx a)) :
    singleSiteDualityFactor nx ξx = 0 := by
  rw [singleSiteDualityFactor_apply,
    prod_eq_zero (mem_univ a) (by simp [Nat.descFactorial_of_lt hlt]), mul_zero]

@[simp]
theorem singleSiteDualityFactor_allHolesOccupation {N ν : ℕ} [NeZero N]
    (nx : SiteOccupation N ν) :
    singleSiteDualityFactor nx (allHolesOccupation N ν) = 1 := by
  simp [singleSiteDualityFactor_apply, div_self (by positivity : (ν.factorial : ℝ) ≠ 0)]

/-- At single occupancy ($\nu = 1$), `singleSiteDualityFactor` reduces to the indicator product
$\prod_{a=1}^{N-1} \mathbbm{1}_{\{\delta_{A, a} \ge \xi_a^x\}}$ of
`\eqref{ElementsDualityMatrixChain_1}`. -/
theorem singleSiteDualityFactor_singleSiteOccupEquiv {N : ℕ} [NeZero N]
    (A : Fin N) (ξx : SiteOccupation N 1) :
    singleSiteDualityFactor (singleSiteOccupEquiv N A) ξx =
      ∏ a : Fin (N - 1),
        if ξx (speciesIdx a) ≤ (if speciesIdx a = A then 1 else 0) then (1 : ℝ) else 0 := by
  have hsum_le : ∑ a : Fin (N - 1), ξx (speciesIdx a) ≤ 1 := siteOccupation_sum_species_le ξx
  have hfac : (((1 - ∑ a : Fin (N - 1), ξx (speciesIdx a)).factorial : ℝ) /
      ((1 : ℕ).factorial : ℝ)) = 1 := by
    have h01 : ∑ a : Fin (N - 1), ξx (speciesIdx a) = 0 ∨
        ∑ a : Fin (N - 1), ξx (speciesIdx a) = 1 := by omega
    rcases h01 with h | h <;> simp [h]
  rw [singleSiteDualityFactor_apply, hfac, one_mul]
  refine prod_congr rfl fun a _ ↦ ?_
  have hξa : ξx (speciesIdx a) ≤ 1 := siteOccupation_le ξx (speciesIdx a)
  have hcases : ξx (speciesIdx a) = 0 ∨ ξx (speciesIdx a) = 1 := by omega
  rcases hcases with h0 | h1
  · simp [h0]
  · rw [h1]
    by_cases hEq : speciesIdx a = A <;> simp [hEq]

/-- Graph absorbing duality function (`\eqref{dualityElements}`):
$D(\mathbf{n}, \boldsymbol{\xi}) = \prod_{x \in V} d_x(n^x, \xi^x) \prod_{a=1}^{N-1}
(\rho_a^x)^{\xi_a^{u(x)}}$. -/
noncomputable def stirringDualityFunc {V : Type*} [Fintype V] {N ν : ℕ}
    (ρ : V → Fin (N - 1) → ℝ) (n : StirringConfig V N ν) (ξ : DualConfig V N ν) : ℝ :=
  ∏ x : V, singleSiteDualityFactor (n x) (ξ.bulk x) * ∏ a : Fin (N - 1), ρ x a ^ ξ.extra x a

@[simp, grind =]
theorem stirringDualityFunc_apply {V : Type*} [Fintype V] {N ν : ℕ}
    (ρ : V → Fin (N - 1) → ℝ) (n : StirringConfig V N ν) (ξ : DualConfig V N ν) :
    stirringDualityFunc ρ n ξ =
      ∏ x : V, singleSiteDualityFactor (n x) (ξ.bulk x) *
        ∏ a : Fin (N - 1), ρ x a ^ ξ.extra x a := by rfl

theorem stirringDualityFunc_of_isDualAbsorbed {V : Type*} [Fintype V] {N ν : ℕ} [NeZero N]
    (ρ : V → Fin (N - 1) → ℝ) (n : StirringConfig V N ν) {ξ : DualConfig V N ν}
    (hAbs : IsDualAbsorbed ξ) :
    stirringDualityFunc ρ n ξ = ∏ x : V, ∏ a : Fin (N - 1), ρ x a ^ ξ.extra x a := by
  rw [stirringDualityFunc_apply]
  refine prod_congr rfl fun x _ ↦ ?_
  rw [hAbs x, singleSiteDualityFactor_allHolesOccupation, one_mul]

/-- Chain absorbing duality function (`\eqref{ElementsDualityMatrixChain_1}`, `main.tex:1984`,
`main.tex:2104`):
$D(\mathbf{n}, \boldsymbol{\xi}) = (\prod_{a=1}^{N-1} (\rho_a^{\mathrm{left}})^{\xi_a^0})
(\prod_{x=1}^L d_x(n^x, \xi^x)) (\prod_{a=1}^{N-1} (\rho_a^{\mathrm{right}})^{\xi_a^{L+1}})$. -/
noncomputable def chainDualityFunc {L N ν : ℕ} (ρLeft ρRight : Fin (N - 1) → ℝ)
    (n : StirringConfig (Fin L) N ν) (ξ : ChainDualConfig L N ν) : ℝ :=
  (∏ a : Fin (N - 1), ρLeft a ^ ξ.left a) *
    (∏ x : Fin L, singleSiteDualityFactor (n x) (ξ.bulk x)) *
    (∏ a : Fin (N - 1), ρRight a ^ ξ.right a)

@[simp, grind =]
theorem chainDualityFunc_apply {L N ν : ℕ} (ρLeft ρRight : Fin (N - 1) → ℝ)
    (n : StirringConfig (Fin L) N ν) (ξ : ChainDualConfig L N ν) :
    chainDualityFunc ρLeft ρRight n ξ =
      (∏ a : Fin (N - 1), ρLeft a ^ ξ.left a) *
        (∏ x : Fin L, singleSiteDualityFactor (n x) (ξ.bulk x)) *
        (∏ a : Fin (N - 1), ρRight a ^ ξ.right a) := by rfl

theorem chainDualityFunc_of_isChainDualAbsorbed {L N ν : ℕ} [NeZero N]
    (ρLeft ρRight : Fin (N - 1) → ℝ) (n : StirringConfig (Fin L) N ν)
    {ξ : ChainDualConfig L N ν} (hAbs : IsChainDualAbsorbed ξ) :
    chainDualityFunc ρLeft ρRight n ξ =
      (∏ a : Fin (N - 1), ρLeft a ^ ξ.left a) * (∏ a : Fin (N - 1), ρRight a ^ ξ.right a) := by
  rw [chainDualityFunc_apply]
  have hbulk : (∏ x : Fin L, singleSiteDualityFactor (n x) (ξ.bulk x)) = 1 :=
    prod_eq_one fun x _ ↦ by rw [hAbs x, singleSiteDualityFactor_allHolesOccupation]
  rw [hbulk, mul_one]

/-- On a chain of length $L \ge 2$, `chainDualityFunc` agrees with `stirringDualityFunc` evaluated
on `ξ.toDualConfig` for any boundary-rate assignment matching `ρLeft` at $0$ and `ρRight` at
$L - 1$. -/
theorem chainDualityFunc_eq_stirringDualityFunc_toDualConfig {L N ν : ℕ} (hL : 2 ≤ L)
    (ρ : Fin L → Fin (N - 1) → ℝ) {ρLeft ρRight : Fin (N - 1) → ℝ}
    (hLeft : ρ ⟨0, by omega⟩ = ρLeft) (hRight : ρ ⟨L - 1, by omega⟩ = ρRight)
    (n : StirringConfig (Fin L) N ν) (ξ : ChainDualConfig L N ν) :
    chainDualityFunc ρLeft ρRight n ξ = stirringDualityFunc ρ n ξ.toDualConfig := by
  rw [stirringDualityFunc_apply, prod_mul_distrib, chainDualityFunc_apply]
  set x₀ : Fin L := ⟨0, by omega⟩
  set xL : Fin L := ⟨L - 1, by omega⟩
  have hx0L : x₀ ≠ xL := fun h ↦ by have hv := congrArg Fin.val h; dsimp [x₀, xL] at hv; omega
  have hextra : (∏ x : Fin L, ∏ a : Fin (N - 1), ρ x a ^ ξ.toDualConfig.extra x a) =
      (∏ a : Fin (N - 1), ρLeft a ^ ξ.left a) * (∏ a : Fin (N - 1), ρRight a ^ ξ.right a) := by
    rw [← mul_prod_erase univ _ (mem_univ x₀),
      ← mul_prod_erase (univ.erase x₀) _ (mem_erase.mpr ⟨hx0L.symm, mem_univ xL⟩)]
    have hrest : (∏ x ∈ (univ.erase x₀).erase xL,
        ∏ a : Fin (N - 1), ρ x a ^ ξ.toDualConfig.extra x a) = 1 :=
      prod_eq_one fun x hx ↦ prod_eq_one fun a _ ↦ by
        have hx0 : x.1 ≠ 0 := fun h0 ↦
          (mem_erase.mp (mem_of_mem_erase hx)).1 (Fin.ext h0)
        have hxL' : x.1 + 1 ≠ L := fun hL1 ↦
          (mem_erase.mp hx).1 (Fin.ext (by dsimp [xL]; omega))
        simp [ChainDualConfig.toDualConfig_extra, hx0, hxL']
    have h0 : (∏ a : Fin (N - 1), ρ x₀ a ^ ξ.toDualConfig.extra x₀ a) =
        ∏ a : Fin (N - 1), ρLeft a ^ ξ.left a := by
      simp [x₀, hLeft]
    have hR : (∏ a : Fin (N - 1), ρ xL a ^ ξ.toDualConfig.extra xL a) =
        ∏ a : Fin (N - 1), ρRight a ^ ξ.right a := by
      have hxL0 : xL.1 ≠ 0 := by dsimp [xL]; omega
      have hxLL : xL.1 + 1 = L := by dsimp [xL]; omega
      simp [ChainDualConfig.toDualConfig_extra, hxL0, hxLL, hRight]
    rw [hrest, mul_one, h0, hR]
  simp only [ChainDualConfig.toDualConfig_bulk, hextra]
  ring

/-! ### 5. Finite-sector restriction of countable jump rate kernels -/

/-- Finite-sector Markov generator matrix obtained by restricting an off-diagonal jump rate kernel
`K : Ω → Ω → ℝ` to a finite subtype `{ξ : Ω // P ξ}`. -/
noncomputable def sectorJumpGenerator {Ω : Type*} {P : Ω → Prop}
    [Fintype {ξ : Ω // P ξ}] (K : Ω → Ω → ℝ) :
    Matrix {ξ : Ω // P ξ} {ξ : Ω // P ξ} ℝ :=
  jumpRateMatrix fun u v ↦ K u.1 v.1

theorem sectorJumpGenerator_def {Ω : Type*} {P : Ω → Prop}
    [Fintype {ξ : Ω // P ξ}] (K : Ω → Ω → ℝ) :
    sectorJumpGenerator (P := P) K = jumpRateMatrix fun u v ↦ K u.1 v.1 := by rfl

theorem isMarkovGenerator_sectorJumpGenerator {Ω : Type*} {P : Ω → Prop}
    [Fintype {ξ : Ω // P ξ}] {K : Ω → Ω → ℝ}
    (hK : ∀ u v : {ξ : Ω // P ξ}, u ≠ v → 0 ≤ K u.1 v.1) :
    (sectorJumpGenerator (P := P) K).IsMarkovGenerator := by
  classical
  rw [sectorJumpGenerator_def, isMarkovGenerator_jumpRateMatrix_iff]
  exact hK

/-- When every active jump `step u.1 i ≠ u.1` with nonzero rate `r u.1 i ≠ 0` preserves `P`,
applying `sectorJumpGenerator` to `f ∘ Subtype.val` agrees pointwise with the full jump sum
$\sum_i r(\xi, i) (f(\mathrm{step}(\xi, i)) - f(\xi))$. -/
theorem sectorJumpGenerator_mulVec_apply {Ω ι : Type*} [DecidableEq Ω] [Fintype ι]
    {P : Ω → Prop} [Fintype {ξ : Ω // P ξ}]
    (r : Ω → ι → ℝ) (step : Ω → ι → Ω)
    (hClosed : ∀ (ξ : Ω) (i : ι), P ξ → r ξ i ≠ 0 → step ξ i ≠ ξ → P (step ξ i))
    (f : Ω → ℝ) (u : {ξ : Ω // P ξ}) :
    (sectorJumpGenerator (P := P)
      (fun ξ η ↦ ∑ i : ι, if η = step ξ i then r ξ i else 0) *ᵥ (f ∘ Subtype.val)) u =
      ∑ i : ι, r u.1 i * (f (step u.1 i) - f u.1) := by
  rw [sectorJumpGenerator_def, jumpRateMatrix_mulVec_apply, jumpGenerator_apply]
  simp only [Function.comp_apply, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ ↦ ?_
  by_cases hself : step u.1 i = u.1
  · rw [hself, sub_self, mul_zero]
    refine sum_eq_zero fun v _ ↦ ?_
    split_ifs with hv
    · rw [hv, sub_self, mul_zero]
    · simp
  · by_cases hr : r u.1 i = 0
    · simp [hr]
    · set v₀ : {ξ : Ω // P ξ} := ⟨step u.1 i, hClosed u.1 i u.2 hr hself⟩
      rw [sum_eq_single v₀]
      · simp [v₀]
      · intro v _ hv
        have hne : v.1 ≠ step u.1 i := fun hEq ↦ hv (Subtype.ext hEq)
        simp [hne]
      · intro hv₀
        exact (hv₀ (mem_univ v₀)).elim

end Papers.arxiv_2312_15532
