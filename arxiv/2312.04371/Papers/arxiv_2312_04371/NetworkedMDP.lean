module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Han Xu, Jialin Zheng, Guannan Qu, "A
   Scalable Network-Aware Multi-Agent Reinforcement Learning Framework for Decentralized
   Inverter-based Voltage Control", arXiv:2312.04371 (v1), https://arxiv.org/abs/2312.04371v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.GraphBurning
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.Kernel.MeasurableIntegral
public import Mathlib.Probability.Kernel.WithDensity
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Probability.Process.MarkovChain

/-!
# Networked MDPs and Decentralized Inverter-Based Voltage Control

This module formalizes the problem formulation of decentralized inverter-based voltage control as
a networked partially observed Markov decision process (MDP) under standard Lean axioms:

1. **Graph $\kappa$-hop neighborhoods, complements, and subvector patching**: closed $\kappa$-hop
   metric neighborhoods $\mathcal{N}_i^\kappa$ (`hopNeighborhood`), complements
   $\mathcal{N}_{-i}^\kappa = \mathcal{N} \setminus \mathcal{N}_i^\kappa$ (`hopComplement`),
   1-step ball expansion, subvector restrictions (`restrictSub`, `restrictHop`,
   `restrictHopComplement`), measurable subvector gluing (`mergeSub`, `mergeHop`,
   `mergeHopMeasurableEquiv`), and single-agent coordinate updates (`updateCoord`) without
   `[DecidableEq]` binders.
2. **Finite product Markov kernels and Networked MDPs**: finite-product Markov kernels (`piKernel`)
   on arbitrary measurable spaces, parameterized `NetworkedMDP` and decentralized `LocalizedPolicy`
   (including density-induced policies), factorized global transition kernels (`globalTransKernel`)
   and joint policy kernels (`jointActionKernel`), one-step state-action transition kernels
   (`stepKernel`) with per-agent product factorization and hop-neighborhood marginal locality,
   infinite-horizon trajectory laws (`trajKernel`, `trajMeasureFrom`, `trajMeasure`), and the
   discounted global objective (`discountedObjective`) with summability and linearity.
3. **Inverter-based DG voltage control and derivative-graph locality**: the 9-coordinate local
   measurement carrier (`DGObservation`), bus voltage magnitude (`busVoltageMagnitude`), the
   piecewise voltage-regulation stage reward (`dgVoltageReward`, `dgStageReward`) with exact bounds
   $[-10, 0.05]$, explicit multi-stage numerical discretization and linear Jacobian power locality
   for 1-hop-local ODEs, the 3-DG circuit state-variable graph (`ThreeDGVar`, `threeDGVarGraph`)
   with minimum distance $4$ between non-adjacent DGs, and concrete $N$-DG `NetworkedMDP`
   constructions (`dgVoltageControlMDP`, `canonicalDGVoltageMDP`).

## Main declarations

- `Papers.arxiv_2312_04371.hopNeighborhood`, `Papers.arxiv_2312_04371.hopComplement`,
  `Papers.arxiv_2312_04371.restrictSub`, `Papers.arxiv_2312_04371.restrictHop`,
  `Papers.arxiv_2312_04371.mergeHop`, `Papers.arxiv_2312_04371.mergeHopMeasurableEquiv`,
  `Papers.arxiv_2312_04371.updateCoord`
- `Papers.arxiv_2312_04371.piKernel`, `Papers.arxiv_2312_04371.NetworkedMDP`,
  `Papers.arxiv_2312_04371.LocalizedPolicy`, `Papers.arxiv_2312_04371.globalNextStateMeasure`,
  `Papers.arxiv_2312_04371.globalTransKernel`, `Papers.arxiv_2312_04371.jointActionKernel`,
  `Papers.arxiv_2312_04371.stepKernel`, `Papers.arxiv_2312_04371.trajKernel`,
  `Papers.arxiv_2312_04371.trajMeasure`, `Papers.arxiv_2312_04371.discountedObjective`
- `Papers.arxiv_2312_04371.DGObservation`, `Papers.arxiv_2312_04371.busVoltageMagnitude`,
  `Papers.arxiv_2312_04371.dgVoltageReward`, `Papers.arxiv_2312_04371.rkStep`,
  `Papers.arxiv_2312_04371.ThreeDGVar`, `Papers.arxiv_2312_04371.dgVoltageControlMDP`,
  `Papers.arxiv_2312_04371.canonicalDGVoltageMDP`

## Source correspondence

Corresponds to Section II (`main.tex` lines 81--155) of Han Xu, Jialin Zheng, and Guannan Qu,
*A Scalable Network-Aware Multi-Agent Reinforcement Learning Framework for Decentralized
Inverter-based Voltage Control*, `arXiv:2312.04371v1`:
- Section II-A & Fig. 1 (, lines 92--99):
  `DGObservation`, `dgVoltageControlMDP`, `canonicalDGVoltageMDP`.
- Section II-B (, Eq. (1)--(3), ,
  lines 100--138): `hopNeighborhood`, `hopComplement`, `NetworkedMDP`, `LocalizedPolicy`,
  `globalNextStateMeasure_pi`, `globalTransKernel_apply_pi`, `globalStageReward`,
  `discountedObjective`, `discountedObjective_eq_sum_individualDiscountedReturn`,
  `busVoltageMagnitude`, `dgVoltageReward` (resolving the overlapping boundary
  $|1 - v_{o,i}| = 0.05$ in Eq. (3) via top-down sequential `if ... else if ...` evaluation).
- Section II-C & Fig. 2 (, lines 141--155):
  `IsOneHopLocal`, `rkStep`, `rkStep_updateCoord_of_lt_edist`,
  `matrix_pow_apply_eq_zero_of_lt_edist`, `ThreeDGVar`, `threeDGVarGraph`,
  `four_le_edist_of_dg0_dg2`, `rkStep_dg0_invariant_of_dg2_perturbation`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Papers.arxiv_2312_04371

/-! ### 1. Graph $\kappa$-Hop Neighborhoods, Complements, and Subvector Patching -/

section GraphNeighborhoods

variable {ι : Type*} [Fintype ι]

/-- The $\kappa$-hop closed neighborhood $\mathcal{N}_i^\kappa = \{j \in \mathcal{N} \mid
\mathrm{edist}_G(i, j) \le \kappa\}$ of agent `i` in a finite undirected network graph `G`. -/
noncomputable def hopNeighborhood (G : SimpleGraph ι) (i : ι) (κ : ℕ) : Finset ι :=
  G.closedBallFinset i κ

theorem hopNeighborhood_def (G : SimpleGraph ι) (i : ι) (κ : ℕ) :
    hopNeighborhood G i κ = G.closedBallFinset i κ := by rfl
@[simp, grind =] theorem mem_hopNeighborhood {G : SimpleGraph ι} {i j : ι} {κ : ℕ} :
    j ∈ hopNeighborhood G i κ ↔ G.edist i j ≤ κ := by simp [hopNeighborhood]
/-- Every agent `i` belongs to its own $\kappa$-hop neighborhood. -/
theorem self_mem_hopNeighborhood (G : SimpleGraph ι) (i : ι) (κ : ℕ) :
    i ∈ hopNeighborhood G i κ := by exact G.self_mem_closedBallFinset i κ
theorem hopNeighborhood_nonempty (G : SimpleGraph ι) (i : ι) (κ : ℕ) :
    (hopNeighborhood G i κ).Nonempty := ⟨i, self_mem_hopNeighborhood G i κ⟩
@[simp] theorem hopNeighborhood_zero (G : SimpleGraph ι) (i : ι) :
    hopNeighborhood G i 0 = {i} := by exact G.closedBallFinset_zero i

/-- $\kappa$-hop neighborhoods grow monotonically with the hop radius $\kappa$. -/
theorem hopNeighborhood_mono {G : SimpleGraph ι} {i : ι} {κ₁ κ₂ : ℕ} (hκ : κ₁ ≤ κ₂) :
    hopNeighborhood G i κ₁ ⊆ hopNeighborhood G i κ₂ := by exact G.closedBallFinset_mono hκ
theorem hopNeighborhood_subset_succ (G : SimpleGraph ι) (i : ι) (κ : ℕ) :
    hopNeighborhood G i κ ⊆ hopNeighborhood G i (κ + 1) := hopNeighborhood_mono (Nat.le_succ κ)

/-- Membership in $\kappa$-hop neighborhoods is symmetric on undirected graphs. -/
theorem mem_hopNeighborhood_symm {G : SimpleGraph ι} {i j : ι} {κ : ℕ} :
    j ∈ hopNeighborhood G i κ ↔ i ∈ hopNeighborhood G j κ := by exact G.mem_closedBallFinset_comm
theorem one_le_card_hopNeighborhood (G : SimpleGraph ι) (i : ι) (κ : ℕ) :
    1 ≤ (hopNeighborhood G i κ).card := by exact G.one_le_card_closedBallFinset i κ
theorem card_hopNeighborhood_le_card (G : SimpleGraph ι) (i : ι) (κ : ℕ) :
    (hopNeighborhood G i κ).card ≤ Fintype.card ι := Finset.card_le_univ _

/-- Triangle-inequality composition of hop neighborhoods: a $\kappa_2$-hop neighbor of a
$\kappa_1$-hop neighbor of `i` lies in the $(\kappa_1 + \kappa_2)$-hop neighborhood of `i`. -/
theorem mem_hopNeighborhood_add {G : SimpleGraph ι} {i j k : ι} {κ₁ κ₂ : ℕ}
    (hj : j ∈ hopNeighborhood G i κ₁) (hk : k ∈ hopNeighborhood G j κ₂) :
    k ∈ hopNeighborhood G i (κ₁ + κ₂) := by
  rw [mem_hopNeighborhood] at hj hk ⊢
  exact G.edist_triangle.trans ((add_le_add hj hk).trans_eq (Nat.cast_add κ₁ κ₂).symm)
theorem mem_hopNeighborhood_succ_of_one {G : SimpleGraph ι} {i j k : ι} {κ : ℕ}
    (hj : j ∈ hopNeighborhood G i κ) (hk : k ∈ hopNeighborhood G j 1) :
    k ∈ hopNeighborhood G i (κ + 1) := mem_hopNeighborhood_add hj hk

/-- For every $j \in \mathcal{N}_i^\kappa$, $\mathcal{N}_j^1 \subseteq \mathcal{N}_i^{\kappa+1}$. -/
theorem hopNeighborhood_one_subset_succ {G : SimpleGraph ι} {i j : ι} {κ : ℕ}
    (hj : j ∈ hopNeighborhood G i κ) :
    hopNeighborhood G j 1 ⊆ hopNeighborhood G i (κ + 1) :=
  fun _ hk ↦ mem_hopNeighborhood_succ_of_one hj hk

/-- Complement `Finset.univ \ S` of `S : Finset ι`, defined without `[DecidableEq ι]`. -/
noncomputable def complFinset (S : Finset ι) : Finset ι := by classical exact Finset.univ \ S
theorem complFinset_def [DecidableEq ι] (S : Finset ι) : complFinset S = Finset.univ \ S := by
  ext j; simp [complFinset]
@[simp, grind =] theorem mem_complFinset {S : Finset ι} {j : ι} :
    j ∈ complFinset S ↔ j ∉ S := by classical simp [complFinset]
theorem disjoint_complFinset (S : Finset ι) : Disjoint S (complFinset S) :=
  Finset.disjoint_left.mpr fun _ hjS hjC ↦ (mem_complFinset.mp hjC) hjS
theorem card_add_card_complFinset (S : Finset ι) :
    S.card + (complFinset S).card = Fintype.card ι := by
  classical
  have hunion : S ∪ complFinset S = Finset.univ := by ext j; by_cases hj : j ∈ S <;> simp [hj]
  rw [← Finset.card_union_of_disjoint (disjoint_complFinset S), hunion, Finset.card_univ]

/-- The $\kappa$-hop complement $\mathcal{N}_{-i}^\kappa = \mathcal{N} \setminus
\mathcal{N}_i^\kappa$ of agents at graph distance strictly greater than $\kappa$ from `i`. -/
@[expose] noncomputable def hopComplement (G : SimpleGraph ι) (i : ι) (κ : ℕ) : Finset ι :=
  complFinset (hopNeighborhood G i κ)
theorem hopComplement_def [DecidableEq ι] (G : SimpleGraph ι) (i : ι) (κ : ℕ) :
    hopComplement G i κ = Finset.univ \ hopNeighborhood G i κ := complFinset_def _
theorem mem_hopComplement_iff_notMem {G : SimpleGraph ι} {i j : ι} {κ : ℕ} :
    j ∈ hopComplement G i κ ↔ j ∉ hopNeighborhood G i κ := mem_complFinset
@[simp, grind =] theorem mem_hopComplement {G : SimpleGraph ι} {i j : ι} {κ : ℕ} :
    j ∈ hopComplement G i κ ↔ (κ : ℕ∞) < G.edist i j := by
  rw [mem_hopComplement_iff_notMem, mem_hopNeighborhood, not_le]

/-- Symmetry of membership in $\kappa$-hop complements on undirected graphs. -/
theorem mem_hopComplement_symm {G : SimpleGraph ι} {i j : ι} {κ : ℕ} :
    j ∈ hopComplement G i κ ↔ i ∈ hopComplement G j κ := by
  rw [mem_hopComplement_iff_notMem, mem_hopComplement_iff_notMem, mem_hopNeighborhood_symm]
theorem disjoint_hopNeighborhood_hopComplement (G : SimpleGraph ι) (i : ι) (κ : ℕ) :
    Disjoint (hopNeighborhood G i κ) (hopComplement G i κ) := disjoint_complFinset _
theorem hopNeighborhood_union_hopComplement [DecidableEq ι] (G : SimpleGraph ι) (i : ι) (κ : ℕ) :
    hopNeighborhood G i κ ∪ hopComplement G i κ = Finset.univ := by
  ext j; simp only [Finset.mem_union, Finset.mem_univ, iff_true, mem_hopComplement_iff_notMem]
  exact em _
theorem card_hopNeighborhood_add_card_hopComplement (G : SimpleGraph ι) (i : ι) (κ : ℕ) :
    (hopNeighborhood G i κ).card + (hopComplement G i κ).card = Fintype.card ι :=
  card_add_card_complFinset _

/-- On a nonempty network, $|\mathcal{N}_{-i}^\kappa| / N = 1 - |\mathcal{N}_i^\kappa| / N$. -/
theorem card_hopComplement_div_card [Nonempty ι] (G : SimpleGraph ι) (i : ι) (κ : ℕ) :
    ((hopComplement G i κ).card : ℝ) / (Fintype.card ι : ℝ) =
      1 - ((hopNeighborhood G i κ).card : ℝ) / (Fintype.card ι : ℝ) := by
  have hN : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsum : ((hopNeighborhood G i κ).card : ℝ) + ((hopComplement G i κ).card : ℝ) =
      (Fintype.card ι : ℝ) := by exact_mod_cast card_hopNeighborhood_add_card_hopComplement G i κ
  rw [one_sub_div hN]; congr 1; linarith

end GraphNeighborhoods

section SubvectorPatching

variable {ι : Type*}

/-- Single-agent coordinate replacement updating coordinate `i` of `x : ∀ j, X j` to `xi : X i`,
defined without requiring `[DecidableEq ι]`. -/
noncomputable def updateCoord {X : ι → Type*} (x : ∀ j, X j) (i : ι) (xi : X i) : ∀ j, X j :=
  fun j ↦ by classical exact if h : j = i then h ▸ xi else x j
theorem updateCoord_def [DecidableEq ι] {X : ι → Type*} (x : ∀ j, X j) (i : ι) (xi : X i) :
    updateCoord x i xi = Function.update x i xi := by
  ext j; by_cases h : j = i <;> [subst h; skip] <;> simp [updateCoord, *]
@[simp, grind =] theorem updateCoord_self {X : ι → Type*} (x : ∀ j, X j) (i : ι) (xi : X i) :
    updateCoord x i xi i = xi := by simp [updateCoord]
@[simp, grind =] theorem updateCoord_of_ne {X : ι → Type*} (x : ∀ j, X j) {i j : ι} (xi : X i)
    (h : j ≠ i) : updateCoord x i xi j = x j := by simp [updateCoord, h]
@[simp, grind =] theorem updateCoord_idem {X : ι → Type*} (x : ∀ j, X j) (i : ι) (xi' xi : X i) :
    updateCoord (updateCoord x i xi') i xi = updateCoord x i xi := by
  ext j; by_cases h : j = i <;> [subst h; skip] <;> simp [*]
@[simp, grind =] theorem updateCoord_eq_self {X : ι → Type*} (x : ∀ j, X j) (i : ι) :
    updateCoord x i (x i) = x := by
  ext j; by_cases h : j = i <;> [subst h; skip] <;> simp [*]

/-- Joint measurability of `updateCoord` on product measurable spaces. -/
theorem measurable_updateCoord {X : ι → Type*} [∀ j, MeasurableSpace (X j)] (i : ι) :
    Measurable (fun p : (∀ j, X j) × X i ↦ updateCoord p.1 i p.2) := by
  rw [measurable_pi_iff]; intro j; by_cases h : j = i
  · subst h; simp only [updateCoord_self]; exact measurable_snd
  · simp only [updateCoord_of_ne _ _ h]; exact (measurable_pi_apply j).comp measurable_fst
theorem measurable_updateCoord_right {X : ι → Type*} [∀ j, MeasurableSpace (X j)]
    (x : ∀ j, X j) (i : ι) : Measurable (fun xi : X i ↦ updateCoord x i xi) :=
  (measurable_updateCoord i).comp (measurable_const.prodMk measurable_id)
theorem measurable_updateCoord_left {X : ι → Type*} [∀ j, MeasurableSpace (X j)]
    (i : ι) (xi : X i) : Measurable (fun x : (∀ j, X j) ↦ updateCoord x i xi) :=
  (measurable_updateCoord i).comp (measurable_id.prodMk measurable_const)

/-- Restriction `x_S` of a global tuple `x : ∀ j, X j` to coordinates in `S : Finset ι`. -/
def restrictSub {X : ι → Type*} (S : Finset ι) (x : ∀ j, X j) : ∀ j : S, X j := fun j ↦ x j.1
theorem restrictSub_def {X : ι → Type*} (S : Finset ι) (x : ∀ j, X j) :
    restrictSub S x = fun j : S ↦ x j.1 := by rfl
@[simp, grind =] theorem restrictSub_apply {X : ι → Type*} (S : Finset ι) (x : ∀ j, X j) (j : S) :
    restrictSub S x j = x j.1 := by rfl

/-- Restriction of a subtuple along a subset inclusion `S ⊆ T`. -/
def restrictSub₂ {X : ι → Type*} {S T : Finset ι} (hST : S ⊆ T) (x : ∀ j : T, X j) :
    ∀ j : S, X j := fun j ↦ x ⟨j.1, hST j.2⟩
theorem restrictSub₂_def {X : ι → Type*} {S T : Finset ι} (hST : S ⊆ T) (x : ∀ j : T, X j) :
    restrictSub₂ hST x = fun j : S ↦ x ⟨j.1, hST j.2⟩ := by rfl
@[simp, grind =] theorem restrictSub₂_apply {X : ι → Type*} {S T : Finset ι} (hST : S ⊆ T)
    (x : ∀ j : T, X j) (j : S) : restrictSub₂ hST x j = x ⟨j.1, hST j.2⟩ := by rfl
@[simp, grind =] theorem restrictSub₂_restrictSub {X : ι → Type*} {S T : Finset ι} (hST : S ⊆ T)
    (x : ∀ j, X j) : restrictSub₂ hST (restrictSub T x) = restrictSub S x := by rfl
theorem measurable_restrictSub {X : ι → Type*} [∀ j, MeasurableSpace (X j)] (S : Finset ι) :
    Measurable (restrictSub (X := X) S) := by
  rw [measurable_pi_iff]; intro j; exact measurable_pi_apply j.1
theorem measurable_restrictSub₂ {X : ι → Type*} [∀ j, MeasurableSpace (X j)] {S T : Finset ι}
    (hST : S ⊆ T) : Measurable (restrictSub₂ (X := X) hST) := by
  rw [measurable_pi_iff]; intro j; exact measurable_pi_apply (⟨j.1, hST j.2⟩ : T)
theorem restrictSub_updateCoord_of_notMem {X : ι → Type*} {S : Finset ι} (x : ∀ j, X j)
    {i : ι} (hi : i ∉ S) (xi : X i) :
    restrictSub S (updateCoord x i xi) = restrictSub S x := by
  ext ⟨j, hj⟩; simp [show j ≠ i from fun h ↦ hi (h ▸ hj)]
theorem restrictSub_updateCoord_of_mem {X : ι → Type*} {S : Finset ι} (x : ∀ j, X j)
    {i : ι} (hi : i ∈ S) (xi : X i) :
    restrictSub S (updateCoord x i xi) = updateCoord (restrictSub S x) ⟨i, hi⟩ xi := by
  ext ⟨j, hj⟩; by_cases h : j = i
  · subst h; simp
  · simp [h, show (⟨j, hj⟩ : S) ≠ ⟨i, hi⟩ from fun heq ↦ h (congrArg Subtype.val heq)]

section FintypePatching

variable [Fintype ι] {X : ι → Type*}

/-- Gluing a subtuple `xS` on `S` and a complementary subtuple `xCompl` on `complFinset S` into a
global tuple `∀ j, X j` without `[DecidableEq ι]`. -/
noncomputable def mergeSub {S : Finset ι} (xS : ∀ j : S, X j)
    (xCompl : ∀ j : complFinset S, X j) : ∀ j, X j :=
  fun j ↦ by classical exact if hj : j ∈ S then xS ⟨j, hj⟩ else xCompl ⟨j, mem_complFinset.mpr hj⟩
@[simp, grind =] theorem mergeSub_apply_of_mem {S : Finset ι} (xS : ∀ j : S, X j)
    (xCompl : ∀ j : complFinset S, X j) {j : ι} (hj : j ∈ S) :
    mergeSub xS xCompl j = xS ⟨j, hj⟩ := by simp [mergeSub, hj]
@[simp, grind =] theorem mergeSub_apply_of_notMem {S : Finset ι} (xS : ∀ j : S, X j)
    (xCompl : ∀ j : complFinset S, X j) {j : ι} (hj : j ∉ S) :
    mergeSub xS xCompl j = xCompl ⟨j, mem_complFinset.mpr hj⟩ := by simp [mergeSub, hj]
@[simp, grind =] theorem restrictSub_mergeSub {S : Finset ι} (xS : ∀ j : S, X j)
    (xCompl : ∀ j : complFinset S, X j) : restrictSub S (mergeSub xS xCompl) = xS := by
  ext ⟨j, hj⟩; simp [hj]
@[simp, grind =] theorem restrictSub_complFinset_mergeSub {S : Finset ι} (xS : ∀ j : S, X j)
    (xCompl : ∀ j : complFinset S, X j) :
    restrictSub (complFinset S) (mergeSub xS xCompl) = xCompl := by
  ext ⟨j, hj⟩; simp [mem_complFinset.mp hj]
@[simp, grind =] theorem mergeSub_restrictSub_self (S : Finset ι) (x : ∀ j, X j) :
    mergeSub (restrictSub S x) (restrictSub (complFinset S) x) = x := by
  ext j; by_cases hj : j ∈ S <;> simp [hj]
theorem measurable_mergeSub [∀ j, MeasurableSpace (X j)] (S : Finset ι) :
    Measurable (fun p : (∀ j : S, X j) × (∀ j : complFinset S, X j) ↦ mergeSub p.1 p.2) := by
  rw [measurable_pi_iff]; intro j; by_cases hj : j ∈ S
  · simp only [mergeSub_apply_of_mem _ _ hj]
    exact (measurable_pi_apply (⟨j, hj⟩ : S)).comp measurable_fst
  · simp only [mergeSub_apply_of_notMem _ _ hj]
    exact (measurable_pi_apply (⟨j, mem_complFinset.mpr hj⟩ : complFinset S)).comp measurable_snd

/-- Canonical measurable equivalence decomposing `∀ j, X j` into `S` and `complFinset S`. -/
noncomputable def mergeSubMeasurableEquiv [∀ j, MeasurableSpace (X j)] (S : Finset ι) :
    ((∀ j : S, X j) × (∀ j : complFinset S, X j)) ≃ᵐ (∀ j, X j) where
  toFun p := mergeSub p.1 p.2
  invFun x := (restrictSub S x, restrictSub (complFinset S) x)
  left_inv p := Prod.ext (restrictSub_mergeSub p.1 p.2) (restrictSub_complFinset_mergeSub p.1 p.2)
  right_inv x := mergeSub_restrictSub_self S x
  measurable_toFun := measurable_mergeSub S
  measurable_invFun := (measurable_restrictSub S).prodMk (measurable_restrictSub (complFinset S))

/-- Restriction $\mathbf{x}_{\mathcal{N}_i^\kappa}$ of `x` to `hopNeighborhood G i κ`. -/
noncomputable def restrictHop (G : SimpleGraph ι) (i : ι) (κ : ℕ) (x : ∀ j, X j) :
    ∀ j : hopNeighborhood G i κ, X j := restrictSub (hopNeighborhood G i κ) x
theorem restrictHop_def (G : SimpleGraph ι) (i : ι) (κ : ℕ) (x : ∀ j, X j) :
    restrictHop G i κ x = restrictSub (hopNeighborhood G i κ) x := by rfl
@[simp, grind =] theorem restrictHop_apply (G : SimpleGraph ι) (i : ι) (κ : ℕ) (x : ∀ j, X j)
    (j : hopNeighborhood G i κ) : restrictHop G i κ x j = x j.1 := by rfl
@[simp, grind =] theorem restrictSub₂_restrictHop {G : SimpleGraph ι} {i j : ι} {κ₁ κ₂ : ℕ}
    (h : hopNeighborhood G i κ₁ ⊆ hopNeighborhood G j κ₂) (x : ∀ m, X m) :
    restrictSub₂ h (restrictHop G j κ₂ x) = restrictHop G i κ₁ x := by rfl
theorem measurable_restrictHop [∀ j, MeasurableSpace (X j)] (G : SimpleGraph ι) (i : ι) (κ : ℕ) :
    Measurable (restrictHop (X := X) G i κ) := measurable_restrictSub _

/-- Restriction $\mathbf{x}_{\mathcal{N}_{-i}^\kappa}$ of `x` to `hopComplement G i κ`. -/
noncomputable def restrictHopComplement (G : SimpleGraph ι) (i : ι) (κ : ℕ) (x : ∀ j, X j) :
    ∀ j : hopComplement G i κ, X j := restrictSub (hopComplement G i κ) x
theorem restrictHopComplement_def (G : SimpleGraph ι) (i : ι) (κ : ℕ) (x : ∀ j, X j) :
    restrictHopComplement G i κ x = restrictSub (hopComplement G i κ) x := by rfl
@[simp, grind =] theorem restrictHopComplement_apply (G : SimpleGraph ι) (i : ι) (κ : ℕ)
    (x : ∀ j, X j) (j : hopComplement G i κ) : restrictHopComplement G i κ x j = x j.1 := by rfl
theorem measurable_restrictHopComplement [∀ j, MeasurableSpace (X j)] (G : SimpleGraph ι) (i : ι)
    (κ : ℕ) : Measurable (restrictHopComplement (X := X) G i κ) := measurable_restrictSub _

/-- Patching $(\mathbf{x}_{\mathcal{N}_i^\kappa}, \mathbf{x}_{\mathcal{N}_{-i}^\kappa})$ of local
$\kappa$-hop coordinates `xLoc` and remote coordinates `xRem` into a global profile `∀ j, X j`. -/
noncomputable def mergeHop (G : SimpleGraph ι) (i : ι) (κ : ℕ)
    (xLoc : ∀ j : hopNeighborhood G i κ, X j)
    (xRem : ∀ j : hopComplement G i κ, X j) : ∀ j, X j := mergeSub xLoc xRem
theorem mergeHop_def (G : SimpleGraph ι) (i : ι) (κ : ℕ)
    (xLoc : ∀ j : hopNeighborhood G i κ, X j) (xRem : ∀ j : hopComplement G i κ, X j) :
    mergeHop G i κ xLoc xRem = mergeSub xLoc xRem := by rfl
@[simp, grind =] theorem mergeHop_apply_of_mem (G : SimpleGraph ι) (i : ι) (κ : ℕ)
    (xLoc : ∀ j : hopNeighborhood G i κ, X j) (xRem : ∀ j : hopComplement G i κ, X j)
    {j : ι} (hj : j ∈ hopNeighborhood G i κ) :
    mergeHop G i κ xLoc xRem j = xLoc ⟨j, hj⟩ := mergeSub_apply_of_mem xLoc xRem hj
@[simp, grind =] theorem mergeHop_apply_of_mem_complement (G : SimpleGraph ι) (i : ι) (κ : ℕ)
    (xLoc : ∀ j : hopNeighborhood G i κ, X j) (xRem : ∀ j : hopComplement G i κ, X j)
    {j : ι} (hj : j ∈ hopComplement G i κ) :
    mergeHop G i κ xLoc xRem j = xRem ⟨j, hj⟩ :=
  mergeSub_apply_of_notMem xLoc xRem (mem_hopComplement_iff_notMem.mp hj)
@[simp, grind =] theorem restrict_hopNeighborhood_mergeHop (G : SimpleGraph ι) (i : ι) (κ : ℕ)
    (xLoc : ∀ j : hopNeighborhood G i κ, X j) (xRem : ∀ j : hopComplement G i κ, X j) :
    restrictHop G i κ (mergeHop G i κ xLoc xRem) = xLoc := restrictSub_mergeSub xLoc xRem
@[simp, grind =] theorem restrict_hopComplement_mergeHop (G : SimpleGraph ι) (i : ι) (κ : ℕ)
    (xLoc : ∀ j : hopNeighborhood G i κ, X j) (xRem : ∀ j : hopComplement G i κ, X j) :
    restrictHopComplement G i κ (mergeHop G i κ xLoc xRem) = xRem :=
  restrictSub_complFinset_mergeSub xLoc xRem
@[simp, grind =] theorem mergeHop_restrict_self (G : SimpleGraph ι) (i : ι) (κ : ℕ)
    (x : ∀ j, X j) : mergeHop G i κ (restrictHop G i κ x) (restrictHopComplement G i κ x) = x :=
  mergeSub_restrictSub_self _ x
theorem measurable_mergeHop [∀ j, MeasurableSpace (X j)] (G : SimpleGraph ι) (i : ι) (κ : ℕ) :
    Measurable (fun p : (∀ j : hopNeighborhood G i κ, X j) × (∀ j : hopComplement G i κ, X j) ↦
      mergeHop G i κ p.1 p.2) := measurable_mergeSub _

/-- Canonical measurable equivalence decomposing `∀ j, X j` into $\kappa$-hop local and
complementary coordinates around agent `i`. -/
noncomputable def mergeHopMeasurableEquiv [∀ j, MeasurableSpace (X j)] (G : SimpleGraph ι) (i : ι)
    (κ : ℕ) :
    ((∀ j : hopNeighborhood G i κ, X j) × (∀ j : hopComplement G i κ, X j)) ≃ᵐ (∀ j, X j) :=
  mergeSubMeasurableEquiv (hopNeighborhood G i κ)

/-- When `j ∈ hopComplement G i κ`, updating `i` leaves `j`'s $\kappa$-hop subvector unchanged. -/
theorem restrictHop_updateCoord_of_mem_hopComplement {G : SimpleGraph ι} {i j : ι} {κ : ℕ}
    (hj : j ∈ hopComplement G i κ) (x : ∀ m, X m) (xi : X i) :
    restrictHop G j κ (updateCoord x i xi) = restrictHop G j κ x :=
  restrictSub_updateCoord_of_notMem x
    (mem_hopComplement_iff_notMem.mp (mem_hopComplement_symm.mp hj)) xi

/-- Decomposition of `updateCoord x i xi` around any remote agent `j ∈ hopComplement G i κ`. -/
theorem updateCoord_eq_mergeHop_of_mem_hopComplement {G : SimpleGraph ι} {i j : ι} {κ : ℕ}
    (hj : j ∈ hopComplement G i κ) (x : ∀ m, X m) (xi : X i) :
    updateCoord x i xi =
      mergeHop G j κ (restrictHop G j κ x) (restrictHopComplement G j κ (updateCoord x i xi)) := by
  rw [← restrictHop_updateCoord_of_mem_hopComplement hj x xi, mergeHop_restrict_self]

end FintypePatching

end SubvectorPatching

/-! ### 2. Finite Product Markov Kernels and Networked MDPs -/

section ProductKernel

variable {ι : Type*} [Fintype ι] {α : Type*} [MeasurableSpace α]
  {X : ι → Type*} [∀ i, MeasurableSpace (X i)]

/-- Pushing a finite product of probability measures forward along `restrictSub S` yields the
product measure over `S`. -/
theorem measure_pi_map_restrictSub (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (S : Finset ι) : (Measure.pi μ).map (restrictSub S) = Measure.pi (fun j : S ↦ μ j.1) := by
  symm; refine Measure.pi_eq fun E hE ↦ ?_
  classical
  rw [Measure.map_apply (measurable_restrictSub S) (MeasurableSet.univ_pi hE)]
  have hpre : restrictSub S ⁻¹' Set.univ.pi E =
      Set.univ.pi (fun i ↦ if hi : i ∈ S then E ⟨i, hi⟩ else Set.univ) := by
    ext x; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, restrictSub_apply]
    refine ⟨fun hx i ↦ ?_, fun hx ⟨i, hi⟩ ↦ by simpa [hi] using hx i⟩
    split_ifs with hi <;> [exact hx ⟨i, hi⟩; trivial]
  rw [hpre, Measure.pi_pi, ← Finset.prod_subset (Finset.subset_univ S)]
  · rw [← Finset.prod_coe_sort S]
    exact Finset.prod_congr rfl fun ⟨i, hi⟩ _ ↦ by simp [hi]
  · intro i _ hi; simp [hi]

/-- Finite product $\bigotimes_{i \in \iota} k_i$ of Markov kernels `k : ∀ i, Kernel α (X i)`. -/
noncomputable def piKernel (k : ∀ i, Kernel α (X i)) [∀ i, IsMarkovKernel (k i)] :
    Kernel α (∀ i, X i) where
  toFun a := Measure.pi (fun i ↦ k i a)
  measurable' := by
    refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
      generateFrom_pi.symm isPiSystem_pi ?_
    rintro _ ⟨E, hE, rfl⟩; rw [Set.mem_univ_pi] at hE; simp_rw [Measure.pi_pi]
    exact Finset.measurable_prod Finset.univ fun i _ ↦ (k i).measurable_coe (hE i)

@[simp, grind =] theorem piKernel_apply (k : ∀ i, Kernel α (X i)) [∀ i, IsMarkovKernel (k i)]
    (a : α) : piKernel k a = Measure.pi (fun i ↦ k i a) := by rfl

/-- The finite product `piKernel k` of Markov kernels is a Markov kernel. -/
instance instIsMarkovKernelPiKernel (k : ∀ i, Kernel α (X i)) [∀ i, IsMarkovKernel (k i)] :
    IsMarkovKernel (piKernel k) := ⟨fun a ↦ by rw [piKernel_apply]; infer_instance⟩

theorem piKernel_apply_pi (k : ∀ i, Kernel α (X i)) [∀ i, IsMarkovKernel (k i)]
    (a : α) (E : ∀ i, Set (X i)) : piKernel k a (Set.univ.pi E) = ∏ i, k i a (E i) := by
  rw [piKernel_apply, Measure.pi_pi]

theorem piKernel_map_restrictSub (k : ∀ i, Kernel α (X i)) [∀ i, IsMarkovKernel (k i)]
    (S : Finset ι) : (piKernel k).map (restrictSub S) = piKernel (fun j : S ↦ k j.1) := by
  ext a
  rw [Kernel.map_apply _ (measurable_restrictSub S), piKernel_apply, piKernel_apply,
    measure_pi_map_restrictSub]

end ProductKernel

private lemma lintegral_fintype_prod_eq_prod.{u, v} {J : Type u} [Fintype J]
    {Y : J → Type v} [∀ j, MeasurableSpace (Y j)] (μ : ∀ j, Measure (Y j))
    [∀ j, SigmaFinite (μ j)] {f : ∀ j, Y j → ℝ≥0∞} (hf : ∀ j, Measurable (f j)) :
    ∫⁻ x : (∀ j, Y j), (∏ j, f j (x j)) ∂Measure.pi μ = ∏ j, ∫⁻ x, f j x ∂μ j := by
  have hgen : ∀ {Y : J → Type v} [∀ j, MeasurableSpace (Y j)] (μ : ∀ j, Measure (Y j))
      [∀ j, SigmaFinite (μ j)] {f : ∀ j, Y j → ℝ≥0∞}, (∀ j, Measurable (f j)) →
      ∫⁻ x : (∀ j, Y j), (∏ j, f j (x j)) ∂Measure.pi μ = ∏ j, ∫⁻ x, f j x ∂μ j := by
    refine @Fintype.induction_empty_option.{u}
      (fun α _ ↦ ∀ {Y : α → Type v} [∀ j, MeasurableSpace (Y j)] (μ : ∀ j, Measure (Y j))
        [∀ j, SigmaFinite (μ j)] {f : ∀ j, Y j → ℝ≥0∞}, (∀ j, Measurable (f j)) →
        ∫⁻ x : (∀ j, Y j), (∏ j, f j (x j)) ∂Measure.pi μ = ∏ j, ∫⁻ x, f j x ∂μ j)
      ?_ ?_ ?_ J ‹_›
    · intro J₁ J₂ _ e ih Y _ μ _ f hf
      let _ : Fintype J₁ := Fintype.ofEquiv J₂ e.symm
      have hmp := measurePreserving_piCongrLeft μ e
      have hg : Measurable (fun x : (∀ i, Y i) ↦ ∏ i, f i (x i)) :=
        Finset.measurable_prod Finset.univ fun i _ ↦ (hf i).comp (measurable_pi_apply i)
      rw [← hmp.lintegral_comp hg]
      have hcomp : ∀ y : (∀ k : J₁, Y (e k)),
          (∏ i : J₂, f i (MeasurableEquiv.piCongrLeft Y e y i)) = ∏ k : J₁, f (e k) (y k) := by
        intro y; rw [← e.prod_comp]
        exact Finset.prod_congr rfl fun k _ ↦ by
          simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
      simp_rw [hcomp]; rw [ih (fun k ↦ μ (e k)) (fun k ↦ hf (e k)), ← e.prod_comp]
    · intro Y _ μ _ f _; simp
    · intro J' _ ih Y _ μ _ f hf
      rw [← Measure.pi_map_piOptionEquivProd μ]
      have hg : Measurable (fun x : (∀ o : Option J', Y o) ↦ ∏ o, f o (x o)) :=
        Finset.measurable_prod Finset.univ fun o _ ↦ (hf o).comp (measurable_pi_apply o)
      rw [lintegral_map hg (MeasurableEquiv.piOptionEquivProd Y).symm.measurable]
      have hcomp : ∀ p : (∀ j : J', Y (some j)) × Y none,
          (∏ o : Option J', f o ((MeasurableEquiv.piOptionEquivProd Y).symm p o)) =
            (∏ j : J', f (some j) (p.1 j)) * f none p.2 := fun p ↦ by
        rw [Fintype.prod_option, mul_comm]; rfl
      simp_rw [hcomp]
      let fsome : (∀ j : J', Y (some j)) → ℝ≥0∞ := fun y ↦ ∏ j, f (some j) (y j)
      have hfsome : Measurable fsome :=
        Finset.measurable_prod Finset.univ fun j _ ↦ (hf (some j)).comp (measurable_pi_apply j)
      change ∫⁻ a, fsome a.1 * f none a.2 ∂(Measure.pi fun i ↦ μ (some i)).prod (μ none) = _
      rw [lintegral_prod_mul hfsome.aemeasurable (hf none).aemeasurable,
        ih (fun j ↦ μ (some j)) (fun j ↦ hf (some j)), Fintype.prod_option, mul_comm]
  exact hgen μ hf

section PolicyDefinitions

/-- Decentralized stochastic policy profile $\pi = (\pi_1, \dots, \pi_N)$ in which each agent $i$
selects $\mathbf{a}_i \sim \pi_i(\cdot \mid \mathbf{o}_i)$ based solely on its local observation. -/
structure LocalizedPolicy (ι : Type*) (O A : ι → Type*)
    [∀ i, MeasurableSpace (O i)] [∀ i, MeasurableSpace (A i)] where
  /-- Individual Markov policy kernel $\pi_i : \mathcal{O}_i \rightsquigarrow \mathcal{A}_i$. -/
  kernel : ∀ i, Kernel (O i) (A i)
  /-- Each agent's local policy kernel is a Markov kernel. -/
  isMarkov_kernel : ∀ i, IsMarkovKernel (kernel i)

variable {ι : Type*} {O A : ι → Type*}
  [∀ i, MeasurableSpace (O i)] [∀ i, MeasurableSpace (A i)]

/-- Automatic `IsMarkovKernel` synthesis for `π.kernel i`. -/
instance instIsMarkovKernelPolicy (π : LocalizedPolicy ι O A) (i : ι) :
    IsMarkovKernel (π.kernel i) := π.isMarkov_kernel i

/-- Construction of a `LocalizedPolicy` from conditional probability densities `p i` wrt `ν i`. -/
noncomputable def LocalizedPolicy.ofDensity (ν : ∀ i, Measure (A i)) [∀ i, SFinite (ν i)]
    (p : ∀ i, O i → A i → ℝ≥0∞) (hp_meas : ∀ i, Measurable (Function.uncurry (p i)))
    (hp_prob : ∀ i o, ∫⁻ a, p i o a ∂ν i = 1) : LocalizedPolicy ι O A where
  kernel i := Kernel.withDensity (Kernel.const (O i) (ν i)) (p i)
  isMarkov_kernel i := ⟨fun o ↦ ⟨by
    rw [Kernel.withDensity_apply' _ (hp_meas i), Kernel.const_apply,
      MeasureTheory.setLIntegral_univ, hp_prob i o]⟩⟩
@[simp] theorem LocalizedPolicy.ofDensity_kernel_apply (ν : ∀ i, Measure (A i))
    [∀ i, SFinite (ν i)] (p : ∀ i, O i → A i → ℝ≥0∞)
    (hp_meas : ∀ i, Measurable (Function.uncurry (p i)))
    (hp_prob : ∀ i o, ∫⁻ a, p i o a ∂ν i = 1) (i : ι) (o : O i) :
    (LocalizedPolicy.ofDensity ν p hp_meas hp_prob).kernel i o = (ν i).withDensity (p i o) := by
  exact Kernel.withDensity_apply _ (hp_meas i) o

/-- Construction of a `LocalizedPolicy` from real-valued conditional probability densities. -/
noncomputable def LocalizedPolicy.ofRealDensity (ν : ∀ i, Measure (A i)) [∀ i, SFinite (ν i)]
    (p : ∀ i, O i → A i → ℝ) (hp_meas : ∀ i, Measurable (Function.uncurry (p i)))
    (hp_prob : ∀ i o, ∫⁻ a, ENNReal.ofReal (p i o a) ∂ν i = 1) : LocalizedPolicy ι O A :=
  LocalizedPolicy.ofDensity ν (fun i o a ↦ ENNReal.ofReal (p i o a))
    (fun i ↦ ENNReal.measurable_ofReal.comp (hp_meas i)) hp_prob

end PolicyDefinitions

section NetworkedMDPModel

/-- A networked partially observed Markov decision process over a finite agent set `ι`, local state
spaces `S i`, local observation spaces `O i`, and local action spaces `A i`. -/
structure NetworkedMDP (ι : Type*) [Fintype ι] (S O A : ι → Type*)
    [∀ i, MeasurableSpace (S i)] [∀ i, MeasurableSpace (O i)] [∀ i, MeasurableSpace (A i)] where
  /-- Underlying undirected interaction graph $\mathcal{G} = (\mathcal{N}, \mathcal{E})$. -/
  graph : SimpleGraph ι
  /-- Local observation map $\mathbf{o}_i = \mathrm{obs}_i(\mathbf{s}_i)$ of agent $i$. -/
  obs : ∀ i, S i → O i
  /-- Measurability of each agent's local observation map. -/
  measurable_obs : ∀ i, Measurable (obs i)
  /-- Local next-state Markov kernel $P_i(\cdot \mid \mathbf{s}_{\mathcal{N}_i}, \mathbf{a}_i)$
  depending only on 1-hop neighbor states and agent $i$'s own action. -/
  localTrans : ∀ i, Kernel ((∀ j : hopNeighborhood graph i 1, S j) × A i) (S i)
  /-- Each local state transition kernel is a Markov kernel. -/
  isMarkov_localTrans : ∀ i, IsMarkovKernel (localTrans i)
  /-- Individual stage reward function $r_i : \mathcal{O}_i \times \mathcal{A}_i \to \mathbb{R}$. -/
  stageReward : ∀ i, O i → A i → ℝ
  /-- Joint measurability of each agent's individual stage reward function. -/
  measurable_stageReward : ∀ i, Measurable (Function.uncurry (stageReward i))
  /-- Infinite-horizon discount factor $\gamma \in [0, 1)$. -/
  discount : ℝ
  /-- Nonnegativity $0 \le \gamma$ of the discount factor. -/
  discount_nonneg : 0 ≤ discount
  /-- Strict contraction bound $\gamma < 1$ of the discount factor. -/
  discount_lt_one : discount < 1

variable {ι : Type*} [Fintype ι] {S O A : ι → Type*}
  [∀ i, MeasurableSpace (S i)] [∀ i, MeasurableSpace (O i)] [∀ i, MeasurableSpace (A i)]

/-- Automatic `IsMarkovKernel` synthesis for `M.localTrans i`. -/
instance instIsMarkovKernelLocalTrans (M : NetworkedMDP ι S O A) (i : ι) :
    IsMarkovKernel (M.localTrans i) := M.isMarkov_localTrans i
theorem NetworkedMDP.one_sub_discount_pos (M : NetworkedMDP ι S O A) : 0 < 1 - M.discount :=
  sub_pos.mpr M.discount_lt_one

/-- Global observation profile $\mathbf{o}_i = \mathrm{obs}_i(\mathbf{s}_i)$ of state `s`. -/
def NetworkedMDP.jointObs (M : NetworkedMDP ι S O A) (s : ∀ i, S i) : ∀ i, O i :=
  fun i ↦ M.obs i (s i)
theorem NetworkedMDP.jointObs_def (M : NetworkedMDP ι S O A) (s : ∀ i, S i) :
    M.jointObs s = fun i ↦ M.obs i (s i) := by rfl
@[simp, grind =] theorem NetworkedMDP.jointObs_apply (M : NetworkedMDP ι S O A) (s : ∀ i, S i)
    (i : ι) : M.jointObs s i = M.obs i (s i) := by rfl
theorem NetworkedMDP.measurable_jointObs (M : NetworkedMDP ι S O A) : Measurable M.jointObs := by
  rw [measurable_pi_iff]; intro i; exact (M.measurable_obs i).comp (measurable_pi_apply i)

private noncomputable def localTransStep (M : NetworkedMDP ι S O A) (i : ι) :
    Kernel ((∀ j, S j) × (∀ j, A j)) (S i) :=
  (M.localTrans i).comap (fun p ↦ (restrictHop M.graph i 1 p.1, p.2 i))
    (((measurable_restrictHop M.graph i 1).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd))
private instance (M : NetworkedMDP ι S O A) (i : ι) : IsMarkovKernel (localTransStep M i) :=
  inferInstanceAs (IsMarkovKernel (Kernel.comap _ _ _))

/-- Global next-state distribution $\bigotimes_{i=1}^N P_i(\cdot \mid \mathbf{s}_{\mathcal{N}_i},
\mathbf{a}_i)$ given current global state `s` and global action `a`. -/
noncomputable def NetworkedMDP.globalNextStateMeasure (M : NetworkedMDP ι S O A)
    (s : ∀ i, S i) (a : ∀ i, A i) : Measure (∀ i, S i) :=
  Measure.pi (fun i ↦ M.localTrans i (restrictHop M.graph i 1 s, a i))
theorem NetworkedMDP.globalNextStateMeasure_def (M : NetworkedMDP ι S O A)
    (s : ∀ i, S i) (a : ∀ i, A i) : M.globalNextStateMeasure s a =
      Measure.pi (fun i ↦ M.localTrans i (restrictHop M.graph i 1 s, a i)) := by rfl
/-- Every global next-state distribution `M.globalNextStateMeasure s a` is a probability measure. -/
instance instIsProbabilityMeasureGlobalNextState (M : NetworkedMDP ι S O A)
    (s : ∀ i, S i) (a : ∀ i, A i) : IsProbabilityMeasure (M.globalNextStateMeasure s a) := by
  rw [NetworkedMDP.globalNextStateMeasure_def]; infer_instance
/-- Factorized global transition law on product events $\prod_{i=1}^N E_i$. -/
theorem NetworkedMDP.globalNextStateMeasure_pi (M : NetworkedMDP ι S O A)
    (s : ∀ i, S i) (a : ∀ i, A i) (E : ∀ i, Set (S i)) :
    M.globalNextStateMeasure s a (Set.univ.pi E) =
      ∏ i, M.localTrans i (restrictHop M.graph i 1 s, a i) (E i) := by
  rw [NetworkedMDP.globalNextStateMeasure_def, Measure.pi_pi]

/-- Global Markov transition kernel `(s, a) ↦ M.globalNextStateMeasure s a`. -/
noncomputable def NetworkedMDP.globalTransKernel (M : NetworkedMDP ι S O A) :
    Kernel ((∀ i, S i) × (∀ i, A i)) (∀ i, S i) := piKernel (fun i ↦ localTransStep M i)
/-- The global transition kernel `M.globalTransKernel` is a Markov kernel. -/
instance instIsMarkovKernelGlobalTrans (M : NetworkedMDP ι S O A) :
    IsMarkovKernel M.globalTransKernel := inferInstanceAs (IsMarkovKernel (piKernel _))
@[simp, grind =] theorem NetworkedMDP.globalTransKernel_apply (M : NetworkedMDP ι S O A)
    (p : (∀ i, S i) × (∀ i, A i)) : M.globalTransKernel p = M.globalNextStateMeasure p.1 p.2 := by
  rfl
/-- Kernel form of the factorized global state-transition identity on product rectangles. -/
theorem NetworkedMDP.globalTransKernel_apply_pi (M : NetworkedMDP ι S O A)
    (s : ∀ i, S i) (a : ∀ i, A i) (E : ∀ i, Set (S i)) :
    M.globalTransKernel (s, a) (Set.univ.pi E) =
      ∏ i, M.localTrans i (restrictHop M.graph i 1 s, a i) (E i) :=
  M.globalNextStateMeasure_pi s a E

/-- Joint decentralized policy kernel `o ↦ ⨂ i, π.kernel i (o i)`. -/
noncomputable def LocalizedPolicy.jointActionKernel (π : LocalizedPolicy ι O A) :
    Kernel (∀ i, O i) (∀ i, A i) :=
  piKernel (fun i ↦ (π.kernel i).comap (fun o : ∀ j, O j ↦ o i) (measurable_pi_apply i))
/-- The joint policy kernel `π.jointActionKernel` is a Markov kernel. -/
instance instIsMarkovKernelJointAction (π : LocalizedPolicy ι O A) :
    IsMarkovKernel π.jointActionKernel := inferInstanceAs (IsMarkovKernel (piKernel _))
@[simp, grind =] theorem LocalizedPolicy.jointActionKernel_apply (π : LocalizedPolicy ι O A)
    (o : ∀ i, O i) : π.jointActionKernel o = Measure.pi (fun i ↦ π.kernel i (o i)) := by rfl
theorem LocalizedPolicy.jointActionKernel_apply_pi (π : LocalizedPolicy ι O A)
    (o : ∀ i, O i) (F : ∀ i, Set (A i)) :
    π.jointActionKernel o (Set.univ.pi F) = ∏ i, π.kernel i (o i) (F i) := by
  rw [π.jointActionKernel_apply, Measure.pi_pi]

/-- State-to-action Markov kernel composing `M.jointObs` with `π.jointActionKernel`. -/
noncomputable def NetworkedMDP.stateActionKernel (M : NetworkedMDP ι S O A)
    (π : LocalizedPolicy ι O A) : Kernel (∀ i, S i) (∀ i, A i) :=
  π.jointActionKernel.comap M.jointObs M.measurable_jointObs
/-- Automatic `IsMarkovKernel` instance for `M.stateActionKernel π`. -/
instance instIsMarkovKernelStateAction (M : NetworkedMDP ι S O A) (π : LocalizedPolicy ι O A) :
    IsMarkovKernel (M.stateActionKernel π) := inferInstanceAs (IsMarkovKernel (Kernel.comap _ _ _))
@[simp, grind =] theorem NetworkedMDP.stateActionKernel_apply (M : NetworkedMDP ι S O A)
    (π : LocalizedPolicy ι O A) (s : ∀ i, S i) :
    M.stateActionKernel π s = Measure.pi (fun i ↦ π.kernel i (M.obs i (s i))) := by rfl

/-- One-step coupled state-action Markov kernel advancing $(\mathbf{s}_t, \mathbf{a}_t)$ to
$(\mathbf{s}_{t+1}, \mathbf{a}_{t+1})$ via environment transition and decentralized policy. -/
noncomputable def NetworkedMDP.stepKernel (M : NetworkedMDP ι S O A)
    (π : LocalizedPolicy ι O A) :
    Kernel ((∀ i, S i) × (∀ i, A i)) ((∀ i, S i) × (∀ i, A i)) :=
  M.globalTransKernel ⊗ₖ Kernel.prodMkLeft _ (M.stateActionKernel π)
/-- The one-step state-action kernel `M.stepKernel π` is a Markov kernel. -/
instance instIsMarkovKernelStep (M : NetworkedMDP ι S O A) (π : LocalizedPolicy ι O A) :
    IsMarkovKernel (M.stepKernel π) := inferInstanceAs (IsMarkovKernel (_ ⊗ₖ _))
theorem NetworkedMDP.stepKernel_apply (M : NetworkedMDP ι S O A) (π : LocalizedPolicy ι O A)
    (p : (∀ i, S i) × (∀ i, A i)) :
    M.stepKernel π p = M.globalNextStateMeasure p.1 p.2 ⊗ₘ M.stateActionKernel π := by
  rw [NetworkedMDP.stepKernel, Kernel.compProd_apply_eq_compProd_sectR, M.globalTransKernel_apply]
  rfl

/-- Per-agent local state-action transition kernel generating $(s_{i,t+1}, a_{i,t+1})$. -/
noncomputable def NetworkedMDP.localStepKernel (M : NetworkedMDP ι S O A)
    (π : LocalizedPolicy ι O A) (i : ι) :
    Kernel ((∀ j : hopNeighborhood M.graph i 1, S j) × A i) (S i × A i) :=
  M.localTrans i ⊗ₖ Kernel.prodMkLeft _ ((π.kernel i).comap (M.obs i) (M.measurable_obs i))
/-- Automatic `IsMarkovKernel` instance for `M.localStepKernel π i`. -/
instance instIsMarkovKernelLocalStep (M : NetworkedMDP ι S O A) (π : LocalizedPolicy ι O A)
    (i : ι) : IsMarkovKernel (M.localStepKernel π i) := inferInstanceAs (IsMarkovKernel (_ ⊗ₖ _))

/-- Splitting map `(∀ j, SJ j × AJ j) → (∀ j, SJ j) × (∀ j, AJ j)`. -/
def splitStateAction {J : Type*} {SJ AJ : J → Type*} (w : ∀ j, SJ j × AJ j) :
    (∀ j, SJ j) × (∀ j, AJ j) := (fun j ↦ (w j).1, fun j ↦ (w j).2)
theorem measurable_splitStateAction {J : Type*} {SJ AJ : J → Type*}
    [∀ j, MeasurableSpace (SJ j)] [∀ j, MeasurableSpace (AJ j)] :
    Measurable (splitStateAction (SJ := SJ) (AJ := AJ)) := by
  refine Measurable.prodMk ?_ ?_ <;> rw [measurable_pi_iff] <;> intro j
  · exact measurable_fst.comp (measurable_pi_apply j)
  · exact measurable_snd.comp (measurable_pi_apply j)

/-- Per-agent product factorization of `M.stepKernel π` across agents $i \in \iota$. -/
theorem NetworkedMDP.stepKernel_eq_map_pi (M : NetworkedMDP ι S O A)
    (π : LocalizedPolicy ι O A) (s : ∀ i, S i) (a : ∀ i, A i) :
    M.stepKernel π (s, a) =
      (Measure.pi (fun i ↦ M.localStepKernel π i (restrictHop M.graph i 1 s, a i))).map
        splitStateAction := by
  let μS : ∀ i, Measure (S i) := fun i ↦ M.localTrans i (restrictHop M.graph i 1 s, a i)
  let νSA : ∀ i, Measure (S i × A i) :=
    fun i ↦ M.localStepKernel π i (restrictHop M.graph i 1 s, a i)
  refine ext_of_generate_finite _
    (generateFrom_eq_prod generateFrom_pi generateFrom_pi
      (IsCountablySpanning.pi fun _ ↦ isCountablySpanning_measurableSet)
      (IsCountablySpanning.pi fun _ ↦ isCountablySpanning_measurableSet)).symm
    (isPiSystem_pi.prod isPiSystem_pi) ?_
    (by rw [measure_univ, Measure.map_apply measurable_splitStateAction MeasurableSet.univ,
      Set.preimage_univ, measure_univ])
  rintro _ ⟨_, ⟨E, hE, rfl⟩, _, ⟨F, hF, rfl⟩, rfl⟩
  rw [Set.mem_univ_pi] at hE hF
  rw [M.stepKernel_apply, Measure.compProd_apply_prod (MeasurableSet.univ_pi hE)
    (MeasurableSet.univ_pi hF), Measure.map_apply measurable_splitStateAction
    ((MeasurableSet.univ_pi hE).prod (MeasurableSet.univ_pi hF))]
  have hpre : splitStateAction ⁻¹' (Set.univ.pi E ×ˢ Set.univ.pi F) =
      Set.univ.pi (fun i ↦ E i ×ˢ F i) := by ext w; simp [splitStateAction, Set.mem_pi, forall_and]
  rw [hpre, Measure.pi_pi]; simp_rw [M.stateActionKernel_apply, Measure.pi_pi]
  rw [← lintegral_indicator (MeasurableSet.univ_pi hE)]
  have hind : (Set.univ.pi E).indicator (fun s' : ∀ i, S i ↦ ∏ i, π.kernel i (M.obs i (s' i)) (F i))
      = fun s' ↦ ∏ i, (E i).indicator (fun si ↦ π.kernel i (M.obs i si) (F i)) (s' i) := by
    ext s'; by_cases hs' : s' ∈ Set.univ.pi E
    · simp [hs', fun i ↦ hs' i (Set.mem_univ i)]
    · have hs'' := hs'
      rw [Set.mem_univ_pi, not_forall] at hs''; obtain ⟨i₀, hi₀⟩ := hs''
      rw [Set.indicator_of_notMem hs']
      exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (Set.indicator_of_notMem hi₀ _)).symm
  rw [hind, NetworkedMDP.globalNextStateMeasure_def, lintegral_fintype_prod_eq_prod]
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [lintegral_indicator (hE i)]
    change ∫⁻ si in E i, π.kernel i (M.obs i si) (F i) ∂μS i = νSA i (E i ×ˢ F i)
    simp only [νSA, NetworkedMDP.localStepKernel]
    rw [Kernel.compProd_apply_prod (hE i) (hF i)]; rfl
  · exact fun i ↦ (((π.kernel i).measurable_coe (hF i)).comp (M.measurable_obs i)).indicator (hE i)

/-- Marginal of `M.stepKernel π` on any subset `L : Finset ι` of agents. -/
theorem NetworkedMDP.stepKernel_map_restrictSub (M : NetworkedMDP ι S O A)
    (π : LocalizedPolicy ι O A) (L : Finset ι) (s : ∀ i, S i) (a : ∀ i, A i) :
    (M.stepKernel π (s, a)).map (Prod.map (restrictSub L) (restrictSub L)) =
      (Measure.pi (fun j : L ↦ M.localStepKernel π j.1 (restrictHop M.graph j.1 1 s, a j.1))).map
        splitStateAction := by
  have hcomp : (Prod.map (restrictSub (X := S) L) (restrictSub (X := A) L)) ∘ splitStateAction =
      splitStateAction ∘ restrictSub (X := fun i ↦ S i × A i) L := rfl
  rw [M.stepKernel_eq_map_pi π s a,
    Measure.map_map ((measurable_restrictSub L).prodMap (measurable_restrictSub L))
      measurable_splitStateAction, hcomp,
    ← Measure.map_map measurable_splitStateAction (measurable_restrictSub L),
    measure_pi_map_restrictSub]

/-- One-step hop-neighborhood marginal locality: agreement on $\mathcal{N}_i^{r + 1}$ implies
equality of one-step next state-action laws on $\mathcal{N}_i^r$. -/
theorem NetworkedMDP.stepKernel_map_restrictHop_eq_of_eq (M : NetworkedMDP ι S O A)
    (π : LocalizedPolicy ι O A) (i : ι) (r : ℕ) {s s' : ∀ m, S m} {a a' : ∀ m, A m}
    (hs : restrictHop M.graph i (r + 1) s = restrictHop M.graph i (r + 1) s')
    (ha : restrictHop M.graph i (r + 1) a = restrictHop M.graph i (r + 1) a') :
    (M.stepKernel π (s, a)).map (Prod.map (restrictHop M.graph i r) (restrictHop M.graph i r)) =
      (M.stepKernel π (s', a')).map
        (Prod.map (restrictHop M.graph i r) (restrictHop M.graph i r)) := by
  unfold restrictHop
  rw [M.stepKernel_map_restrictSub, M.stepKernel_map_restrictSub]
  congr 2; ext ⟨j, hj⟩ : 1
  have hj_sub := hopNeighborhood_one_subset_succ hj
  have hs_j : restrictHop M.graph j 1 s = restrictHop M.graph j 1 s' := by
    rw [← restrictSub₂_restrictHop hj_sub s, ← restrictSub₂_restrictHop hj_sub s', hs]
  have ha_j : a j = a' j := congrFun ha ⟨j, hopNeighborhood_subset_succ M.graph i r hj⟩
  rw [hs_j, ha_j]

/-! ### 3. Infinite-Horizon Trajectory Laws and Discounted Return Objective -/

/-- Path-law Markov kernel mapping $(\mathbf{s}_0, \mathbf{a}_0)$ to the infinite trajectory law. -/
noncomputable def NetworkedMDP.trajKernel (M : NetworkedMDP ι S O A)
    (π : LocalizedPolicy ι O A) :
    Kernel ((∀ i, S i) × (∀ i, A i)) (ℕ → (∀ i, S i) × (∀ i, A i)) :=
  (M.stepKernel π).markovChainKernel
/-- The trajectory kernel `M.trajKernel π` is a Markov kernel. -/
instance instIsMarkovKernelTraj (M : NetworkedMDP ι S O A) (π : LocalizedPolicy ι O A) :
    IsMarkovKernel (M.trajKernel π) := inferInstanceAs (IsMarkovKernel (Kernel.markovChainKernel _))

/-- Trajectory probability measure starting from a fixed initial state-action pair `sa₀`. -/
noncomputable def NetworkedMDP.trajMeasureFrom (M : NetworkedMDP ι S O A)
    (π : LocalizedPolicy ι O A) (sa₀ : (∀ i, S i) × (∀ i, A i)) :
    Measure (ℕ → (∀ i, S i) × (∀ i, A i)) :=
  TauCeti.Probability.markovChainLaw (Measure.dirac sa₀) (M.stepKernel π)
/-- Every trajectory law `M.trajMeasureFrom π sa₀` is a probability measure. -/
instance instIsProbabilityMeasureTrajFrom (M : NetworkedMDP ι S O A)
    (π : LocalizedPolicy ι O A) (sa₀ : (∀ i, S i) × (∀ i, A i)) :
    IsProbabilityMeasure (M.trajMeasureFrom π sa₀) :=
  inferInstanceAs (IsProbabilityMeasure (TauCeti.Probability.markovChainLaw _ _))
@[simp, grind =] theorem NetworkedMDP.trajKernel_apply (M : NetworkedMDP ι S O A)
    (π : LocalizedPolicy ι O A) (sa₀ : (∀ i, S i) × (∀ i, A i)) :
    M.trajKernel π sa₀ = M.trajMeasureFrom π sa₀ := by
  exact (M.stepKernel π).markovChainKernel_apply sa₀
@[simp] theorem NetworkedMDP.trajMeasureFrom_map_eval_zero (M : NetworkedMDP ι S O A)
    (π : LocalizedPolicy ι O A) (sa₀ : (∀ i, S i) × (∀ i, A i)) :
    (M.trajMeasureFrom π sa₀).map (fun ω ↦ ω 0) = Measure.dirac sa₀ := by
  exact TauCeti.Probability.markovChainLaw_map_eval_zero _ _
@[simp] theorem NetworkedMDP.trajMeasureFrom_map_eval_succ (M : NetworkedMDP ι S O A)
    (π : LocalizedPolicy ι O A) (sa₀ : (∀ i, S i) × (∀ i, A i)) (t : ℕ) :
    (M.trajMeasureFrom π sa₀).map (fun ω ↦ ω (t + 1)) =
      M.stepKernel π ∘ₘ ((M.trajMeasureFrom π sa₀).map fun ω ↦ ω t) := by
  exact TauCeti.Probability.markovChainLaw_map_eval_succ _ _ t
@[simp] theorem NetworkedMDP.trajKernel_map_eval (M : NetworkedMDP ι S O A)
    (π : LocalizedPolicy ι O A) (t : ℕ) :
    (M.trajKernel π).map (fun ω ↦ ω t) = M.stepKernel π ^ t := by
  exact (M.stepKernel π).markovChainKernel_map_eval t

/-- Initial state-action law $\mu_0 \otimes_{\mathrm{m}} \pi(\cdot \mid \mathrm{obs}(\cdot))$. -/
noncomputable def NetworkedMDP.initStateActionMeasure (M : NetworkedMDP ι S O A)
    (μ₀ : Measure (∀ i, S i)) (π : LocalizedPolicy ι O A) :
    Measure ((∀ i, S i) × (∀ i, A i)) := μ₀ ⊗ₘ M.stateActionKernel π
/-- When `μ₀` is a probability measure, `M.initStateActionMeasure μ₀ π` is a probability measure. -/
instance instIsProbabilityMeasureInitStateAction (M : NetworkedMDP ι S O A)
    (μ₀ : Measure (∀ i, S i)) [IsProbabilityMeasure μ₀] (π : LocalizedPolicy ι O A) :
    IsProbabilityMeasure (M.initStateActionMeasure μ₀ π) :=
  inferInstanceAs (IsProbabilityMeasure (_ ⊗ₘ _))

/-- Infinite-horizon state-action trajectory measure from initial state distribution `μ₀`. -/
noncomputable def NetworkedMDP.trajMeasure (M : NetworkedMDP ι S O A)
    (μ₀ : Measure (∀ i, S i)) (π : LocalizedPolicy ι O A) :
    Measure (ℕ → (∀ i, S i) × (∀ i, A i)) :=
  TauCeti.Probability.markovChainLaw (M.initStateActionMeasure μ₀ π) (M.stepKernel π)
/-- When `μ₀` is a probability measure, `M.trajMeasure μ₀ π` is a probability measure. -/
instance instIsProbabilityMeasureTraj (M : NetworkedMDP ι S O A)
    (μ₀ : Measure (∀ i, S i)) [IsProbabilityMeasure μ₀] (π : LocalizedPolicy ι O A) :
    IsProbabilityMeasure (M.trajMeasure μ₀ π) :=
  inferInstanceAs (IsProbabilityMeasure (TauCeti.Probability.markovChainLaw _ _))
theorem NetworkedMDP.trajMeasure_eq_comp_trajKernel (M : NetworkedMDP ι S O A)
    (μ₀ : Measure (∀ i, S i)) (π : LocalizedPolicy ι O A) :
    M.trajMeasure μ₀ π = M.trajKernel π ∘ₘ M.initStateActionMeasure μ₀ π := by
  exact Measure.markovChainLaw_eq_comp _ _
@[simp] theorem NetworkedMDP.trajMeasure_map_eval_zero (M : NetworkedMDP ι S O A)
    (μ₀ : Measure (∀ i, S i)) (π : LocalizedPolicy ι O A) :
    (M.trajMeasure μ₀ π).map (fun ω ↦ ω 0) = M.initStateActionMeasure μ₀ π := by
  exact TauCeti.Probability.markovChainLaw_map_eval_zero _ _
/-- One-step Markov property of `(ω t, ω (t + 1))` under `M.trajMeasure μ₀ π`. -/
theorem NetworkedMDP.trajMeasure_map_pair_succ (M : NetworkedMDP ι S O A)
    (μ₀ : Measure (∀ i, S i)) (π : LocalizedPolicy ι O A) (t : ℕ) :
    (M.trajMeasure μ₀ π).map (fun ω ↦ (ω t, ω (t + 1))) =
      ((M.trajMeasure μ₀ π).map fun ω ↦ ω t) ⊗ₘ M.stepKernel π := by
  have : SFinite (M.initStateActionMeasure μ₀ π) := inferInstanceAs (SFinite (_ ⊗ₘ _))
  exact TauCeti.Probability.markovChainLaw_map_pair_succ _ _ t
@[simp] theorem NetworkedMDP.trajMeasure_map_eval_succ (M : NetworkedMDP ι S O A)
    (μ₀ : Measure (∀ i, S i)) (π : LocalizedPolicy ι O A) (t : ℕ) :
    (M.trajMeasure μ₀ π).map (fun ω ↦ ω (t + 1)) =
      M.stepKernel π ∘ₘ ((M.trajMeasure μ₀ π).map fun ω ↦ ω t) := by
  exact TauCeti.Probability.markovChainLaw_map_eval_succ _ _ t

/-- Global stage reward $r(\mathbf{o}, \mathbf{a}) = \frac{1}{N} \sum_{i=1}^N r_i(\mathbf{o}_i,
\mathbf{a}_i)$ averaging all agents' local stage rewards. -/
noncomputable def NetworkedMDP.globalStageReward (M : NetworkedMDP ι S O A)
    (o : ∀ i, O i) (a : ∀ i, A i) : ℝ :=
  (∑ i, M.stageReward i (o i) (a i)) / (Fintype.card ι : ℝ)
theorem NetworkedMDP.globalStageReward_def (M : NetworkedMDP ι S O A)
    (o : ∀ i, O i) (a : ∀ i, A i) :
    M.globalStageReward o a = (∑ i, M.stageReward i (o i) (a i)) / (Fintype.card ι : ℝ) := by rfl

/-- Agent $i$'s local stage reward $r_{i,t}$ along trajectory $\omega$ at step $t$. -/
def NetworkedMDP.trajIndividualReward (M : NetworkedMDP ι S O A) (i : ι) (t : ℕ)
    (ω : ℕ → (∀ j, S j) × (∀ j, A j)) : ℝ :=
  M.stageReward i (M.obs i ((ω t).1 i)) ((ω t).2 i)
@[simp, grind =] theorem NetworkedMDP.trajIndividualReward_apply (M : NetworkedMDP ι S O A)
    (i : ι) (t : ℕ) (ω : ℕ → (∀ j, S j) × (∀ j, A j)) :
    M.trajIndividualReward i t ω = M.stageReward i (M.obs i ((ω t).1 i)) ((ω t).2 i) := by rfl
theorem NetworkedMDP.measurable_trajIndividualReward (M : NetworkedMDP ι S O A) (i : ι) (t : ℕ) :
    Measurable (M.trajIndividualReward i t) := by
  have heval : Measurable (fun ω : ℕ → (∀ j, S j) × (∀ j, A j) ↦ ω t) := measurable_pi_apply t
  exact (M.measurable_stageReward i).comp
    (((M.measurable_obs i).comp ((measurable_pi_apply i).comp (measurable_fst.comp heval))).prodMk
      ((measurable_pi_apply i).comp (measurable_snd.comp heval)))

/-- Global stage reward $r_t = \frac{1}{N} \sum_{i=1}^N r_{i,t}$ along trajectory $\omega$. -/
noncomputable def NetworkedMDP.trajGlobalReward (M : NetworkedMDP ι S O A) (t : ℕ)
    (ω : ℕ → (∀ j, S j) × (∀ j, A j)) : ℝ :=
  M.globalStageReward (M.jointObs (ω t).1) (ω t).2
theorem NetworkedMDP.trajGlobalReward_eq_sum_div (M : NetworkedMDP ι S O A) (t : ℕ)
    (ω : ℕ → (∀ j, S j) × (∀ j, A j)) :
    M.trajGlobalReward t ω = (∑ i, M.trajIndividualReward i t ω) / (Fintype.card ι : ℝ) := by rfl
theorem NetworkedMDP.measurable_trajGlobalReward (M : NetworkedMDP ι S O A) (t : ℕ) :
    Measurable (M.trajGlobalReward t) := by
  have hfun : M.trajGlobalReward t =
      fun ω ↦ (∑ i, M.trajIndividualReward i t ω) / (Fintype.card ι : ℝ) := rfl
  rw [hfun]
  exact (Finset.measurable_sum Finset.univ fun i _ ↦
    M.measurable_trajIndividualReward i t).div_const (Fintype.card ι : ℝ)

/-- Pathwise infinite-horizon discounted return $\sum_{t=0}^\infty \gamma^t r_{i,t}(\omega)$. -/
noncomputable def NetworkedMDP.individualTrajectoryReturn (M : NetworkedMDP ι S O A) (i : ι)
    (ω : ℕ → (∀ j, S j) × (∀ j, A j)) : ℝ :=
  ∑' t : ℕ, M.discount ^ t * M.trajIndividualReward i t ω
/-- Pathwise infinite-horizon discounted global return $\sum_{t=0}^\infty \gamma^t r_t(\omega)$. -/
noncomputable def NetworkedMDP.discountedTrajectoryReturn (M : NetworkedMDP ι S O A)
    (ω : ℕ → (∀ j, S j) × (∀ j, A j)) : ℝ :=
  ∑' t : ℕ, M.discount ^ t * M.trajGlobalReward t ω
/-- Expected infinite-horizon discounted individual return of agent $i$. -/
noncomputable def NetworkedMDP.individualDiscountedReturn (M : NetworkedMDP ι S O A)
    (μ₀ : Measure (∀ i, S i)) (π : LocalizedPolicy ι O A) (i : ι) : ℝ :=
  ∫ ω, M.individualTrajectoryReturn i ω ∂M.trajMeasure μ₀ π
/-- Infinite-horizon discounted global objective $J(\pi) = \mathbb{E}[\sum_{t=0}^\infty \gamma^t
r_t]$ from initial state law `μ₀` under decentralized policy `π`. -/
noncomputable def NetworkedMDP.discountedObjective (M : NetworkedMDP ι S O A)
    (μ₀ : Measure (∀ i, S i)) (π : LocalizedPolicy ι O A) : ℝ :=
  ∫ ω, M.discountedTrajectoryReturn ω ∂M.trajMeasure μ₀ π
theorem NetworkedMDP.discountedObjective_def (M : NetworkedMDP ι S O A)
    (μ₀ : Measure (∀ i, S i)) (π : LocalizedPolicy ι O A) :
    M.discountedObjective μ₀ π = ∫ ω, M.discountedTrajectoryReturn ω ∂M.trajMeasure μ₀ π := by rfl
theorem NetworkedMDP.measurable_individualTrajectoryReturn (M : NetworkedMDP ι S O A) (i : ι) :
    Measurable (M.individualTrajectoryReturn i) :=
  Measurable.tsum fun t ↦ measurable_const.mul (M.measurable_trajIndividualReward i t)

private lemma summable_discounted_of_le {Ω : Type*} {γ B : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {g : ℕ → Ω → ℝ} (hg : ∀ t ω, |g t ω| ≤ B) (ω : Ω) :
    Summable (fun t : ℕ ↦ γ ^ t * g t ω) := by
  have hgeom := (summable_geometric_of_lt_one hγ₀ hγ₁).mul_left (max B 0)
  refine Summable.of_norm_bounded hgeom fun t ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ₀ t), mul_comm]
  exact mul_le_mul_of_nonneg_right ((hg t ω).trans (le_max_left B 0)) (pow_nonneg hγ₀ t)

private lemma integral_tsum_discounted_of_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {γ B : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {g : ℕ → Ω → ℝ} (hm : ∀ t, Measurable (g t)) (hg : ∀ t ω, |g t ω| ≤ B) :
    ∫ ω, (∑' t : ℕ, γ ^ t * g t ω) ∂P = ∑' t : ℕ, γ ^ t * ∫ ω, g t ω ∂P := by
  let C := max B 0
  have hbound : ∀ t ω, ‖γ ^ t * g t ω‖ ≤ C * γ ^ t := fun t ω ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ₀ t), mul_comm]
    exact mul_le_mul_of_nonneg_right ((hg t ω).trans (le_max_left B 0)) (pow_nonneg hγ₀ t)
  have hint : ∀ t : ℕ, Integrable (fun ω ↦ γ ^ t * g t ω) P := fun t ↦
    Integrable.of_bound (measurable_const.mul (hm t)).aestronglyMeasurable (C * γ ^ t)
      (ae_of_all P (hbound t))
  have hsum : Summable (fun t : ℕ ↦ ∫ ω, ‖γ ^ t * g t ω‖ ∂P) := by
    have hgeom := (summable_geometric_of_lt_one hγ₀ hγ₁).mul_left (C * P.real Set.univ)
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun t ↦ ?_)
      hgeom
    calc ∫ ω, ‖γ ^ t * g t ω‖ ∂P ≤ ∫ _ω, C * γ ^ t ∂P :=
          integral_mono_of_nonneg (ae_of_all P fun _ ↦ norm_nonneg _) (integrable_const _)
            (ae_of_all P (hbound t))
      _ = (C * P.real Set.univ) * γ ^ t := by rw [integral_const, smul_eq_mul]; ring
  rw [← integral_tsum_of_summable_integral_norm hint hsum]
  congr 1 with t; exact integral_const_mul (γ ^ t) _

/-- Under bounded stage rewards $|r_i(o_i, a_i)| \le R$, the discounted individual stage-reward
series is summable along every trajectory. -/
theorem NetworkedMDP.summable_discounted_trajIndividualReward (M : NetworkedMDP ι S O A)
    {R : ℝ} (hR : ∀ i o a, |M.stageReward i o a| ≤ R) (i : ι)
    (ω : ℕ → (∀ j, S j) × (∀ j, A j)) :
    Summable (fun t : ℕ ↦ M.discount ^ t * M.trajIndividualReward i t ω) :=
  summable_discounted_of_le M.discount_nonneg M.discount_lt_one (fun _ _ ↦ hR i _ _) ω

theorem NetworkedMDP.abs_globalStageReward_le (M : NetworkedMDP ι S O A)
    {R : ℝ} (hR : ∀ i o a, |M.stageReward i o a| ≤ R) (o : ∀ i, O i) (a : ∀ i, A i) :
    |M.globalStageReward o a| ≤ max R 0 := by
  rcases isEmpty_or_nonempty ι with hEmpty | hNonempty
  · simp [NetworkedMDP.globalStageReward]
  · have hNpos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
    rw [NetworkedMDP.globalStageReward, abs_div, abs_of_pos hNpos, div_le_iff₀ hNpos]
    calc |∑ i, M.stageReward i (o i) (a i)|
        ≤ ∑ i, |M.stageReward i (o i) (a i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : ι, max R 0 := Finset.sum_le_sum fun i _ ↦ (hR i _ _).trans (le_max_left R 0)
      _ = max R 0 * Fintype.card ι := by simp [mul_comm]

theorem NetworkedMDP.summable_discounted_trajGlobalReward (M : NetworkedMDP ι S O A)
    {R : ℝ} (hR : ∀ i o a, |M.stageReward i o a| ≤ R)
    (ω : ℕ → (∀ j, S j) × (∀ j, A j)) :
    Summable (fun t : ℕ ↦ M.discount ^ t * M.trajGlobalReward t ω) :=
  summable_discounted_of_le M.discount_nonneg M.discount_lt_one
    (fun _ _ ↦ M.abs_globalStageReward_le hR _ _) ω

/-- Pathwise bound $|G_i(\omega)| \le \max(R, 0) / (1 - \gamma)$ on individual returns. -/
theorem NetworkedMDP.abs_individualTrajectoryReturn_le (M : NetworkedMDP ι S O A)
    {R : ℝ} (hR : ∀ i o a, |M.stageReward i o a| ≤ R) (i : ι)
    (ω : ℕ → (∀ j, S j) × (∀ j, A j)) :
    |M.individualTrajectoryReturn i ω| ≤ max R 0 / (1 - M.discount) := by
  let B := max R 0
  have hsum := M.summable_discounted_trajIndividualReward hR i ω
  have hgeom := (hasSum_geometric_of_lt_one M.discount_nonneg M.discount_lt_one).mul_left B
  calc |M.individualTrajectoryReturn i ω|
      = ‖∑' t : ℕ, M.discount ^ t * M.trajIndividualReward i t ω‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' t : ℕ, ‖M.discount ^ t * M.trajIndividualReward i t ω‖ :=
        norm_tsum_le_tsum_norm hsum.norm
    _ ≤ ∑' t : ℕ, B * M.discount ^ t := by
        refine Summable.tsum_le_tsum (fun t ↦ ?_) hsum.norm hgeom.summable
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg M.discount_nonneg t), mul_comm]
        exact mul_le_mul_of_nonneg_right ((hR i _ _).trans (le_max_left R 0))
          (pow_nonneg M.discount_nonneg t)
    _ = B / (1 - M.discount) := by rw [hgeom.tsum_eq, div_eq_mul_inv]

theorem NetworkedMDP.discountedTrajectoryReturn_eq_sum_div (M : NetworkedMDP ι S O A)
    {R : ℝ} (hR : ∀ i o a, |M.stageReward i o a| ≤ R)
    (ω : ℕ → (∀ j, S j) × (∀ j, A j)) :
    M.discountedTrajectoryReturn ω =
      (∑ i, M.individualTrajectoryReturn i ω) / (Fintype.card ι : ℝ) := by
  unfold NetworkedMDP.discountedTrajectoryReturn NetworkedMDP.individualTrajectoryReturn
  simp_rw [M.trajGlobalReward_eq_sum_div, ← mul_div_assoc]; rw [tsum_div_const]; congr 1
  have hmul : (fun t : ℕ ↦ M.discount ^ t * ∑ i, M.trajIndividualReward i t ω) =
      fun t ↦ ∑ i, M.discount ^ t * M.trajIndividualReward i t ω :=
    funext fun _ ↦ Finset.mul_sum _ _ _
  rw [hmul]
  exact Summable.tsum_finsetSum fun i _ ↦ M.summable_discounted_trajIndividualReward hR i ω
theorem NetworkedMDP.integrable_individualTrajectoryReturn (M : NetworkedMDP ι S O A)
    {R : ℝ} (hR : ∀ i o a, |M.stageReward i o a| ≤ R) (i : ι)
    (P : Measure (ℕ → (∀ j, S j) × (∀ j, A j))) [IsFiniteMeasure P] :
    Integrable (M.individualTrajectoryReturn i) P :=
  Integrable.of_bound (M.measurable_individualTrajectoryReturn i).aestronglyMeasurable
    (max R 0 / (1 - M.discount)) (ae_of_all P fun ω ↦ by
      rw [Real.norm_eq_abs]; exact M.abs_individualTrajectoryReturn_le hR i ω)
theorem NetworkedMDP.integrable_discountedTrajectoryReturn (M : NetworkedMDP ι S O A)
    {R : ℝ} (hR : ∀ i o a, |M.stageReward i o a| ≤ R)
    (P : Measure (ℕ → (∀ j, S j) × (∀ j, A j))) [IsFiniteMeasure P] :
    Integrable M.discountedTrajectoryReturn P := by
  have hfun : M.discountedTrajectoryReturn =
      fun ω ↦ (∑ i, M.individualTrajectoryReturn i ω) / (Fintype.card ι : ℝ) :=
    funext (M.discountedTrajectoryReturn_eq_sum_div hR)
  rw [hfun]; exact (integrable_finsetSum Finset.univ fun i _ ↦
    M.integrable_individualTrajectoryReturn hR i P).div_const (Fintype.card ι : ℝ)

/-- Fubini--Tonelli interchange of expectation and infinite discounted summation for individual
returns against any finite trajectory measure `P`. -/
theorem NetworkedMDP.integral_individualTrajectoryReturn_eq_tsum (M : NetworkedMDP ι S O A)
    {R : ℝ} (hR : ∀ i o a, |M.stageReward i o a| ≤ R) (i : ι)
    (P : Measure (ℕ → (∀ j, S j) × (∀ j, A j))) [IsFiniteMeasure P] :
    ∫ ω, M.individualTrajectoryReturn i ω ∂P =
      ∑' t : ℕ, M.discount ^ t * ∫ ω, M.trajIndividualReward i t ω ∂P :=
  integral_tsum_discounted_of_le M.discount_nonneg M.discount_lt_one
    (M.measurable_trajIndividualReward i) (fun _ _ ↦ hR i _ _)
theorem NetworkedMDP.individualDiscountedReturn_eq_tsum (M : NetworkedMDP ι S O A)
    (μ₀ : Measure (∀ i, S i)) [IsProbabilityMeasure μ₀] (π : LocalizedPolicy ι O A)
    {R : ℝ} (hR : ∀ i o a, |M.stageReward i o a| ≤ R) (i : ι) :
    M.individualDiscountedReturn μ₀ π i =
      ∑' t : ℕ, M.discount ^ t * ∫ ω, M.trajIndividualReward i t ω ∂M.trajMeasure μ₀ π :=
  M.integral_individualTrajectoryReturn_eq_tsum hR i (M.trajMeasure μ₀ π)

/-- Linearity of the global discounted return objective into individual agent discounted returns:
$J(\pi) = \frac{1}{N} \sum_{i=1}^N J_i(\pi)$. -/
theorem NetworkedMDP.discountedObjective_eq_sum_individualDiscountedReturn
    (M : NetworkedMDP ι S O A) (μ₀ : Measure (∀ i, S i)) [IsProbabilityMeasure μ₀]
    (π : LocalizedPolicy ι O A) {R : ℝ} (hR : ∀ i o a, |M.stageReward i o a| ≤ R) :
    M.discountedObjective μ₀ π =
      (∑ i, M.individualDiscountedReturn μ₀ π i) / (Fintype.card ι : ℝ) := by
  rw [NetworkedMDP.discountedObjective_def]
  have hfun : M.discountedTrajectoryReturn =
      fun ω ↦ (∑ i, M.individualTrajectoryReturn i ω) / (Fintype.card ι : ℝ) :=
    funext (M.discountedTrajectoryReturn_eq_sum_div hR)
  rw [hfun, integral_div, integral_finsetSum Finset.univ fun i _ ↦
    M.integrable_individualTrajectoryReturn hR i (M.trajMeasure μ₀ π)]; rfl

/-- Time-series expansion $J(\pi) = \sum_{t=0}^\infty \gamma^t \mathbb{E}[r_t]$ of the global
discounted return objective under bounded stage rewards. -/
theorem NetworkedMDP.discountedObjective_eq_tsum (M : NetworkedMDP ι S O A)
    (μ₀ : Measure (∀ i, S i)) [IsProbabilityMeasure μ₀] (π : LocalizedPolicy ι O A)
    {R : ℝ} (hR : ∀ i o a, |M.stageReward i o a| ≤ R) :
    M.discountedObjective μ₀ π =
      ∑' t : ℕ, M.discount ^ t * ∫ ω, M.trajGlobalReward t ω ∂M.trajMeasure μ₀ π :=
  integral_tsum_discounted_of_le M.discount_nonneg M.discount_lt_one
    M.measurable_trajGlobalReward (fun _ _ ↦ M.abs_globalStageReward_le hR _ _)

/-- Measurability of `sa₀ ↦ ∫ ω, M.individualTrajectoryReturn i ω ∂(M.trajMeasureFrom π sa₀)`. -/
theorem NetworkedMDP.measurable_integral_individualTrajectoryReturn (M : NetworkedMDP ι S O A)
    (π : LocalizedPolicy ι O A) (i : ι) :
    Measurable (fun sa₀ : (∀ j, S j) × (∀ j, A j) ↦
      ∫ ω, M.individualTrajectoryReturn i ω ∂M.trajMeasureFrom π sa₀) := by
  simp_rw [← M.trajKernel_apply]
  exact (M.measurable_individualTrajectoryReturn i).stronglyMeasurable.integral_kernel.measurable

end NetworkedMDPModel

/-! ### 4. Inverter-Based DG Voltage Control Specialization -/

section DGVoltageControl

/-- The 9-dimensional local measurement tuple $(P_i, Q_i, \delta_i, i_{ld,i}, i_{lq,i}, i_{od,i},
i_{oq,i}, v_{od,i}, v_{oq,i})$ observed at inverter-based distributed generator $i$. -/
@[ext]
structure DGObservation where
  /-- Measured active power $P_i$. -/
  activePower : ℝ
  /-- Measured reactive power $Q_i$. -/
  reactivePower : ℝ
  /-- Voltage angle $\delta_i$ referred to the common reference angle. -/
  voltageAngle : ℝ
  /-- Load/line $d$-axis current $i_{ld,i}$. -/
  ild : ℝ
  /-- Load/line $q$-axis current $i_{lq,i}$. -/
  ilq : ℝ
  /-- Output $d$-axis current $i_{od,i}$. -/
  iod : ℝ
  /-- Output $q$-axis current $i_{oq,i}$. -/
  ioq : ℝ
  /-- Output $d$-axis bus voltage $v_{od,i}$. -/
  vod : ℝ
  /-- Output $q$-axis bus voltage $v_{oq,i}$. -/
  voq : ℝ
  deriving Inhabited

/-- Coordinate bijection between `DGObservation` and `Fin 9 → ℝ`. -/
def dgObservationEquiv : DGObservation ≃ (Fin 9 → ℝ) where
  toFun o := ![o.activePower, o.reactivePower, o.voltageAngle,
    o.ild, o.ilq, o.iod, o.ioq, o.vod, o.voq]
  invFun v := ⟨v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8⟩
  left_inv o := by cases o; rfl
  right_inv v := by ext k; fin_cases k <;> rfl

/-- Euclidean product topology on `DGObservation` induced by `dgObservationEquiv`. -/
instance instTopologicalSpaceDGObservation : TopologicalSpace DGObservation :=
  TopologicalSpace.induced dgObservationEquiv inferInstance

/-- Borel product measurable space on `DGObservation` induced by `dgObservationEquiv`. -/
instance instMeasurableSpaceDGObservation : MeasurableSpace DGObservation :=
  MeasurableSpace.comap dgObservationEquiv inferInstance

/-- Measurable equivalence between `DGObservation` and `Fin 9 → ℝ`. -/
def dgObservationMeasurableEquiv : DGObservation ≃ᵐ (Fin 9 → ℝ) where
  toEquiv := dgObservationEquiv
  measurable_toFun := comap_measurable dgObservationEquiv
  measurable_invFun := by
    let m9 : MeasurableSpace (Fin 9 → ℝ) := inferInstance
    refine Measurable.of_comap_le ?_
    change MeasurableSpace.comap dgObservationEquiv.symm
      (MeasurableSpace.comap dgObservationEquiv m9) ≤ m9
    rw [MeasurableSpace.comap_comp]
    have hcomp : dgObservationEquiv ∘ dgObservationEquiv.symm = id :=
      funext dgObservationEquiv.right_inv
    rw [hcomp, MeasurableSpace.comap_id]

theorem continuous_vod : Continuous DGObservation.vod := by
  exact (continuous_apply 7).comp (continuous_induced_dom (f := dgObservationEquiv))
theorem continuous_voq : Continuous DGObservation.voq := by
  exact (continuous_apply 8).comp (continuous_induced_dom (f := dgObservationEquiv))
theorem measurable_vod : Measurable DGObservation.vod :=
  (measurable_pi_apply 7).comp dgObservationMeasurableEquiv.measurable
theorem measurable_voq : Measurable DGObservation.voq :=
  (measurable_pi_apply 8).comp dgObservationMeasurableEquiv.measurable

/-- Per-unit bus voltage magnitude $v_{o,i} = \sqrt{v_{od,i}^2 + v_{oq,i}^2}$. -/
noncomputable def busVoltageMagnitude (o : DGObservation) : ℝ :=
  Real.sqrt (o.vod ^ 2 + o.voq ^ 2)
theorem busVoltageMagnitude_def (o : DGObservation) :
    busVoltageMagnitude o = Real.sqrt (o.vod ^ 2 + o.voq ^ 2) := by rfl
theorem busVoltageMagnitude_nonneg (o : DGObservation) : 0 ≤ busVoltageMagnitude o :=
  Real.sqrt_nonneg _
@[simp] theorem busVoltageMagnitude_sq (o : DGObservation) :
    busVoltageMagnitude o ^ 2 = o.vod ^ 2 + o.voq ^ 2 := Real.sq_sqrt (by positivity)
theorem continuous_busVoltageMagnitude : Continuous busVoltageMagnitude :=
  Real.continuous_sqrt.comp ((continuous_vod.pow 2).add (continuous_voq.pow 2))
theorem measurable_busVoltageMagnitude : Measurable busVoltageMagnitude :=
  Real.continuous_sqrt.measurable.comp
    ((measurable_vod.pow_const 2).add (measurable_voq.pow_const 2))

/-- Piecewise voltage-regulation reward function $r_i(v_{o,i})$ rewarding regulation within
$0.05\;\mathrm{p.u.}$ of nominal voltage $1\;\mathrm{p.u.}$, penalizing deviations in
$(0.05, 0.2]$ linearly, and assigning $-10$ outside $|1 - v_{o,i}| \le 0.2$. -/
noncomputable def dgVoltageReward (v : ℝ) : ℝ :=
  if |1 - v| ≤ (1 / 20 : ℝ) then (1 / 20 : ℝ) - |1 - v|
  else if |1 - v| ≤ (1 / 5 : ℝ) then -|1 - v|
  else -10
theorem dgVoltageReward_def (v : ℝ) :
    dgVoltageReward v =
      if |1 - v| ≤ (1 / 20 : ℝ) then (1 / 20 : ℝ) - |1 - v|
      else if |1 - v| ≤ (1 / 5 : ℝ) then -|1 - v|
      else -10 := by rfl
@[simp, grind =] theorem dgVoltageReward_one : dgVoltageReward 1 = 1 / 20 := by
  norm_num [dgVoltageReward]
theorem dgVoltageReward_of_le_one_twentieth {v : ℝ} (hv : |1 - v| ≤ 1 / 20) :
    dgVoltageReward v = 1 / 20 - |1 - v| := by
  unfold dgVoltageReward; split_ifs <;> linarith
theorem dgVoltageReward_of_gt_one_twentieth_le_one_fifth {v : ℝ}
    (hv₁ : 1 / 20 < |1 - v|) (hv₂ : |1 - v| ≤ 1 / 5) :
    dgVoltageReward v = -|1 - v| := by
  unfold dgVoltageReward; split_ifs <;> linarith
theorem dgVoltageReward_of_gt_one_fifth {v : ℝ} (hv : 1 / 5 < |1 - v|) :
    dgVoltageReward v = -10 := by
  unfold dgVoltageReward; split_ifs <;> linarith

/-- Borel measurability of `dgVoltageReward`. -/
theorem measurable_dgVoltageReward : Measurable dgVoltageReward := by
  have hdev : Continuous (fun v : ℝ ↦ |1 - v|) :=
    continuous_abs.comp (continuous_const.sub continuous_id)
  have hs₁ : MeasurableSet {v : ℝ | |1 - v| ≤ (1 / 20 : ℝ)} :=
    (isClosed_le hdev continuous_const).measurableSet
  have hs₂ : MeasurableSet {v : ℝ | |1 - v| ≤ (1 / 5 : ℝ)} :=
    (isClosed_le hdev continuous_const).measurableSet
  refine Measurable.ite hs₁ (measurable_const.sub hdev.measurable) ?_
  exact Measurable.ite hs₂ hdev.measurable.neg measurable_const

/-- Exact lower bound $-10 \le \mathrm{dgVoltageReward}(v)$ for every $v \in \mathbb{R}$. -/
theorem neg_ten_le_dgVoltageReward (v : ℝ) : (-10 : ℝ) ≤ dgVoltageReward v := by
  unfold dgVoltageReward; split_ifs <;> linarith
/-- Exact upper bound $\mathrm{dgVoltageReward}(v) \le 0.05$ for every $v \in \mathbb{R}$. -/
theorem dgVoltageReward_le_one_twentieth (v : ℝ) : dgVoltageReward v ≤ 1 / 20 := by
  unfold dgVoltageReward; have := abs_nonneg (1 - v); split_ifs <;> linarith

/-- The maximum reward $0.05$ of `dgVoltageReward` is attained if and only if $v = 1$. -/
theorem dgVoltageReward_eq_one_twentieth_iff (v : ℝ) :
    dgVoltageReward v = 1 / 20 ↔ v = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ dgVoltageReward_one⟩
  unfold dgVoltageReward at h; have := abs_nonneg (1 - v); split_ifs at h
  · linarith [abs_eq_zero.mp (show |1 - v| = 0 by linarith)]
  · linarith
  · linarith
theorem abs_dgVoltageReward_le_ten (v : ℝ) : |dgVoltageReward v| ≤ 10 :=
  abs_le.mpr
    ⟨neg_ten_le_dgVoltageReward v, (dgVoltageReward_le_one_twentieth v).trans (by norm_num)⟩

/-- Individual DG stage reward $(o_i, V_{mi}) \mapsto r_i(\sqrt{v_{od,i}^2 + v_{oq,i}^2})$. -/
noncomputable def dgStageReward (o : DGObservation) (_a : ℝ) : ℝ :=
  dgVoltageReward (busVoltageMagnitude o)
theorem dgStageReward_def (o : DGObservation) (a : ℝ) :
    dgStageReward o a = dgVoltageReward (busVoltageMagnitude o) := by rfl
theorem measurable_dgStageReward : Measurable (Function.uncurry dgStageReward) :=
  (measurable_dgVoltageReward.comp measurable_busVoltageMagnitude).comp measurable_fst
theorem abs_dgStageReward_le_ten (o : DGObservation) (a : ℝ) : |dgStageReward o a| ≤ 10 :=
  abs_dgVoltageReward_le_ten _

end DGVoltageControl

/-! ### 5. Derivative-Dependency Graph Locality and Concrete $N$-DG Networked MDP -/

section DerivativeGraphLocality

variable {V : Type*} [Fintype V]

/-- A vector field `F : (V → ℝ) → (V → ℝ)` is 1-hop local on a state-variable interaction graph `G`
if each coordinate derivative `(F x) q` depends only on the 1-hop neighborhood of `q` in `G`. -/
def IsOneHopLocal (G : SimpleGraph V) (F : (V → ℝ) → (V → ℝ)) : Prop :=
  ∀ (q : V) {x y : V → ℝ}, restrictHop G q 1 x = restrictHop G q 1 y → F x q = F y q

/-- Recursive explicit Runge--Kutta stage evaluations for an ODE $\dot{x} = F(x)$. -/
def rkStage (F : (V → ℝ) → (V → ℝ)) (Δt : ℝ) (a : ℕ → ℕ → ℝ) (x : V → ℝ) : ℕ → (V → ℝ)
  | 0 => F x
  | s + 1 =>
    F (fun q ↦ x q + Δt * ∑ r : Fin (s + 1), a (s + 1) r.1 * rkStage F Δt a x r.1 q)
  termination_by s => s

/-- Explicit `m`-stage numerical discretization step $x^+ = x + \Delta t \sum_{s < m} b_s k_s$
(encompassing Forward Euler $m = 1$, explicit trapezoidal / Heun $m = 2$, and RK3 $m = 3$). -/
def rkStep (F : (V → ℝ) → (V → ℝ)) (Δt : ℝ) (a : ℕ → ℕ → ℝ) (b : ℕ → ℝ) (m : ℕ)
    (x : V → ℝ) : V → ℝ :=
  fun q ↦ x q + Δt * ∑ s ∈ Finset.range m, b s * rkStage F Δt a x s q

/-- Stage-$s$ locality: for any 1-hop-local ODE `F`, stage `s` at coordinate `q` depends only on
the $(s + 1)$-hop neighborhood $\mathcal{N}_q^{s + 1}$ in `G`. -/
theorem rkStage_eq_of_restrictHop_eq {G : SimpleGraph V} {F : (V → ℝ) → (V → ℝ)}
    (hF : IsOneHopLocal G F) (Δt : ℝ) (a : ℕ → ℕ → ℝ) :
    ∀ (s : ℕ) (q : V) {x y : V → ℝ},
      restrictHop G q (s + 1) x = restrictHop G q (s + 1) y →
      rkStage F Δt a x s q = rkStage F Δt a y s q
  | 0, q, _, _, hxy => by rw [rkStage, rkStage]; exact hF q hxy
  | s + 1, q, x, y, hxy => by
    rw [rkStage, rkStage]; refine hF q ?_; ext ⟨u, hu⟩
    have hu_sub : hopNeighborhood G u (s + 1) ⊆ hopNeighborhood G q (s + 1 + 1) := fun w hw ↦ by
      simpa only [Nat.add_comm 1 (s + 1)] using mem_hopNeighborhood_add hu hw
    have hxy_u : x u = y u := congrFun hxy ⟨u, hu_sub (self_mem_hopNeighborhood G u (s + 1))⟩
    have hxy_sub : restrictHop G u (s + 1) x = restrictHop G u (s + 1) y := by
      rw [← restrictSub₂_restrictHop hu_sub x, ← restrictSub₂_restrictHop hu_sub y, hxy]
    simp only [restrictHop_apply, hxy_u]; congr 2
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hr_sub : hopNeighborhood G u (r.1 + 1) ⊆ hopNeighborhood G u (s + 1) :=
      hopNeighborhood_mono (Nat.add_le_add_right (Nat.le_of_lt_succ r.2) 1)
    have hxy_r : restrictHop G u (r.1 + 1) x = restrictHop G u (r.1 + 1) y := by
      rw [← restrictSub₂_restrictHop hr_sub x, ← restrictSub₂_restrictHop hr_sub y, hxy_sub]
    rw [rkStage_eq_of_restrictHop_eq hF Δt a r.1 u hxy_r]

/-- Multi-stage discretization locality: an `m`-stage discretization of a 1-hop-local ODE depends
at coordinate `q` solely on `restrictHop G q m x`. -/
theorem rkStep_eq_of_restrictHop_eq {G : SimpleGraph V} {F : (V → ℝ) → (V → ℝ)}
    (hF : IsOneHopLocal G F) (Δt : ℝ) (a : ℕ → ℕ → ℝ) (b : ℕ → ℝ) (m : ℕ) (q : V)
    {x y : V → ℝ} (hxy : restrictHop G q m x = restrictHop G q m y) :
    rkStep F Δt a b m x q = rkStep F Δt a b m y q := by
  have hq : x q = y q := congrFun hxy ⟨q, self_mem_hopNeighborhood G q m⟩
  simp only [rkStep, hq]; congr 2
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hs_sub : hopNeighborhood G q (s + 1) ⊆ hopNeighborhood G q m :=
    hopNeighborhood_mono (Nat.succ_le_of_lt (Finset.mem_range.mp hs))
  have hxy_s : restrictHop G q (s + 1) x = restrictHop G q (s + 1) y := by
    rw [← restrictSub₂_restrictHop hs_sub x, ← restrictSub₂_restrictHop hs_sub y, hxy]
  rw [rkStage_eq_of_restrictHop_eq hF Δt a s q hxy_s]

/-- Zero-coupling theorem for sub-distance numerical discretizations: if `G.edist q p > m`, then
perturbing coordinate `p` leaves `rkStep F Δt a b m x q` unchanged. -/
theorem rkStep_updateCoord_of_lt_edist {G : SimpleGraph V} {F : (V → ℝ) → (V → ℝ)}
    (hF : IsOneHopLocal G F) (Δt : ℝ) (a : ℕ → ℕ → ℝ) (b : ℕ → ℝ) {m : ℕ} {q p : V}
    (hdist : (m : ℕ∞) < G.edist q p) (x : V → ℝ) (val : ℝ) :
    rkStep F Δt a b m (updateCoord x p val) q = rkStep F Δt a b m x q :=
  rkStep_eq_of_restrictHop_eq hF Δt a b m q
    (restrictSub_updateCoord_of_notMem x (by rw [mem_hopNeighborhood]; exact not_le.mpr hdist) val)

/-- Matrix-power derivative locality: if `J : Matrix V V ℝ` has nonzero entries only within graph
distance $1$, then `(J ^ r) q p = 0` whenever `G.edist q p > r`. -/
theorem matrix_pow_apply_eq_zero_of_lt_edist [DecidableEq V] (G : SimpleGraph V)
    (J : Matrix V V ℝ) (hJ : ∀ q p, J q p ≠ 0 → G.edist q p ≤ 1) :
    ∀ (r : ℕ) (q p : V), (r : ℕ∞) < G.edist q p → (J ^ r) q p = 0
  | 0, q, p, hdist => by
    have hqp : q ≠ p := by rintro rfl; simp at hdist
    simp [Matrix.one_apply_ne hqp]
  | r + 1, q, p, hdist => by
    rw [pow_succ, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    by_cases hup : J u p = 0
    · simp [hup]
    · have hed_qu : (r : ℕ∞) < G.edist q u := by
        by_contra hle; push Not at hle
        exact not_le_of_gt hdist (G.edist_triangle.trans
          ((add_le_add hle (hJ u p hup)).trans_eq (by norm_cast)))
      rw [matrix_pow_apply_eq_zero_of_lt_edist G J hJ r q u hed_qu, zero_mul]

/-- State-variable nodes of the 3-DG chain ($\mathrm{DG}_0$--$\mathrm{DG}_1$--$\mathrm{DG}_2$). -/
inductive ThreeDGVar : Type
  /-- Internal controller and filter state $x_{\mathrm{DG},m}$ of $\mathrm{DG}_m$. -/
  | xDG : Fin 3 → ThreeDGVar
  /-- Local load current $i_{l,m}$ at $\mathrm{DG}_m$. -/
  | iLoad : Fin 3 → ThreeDGVar
  /-- Bus capacitor voltage $u_m$ at $\mathrm{DG}_m$. -/
  | uCap : Fin 3 → ThreeDGVar
  /-- Transmission-line current between $\mathrm{DG}_0$ and $\mathrm{DG}_1$. -/
  | iLine01 : ThreeDGVar
  /-- Transmission-line current between $\mathrm{DG}_1$ and $\mathrm{DG}_2$. -/
  | iLine12 : ThreeDGVar
  deriving DecidableEq, Fintype

private def threeDGPos : ThreeDGVar → ℤ
  | .xDG m | .iLoad m => ![(-1 : ℤ), 2, 5] m
  | .uCap m => ![(0 : ℤ), 2, 4] m
  | .iLine01 => 1
  | .iLine12 => 3

/-- Symmetric first-order derivative adjacency relation on `ThreeDGVar`. -/
def threeDGAdj : ThreeDGVar → ThreeDGVar → Prop
  | .xDG m, .uCap m' | .uCap m, .xDG m' | .iLoad m, .uCap m' | .uCap m, .iLoad m' => m = m'
  | .uCap m, .iLine01 | .iLine01, .uCap m => m = 0 ∨ m = 1
  | .uCap m, .iLine12 | .iLine12, .uCap m => m = 1 ∨ m = 2
  | _, _ => False

/-- Undirected state-variable derivative interaction graph of the 3-DG power network. -/
def threeDGVarGraph : SimpleGraph ThreeDGVar where
  Adj := threeDGAdj
  symm := ⟨by intro v w h; cases v <;> cases w <;> simp [threeDGAdj] at h ⊢ <;> tauto⟩
  loopless := ⟨by intro v; cases v <;> simp [threeDGAdj]⟩

private lemma threeDGPos_step_le_one {v w : ThreeDGVar} (h : threeDGVarGraph.Adj v w) :
    Int.natAbs (threeDGPos v - threeDGPos w) ≤ 1 := by
  rcases v with m | m | m | _ | _ <;> rcases w with m' | m' | m' | _ | _ <;>
    simp only [threeDGVarGraph, threeDGAdj] at h
  all_goals try (subst h; fin_cases m <;> decide)
  all_goals (rcases h with rfl | rfl <;> decide)

private lemma threeDGPos_walk_bound {v w : ThreeDGVar} (p : threeDGVarGraph.Walk v w) :
    Int.natAbs (threeDGPos v - threeDGPos w) ≤ p.length := by
  induction p with
  | nil => simp
  | @cons u₁ u₂ u₃ h _ ih =>
    simp only [SimpleGraph.Walk.length_cons]
    have hsplit : threeDGPos u₁ - threeDGPos u₃ =
        (threeDGPos u₁ - threeDGPos u₂) + (threeDGPos u₂ - threeDGPos u₃) := by ring
    rw [hsplit]
    exact (Int.natAbs_add_le _ _).trans (by have := threeDGPos_step_le_one h; omega)

private lemma natCast_threeDGPos_le_edist (v w : ThreeDGVar) :
    (Int.natAbs (threeDGPos v - threeDGPos w) : ℕ∞) ≤ threeDGVarGraph.edist v w := by
  rw [SimpleGraph.edist_eq_sInf]; refine le_sInf ?_
  rintro _ ⟨p, rfl⟩; exact Nat.cast_le.mpr (threeDGPos_walk_bound p)

/-- Membership predicate identifying state variables belonging to $\mathrm{DG}_m$. -/
def belongsToDG (m : Fin 3) : ThreeDGVar → Prop
  | .xDG m' | .iLoad m' | .uCap m' => m' = m
  | _ => False

/-- Adjacent DGs ($\mathrm{DG}_0$ and $\mathrm{DG}_1$) have capacitor-voltage distance $2$. -/
theorem threeDGVarGraph_edist_uCap0_uCap1 :
    threeDGVarGraph.edist (.uCap 0) (.uCap 1) = 2 := by
  apply le_antisymm
  · have h01 : threeDGVarGraph.Adj (.uCap 0) .iLine01 := Or.inl rfl
    have h12 : threeDGVarGraph.Adj .iLine01 (.uCap 1) := Or.inr rfl
    exact threeDGVarGraph.edist_triangle.trans (add_le_add
      (SimpleGraph.edist_le_one_iff_adj_or_eq.mpr (.inl h01))
      (SimpleGraph.edist_le_one_iff_adj_or_eq.mpr (.inl h12)))
  · simpa [threeDGPos] using natCast_threeDGPos_le_edist (.uCap 0) (.uCap 1)

/-- Non-adjacent DGs ($\mathrm{DG}_0$ and $\mathrm{DG}_2$) have capacitor-voltage distance $4$. -/
theorem threeDGVarGraph_edist_uCap0_uCap2 :
    threeDGVarGraph.edist (.uCap 0) (.uCap 2) = 4 := by
  apply le_antisymm
  · have h12 : threeDGVarGraph.Adj (.uCap 1) .iLine12 := Or.inl rfl
    have h23 : threeDGVarGraph.Adj .iLine12 (.uCap 2) := Or.inr rfl
    have hed12 : threeDGVarGraph.edist (.uCap 1) (.uCap 2) ≤ 2 :=
      threeDGVarGraph.edist_triangle.trans (add_le_add
        (SimpleGraph.edist_le_one_iff_adj_or_eq.mpr (.inl h12))
        (SimpleGraph.edist_le_one_iff_adj_or_eq.mpr (.inl h23)))
    calc threeDGVarGraph.edist (.uCap 0) (.uCap 2)
        ≤ threeDGVarGraph.edist (.uCap 0) (.uCap 1) +
            threeDGVarGraph.edist (.uCap 1) (.uCap 2) := threeDGVarGraph.edist_triangle
      _ ≤ 2 + 2 := by rw [threeDGVarGraph_edist_uCap0_uCap1]; exact add_le_add le_rfl hed12
      _ = 4 := rfl
  · simpa [threeDGPos] using natCast_threeDGPos_le_edist (.uCap 0) (.uCap 2)

/-- Every state variable of $\mathrm{DG}_0$ and every state variable of $\mathrm{DG}_2$ have graph
distance at least $4$ in `threeDGVarGraph`. -/
theorem four_le_edist_of_dg0_dg2 {v w : ThreeDGVar}
    (hv : belongsToDG 0 v) (hw : belongsToDG 2 w) :
    (4 : ℕ∞) ≤ threeDGVarGraph.edist v w := by
  have hpos_v : threeDGPos v ≤ 0 := by
    rcases v with m | m | m | _ | _ <;> cases hv <;> norm_num [threeDGPos]
  have hpos_w : 4 ≤ threeDGPos w := by
    rcases w with m | m | m | _ | _ <;> cases hw <;> norm_num [threeDGPos]
  exact (Nat.cast_le.mpr (show 4 ≤ Int.natAbs (threeDGPos v - threeDGPos w) by omega)).trans
    (natCast_threeDGPos_le_edist v w)

/-- Numerical justification of 1-hop locality for the 3-DG system: under any explicit discretization
of stages `m < 4` (including 2nd-order trapezoidal predictor-corrector `m = 2`), perturbing any
state variable of $\mathrm{DG}_2$ leaves every next-step state variable of $\mathrm{DG}_0$
identically invariant. -/
theorem rkStep_dg0_invariant_of_dg2_perturbation {F : (ThreeDGVar → ℝ) → (ThreeDGVar → ℝ)}
    (hF : IsOneHopLocal threeDGVarGraph F) (Δt : ℝ) (a : ℕ → ℕ → ℝ) (b : ℕ → ℝ)
    {m : ℕ} (hm : m < 4) {v w : ThreeDGVar} (hv : belongsToDG 0 v) (hw : belongsToDG 2 w)
    (x : ThreeDGVar → ℝ) (val : ℝ) :
    rkStep F Δt a b m (updateCoord x w val) v = rkStep F Δt a b m x v :=
  rkStep_updateCoord_of_lt_edist hF Δt a b
    (lt_of_lt_of_le (Nat.cast_lt.mpr hm) (four_le_edist_of_dg0_dg2 hv hw)) x val

/-- Assembly of an $N$-DG inverter-based voltage-control `NetworkedMDP` on any finite network graph
`G : SimpleGraph ι` with local DG state spaces `S`, observation maps `obs : ∀ i, S i →
DGObservation`, voltage-reference action spaces `ℝ`, and stage reward `dgStageReward`. -/
@[expose] noncomputable def dgVoltageControlMDP {ι : Type*} [Fintype ι] (G : SimpleGraph ι)
    (S : ι → Type*) [∀ i, MeasurableSpace (S i)]
    (obs : ∀ i, S i → DGObservation) (hobs : ∀ i, Measurable (obs i))
    (localTrans : ∀ i, Kernel ((∀ j : hopNeighborhood G i 1, S j) × ℝ) (S i))
    [hMarkov : ∀ i, IsMarkovKernel (localTrans i)]
    (γ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    NetworkedMDP ι S (fun _ ↦ DGObservation) (fun _ ↦ ℝ) where
  graph := G
  obs := obs
  measurable_obs := hobs
  localTrans := localTrans
  isMarkov_localTrans := hMarkov
  stageReward _ := dgStageReward
  measurable_stageReward _ := measurable_dgStageReward
  discount := γ
  discount_nonneg := hγ₀
  discount_lt_one := hγ₁

private lemma measurable_dgObservation_mk {α : Type*} [MeasurableSpace α]
    {f₀ f₁ f₂ f₃ f₄ f₅ f₆ f₇ f₈ : α → ℝ}
    (h₀ : Measurable f₀) (h₁ : Measurable f₁) (h₂ : Measurable f₂)
    (h₃ : Measurable f₃) (h₄ : Measurable f₄) (h₅ : Measurable f₅)
    (h₆ : Measurable f₆) (h₇ : Measurable f₇) (h₈ : Measurable f₈) :
    Measurable (fun x ↦ DGObservation.mk (f₀ x) (f₁ x) (f₂ x) (f₃ x) (f₄ x) (f₅ x)
      (f₆ x) (f₇ x) (f₈ x)) := by
  have hvec : Measurable (fun x ↦ ![f₀ x, f₁ x, f₂ x, f₃ x, f₄ x, f₅ x, f₆ x, f₇ x, f₈ x]) := by
    rw [measurable_pi_iff]; intro k; fin_cases k <;> assumption
  exact dgObservationMeasurableEquiv.symm.measurable.comp hvec

/-- Concrete unconditional instantiation of `dgVoltageControlMDP` on any finite graph `G` with
droop-coupled bus voltage dynamics driven by neighbor bus voltages and local secondary voltage
reference $V_{mi} \in \mathbb{R}$. -/
@[expose] noncomputable def canonicalDGVoltageMDP {ι : Type*} [Fintype ι] (G : SimpleGraph ι)
    (γ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    NetworkedMDP ι (fun _ ↦ DGObservation) (fun _ ↦ DGObservation) (fun _ ↦ ℝ) :=
  dgVoltageControlMDP G (fun _ ↦ DGObservation) (fun _ ↦ id) (fun _ ↦ measurable_id)
    (fun i ↦ Kernel.deterministic
      (fun p : (∀ j : hopNeighborhood G i 1, DGObservation) × ℝ ↦
        let oi := p.1 ⟨i, self_mem_hopNeighborhood G i 1⟩
        let vCoupled := (∑ j : hopNeighborhood G i 1, (p.1 j).vod) /
          ((hopNeighborhood G i 1).card : ℝ)
        { oi with
          vod := (1 / 2 : ℝ) * p.2 + (1 / 2 : ℝ) * vCoupled
          voq := (1 / 2 : ℝ) * oi.voq })
      (by
        let ii : hopNeighborhood G i 1 := ⟨i, self_mem_hopNeighborhood G i 1⟩
        have hself : Measurable
            (fun p : (∀ j : hopNeighborhood G i 1, DGObservation) × ℝ ↦ p.1 ii) :=
          (measurable_pi_apply ii).comp measurable_fst
        have hcoord : ∀ k : Fin 9, Measurable
            (fun p : (∀ j : hopNeighborhood G i 1, DGObservation) × ℝ ↦
              dgObservationEquiv (p.1 ii) k) :=
          fun k ↦ ((measurable_pi_apply k).comp dgObservationMeasurableEquiv.measurable).comp hself
        have hsum : Measurable (fun p : (∀ j : hopNeighborhood G i 1, DGObservation) × ℝ ↦
            (∑ j : hopNeighborhood G i 1, (p.1 j).vod) / ((hopNeighborhood G i 1).card : ℝ)) :=
          (Finset.measurable_sum Finset.univ fun j _ ↦
            measurable_vod.comp ((measurable_pi_apply j).comp measurable_fst)).div_const _
        exact measurable_dgObservation_mk (hcoord 0) (hcoord 1) (hcoord 2) (hcoord 3)
          (hcoord 4) (hcoord 5) (hcoord 6)
          ((measurable_const.mul measurable_snd).add (measurable_const.mul hsum))
          (measurable_const.mul (measurable_voq.comp hself))))
    γ hγ₀ hγ₁

/-- Every instantiation of `dgVoltageControlMDP` has global stage rewards bounded in magnitude by
$10$, guaranteeing summability and linearity of `discountedObjective`. -/
theorem dgVoltageControlMDP_discountedObjective_eq_sum {ι : Type*} [Fintype ι]
    (G : SimpleGraph ι) (S : ι → Type*) [∀ i, MeasurableSpace (S i)]
    (obs : ∀ i, S i → DGObservation) (hobs : ∀ i, Measurable (obs i))
    (localTrans : ∀ i, Kernel ((∀ j : hopNeighborhood G i 1, S j) × ℝ) (S i))
    [∀ i, IsMarkovKernel (localTrans i)] (γ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (μ₀ : Measure (∀ i, S i)) [IsProbabilityMeasure μ₀]
    (π : LocalizedPolicy ι (fun _ ↦ DGObservation) (fun _ ↦ ℝ)) :
    (dgVoltageControlMDP G S obs hobs localTrans γ hγ₀ hγ₁).discountedObjective μ₀ π =
      (∑ i, (dgVoltageControlMDP G S obs hobs localTrans γ hγ₀ hγ₁).individualDiscountedReturn
        μ₀ π i) / (Fintype.card ι : ℝ) :=
  (dgVoltageControlMDP G S obs hobs localTrans γ hγ₀ hγ₁)
    |>.discountedObjective_eq_sum_individualDiscountedReturn μ₀ π
      (fun _ o a ↦ abs_dgStageReward_le_ten o a)

end DerivativeGraphLocality

end Papers.arxiv_2312_04371
