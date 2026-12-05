module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shenghua Li, Maximilien Gadouleau, Jiaojiao
   Wang, Dabin Zheng, "A New Centralized Multi-Node Repair Scheme of MSR codes with
   Error-Correcting Capability", arXiv:2309.15668 (v1), https://arxiv.org/abs/2309.15668.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.ArrayCode
public import Mathlib.Data.ZMod.Basic

/-!
# Centralized Multi-Node Repair Definitions and Scheme Soundness

This module formalizes the foundational definitions of Section I (*Introduction / Cut-set Bounds*)
and Section II (*Proposed Repair Framework*) of Shenghua Li, Maximilien Gadouleau, Jiaojiao Wang,
and Dabin Zheng, *"A New Centralized Multi-Node Repair Scheme of MSR codes with Error-Correcting
Capability"* (`arXiv:2309.15668v1`):

* **$s$-ary sub-packetization coordinates** (`SubpacketCoord n s := Fin n → ZMod s`), single-digit
  replacement `replaceDigit` ($a(i; u)$), multi-digit replacement `replaceDigits`
  ($a(i_1, \dots, i_h; u_1, \dots, u_h)$), and standard basis vectors `stdBasisVec` ($e_a$).
* **Repair bandwidth** (`repairBandwidth`, Eq. (1) `\label{repair}`), universally error-resilient
  (UER) multi-node repair (`HasUERMultiNodeRepair`), coordinate-access UER repair
  (`HasUERCoordinateAccessRepair`), UER $(h, d)$-optimal repair (`HasUEROptimalRepairProperty`),
  and UER $(h, d)$-optimal access (`HasUEROptimalAccessProperty`), together with the minimax UER
  repair bandwidths `uerPairRepairBandwidth` ($\beta(\mathcal{E}, \mathcal{R}, e)$) and
  `uerRepairBandwidth` ($\beta(h, d, e)$, Eq. (3) `\label{defhde}`).
* **Definition 1** (`CentralizedRepairScheme`, `\label{def1}`, Eq. (6) `\label{scheme}`): grouped
  centralized multi-node repair scheme divided into $a$ groups recovering $l' = l / a$ coordinates
  per failed node per group via a $(d, d - 2e)$ MDS helper array code, together with unique MDS
  error correction (`mds_unique_of_error_le`) and soundness
  (`CentralizedRepairScheme.hasUERMultiNodeRepair`).
-/

@[expose] public section

namespace Papers.arxiv_2309_15668

open TauCeti

/-! ### Sub-packetization coordinates and $s$-ary digit replacement -/

/-- The sub-packetization coordinate space $\mathbb{Z}_s^n$ representing the $s$-ary expansion
$(a_n, \dots, a_1)$ of length $n$ for $a \in [0, s^n - 1]$. -/
abbrev SubpacketCoord (n s : ℕ) : Type := Fin n → ZMod s

/-- The sub-packetization level $l = |\mathbb{Z}_s^n|$ equals $s^n$. -/
theorem card_subpacketCoord (n s : ℕ) [NeZero s] :
    Fintype.card (SubpacketCoord n s) = s ^ n := by
  simp [SubpacketCoord, ZMod.card]

/-- Bijection between `[0, s^n - 1]` (`Fin (s ^ n)`) and $s$-ary digit tuples
`SubpacketCoord n s`. -/
noncomputable def sAryEquiv (n s : ℕ) [NeZero s] : Fin (s ^ n) ≃ SubpacketCoord n s :=
  (Fintype.equivFinOfCardEq (card_subpacketCoord n s)).symm

/-- Single-digit replacement $a(i; u)$ replacing the $i$-th digit of $a \in \mathbb{Z}_s^n$ by
$u \in \mathbb{Z}_s$. -/
def replaceDigit {n s : ℕ} (a : SubpacketCoord n s) (i : Fin n) (u : ZMod s) :
    SubpacketCoord n s :=
  Function.update a i u

@[simp]
theorem replaceDigit_same {n s : ℕ} (a : SubpacketCoord n s) (i : Fin n) (u : ZMod s) :
    replaceDigit a i u i = u := by
  simp [replaceDigit]

@[simp]
theorem replaceDigit_of_ne {n s : ℕ} (a : SubpacketCoord n s) {i j : Fin n} (u : ZMod s)
    (h : j ≠ i) : replaceDigit a i u j = a j := by
  simp [replaceDigit, h]

@[simp]
theorem replaceDigit_self {n s : ℕ} (a : SubpacketCoord n s) (i : Fin n) :
    replaceDigit a i (a i) = a := by
  ext j
  by_cases h : j = i
  · subst h; simp
  · simp [h]

@[simp]
theorem replaceDigit_replaceDigit_same {n s : ℕ} (a : SubpacketCoord n s) (i : Fin n)
    (u v : ZMod s) : replaceDigit (replaceDigit a i u) i v = replaceDigit a i v := by
  simp [replaceDigit]

theorem replaceDigit_comm {n s : ℕ} (a : SubpacketCoord n s) {i j : Fin n} (hij : i ≠ j)
    (u v : ZMod s) :
    replaceDigit (replaceDigit a i u) j v = replaceDigit (replaceDigit a j v) i u := by
  simpa [replaceDigit] using Function.update_comm hij u v a

/-- Multi-digit replacement $a(i_1, \dots, i_h; u_1, \dots, u_h)$ replacing the $\iota(b)$-th digit
of $a \in \mathbb{Z}_s^n$ by $u_b \in \mathbb{Z}_s$ for each $b \in \text{Fin } h$, and leaving
all other digits of $a$ unchanged. -/
noncomputable def replaceDigits {n s h : ℕ} (a : SubpacketCoord n s) (ι : Fin h ↪ Fin n)
    (u : Fin h → ZMod s) : SubpacketCoord n s :=
  fun i ↦
    @dite _ (∃ b : Fin h, ι b = i) (Classical.propDecidable _)
      (fun hi ↦ u hi.choose) (fun _ ↦ a i)

@[simp]
theorem replaceDigits_apply_at {n s h : ℕ} (a : SubpacketCoord n s) (ι : Fin h ↪ Fin n)
    (u : Fin h → ZMod s) (b : Fin h) :
    replaceDigits a ι u (ι b) = u b := by
  classical
  dsimp only [replaceDigits]
  split_ifs with h'
  · exact congrArg u (ι.injective h'.choose_spec)
  · exact absurd ⟨b, rfl⟩ h'

@[simp]
theorem replaceDigits_apply_of_forall_ne {n s h : ℕ} (a : SubpacketCoord n s) (ι : Fin h ↪ Fin n)
    (u : Fin h → ZMod s) {i : Fin n} (hi : ∀ b : Fin h, ι b ≠ i) :
    replaceDigits a ι u i = a i := by
  classical
  dsimp only [replaceDigits]
  split_ifs with h'
  · rcases h' with ⟨b, rfl⟩
    exact absurd rfl (hi b)
  · rfl

@[simp]
theorem replaceDigits_idem {n s h : ℕ} (a : SubpacketCoord n s) (ι : Fin h ↪ Fin n)
    (u v : Fin h → ZMod s) :
    replaceDigits (replaceDigits a ι u) ι v = replaceDigits a ι v := by
  classical
  ext i
  by_cases hi : ∃ b : Fin h, ι b = i
  · rcases hi with ⟨b, rfl⟩
    simp
  · have hforall : ∀ b : Fin h, ι b ≠ i := fun b hb ↦ hi ⟨b, hb⟩
    simp [hforall]

theorem replaceDigits_self {n s h : ℕ} (a : SubpacketCoord n s) (ι : Fin h ↪ Fin n) :
    replaceDigits a ι (fun b ↦ a (ι b)) = a := by
  classical
  ext i
  by_cases hi : ∃ b : Fin h, ι b = i
  · rcases hi with ⟨b, rfl⟩
    simp
  · have hforall : ∀ b : Fin h, ι b ≠ i := fun b hb ↦ hi ⟨b, hb⟩
    simp [hforall]

/-- The standard basis vector $e_a \in \mathbb{F}^\alpha$ with $1$ at coordinate $a$ and $0$
elsewhere. -/
def stdBasisVec (F : Type*) [Semiring F] {α : Type*} [DecidableEq α] (a : α) : α → F :=
  Pi.single a 1

@[simp]
theorem stdBasisVec_self (F : Type*) [Semiring F] {α : Type*} [DecidableEq α] (a : α) :
    stdBasisVec F a a = 1 :=
  Pi.single_eq_same a 1

@[simp]
theorem stdBasisVec_of_ne (F : Type*) [Semiring F] {α : Type*} [DecidableEq α] {a b : α}
    (h : b ≠ a) : stdBasisVec F a b = 0 :=
  Pi.single_eq_of_ne h 1

/-! ### Repair bandwidth, UER multi-node repair, optimal access, and Definition 1 -/

/-- Equation (1) (`\label{repair}`): the repair bandwidth $\beta(\mathcal{E}, \mathcal{R}) =
\sum_{j \in \mathcal{R}} \beta_j$ when $\beta_j$ symbols are downloaded from helper node
$j \in \mathcal{R}$. -/
def repairBandwidth {ν : Type*} {R : Set ν} [Fintype R] (β : R → ℕ) : ℕ :=
  ∑ j : R, β j

@[simp]
theorem repairBandwidth_eq_sum {ν : Type*} {R : Set ν} [Fintype R] (β : R → ℕ) :
    repairBandwidth β = ∑ j : R, β j := rfl

/-- Universally error-resilient (UER) multi-node centralized repair of failed node set `E` from
helper node set `R` downloading `β i` symbols from each helper node `i ∈ R` and correcting up to
`e` erroneous helper nodes in `R`. -/
def HasUERMultiNodeRepair {F ν α : Type*} [AddGroup F] (C : Set (ν → (α → F)))
    (E R : Set ν) (e : ℕ) (β : R → ℕ) : Prop :=
  Disjoint E R ∧
    ∃ (download : ∀ i : R, (α → F) → (Fin (β i) → F))
      (recover : (∀ i : R, Fin (β i) → F) → (E → (α → F))),
      ∀ c ∈ C, ∀ err : ∀ i : R, Fin (β i) → F,
        {i : R | err i ≠ 0}.ncard ≤ e →
          recover (fun i ↦ download i (c i.1) + err i) = fun i : E ↦ c i.1

theorem hasUERMultiNodeRepair_def {F ν α : Type*} [AddGroup F] (C : Set (ν → (α → F)))
    (E R : Set ν) (e : ℕ) (β : R → ℕ) :
    HasUERMultiNodeRepair C E R e β ↔
      Disjoint E R ∧
        ∃ (download : ∀ i : R, (α → F) → (Fin (β i) → F))
          (recover : (∀ i : R, Fin (β i) → F) → (E → (α → F))),
          ∀ c ∈ C, ∀ err : ∀ i : R, Fin (β i) → F,
            {i : R | err i ≠ 0}.ncard ≤ e →
              recover (fun i ↦ download i (c i.1) + err i) = fun i : E ↦ c i.1 :=
  Iff.rfl

theorem HasUERMultiNodeRepair.disjoint {F ν α : Type*} [AddGroup F] {C : Set (ν → (α → F))}
    {E R : Set ν} {e : ℕ} {β : R → ℕ} (h : HasUERMultiNodeRepair C E R e β) :
    Disjoint E R :=
  h.1

/-- Coordinate-access (optimal-access) UER multi-node centralized repair of failed node set `E`
from helper node set `R`, where each helper node `i ∈ R` transmits `β i` raw coordinates specified
by an injective coordinate map `accessIdx i : Fin (β i) ↪ α` (so the number of symbols accessed
equals the number of symbols downloaded) and the repair center recovers `E` under up to `e`
erroneous helper nodes. -/
def HasUERCoordinateAccessRepair {F ν α : Type*} [AddGroup F] (C : Set (ν → (α → F)))
    (E R : Set ν) (e : ℕ) (β : R → ℕ) : Prop :=
  Disjoint E R ∧
    ∃ (accessIdx : ∀ i : R, Fin (β i) ↪ α)
      (recover : (∀ i : R, Fin (β i) → F) → (E → (α → F))),
      ∀ c ∈ C, ∀ err : ∀ i : R, Fin (β i) → F,
        {i : R | err i ≠ 0}.ncard ≤ e →
          recover (fun i ↦ (fun k ↦ c i.1 (accessIdx i k)) + err i) = fun i : E ↦ c i.1

theorem hasUERCoordinateAccessRepair_def {F ν α : Type*} [AddGroup F] (C : Set (ν → (α → F)))
    (E R : Set ν) (e : ℕ) (β : R → ℕ) :
    HasUERCoordinateAccessRepair C E R e β ↔
      Disjoint E R ∧
        ∃ (accessIdx : ∀ i : R, Fin (β i) ↪ α)
          (recover : (∀ i : R, Fin (β i) → F) → (E → (α → F))),
          ∀ c ∈ C, ∀ err : ∀ i : R, Fin (β i) → F,
            {i : R | err i ≠ 0}.ncard ≤ e →
              recover (fun i ↦ (fun k ↦ c i.1 (accessIdx i k)) + err i) = fun i : E ↦ c i.1 :=
  Iff.rfl

/-- Every coordinate-access UER multi-node repair scheme is in particular a UER multi-node repair
scheme with the same per-helper download counts `β`. -/
theorem HasUERCoordinateAccessRepair.hasUERMultiNodeRepair {F ν α : Type*} [AddGroup F]
    {C : Set (ν → (α → F))} {E R : Set ν} {e : ℕ} {β : R → ℕ}
    (h : HasUERCoordinateAccessRepair C E R e β) :
    HasUERMultiNodeRepair C E R e β := by
  rcases h with ⟨hdisj, accessIdx, recover, hrec⟩
  exact ⟨hdisj, fun i v k ↦ v (accessIdx i k), recover, hrec⟩

/-- The UER $(h, d)$-optimal repair property (Section I.A, Eq. (4) `\label{cut-bound2}`): an
$(n, k, l)$ MDS array code `C` has the UER $(h, d)$-optimal repair property for up to `e` erroneous
helper nodes when $1 \le h$, $k + 2e \le d \le n - h$, and every set `E` of $h$ failed nodes can be
repaired from every disjoint set `R` of $d$ helper nodes against up to $e$ helper node errors with
total repair bandwidth achieving the cut-set bound
$(d - 2e - k + h) \sum_{i \in R} \beta_i = d h l$. -/
def HasUEROptimalRepairProperty {F ν α : Type*} [Field F] [Fintype ν] [Fintype α]
    (C : LinearArrayCode F ν α) (k h d e : ℕ) : Prop :=
  IsMDSArrayCode C k ∧ 1 ≤ h ∧ k + 2 * e ≤ d ∧ d + h ≤ Fintype.card ν ∧
    ∀ (E R : Set ν) [Fintype R],
      E.ncard = h → R.ncard = d → Disjoint E R →
        ∃ β : R → ℕ,
          HasUERMultiNodeRepair (C : Set (ν → (α → F))) E R e β ∧
            (d - 2 * e - k + h) * (∑ i : R, β i) = d * h * Fintype.card α

theorem hasUEROptimalRepairProperty_def {F ν α : Type*} [Field F] [Fintype ν] [Fintype α]
    (C : LinearArrayCode F ν α) (k h d e : ℕ) :
    HasUEROptimalRepairProperty C k h d e ↔
      IsMDSArrayCode C k ∧ 1 ≤ h ∧ k + 2 * e ≤ d ∧ d + h ≤ Fintype.card ν ∧
        ∀ (E R : Set ν) [Fintype R],
          E.ncard = h → R.ncard = d → Disjoint E R →
            ∃ β : R → ℕ,
              HasUERMultiNodeRepair (C : Set (ν → (α → F))) E R e β ∧
                (d - 2 * e - k + h) * (∑ i : R, β i) = d * h * Fintype.card α :=
  Iff.rfl

/-- The UER $(h, d)$-optimal access property (Section I.A & Section IV, Theorem 3 `\label{UER2}`):
an $(n, k, l)$ MDS array code `C` has the UER $(h, d)$-optimal access property for up to `e`
erroneous helper nodes when every set `E` of $h$ failed nodes can be repaired by direct coordinate
access from every disjoint set `R` of $d$ helper nodes against up to $e$ helper node errors with
total accessed (and downloaded) symbols achieving the cut-set bound
$(d - 2e - k + h) \sum_{i \in R} \beta_i = d h l$. -/
def HasUEROptimalAccessProperty {F ν α : Type*} [Field F] [Fintype ν] [Fintype α]
    (C : LinearArrayCode F ν α) (k h d e : ℕ) : Prop :=
  IsMDSArrayCode C k ∧ 1 ≤ h ∧ k + 2 * e ≤ d ∧ d + h ≤ Fintype.card ν ∧
    ∀ (E R : Set ν) [Fintype R],
      E.ncard = h → R.ncard = d → Disjoint E R →
        ∃ β : R → ℕ,
          HasUERCoordinateAccessRepair (C : Set (ν → (α → F))) E R e β ∧
            (d - 2 * e - k + h) * (∑ i : R, β i) = d * h * Fintype.card α

theorem hasUEROptimalAccessProperty_def {F ν α : Type*} [Field F] [Fintype ν] [Fintype α]
    (C : LinearArrayCode F ν α) (k h d e : ℕ) :
    HasUEROptimalAccessProperty C k h d e ↔
      IsMDSArrayCode C k ∧ 1 ≤ h ∧ k + 2 * e ≤ d ∧ d + h ≤ Fintype.card ν ∧
        ∀ (E R : Set ν) [Fintype R],
          E.ncard = h → R.ncard = d → Disjoint E R →
            ∃ β : R → ℕ,
              HasUERCoordinateAccessRepair (C : Set (ν → (α → F))) E R e β ∧
                (d - 2 * e - k + h) * (∑ i : R, β i) = d * h * Fintype.card α :=
  Iff.rfl

/-- The UER $(h, d)$-optimal access property implies the UER $(h, d)$-optimal repair property. -/
theorem HasUEROptimalAccessProperty.hasUEROptimalRepairProperty {F ν α : Type*} [Field F]
    [Fintype ν] [Fintype α] {C : LinearArrayCode F ν α} {k h d e : ℕ}
    (hacc : HasUEROptimalAccessProperty C k h d e) :
    HasUEROptimalRepairProperty C k h d e := by
  rcases hacc with ⟨hmds, hh, hkd, hdh, hrep⟩
  refine ⟨hmds, hh, hkd, hdh, fun E R _ hE hR hdisj ↦ ?_⟩
  obtain ⟨β, hacc', hbw⟩ := hrep E R hE hR hdisj
  exact ⟨β, hacc'.hasUERMultiNodeRepair, hbw⟩

/-- Minimum UER repair bandwidth $\beta(\mathcal{E}, \mathcal{R}, e)$ (Section I.A, line 166)
over all UER repair schemes for failed set `E` from helper set `R` tolerating `e` erroneous
helper nodes (defaulting to `0` when no such repair scheme exists). -/
noncomputable def uerPairRepairBandwidth {F ν α : Type*} [AddGroup F] (C : Set (ν → (α → F)))
    (E R : Set ν) [Fintype R] (e : ℕ) : ℕ :=
  sInf {B : ℕ | ∃ β : R → ℕ, HasUERMultiNodeRepair C E R e β ∧ repairBandwidth β = B}

theorem uerPairRepairBandwidth_def {F ν α : Type*} [AddGroup F] (C : Set (ν → (α → F)))
    (E R : Set ν) [Fintype R] (e : ℕ) :
    uerPairRepairBandwidth C E R e =
      sInf {B : ℕ | ∃ β : R → ℕ, HasUERMultiNodeRepair C E R e β ∧ repairBandwidth β = B} :=
  rfl

/-- The universally error-resilient (UER) $(h, d)$-repair bandwidth $\beta(h, d, e)$
(Section I.A, Eq. (3) `\label{defhde}`): maximum of $\beta(\mathcal{E}, \mathcal{R}, e)$ over
all disjoint $h$-subsets $\mathcal{E}$ and $d$-subsets $\mathcal{R}$. -/
noncomputable def uerRepairBandwidth {F ν α : Type*} [AddGroup F]
    (C : Set (ν → (α → F))) (h d e : ℕ) : ℕ :=
  sSup {B : ℕ | ∃ (E R : Set ν) (_ : Fintype R),
    E.ncard = h ∧ R.ncard = d ∧ Disjoint E R ∧ uerPairRepairBandwidth C E R e = B}

theorem uerRepairBandwidth_def {F ν α : Type*} [AddGroup F]
    (C : Set (ν → (α → F))) (h d e : ℕ) :
    uerRepairBandwidth C h d e =
      sSup {B : ℕ | ∃ (E R : Set ν) (_ : Fintype R),
        E.ncard = h ∧ R.ncard = d ∧ Disjoint E R ∧ uerPairRepairBandwidth C E R e = B} :=
  rfl

/-- **Definition 1** (`\label{def1}`, `\label{scheme}`): A grouped centralized repair scheme for
an $(n, k, l)$ array code `C` over `F` repairing a failed node set `E` (`|E| = h`) from a disjoint
helper node set `R` (`|R| = d`) with error-correcting capability against `e` erroneous helper
nodes. The coordinates `α` of each failed node are partitioned into `a` groups (`j : GroupIdx`)
of size `l'` (`x : GroupCoord`, with `l = a * l'`) via `groupCoordEquiv`, and in each group `j`:
1. The downloaded helper vectors `(f i j (c i))_{i ∈ R}` belong to a `(d, d - 2e)` MDS array code
   `helperCode j` over `R`;
2. The group recovery function `g j` reconstructs the `l'` coordinates of all failed nodes
   `i ∈ E` in group `j` from the uncorrupted helper downloads `(f i j (c i))_{i ∈ R}`. -/
structure CentralizedRepairScheme {F ν α : Type*} [Field F] [Fintype ν] [Fintype α]
    (C : LinearArrayCode F ν α) (E R : Set ν) [Fintype R] (e : ℕ) where
  /-- Index type of the $a$ repair groups ($j \in [a]$). -/
  GroupIdx : Type
  [instFintypeGroup : Fintype GroupIdx]
  [instNonemptyGroup : Nonempty GroupIdx]
  /-- Index type of the $l'$ coordinates recovered per failed node in each group. -/
  GroupCoord : Type
  [instFintypeGroupCoord : Fintype GroupCoord]
  [instNonemptyGroupCoord : Nonempty GroupCoord]
  /-- Number of symbols $\beta'_{i, j}$ downloaded from helper node $i \in \mathcal{R}$ in group $j$
  (uniform width `dlWidth j` for the $(d, d - 2e)$ helper array code in group $j$). -/
  dlWidth : GroupIdx → ℕ
  /-- Partition of each failed node's $l$ coordinates into $a$ groups of $l'$ coordinates
  (Eq. (5) `\label{sum_m}`: $\bigcup_{j=1}^a m_{b, j} = \{c_{i_b, 0}, \dots, c_{i_b, l-1}\}$). -/
  groupCoordEquiv : E → (GroupIdx × GroupCoord ≃ α)
  /-- Helper download functions $f_{i, j} : \mathbb{F}^l \to \mathbb{F}^{\beta'_{i, j}}$. -/
  f : ∀ (_ : R) (j : GroupIdx), (α → F) → (Fin (dlWidth j) → F)
  /-- The $(d, d - 2e)$ helper array code in group $j$. -/
  helperCode : ∀ j : GroupIdx, LinearArrayCode F R (Fin (dlWidth j))
  /-- Condition 1) of Definition 1: the helper code in each group $j$ is a $(d, d - 2e)$ MDS
  array code, and for every codeword $c \in \mathcal{C}$, the helper downloads belong to
  `helperCode j`. -/
  helperCode_isMDS : ∀ j : GroupIdx, IsMDSArrayCode (helperCode j) (Fintype.card R - 2 * e)
  f_mem_helperCode : ∀ c ∈ C, ∀ j : GroupIdx,
    (fun i : R ↦ f i j (c i.1)) ∈ helperCode j
  /-- Group recovery functions $g_j$ reconstructing the $h l'$ failed-node coordinates in group $j$
  from the group-$j$ helper vector. -/
  g : ∀ j : GroupIdx, (R → Fin (dlWidth j) → F) → (E → GroupCoord → F)
  /-- Condition 2) of Definition 1: $g_j$ recovers the group-$j$ coordinates of all failed nodes
  $i \in \mathcal{E}$. -/
  g_recover : ∀ c ∈ C, ∀ j : GroupIdx, ∀ i : E, ∀ x : GroupCoord,
    g j (fun r : R ↦ f r j (c r.1)) i x = c i.1 (groupCoordEquiv i (j, x))

attribute [local instance] CentralizedRepairScheme.instFintypeGroup
attribute [local instance] CentralizedRepairScheme.instNonemptyGroup
attribute [local instance] CentralizedRepairScheme.instFintypeGroupCoord
attribute [local instance] CentralizedRepairScheme.instNonemptyGroupCoord

/-- Equation (5) (`\label{sum_m}`) & Condition 2) of Definition 1: for any failed node $i \in E$,
the union of the coordinate sets recovered across the $a$ groups is the entire coordinate set
$\alpha$, with $l = a \cdot l'$. -/
theorem CentralizedRepairScheme.card_alpha_eq_mul {F ν α : Type*} [Field F] [Fintype ν]
    [Fintype α] {C : LinearArrayCode F ν α} {E R : Set ν} [Fintype R] {e : ℕ}
    (S : CentralizedRepairScheme C E R e) (i : E) :
    Fintype.card α = Fintype.card S.GroupIdx * Fintype.card S.GroupCoord := by
  rw [← Fintype.card_prod, Fintype.card_congr (S.groupCoordEquiv i)]

/-- Number of symbols $\beta_i = \sum_{j=1}^a \beta'_{i, j}$ downloaded from helper node
$i \in \mathcal{R}$ across all groups in a `CentralizedRepairScheme`. -/
def CentralizedRepairScheme.nodeBandwidth {F ν α : Type*} [Field F] [Fintype ν] [Fintype α]
    {C : LinearArrayCode F ν α} {E R : Set ν} [Fintype R] {e : ℕ}
    (S : CentralizedRepairScheme C E R e) (_ : R) : ℕ :=
  ∑ j : S.GroupIdx, S.dlWidth j

/-- Equation (6) (`\label{scheme}`) in Definition 1: the total repair bandwidth of the scheme is
$\sum_{j=1}^a \sum_{i \in \mathcal{R}} \beta'_{i, j}$, which equals
$\sum_{i \in \mathcal{R}} \beta_i$. -/
def CentralizedRepairScheme.totalBandwidth {F ν α : Type*} [Field F] [Fintype ν] [Fintype α]
    {C : LinearArrayCode F ν α} {E R : Set ν} [Fintype R] {e : ℕ}
    (S : CentralizedRepairScheme C E R e) : ℕ :=
  ∑ j : S.GroupIdx, ∑ _i : R, S.dlWidth j

theorem CentralizedRepairScheme.totalBandwidth_eq_repairBandwidth {F ν α : Type*} [Field F]
    [Fintype ν] [Fintype α] {C : LinearArrayCode F ν α} {E R : Set ν} [Fintype R] {e : ℕ}
    (S : CentralizedRepairScheme C E R e) :
    S.totalBandwidth = repairBandwidth S.nodeBandwidth := by
  simp only [totalBandwidth, repairBandwidth, nodeBandwidth]
  exact Finset.sum_comm

/-- Unique error-correction property of a $(d, d - 2e)$ MDS array code: any two codewords
$y_1, y_2$ of a $(d, d - 2e)$ MDS array code over $R$ ($|R| = d$) that can both be corrupted into
the same received array by errors on at most $e$ nodes must be equal ($y_1 = y_2$). -/
theorem mds_unique_of_error_le {F ρ β : Type*} [Field F] [Fintype ρ]
    {D : LinearArrayCode F ρ β} {e : ℕ}
    (hmds : IsMDSArrayCode D (Fintype.card ρ - 2 * e))
    {y₁ y₂ : ρ → (β → F)} (hy₁ : y₁ ∈ D) (hy₂ : y₂ ∈ D)
    {err₁ err₂ : ρ → (β → F)}
    (herr₁ : {i : ρ | err₁ i ≠ 0}.ncard ≤ e)
    (herr₂ : {i : ρ | err₂ i ≠ 0}.ncard ≤ e)
    (heq : y₁ + err₁ = y₂ + err₂) : y₁ = y₂ := by
  let Fset : Set ρ := {i : ρ | err₁ i ≠ 0} ∪ {i : ρ | err₂ i ≠ 0}
  have hFset_le_2e : Fset.ncard ≤ 2 * e := by
    have hunion : Fset.ncard ≤ {i : ρ | err₁ i ≠ 0}.ncard + {i : ρ | err₂ i ≠ 0}.ncard :=
      Set.ncard_union_le _ _
    omega
  have hcard_le : Fset.ncard ≤ Fintype.card ρ := by
    have huniv : (Set.univ : Set ρ).ncard = Fintype.card ρ := by simp
    exact huniv ▸ Set.ncard_le_ncard (Set.subset_univ Fset)
  have hFset : Fset.ncard ≤ Fintype.card ρ - (Fintype.card ρ - 2 * e) := by omega
  have hdiff_mem : y₁ - y₂ ∈ D := D.sub_mem hy₁ hy₂
  have hdiff_zero : ∀ i ∉ Fset, (y₁ - y₂) i = 0 := by
    intro i hi
    have h1 : err₁ i = 0 := by
      by_contra hne
      exact hi (Or.inl hne)
    have h2 : err₂ i = 0 := by
      by_contra hne
      exact hi (Or.inr hne)
    have hi_eq := congrFun heq i
    simp only [Pi.add_apply, h1, h2, add_zero] at hi_eq
    simp [Pi.sub_apply, hi_eq]
  have hsub0 := hmds.eq_zero_of_forall_notMem_eq_zero hFset hdiff_mem hdiff_zero
  exact sub_eq_zero.mp hsub0

/-- Every `CentralizedRepairScheme` (Definition 1) induces a universally error-resilient
multi-node repair procedure (`HasUERMultiNodeRepair`) for failed nodes `E` from helper nodes `R`
tolerating up to `e` erroneous helper nodes. -/
theorem CentralizedRepairScheme.hasUERMultiNodeRepair {F ν α : Type*} [Field F] [Fintype ν]
    [Fintype α] {C : LinearArrayCode F ν α} {E R : Set ν} [Fintype R] {e : ℕ}
    (S : CentralizedRepairScheme C E R e) (hdisj : Disjoint E R) :
    ∃ β : R → ℕ,
      (∀ i : R, β i = S.nodeBandwidth i) ∧
      HasUERMultiNodeRepair (C : Set (ν → (α → F))) E R e β := by
  classical
  let β : R → ℕ := S.nodeBandwidth
  let eSigma : (Σ j : S.GroupIdx, Fin (S.dlWidth j)) ≃ Fin (∑ j : S.GroupIdx, S.dlWidth j) :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma])
  let download : ∀ i : R, (α → F) → (Fin (β i) → F) :=
    fun i v k ↦ S.f i (eSigma.symm k).1 v (eSigma.symm k).2
  let decodeGroup : ∀ j : S.GroupIdx, (R → Fin (S.dlWidth j) → F) → (R → Fin (S.dlWidth j) → F) :=
    fun j recVec ↦
      if h : ∃ y ∈ S.helperCode j, {i : R | recVec i ≠ y i}.ncard ≤ e then h.choose else recVec
  let recover : (∀ i : R, Fin (β i) → F) → (E → (α → F)) :=
    fun recAll i a ↦
      let p := (S.groupCoordEquiv i).symm a
      S.g p.1 (decodeGroup p.1 (fun r k ↦ recAll r (eSigma ⟨p.1, k⟩))) i p.2
  have hrec : ∀ c ∈ C, ∀ err : ∀ i : R, Fin (β i) → F,
      {i : R | err i ≠ 0}.ncard ≤ e →
        recover (fun i ↦ download i (c i.1) + err i) = fun i : E ↦ c i.1 := by
    intro c hc err herr
    ext i a
    let p := (S.groupCoordEquiv i).symm a
    have hp : S.groupCoordEquiv i p = a := (S.groupCoordEquiv i).apply_symm_apply a
    let j := p.1
    let x := p.2
    let yTrue : R → Fin (S.dlWidth j) → F := fun r ↦ S.f r j (c r.1)
    let errJ : R → Fin (S.dlWidth j) → F := fun r k ↦ err r (eSigma ⟨j, k⟩)
    let recJ : R → Fin (S.dlWidth j) → F := fun r k ↦
      (download r (c r.1) + err r) (eSigma ⟨j, k⟩)
    have hrecJ_eq : recJ = yTrue + errJ := by
      ext r k
      have hsym : eSigma.symm (eSigma ⟨j, k⟩) = ⟨j, k⟩ := eSigma.symm_apply_apply ⟨j, k⟩
      change S.f r (eSigma.symm (eSigma ⟨j, k⟩)).1 (c r.1)
        (eSigma.symm (eSigma ⟨j, k⟩)).2 + err r (eSigma ⟨j, k⟩) =
        S.f r j (c r.1) k + err r (eSigma ⟨j, k⟩)
      rw [hsym]
    have hyTrue_mem : yTrue ∈ S.helperCode j := S.f_mem_helperCode c hc j
    have herrJ_sub : {r : R | recJ r ≠ yTrue r} ⊆ {r : R | err r ≠ 0} := by
      intro r hr
      simp only [Set.mem_ofPred_eq, hrecJ_eq] at hr ⊢
      intro herr0
      apply hr
      ext k
      have herrJk : errJ r k = 0 := by
        change err r (eSigma ⟨j, k⟩) = 0
        rw [herr0]
        rfl
      simp [herrJk]
    have herrJ_le : {r : R | recJ r ≠ yTrue r}.ncard ≤ e :=
      (Set.ncard_le_ncard herrJ_sub (Set.toFinite _)).trans herr
    have hex : ∃ y ∈ S.helperCode j, {r : R | recJ r ≠ y r}.ncard ≤ e :=
      ⟨yTrue, hyTrue_mem, herrJ_le⟩
    have hchoose_eq : decodeGroup j recJ = yTrue := by
      simp only [decodeGroup, hex, ↓reduceDIte]
      have hmem := hex.choose_spec.1
      have hle := hex.choose_spec.2
      let errChosen : R → Fin (S.dlWidth j) → F := recJ - hex.choose
      have hChosen_sub : {r : R | errChosen r ≠ 0} = {r : R | recJ r ≠ hex.choose r} := by
        ext r
        simp [errChosen, sub_ne_zero]
      have hChosen_le : {r : R | errChosen r ≠ 0}.ncard ≤ e := by
        rwa [hChosen_sub]
      have herrJ_le' : {r : R | errJ r ≠ 0}.ncard ≤ e := by
        have hsub : {r : R | errJ r ≠ 0} = {r : R | recJ r ≠ yTrue r} := by
          ext r
          simp [hrecJ_eq]
        rwa [hsub]
      have hsum_eq : hex.choose + errChosen = yTrue + errJ := by
        ext r k
        simp [errChosen, hrecJ_eq]
      exact mds_unique_of_error_le (S.helperCode_isMDS j) hmem hyTrue_mem
        hChosen_le herrJ_le' hsum_eq
    change S.g j (decodeGroup j recJ) i x = c i.1 a
    rw [hchoose_eq, S.g_recover c hc j i x]
    exact congrArg (c i.1) hp
  exact ⟨β, fun _ ↦ rfl, hdisj, download, recover, hrec⟩

end Papers.arxiv_2309_15668
