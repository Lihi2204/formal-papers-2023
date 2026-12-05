module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anindya Bijoy Das, Aditya Ramamoorthy,
   David J. Love, Christopher G. Brinton, "Coded Matrix Computations for D2D-enabled Linearized
   Federated Learning", arXiv:2302.12305 (v1), https://arxiv.org/abs/2302.12305v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2302_12305.HomogeneousScheme

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Sum

/-!
# Heterogeneous Distributed Coded Matrix-Vector Multiplication (`arXiv:2302.12305`)

This module formalizes Section 4 of the paper: decomposing heterogeneous active and passive clients
of differing data-generation and computation capabilities $c_{ij} \ge 1$ into an equivalent
homogeneous system of $\bar{k}_A = \sum_{i=0}^{k_A - 1} c_{ij}$ virtual active and
$\bar{s} = \sum_{i=k_A}^{n - 1} c_{ij}$ virtual passive weakest-type clients (Theorem 2(a)),
establishing straggler resilience to any $\bar{s}$ virtual client failures (Theorem 2(b)) and to
any set of physical client stragglers of total capability weight at most $\bar{s}$ (Remark 2), and
verifying Example 2 (`exmpl:hetero`, Figure 2) including the $4/7$ and $3/7$ privacy data-access
fractions.

## Main declarations

* `prefixOffset`, `weightedFinEquiv`: prefix-sum bijection
  $(\Sigma k : \mathrm{Fin}\,n,\, \mathrm{Fin}\,(w\,k)) \simeq \mathrm{Fin}\,(\sum k,\, w\,k)$
  splitting each heterogeneous client into $c_{kj}$ virtual weakest-type units.
* `virtualActiveCount`, `virtualPassiveCount`, `virtualPassiveCount_lt_virtualActiveCount`:
  definitions of $\bar{k}_A$ and $\bar{s}$ and proof that per-type passive-fewer-than-active
  dominance implies $\bar{s} < \bar{k}_A$.
* `hetero_processing_time_eq`: equal processing time $(c\alpha)/(c\beta) = \alpha/\beta$ across
  heterogeneous device types.
* `heteroColumnEquiv`, `elementaryBlockColumns`, `hetero_transpose_mulVec_equiv`: Theorem 2(a)
  canonical equivalence between the heterogeneous block-column matrix $\mathbf{A}$ and the
  $\bar{k}_A$ homogeneous elementary block-columns $\bar{\mathbf{A}}_0, \dots,
  \bar{\mathbf{A}}_{\bar{k}_A - 1}$.
* `hetero_straggler_resilience`, `hetero_straggler_resilience_infinite`: Theorem 2(b) establishing
  resilience to any $\bar{s}$ virtual weakest-type stragglers.
* `physical_straggler_tolerance_of_weight_le`: Remark 2 resilience to any set of failed physical
  clients whose combined capability weight is at most $\bar{s}$.
* `example_hetero_7`: verification of Example 2 ($n = 7$, $k_A = 5$, $s = 2$, $\bar{k}_A = 7$,
  $\bar{s} = 2$, $\bar{n} = 9$, Figure 2(b) window allocations, $4/7$ vs. $3/7$ data-access
  fractions, and tolerance to two type-0 clients or one type-1 client).

## Source correspondence

* Section 4, Setup & Theorem 2(a) (`icassp_sub_edited.tex` lines 334–360): `prefixOffset`,
  `weightedFinEquiv`, `virtualActiveCount`, `virtualPassiveCount`,
  `virtualPassiveCount_lt_virtualActiveCount`, `hetero_processing_time_eq`,
  `elementaryBlockColumns`, `hetero_transpose_mulVec_equiv`.
* Section 4, Theorem 2(b) (`icassp_sub_edited.tex` lines 346–360):
  `hetero_straggler_resilience`, `hetero_straggler_resilience_infinite`.
* Section 4, Remark 2 (`icassp_sub_edited.tex` lines 363–365):
  `physical_straggler_tolerance_of_weight_le`.
* Section 4, Example 2 (`exmpl:hetero`, `hetero_7_edited.tex` lines 1–93,
  `icassp_sub_edited.tex` lines 372–376 & 412): `example_hetero_7`.
-/

public section

namespace Papers.arxiv_2302_12305

open scoped Matrix

/-- Prefix sum $m_k = \sum_{i < k} w(i)$ giving the starting virtual index of client $k$. -/
@[expose] def prefixOffset {n : ℕ} (w : Fin n → ℕ) (k : Fin n) : ℕ :=
  ∑ i ∈ Finset.univ.filter fun i : Fin n ↦ i < k, w i

/-- Helper: `prefixOffset w k + w k ≤ ∑ i : Fin n, w i`. -/
private lemma prefixOffset_add_le {n : ℕ} (w : Fin n → ℕ) (k : Fin n) :
    prefixOffset w k + w k ≤ ∑ i : Fin n, w i := by
  let S_le := Finset.univ.filter fun i : Fin n ↦ i ≤ k
  let S_lt := Finset.univ.filter fun i : Fin n ↦ i < k
  have h_eq_insert : S_le = insert k S_lt := by
    ext i
    simp only [S_le, S_lt, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    exact le_iff_eq_or_lt
  have hk_not_mem : k ∉ S_lt := by
    simp [S_lt]
  have hsum_le : ∑ i ∈ S_le, w i = prefixOffset w k + w k := by
    rw [h_eq_insert, Finset.sum_insert hk_not_mem, Nat.add_comm]
    rfl
  rw [← hsum_le]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ S_le)

/-- Helper: strict monotonicity `prefixOffset w k₁ + w k₁ ≤ prefixOffset w k₂` for `k₁ < k₂`. -/
private lemma prefixOffset_add_le_of_lt {n : ℕ} (w : Fin n → ℕ) {k₁ k₂ : Fin n} (hlt : k₁ < k₂) :
    prefixOffset w k₁ + w k₁ ≤ prefixOffset w k₂ := by
  let S_le := Finset.univ.filter fun i : Fin n ↦ i ≤ k₁
  let S_lt2 := Finset.univ.filter fun i : Fin n ↦ i < k₂
  have h_sub : S_le ⊆ S_lt2 := by
    intro i hi
    simp only [S_le, S_lt2, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact lt_of_le_of_lt hi hlt
  have h_eq_insert : S_le = insert k₁ (Finset.univ.filter fun i : Fin n ↦ i < k₁) := by
    ext i
    simp only [S_le, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    exact le_iff_eq_or_lt
  have hk_not_mem : k₁ ∉ Finset.univ.filter fun i : Fin n ↦ i < k₁ := by simp
  have hsum_le : ∑ i ∈ S_le, w i = prefixOffset w k₁ + w k₁ := by
    rw [h_eq_insert, Finset.sum_insert hk_not_mem, Nat.add_comm]
    rfl
  rw [← hsum_le]
  exact Finset.sum_le_sum_of_subset h_sub

/-- Canonical bijection $(\Sigma k : \mathrm{Fin}\,n,\, \mathrm{Fin}\,(w\,k)) \simeq
\mathrm{Fin}\,(\sum_{k=0}^{n-1} w(k))$ mapping `(k, j)` to `prefixOffset w k + j`. -/
noncomputable def weightedFinEquiv {n : ℕ} (w : Fin n → ℕ) :
    (Σ k : Fin n, Fin (w k)) ≃ Fin (∑ k : Fin n, w k) := by
  let fwd : (Σ k : Fin n, Fin (w k)) → Fin (∑ k : Fin n, w k) := fun p ↦
    ⟨prefixOffset w p.1 + p.2.val,
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left p.2.isLt _) (prefixOffset_add_le w p.1)⟩
  have hfwd_inj : Function.Injective fwd := by
    rintro ⟨k₁, j₁⟩ ⟨k₂, j₂⟩ h
    have hval : prefixOffset w k₁ + j₁.val = prefixOffset w k₂ + j₂.val := congrArg Fin.val h
    rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
    · have hle := prefixOffset_add_le_of_lt w hlt
      have hj := j₁.isLt
      omega
    · have hj : j₁ = j₂ := Fin.ext (by omega)
      subst hj
      rfl
    · have hle := prefixOffset_add_le_of_lt w hgt
      have hj := j₂.isLt
      omega
  have hcard : Fintype.card (Σ k : Fin n, Fin (w k)) = Fintype.card (Fin (∑ k : Fin n, w k)) := by
    simp [Fintype.card_sigma]
  exact Equiv.ofBijective fwd ((Fintype.bijective_iff_injective_and_card fwd).mpr ⟨hfwd_inj, hcard⟩)

/-- Forward evaluation of `weightedFinEquiv`. -/
@[simp]
theorem val_weightedFinEquiv_apply {n : ℕ} (w : Fin n → ℕ) (p : Σ k : Fin n, Fin (w k)) :
    (weightedFinEquiv w p).val = prefixOffset w p.1 + p.2.val := by
  simp [weightedFinEquiv]

/-- Total number of virtual weakest-type active clients
$\bar{k}_A = \sum_{i = 0}^{k_A - 1} c_{ij}$. -/
@[expose] def virtualActiveCount {numTypes k_A : ℕ} (cap : Fin numTypes → ℕ)
    (activeType : Fin k_A → Fin numTypes) : ℕ :=
  ∑ k : Fin k_A, cap (activeType k)

/-- Total number of virtual weakest-type passive clients
$\bar{s} = \sum_{i = k_A}^{n - 1} c_{ij}$. -/
@[expose] def virtualPassiveCount {numTypes s : ℕ} (cap : Fin numTypes → ℕ)
    (passiveType : Fin s → Fin numTypes) : ℕ :=
  ∑ j : Fin s, cap (passiveType j)

/-- **Standing dominance bound** (Section 4, line 336): if every client type $\tau$ has strictly
fewer passive clients than active clients and capability $c_\tau \ge 1$, then the total virtual
passive count satisfies $\bar{s} < \bar{k}_A$. -/
theorem virtualPassiveCount_lt_virtualActiveCount {numTypes k_A s : ℕ} (hk : 0 < k_A)
    (cap : Fin numTypes → ℕ) (hcap : ∀ τ : Fin numTypes, 1 ≤ cap τ)
    (activeType : Fin k_A → Fin numTypes) (passiveType : Fin s → Fin numTypes)
    (hdom : ∀ τ : Fin numTypes,
      (Finset.univ.filter fun j : Fin s ↦ passiveType j = τ).card <
        (Finset.univ.filter fun k : Fin k_A ↦ activeType k = τ).card) :
    virtualPassiveCount cap passiveType < virtualActiveCount cap activeType := by
  have : Nonempty (Fin numTypes) := ⟨activeType ⟨0, hk⟩⟩
  have h_active_fiber :
      virtualActiveCount cap activeType =
        ∑ τ : Fin numTypes,
          (Finset.univ.filter fun k : Fin k_A ↦ activeType k = τ).card * cap τ := by
    rw [virtualActiveCount, ← Finset.sum_fiberwise_of_maps_to (g := activeType)
      (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [Finset.sum_congr rfl (fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]),
      Finset.sum_const, smul_eq_mul]
  have h_passive_fiber :
      virtualPassiveCount cap passiveType =
        ∑ τ : Fin numTypes,
          (Finset.univ.filter fun j : Fin s ↦ passiveType j = τ).card * cap τ := by
    rw [virtualPassiveCount, ← Finset.sum_fiberwise_of_maps_to (g := passiveType)
      (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [Finset.sum_congr rfl (fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]),
      Finset.sum_const, smul_eq_mul]
  rw [h_passive_fiber, h_active_fiber]
  refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun τ _ ↦ ?_
  exact Nat.mul_lt_mul_of_pos_right (hdom τ) (hcap τ)

/-- **Processing-time equalization** (Section 4, lines 336 & 359): a device of type $\tau$
with capability $c_\tau > 0$ processes $c_\tau \alpha$ columns at speed $c_\tau \beta$ in the
same unit time $\alpha / \beta$ as a weakest-type device processing $\alpha$ columns at speed
$\beta$. -/
theorem hetero_processing_time_eq {c α : ℕ} {β : ℚ} (hc : (c : ℚ) ≠ 0) :
    ((c * α : ℕ) : ℚ) / ((c : ℚ) * β) = (α : ℚ) / β := by
  push_cast
  exact mul_div_mul_left (α : ℚ) β hc

/-- Horizontal concatenation of heterogeneous active block-columns
$\mathbf{A}_k \in F^{t \times (c_k \alpha)}$ ($0 \le k < k_A$). -/
@[expose] def assembleHeteroBlocks {F : Type*} {numTypes k_A t α : ℕ}
    (cap : Fin numTypes → ℕ) (activeType : Fin k_A → Fin numTypes)
    (A_phys : ∀ k : Fin k_A, Matrix (Fin t) (Fin (cap (activeType k) * α)) F) :
    Matrix (Fin t) (Σ k : Fin k_A, Fin (cap (activeType k) * α)) F :=
  Matrix.of fun row col ↦ A_phys col.1 row col.2

/-- Canonical column-index equivalence between heterogeneous block-columns
$\Sigma k : \mathrm{Fin}\,k_A,\, \mathrm{Fin}\,(c_k \alpha)$ and homogeneous elementary
block-columns $\mathrm{Fin}\,\bar{k}_A \times \mathrm{Fin}\,\alpha$. -/
noncomputable def heteroColumnEquiv {numTypes k_A : ℕ} (cap : Fin numTypes → ℕ)
    (activeType : Fin k_A → Fin numTypes) (α : ℕ) :
    (Σ k : Fin k_A, Fin (cap (activeType k) * α)) ≃
      Fin (virtualActiveCount cap activeType) × Fin α :=
  (Equiv.sigmaCongrRight fun k ↦
      finProdFinEquiv.symm.trans
        (Equiv.sigmaEquivProd (Fin (cap (activeType k))) (Fin α)).symm).trans
    ((@Equiv.sigmaAssoc (Fin k_A) (fun k ↦ Fin (cap (activeType k)))
        (fun _ _ ↦ Fin α)).symm.trans
      ((Equiv.sigmaEquivProd (Σ k : Fin k_A, Fin (cap (activeType k))) (Fin α)).trans
        (Equiv.prodCongrLeft fun _ ↦ weightedFinEquiv fun k ↦ cap (activeType k))))

@[simp] theorem heteroColumnEquiv_apply {numTypes k_A : ℕ} (cap : Fin numTypes → ℕ)
    (activeType : Fin k_A → Fin numTypes) (α : ℕ)
    (col : Σ k : Fin k_A, Fin (cap (activeType k) * α)) :
    heteroColumnEquiv cap activeType α col =
      ((weightedFinEquiv fun k ↦ cap (activeType k)) ⟨col.1, (finProdFinEquiv.symm col.2).1⟩,
        (finProdFinEquiv.symm col.2).2) := by rfl

/-- Elementary $\alpha$-column sub-blocks $\bar{\mathbf{A}}_0, \dots,
\bar{\mathbf{A}}_{\bar{k}_A - 1}$ obtained by splitting each $\mathbf{A}_k$ into $c_k$
equal slices of $\alpha$ columns (Theorem 2(a)). -/
noncomputable def elementaryBlockColumns {F : Type*} {numTypes k_A t α : ℕ}
    (cap : Fin numTypes → ℕ) (activeType : Fin k_A → Fin numTypes)
    (A_phys : ∀ k : Fin k_A, Matrix (Fin t) (Fin (cap (activeType k) * α)) F) :
    Fin (virtualActiveCount cap activeType) → Matrix (Fin t) (Fin α) F := fun ℓ ↦
  let p := (weightedFinEquiv fun k ↦ cap (activeType k)).symm ℓ
  Matrix.of fun row j ↦ A_phys p.1 row (finProdFinEquiv (p.2, j))

/-- **Theorem 2(a) (Matrix-vector product equivalence)**: under `heteroColumnEquiv`, the
transpose matrix-vector product $\mathbf{A}^T \mathbf{x}$ of the heterogeneous data matrix equals
that of the reduced homogeneous system of $\bar{k}_A$ elementary block-columns. -/
theorem hetero_transpose_mulVec_equiv {F : Type*} [CommSemiring F] {numTypes k_A t α : ℕ}
    (cap : Fin numTypes → ℕ) (activeType : Fin k_A → Fin numTypes)
    (A_phys : ∀ k : Fin k_A, Matrix (Fin t) (Fin (cap (activeType k) * α)) F)
    (x : Fin t → F) (col : Σ k : Fin k_A, Fin (cap (activeType k) * α)) :
    ((assembleHeteroBlocks cap activeType A_phys)ᵀ *ᵥ x) col =
      ((assembleBlockColumns (elementaryBlockColumns cap activeType A_phys))ᵀ *ᵥ x)
        (heteroColumnEquiv cap activeType α col) := by
  rcases col with ⟨k, c⟩
  simp only [Matrix.mulVec, dotProduct, assembleHeteroBlocks,
    Matrix.transpose_apply, Matrix.of_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [assembleBlockColumns_apply]
  dsimp [elementaryBlockColumns]
  rw [heteroColumnEquiv_apply, Equiv.symm_apply_apply]
  exact congrArg (· * x i) (congrArg (A_phys k i) (finProdFinEquiv.apply_symm_apply c).symm)

/-- **Theorem 2(b) (Heterogeneous straggler resilience over finite alphabets)**:
applying Algorithm 1 to the reduced homogeneous system of $\bar{k}_A$ virtual active and
$\bar{s}$ virtual passive weakest-type clients achieves resilience to any $\bar{s}$ virtual
client stragglers and recovers $\mathbf{A}^T \mathbf{x}$ identically. -/
theorem hetero_straggler_resilience {F : Type*} [Field F] {numTypes k_A s : ℕ} (hk : 0 < k_A)
    (cap : Fin numTypes → ℕ) (hcap : ∀ τ : Fin numTypes, 1 ≤ cap τ)
    (activeType : Fin k_A → Fin numTypes) (passiveType : Fin s → Fin numTypes)
    (hdom : ∀ τ : Fin numTypes,
      (Finset.univ.filter fun j : Fin s ↦ passiveType j = τ).card <
        (Finset.univ.filter fun k : Fin k_A ↦ activeType k = τ).card)
    (S : Finset F)
    (hS : (virtualActiveCount cap activeType + virtualPassiveCount cap passiveType).choose
        (virtualActiveCount cap activeType) * virtualActiveCount cap activeType < S.card) :
    let barKA := virtualActiveCount cap activeType
    let barS := virtualPassiveCount cap passiveType
    ∃ r : Fin (barKA + barS) × Fin (windowWeight barS) → F,
      ∀ (𝒞 : Finset (Fin (barKA + barS))), 𝒞.card = barKA → ∀ (e : Fin barKA ≃ 𝒞),
        (subEncodingMatrix e r).det ≠ 0 ∧
        ∀ {t α : ℕ}
          (A_phys : ∀ k : Fin k_A, Matrix (Fin t) (Fin (cap (activeType k) * α)) F)
          (x : Fin t → F) (col : Σ k : Fin k_A, Fin (cap (activeType k) * α)),
          ((assembleHeteroBlocks cap activeType A_phys)ᵀ *ᵥ x) col =
            decodeBlockProducts e r
              (codedClientProducts (Nat.zero_lt_of_lt
                (virtualPassiveCount_lt_virtualActiveCount hk cap hcap activeType passiveType hdom))
                (elementaryBlockColumns cap activeType A_phys) x r e)
              (heteroColumnEquiv cap activeType α col).1
              (heteroColumnEquiv cap activeType α col).2 := by
  intro barKA barS
  have hs_lt : barS < barKA :=
    virtualPassiveCount_lt_virtualActiveCount hk cap hcap activeType passiveType hdom
  obtain ⟨r, hr⟩ := exists_straggler_resilient_coding hs_lt S hS
  refine ⟨r, fun 𝒞 h𝒞 e ↦ ⟨(hr 𝒞 h𝒞 e).1, fun {t α} A_phys x col ↦ ?_⟩⟩
  rw [hetero_transpose_mulVec_equiv]
  exact recover_assembleBlockColumns_transpose_mulVec (Nat.zero_lt_of_lt hs_lt)
    (elementaryBlockColumns cap activeType A_phys) x r e (hr 𝒞 h𝒞 e).1
    (heteroColumnEquiv cap activeType α col).1 (heteroColumnEquiv cap activeType α col).2

/-- **Theorem 2(b) over infinite fields (including $\mathbb{R}$)**. -/
theorem hetero_straggler_resilience_infinite (F : Type*) [Field F] [Infinite F]
    {numTypes k_A s : ℕ} (hk : 0 < k_A) (cap : Fin numTypes → ℕ)
    (hcap : ∀ τ : Fin numTypes, 1 ≤ cap τ)
    (activeType : Fin k_A → Fin numTypes) (passiveType : Fin s → Fin numTypes)
    (hdom : ∀ τ : Fin numTypes,
      (Finset.univ.filter fun j : Fin s ↦ passiveType j = τ).card <
        (Finset.univ.filter fun k : Fin k_A ↦ activeType k = τ).card) :
    let barKA := virtualActiveCount cap activeType
    let barS := virtualPassiveCount cap passiveType
    ∃ r : Fin (barKA + barS) × Fin (windowWeight barS) → F,
      ∀ (𝒞 : Finset (Fin (barKA + barS))), 𝒞.card = barKA → ∀ (e : Fin barKA ≃ 𝒞),
        (subEncodingMatrix e r).det ≠ 0 ∧
        ∀ {t α : ℕ}
          (A_phys : ∀ k : Fin k_A, Matrix (Fin t) (Fin (cap (activeType k) * α)) F)
          (x : Fin t → F) (col : Σ k : Fin k_A, Fin (cap (activeType k) * α)),
          ((assembleHeteroBlocks cap activeType A_phys)ᵀ *ᵥ x) col =
            decodeBlockProducts e r
              (codedClientProducts (Nat.zero_lt_of_lt
                (virtualPassiveCount_lt_virtualActiveCount hk cap hcap activeType passiveType hdom))
                (elementaryBlockColumns cap activeType A_phys) x r e)
              (heteroColumnEquiv cap activeType α col).1
              (heteroColumnEquiv cap activeType α col).2 := by
  classical
  intro barKA barS
  obtain ⟨S, hS⟩ := Infinite.exists_subset_card_eq F ((barKA + barS).choose barKA * barKA + 1)
  have hS' : (virtualActiveCount cap activeType + virtualPassiveCount cap passiveType).choose
      (virtualActiveCount cap activeType) * virtualActiveCount cap activeType < S.card := by
    dsimp [barKA, barS] at hS
    omega
  exact hetero_straggler_resilience hk cap hcap activeType passiveType hdom S hS'

/-- Combined client-type assignment across all $n = k_A + s$ physical clients. -/
@[expose] def combinedClientType {numTypes k_A s : ℕ} (activeType : Fin k_A → Fin numTypes)
    (passiveType : Fin s → Fin numTypes) (i : Fin (k_A + s)) : Fin numTypes :=
  if h : i.val < k_A then activeType ⟨i.val, h⟩ else passiveType ⟨i.val - k_A, by omega⟩

/-- Total virtual client count equals $\bar{k}_A + \bar{s}$. -/
theorem sum_combinedClientCap_eq {numTypes k_A s : ℕ} (cap : Fin numTypes → ℕ)
    (activeType : Fin k_A → Fin numTypes) (passiveType : Fin s → Fin numTypes) :
    (∑ i : Fin (k_A + s), cap (combinedClientType activeType passiveType i)) =
      virtualActiveCount cap activeType + virtualPassiveCount cap passiveType := by
  rw [Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [combinedClientType]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [combinedClientType]

/-- **Remark 2 (Physical client straggler capacity bound)**: if a subset $F_{\mathrm{fail}}$ of
physical clients fails with combined capability weight $\sum_{i \in F_{\mathrm{fail}}} c_i \le
\bar{s}$, then the remaining physical clients contribute at least $\bar{k}_A$ virtual block-column
tasks, so the server recovers $\mathbf{A}^T \mathbf{x}$. -/
theorem physical_straggler_tolerance_of_weight_le {numTypes k_A s : ℕ} (cap : Fin numTypes → ℕ)
    (activeType : Fin k_A → Fin numTypes) (passiveType : Fin s → Fin numTypes)
    (F_fail : Finset (Fin (k_A + s)))
    (h_weight : (∑ i ∈ F_fail, cap (combinedClientType activeType passiveType i)) ≤
      virtualPassiveCount cap passiveType) :
    virtualActiveCount cap activeType ≤
      ∑ i ∈ Finset.univ \ F_fail, cap (combinedClientType activeType passiveType i) := by
  have htot := sum_combinedClientCap_eq cap activeType passiveType
  have hpart := Finset.sum_sdiff (f := fun i ↦ cap (combinedClientType activeType passiveType i))
    (Finset.subset_univ F_fail)
  omega

/-- Capability vector `![1, 2]` for Example 2 (`exmpl:hetero`). -/
@[expose] def exampleHeteroCap : Fin 2 → ℕ := ![1, 2]

/-- Active client types `![1, 1, 0, 0, 0]` for $W_0, W_1$ (type 1) and $W_2, W_3, W_4$ (type 0)
in Example 2 (`exmpl:hetero`). -/
@[expose] def exampleHeteroActiveType : Fin 5 → Fin 2 := ![1, 1, 0, 0, 0]

/-- Passive client types `![0, 0]` for $W_5, W_6$ (type 0) in Example 2 (`exmpl:hetero`). -/
@[expose] def exampleHeteroPassiveType : Fin 2 → Fin 2 := ![0, 0]

/-- **Example 2 (`exmpl:hetero`, `hetero_7_edited.tex`, and privacy access fractions)**:
for $n = 7$ clients ($k_A = 5$ active, $s = 2$ passive) where $W_0, W_1$ have capability $2$ and
$W_2, \dots, W_6$ have capability $1$:
1. $\bar{k}_A = 7$, $\bar{s} = 2$, $\bar{n} = 9$, and $\bar{\omega}_A = 3$;
2. the $9$ virtual tasks have exact support windows matching Figure 2(b);
3. $W_0$ and $W_1$ each access $4$ of the $7$ elementary block-columns ($4/7$ fraction of
   $\mathbf{A}$), while $W_2, W_3, W_4$ each access $3$ ($3/7$ fraction of $\mathbf{A}$);
4. the system tolerates any two type-0 stragglers or any one type-1 straggler, and admits a real
   coding assignment recovering $\mathbf{A}^T \mathbf{x}$ from any $7$ completed virtual tasks. -/
theorem example_hetero_7 :
    virtualActiveCount exampleHeteroCap exampleHeteroActiveType = 7 ∧
    virtualPassiveCount exampleHeteroCap exampleHeteroPassiveType = 2 ∧
    windowWeight 2 = 3 ∧
    (supportWindow 7 2 (by omega) 0 ∪ supportWindow 7 2 (by omega) 1 = {0, 1, 2, 3}) ∧
    (supportWindow 7 2 (by omega) 2 ∪ supportWindow 7 2 (by omega) 3 = {2, 3, 4, 5}) ∧
    supportWindow 7 2 (by omega) 4 = {4, 5, 6} ∧
    supportWindow 7 2 (by omega) 5 = {5, 6, 0} ∧
    supportWindow 7 2 (by omega) 6 = {6, 0, 1} ∧
    supportWindow 7 2 (by omega) 7 = {0, 1, 2} ∧
    supportWindow 7 2 (by omega) 8 = {1, 2, 3} ∧
    ((supportWindow 7 2 (by omega) 0 ∪ supportWindow 7 2 (by omega) 1).card : ℚ) / 7 = 4 / 7 ∧
    ((supportWindow 7 2 (by omega) 4).card : ℚ) / 7 = 3 / 7 ∧
    (∀ F_fail : Finset (Fin (5 + 2)),
      (∀ i ∈ F_fail,
        combinedClientType exampleHeteroActiveType exampleHeteroPassiveType i = 0) →
        F_fail.card ≤ 2 →
          7 ≤ ∑ i ∈ Finset.univ \ F_fail,
            exampleHeteroCap
              (combinedClientType exampleHeteroActiveType exampleHeteroPassiveType i)) ∧
    (∀ F_fail : Finset (Fin (5 + 2)),
      (∀ i ∈ F_fail,
        combinedClientType exampleHeteroActiveType exampleHeteroPassiveType i = 1) →
        F_fail.card ≤ 1 →
          7 ≤ ∑ i ∈ Finset.univ \ F_fail,
            exampleHeteroCap
              (combinedClientType exampleHeteroActiveType exampleHeteroPassiveType i)) := by
  have hkA : virtualActiveCount exampleHeteroCap exampleHeteroActiveType = 7 := by decide
  have hs : virtualPassiveCount exampleHeteroCap exampleHeteroPassiveType = 2 := by decide
  refine ⟨hkA, hs, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext x; fin_cases x <;> decide
  · ext x; fin_cases x <;> decide
  · ext x; fin_cases x <;> decide
  · ext x; fin_cases x <;> decide
  · ext x; fin_cases x <;> decide
  · ext x; fin_cases x <;> decide
  · ext x; fin_cases x <;> decide
  · have hcard : (supportWindow 7 2 (by omega) 0 ∪ supportWindow 7 2 (by omega) 1).card = 4 := by
      decide
    rw [hcard]
    norm_num
  · have hcard : (supportWindow 7 2 (by omega) 4).card = 3 := by decide
    rw [hcard]
    norm_num
  · intro F_fail htype hcard
    rw [← hkA]
    apply physical_straggler_tolerance_of_weight_le
    rw [hs]
    calc
      ∑ i ∈ F_fail,
          exampleHeteroCap (combinedClientType exampleHeteroActiveType exampleHeteroPassiveType i)
        ≤ ∑ _i ∈ F_fail, 1 := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          rw [htype i hi]
          decide
      _ = F_fail.card := by simp
      _ ≤ 2 := hcard
  · intro F_fail htype hcard
    rw [← hkA]
    apply physical_straggler_tolerance_of_weight_le
    rw [hs]
    calc
      ∑ i ∈ F_fail,
          exampleHeteroCap (combinedClientType exampleHeteroActiveType exampleHeteroPassiveType i)
        ≤ ∑ _i ∈ F_fail, 2 := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          rw [htype i hi]
          decide
      _ = F_fail.card * 2 := by simp
      _ ≤ 2 := by omega

end Papers.arxiv_2302_12305
