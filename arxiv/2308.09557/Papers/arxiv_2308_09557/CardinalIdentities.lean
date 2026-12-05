module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafał Filipów, Adam Kwela, "Spaces not
   distinguishing ideal pointwise and $\sigma$-uniform convergence", arXiv:2308.09557 (v1),
   https://arxiv.org/abs/2308.09557. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_09557.Defs

/-!
# Cardinal Identities and Bounds for $\mathfrak{b}_\sigma$, $\mathfrak{b}_s$, and
$\mathrm{add}_\omega$ (`arXiv:2308.09557v1`)

This module formalizes Section 5.0--5.1a (`paper.tex:1210-1340`) of Rafał Filipów and Adam Kwela,
*Spaces not distinguishing ideal pointwise and $\sigma$-uniform convergence*
(`arXiv:2308.09557v1`), under standard Lean axioms:

1. **Proposition 5.1** (`prop:monotonicity-of-b-numbers`, `paper.tex:1216-1229`): coordinate-wise
   monotonicity and antitonicity of `bSubS`, `bSigma`, and `addOmega` for arbitrary ideals on any
   type `ι : Type u`.
2. **Theorem 5.2** (`thm:bsigma-leq-min-bs-and-add-omega`, `paper.tex:1233-1307`): the minimum
   decomposition $\mathfrak{b}_\sigma(\mathcal{I}, \mathcal{J}) =
   \min\{\mathfrak{b}_s(\mathcal{I} \cap \mathcal{J}, \mathcal{J}, \mathcal{I}),
   \mathrm{add}_\omega(\mathcal{I}, \mathcal{J})\}$ and its single-ideal specialization
   $\mathfrak{b}_\sigma(\mathcal{I}) = \min\{\mathfrak{b}_s(\mathcal{I}),
   \mathrm{add}_\omega(\mathcal{I})\}$.
3. **Proposition 5.3(1)(a--d)** (`prop:bounds-for-bs`, `paper.tex:1331-1339`): for free ideals
   $\mathcal{I}, \mathcal{J}$ on $\mathbb{N}$, the dichotomy $\mathfrak{b}_s(\mathcal{I} \cap
   \mathcal{J}, \mathcal{J}, \mathcal{I}) = 1$ for $\mathcal{I} \not\subseteq \mathcal{J}$ versus
   $\ge \aleph_1$ for $\mathcal{I} \subseteq \mathcal{J}$, the unconditional interval $\aleph_1 \le
   \mathfrak{b}_s(\mathcal{I}) \le \mathfrak{c}$, and the direct combinatorial proof of
   $\mathfrak{b}_s(\mathrm{Fin}, \mathcal{J}, \mathrm{Fin}) = \mathfrak{b}$.

## Main declarations

- `Papers.arxiv_2308_09557.bSubS_mono_left`,
  `Papers.arxiv_2308_09557.bSigma_antitone_left`,
  `Papers.arxiv_2308_09557.addOmega_antitone_left`,
  `Papers.arxiv_2308_09557.bSubS_mono_mid`,
  `Papers.arxiv_2308_09557.bSigma_mono_right`,
  `Papers.arxiv_2308_09557.addOmega_mono_right`,
  `Papers.arxiv_2308_09557.bSubS_antitone_right`,
  `Papers.arxiv_2308_09557.prop_monotonicity_of_b_numbers`
- `Papers.arxiv_2308_09557.thm_bSigma_eq_min`,
  `Papers.arxiv_2308_09557.thm_bSigmaOne_eq_min`
- `Papers.arxiv_2308_09557.bSubS_inf_eq_one_of_not_le`,
  `Papers.arxiv_2308_09557.aleph_one_le_bSubS_inf_of_le`,
  `Papers.arxiv_2308_09557.aleph_one_le_bSubSOne`,
  `Papers.arxiv_2308_09557.bSubSOne_le_continuum`,
  `Papers.arxiv_2308_09557.bSubS_finite_eq_boundingNumber`,
  `Papers.arxiv_2308_09557.prop_bounds_for_bSubS`

## Source correspondence

`paper.tex` (`arXiv:2308.09557v1`):
- Proposition 5.1 (`\label{prop:monotonicity-of-b-numbers}`, `paper.tex:1216-1229`).
- Theorem 5.2 (`\label{thm:bsigma-leq-min-bs-and-add-omega}`, `paper.tex:1233-1307`).
- Proposition 5.3(1)(a--d) (`\label{prop:bounds-for-bs}`, `paper.tex:1331-1339`).
-/

public section

universe u

namespace Papers.arxiv_2308_09557

open Filter Function Order PaperLib Set
open scoped Cardinal

/-! ### 1. Internal `WithTop Cardinal`, Ideal-Union, and Partition Helpers -/

section Helpers

private lemma coe_sInf_eq_sInf_image {S₀ : Set Cardinal.{u}} (hne : S₀.Nonempty) :
    ((sInf S₀ : Cardinal.{u}) : WithTop Cardinal.{u}) =
      sInf ((fun c : Cardinal.{u} ↦ (c : WithTop Cardinal.{u})) '' S₀) :=
  le_antisymm (le_sInf (by
      rintro _ ⟨c, hc, rfl⟩
      exact WithTop.coe_le_coe.mpr (csInf_le (OrderBot.bddBelow S₀) hc)))
    (sInf_le ⟨sInf S₀, csInf_mem hne, rfl⟩)

private lemma coe_lt_sInf_card_iff {Y : Type u} {Q : Set Y → Prop} {κ : Cardinal.{u}} :
    (κ : WithTop Cardinal.{u}) <
        sInf {(#𝒜 : WithTop Cardinal.{u}) | (𝒜 : Set Y) (_ : Q 𝒜)} ↔
      ∀ 𝒜 : Set Y, #𝒜 ≤ κ → ¬ Q 𝒜 := by
  let S₀ : Set Cardinal.{u} := {#𝒜 | (𝒜 : Set Y) (_ : Q 𝒜)}
  have himg : {(#𝒜 : WithTop Cardinal.{u}) | (𝒜 : Set Y) (_ : Q 𝒜)} =
      (fun c : Cardinal.{u} ↦ (c : WithTop Cardinal.{u})) '' S₀ := by
    ext x
    simp [S₀]
  rw [himg]
  refine ⟨fun hlt 𝒜 hle hQ ↦ ?_, fun H ↦ ?_⟩
  · have hmem : (#𝒜 : WithTop Cardinal.{u}) ∈
        (fun c : Cardinal.{u} ↦ (c : WithTop Cardinal.{u})) '' S₀ := ⟨#𝒜, ⟨𝒜, hQ, rfl⟩, rfl⟩
    exact not_le_of_gt hlt ((sInf_le hmem).trans (WithTop.coe_le_coe.mpr hle))
  · rcases S₀.eq_empty_or_nonempty with hemp | hne
    · rw [hemp, Set.image_empty, sInf_empty]
      exact WithTop.coe_lt_top κ
    · rw [← coe_sInf_eq_sInf_image hne, WithTop.coe_lt_coe]
      obtain ⟨𝒜, hQ, hcard⟩ := csInf_mem hne
      by_contra! hle
      exact H 𝒜 (hcard.trans_le hle) hQ

private lemma withTop_card_le_of_forall_coe_lt {x y : WithTop Cardinal.{u}}
    (h : ∀ κ : Cardinal.{u}, (κ : WithTop Cardinal.{u}) < x → (κ : WithTop Cardinal.{u}) < y) :
    x ≤ y := by
  cases x with
  | top =>
    cases y with
    | top => exact le_rfl
    | coe b => exact absurd (h b (WithTop.coe_lt_top b)) (lt_irrefl _)
  | coe a =>
    cases y with
    | top => exact le_top
    | coe b =>
      rw [WithTop.coe_le_coe]
      by_contra! hlt
      exact lt_irrefl (b : WithTop Cardinal.{u}) (h b (WithTop.coe_lt_coe.mpr hlt))

private lemma iUnion_le_zero {ι : Type u} (E : ℕ → Set ι) : (⋃ i ≤ 0, E i) = E 0 := by
  ext x
  simp only [mem_iUnion, Nat.le_zero, exists_prop, exists_eq_left]

private lemma iUnion_le_succ {ι : Type u} (E : ℕ → Set ι) (k : ℕ) :
    (⋃ i ≤ k + 1, E i) = (⋃ i ≤ k, E i) ∪ E (k + 1) := by
  ext x
  simp only [mem_iUnion, mem_union, exists_prop]
  constructor
  · rintro ⟨i, hi, hx⟩
    rcases Nat.lt_or_eq_of_le hi with hlt | rfl
    · exact Or.inl ⟨i, Nat.lt_succ_iff.mp hlt, hx⟩
    · exact Or.inr hx
  · rintro (⟨i, hi, hx⟩ | hx)
    · exact ⟨i, Nat.le_succ_of_le hi, hx⟩
    · exact ⟨k + 1, le_rfl, hx⟩

private lemma ideal_iUnion_le_mem {ι : Type u} (I : Order.Ideal (Set ι)) {E : ℕ → Set ι}
    (hE : ∀ i : ℕ, E i ∈ I) (n : ℕ) : (⋃ i ≤ n, E i) ∈ I := by
  induction n with
  | zero => rw [iUnion_le_zero]; exact hE 0
  | succ k ih => rw [iUnion_le_succ]; exact I.sup_mem ih (hE (k + 1))

private def disjDiff {ι : Type u} (E : ℕ → Set ι) : ℕ → Set ι
  | 0 => E 0
  | n + 1 => E (n + 1) \ E n

private lemma disjDiff_mem_hatPI_of_mem_monoI {ι : Type u} {I : Order.Ideal (Set ι)}
    {E : ℕ → Set ι} (hE : E ∈ monoI I) : disjDiff E ∈ hatPI I := by
  rw [mem_monoI_iff_monotone] at hE
  rw [mem_hatPI_iff]
  have hlt_disj : ∀ i j : ℕ, i < j → Disjoint (disjDiff E i) (disjDiff E j) := by
    intro i j hlt
    cases j with
    | zero => exact absurd hlt (Nat.not_lt_zero i)
    | succ m =>
      rw [Set.disjoint_left]
      intro x hxi hxm
      have hxEi : x ∈ E i := by
        cases i with
        | zero => exact hxi
        | succ k => exact hxi.1
      exact hxm.2 (hE.2 (Nat.lt_succ_iff.mp hlt) hxEi)
  refine ⟨fun n ↦ ?_, fun i j hij ↦ ?_⟩
  · cases n with
    | zero => exact hE.1 0
    | succ k => exact I.lower Set.sdiff_subset (hE.1 (k + 1))
  · exact (lt_or_gt_of_ne hij).elim (hlt_disj i j) fun h ↦ (hlt_disj j i h).symm

private lemma iUnion_le_disjDiff_eq {ι : Type u} {E : ℕ → Set ι} (hmono : Monotone E) (n : ℕ) :
    (⋃ i ≤ n, disjDiff E i) = E n := by
  induction n with
  | zero =>
    rw [iUnion_le_zero]
    rfl
  | succ k ih =>
    rw [iUnion_le_succ, ih, disjDiff]
    exact Set.union_sdiff_cancel (hmono (Nat.le_succ k))

private lemma partOfMonotone_mem_partI {ι : Type u} {J : Order.Ideal (Set ι)} {C : ℕ → Set ι}
    (hmem : ∀ k : ℕ, C k ∈ J) (hmono : Monotone C) (hcov : (⋃ k : ℕ, C k) = Set.univ) :
    disjDiff C ∈ partI J := by
  rw [mem_partI_iff]
  have hC : C ∈ monoI J := mem_monoI_iff_monotone.mpr ⟨hmem, hmono⟩
  refine ⟨disjDiff_mem_hatPI_of_mem_monoI hC, ?_⟩
  ext x
  simp only [mem_iUnion, mem_univ, iff_true]
  obtain ⟨k, hk⟩ := mem_iUnion.mp (hcov ▸ mem_univ x)
  have hsub : C k ⊆ ⋃ i ≤ k, disjDiff C i := (iUnion_le_disjDiff_eq hmono k).symm.subset
  obtain ⟨i, _, hxi⟩ := mem_iUnion₂.mp (hsub hk)
  exact ⟨i, hxi⟩

private lemma singletonPart_mem_partI (J : Order.Ideal (Set ℕ)) [hJ : J.IsFree] :
    (fun n : ℕ ↦ ({n} : Set ℕ)) ∈ partI J := by
  rw [mem_partI_iff, mem_hatPI_iff]
  refine ⟨⟨fun n ↦ hJ.singleton_mem n, fun i j hij ↦ ?_⟩, ?_⟩
  · rw [Function.onFun, Set.disjoint_singleton]
    exact hij
  · ext n
    simp

private lemma one_le_bSubS_of_isFree (I J K : Order.Ideal (Set ℕ)) [J.IsFree] :
    (1 : WithTop Cardinal.{0}) ≤ bSubS I J K := by
  rw [bSubS_def]
  refine le_sInf ?_
  rintro _ ⟨ℰ, ⟨_, hℰcov⟩, rfl⟩
  rw [← WithTop.coe_one, WithTop.coe_le_coe]
  obtain ⟨E, hE, _⟩ := hℰcov (fun n : ℕ ↦ ({n} : Set ℕ)) (singletonPart_mem_partI J)
  exact (Cardinal.mk_singleton E).symm.trans_le
    (Cardinal.mk_le_mk_of_subset (Set.singleton_subset_iff.mpr hE))

end Helpers

/-! ### 2. Proposition 5.1: Monotonicity of Cardinals (`paper.tex:1216-1229`) -/

section Proposition51

/-- Coordinate-wise monotonicity of `bSubS` in its first argument
(Proposition 5.1(1), `paper.tex:1220-1221`). -/
theorem bSubS_mono_left {ι : Type u} {I I' : Order.Ideal (Set ι)} (hI : I ≤ I')
    (J K : Order.Ideal (Set ι)) : bSubS I J K ≤ bSubS I' J K := by
  rw [bSubS_def, bSubS_def]
  refine le_sInf ?_
  rintro _ ⟨ℰ, ⟨hℰsub, hℰcov⟩, rfl⟩
  refine sInf_le ⟨ℰ, ⟨hℰsub, fun A hA ↦ ?_⟩, rfl⟩
  obtain ⟨E, hE, hnot⟩ := hℰcov A hA
  exact ⟨E, hE, fun hmem ↦ hnot (hI hmem)⟩

/-- Coordinate-wise antitonicity of `bSigma` in its first argument
(Proposition 5.1(1), `paper.tex:1220-1222`). -/
theorem bSigma_antitone_left {ι : Type u} {I I' : Order.Ideal (Set ι)} (hI : I ≤ I')
    (J : Order.Ideal (Set ι)) : bSigma I' J ≤ bSigma I J := by
  rw [bSigma_def, bSigma_def]
  refine le_sInf ?_
  rintro _ ⟨ℰ, ⟨hℰsub, hℰcov⟩, rfl⟩
  refine sInf_le ⟨ℰ, ⟨fun E hE ↦ ?_, hℰcov⟩, rfl⟩
  have hEm := mem_monoI_iff.mp (hℰsub hE)
  exact mem_monoI_iff.mpr ⟨fun k ↦ hI (hEm.1 k), hEm.2⟩

/-- Coordinate-wise antitonicity of `addOmega` in its first argument
(Proposition 5.1(1), `paper.tex:1220-1222`). -/
theorem addOmega_antitone_left {ι : Type u} {I I' : Order.Ideal (Set ι)} (hI : I ≤ I')
    (J : Order.Ideal (Set ι)) : addOmega I' J ≤ addOmega I J := by
  rw [addOmega_def, addOmega_def]
  refine le_sInf ?_
  rintro _ ⟨𝒜, ⟨h𝒜sub, h𝒜cov⟩, rfl⟩
  exact sInf_le ⟨𝒜, ⟨fun A hA ↦ hI (h𝒜sub hA), h𝒜cov⟩, rfl⟩

/-- Coordinate-wise monotonicity of `bSubS` in its second argument
(Proposition 5.1(2), `paper.tex:1223-1224`). -/
theorem bSubS_mono_mid {ι : Type u} (I : Order.Ideal (Set ι)) {J J' : Order.Ideal (Set ι)}
    (hJ : J ≤ J') (K : Order.Ideal (Set ι)) : bSubS I J K ≤ bSubS I J' K := by
  rw [bSubS_def, bSubS_def]
  refine le_sInf ?_
  rintro _ ⟨ℰ, ⟨hℰsub, hℰcov⟩, rfl⟩
  refine sInf_le ⟨ℰ, ⟨hℰsub, fun A hA ↦ ?_⟩, rfl⟩
  rw [mem_partI_iff, mem_hatPI_iff] at hA
  exact hℰcov A (mem_partI_iff.mpr ⟨mem_hatPI_iff.mpr ⟨fun n ↦ hJ (hA.1.1 n), hA.1.2⟩, hA.2⟩)

/-- Coordinate-wise monotonicity of `bSigma` in its second argument
(Proposition 5.1(2), `paper.tex:1223-1225`). -/
theorem bSigma_mono_right {ι : Type u} (I : Order.Ideal (Set ι)) {J J' : Order.Ideal (Set ι)}
    (hJ : J ≤ J') : bSigma I J ≤ bSigma I J' := by
  rw [bSigma_def, bSigma_def]
  refine le_sInf ?_
  rintro _ ⟨ℰ, ⟨hℰsub, hℰcov⟩, rfl⟩
  refine sInf_le ⟨ℰ, ⟨hℰsub, fun A hA ↦ ?_⟩, rfl⟩
  rw [mem_monoI_iff] at hA
  exact hℰcov A (mem_monoI_iff.mpr ⟨fun k ↦ hJ (hA.1 k), hA.2⟩)

/-- Coordinate-wise monotonicity of `addOmega` in its second argument
(Proposition 5.1(2), `paper.tex:1223-1225`). -/
theorem addOmega_mono_right {ι : Type u} (I : Order.Ideal (Set ι)) {J J' : Order.Ideal (Set ι)}
    (hJ : J ≤ J') : addOmega I J ≤ addOmega I J' := by
  rw [addOmega_def, addOmega_def]
  refine le_sInf ?_
  rintro _ ⟨𝒜, ⟨h𝒜sub, h𝒜cov⟩, rfl⟩
  exact sInf_le ⟨𝒜, ⟨h𝒜sub, fun B hB ↦ h𝒜cov B fun n ↦ hJ (hB n)⟩, rfl⟩

/-- Coordinate-wise antitonicity of `bSubS` in its third argument
(Proposition 5.1(3), `paper.tex:1226-1227`). -/
theorem bSubS_antitone_right {ι : Type u} (I J : Order.Ideal (Set ι))
    {K K' : Order.Ideal (Set ι)} (hK : K ≤ K') : bSubS I J K' ≤ bSubS I J K := by
  rw [bSubS_def, bSubS_def]
  refine le_sInf ?_
  rintro _ ⟨ℰ, ⟨hℰsub, hℰcov⟩, rfl⟩
  refine sInf_le ⟨ℰ, ⟨fun E hE ↦ ?_, hℰcov⟩, rfl⟩
  have hEk := mem_hatPI_iff.mp (hℰsub hE)
  exact mem_hatPI_iff.mpr ⟨fun n ↦ hK (hEk.1 n), hEk.2⟩

/-- **Proposition 5.1** (`prop:monotonicity-of-b-numbers`, `paper.tex:1216-1229`): bundled
coordinate-wise monotonicity and antitonicity of `bSubS`, `bSigma`, and `addOmega`. -/
theorem prop_monotonicity_of_b_numbers {ι : Type u} (I I' J J' K K' : Order.Ideal (Set ι)) :
    (I ≤ I' →
      bSubS I J K ≤ bSubS I' J K ∧
      bSigma I' J ≤ bSigma I J ∧
      addOmega I' J ≤ addOmega I J) ∧
    (J ≤ J' →
      bSubS I J K ≤ bSubS I J' K ∧
      bSigma I J ≤ bSigma I J' ∧
      addOmega I J ≤ addOmega I J') ∧
    (K ≤ K' → bSubS I J K' ≤ bSubS I J K) :=
  ⟨fun hI ↦ ⟨bSubS_mono_left hI J K, bSigma_antitone_left hI J, addOmega_antitone_left hI J⟩,
   fun hJ ↦ ⟨bSubS_mono_mid I hJ K, bSigma_mono_right I hJ, addOmega_mono_right I hJ⟩,
   fun hK ↦ bSubS_antitone_right I J hK⟩

end Proposition51

/-! ### 3. Theorem 5.2: $\mathfrak{b}_\sigma = \min\{\mathfrak{b}_s, \mathrm{add}_\omega\}$
(`paper.tex:1233-1307`) -/

section Theorem52

private lemma bSigma_le_bSubS_inf (I J : Order.Ideal (Set ℕ)) [hJ : J.IsFree] :
    bSigma I J ≤ bSubS (I ⊓ J) J I := by
  rw [bSigma_def, bSubS_def]
  refine le_sInf ?_
  rintro _ ⟨ℰ, ⟨hℰsub, hℰcov⟩, rfl⟩
  let φ : (ℕ → Set ℕ) → (ℕ → Set ℕ) := fun E n ↦ ⋃ i ≤ n, E i
  refine (sInf_le (a := (#(φ '' ℰ) : WithTop Cardinal.{0})) ?_).trans
    (WithTop.coe_le_coe.mpr Cardinal.mk_image_le)
  refine ⟨φ '' ℰ, ⟨?_, ?_⟩, rfl⟩
  · rintro _ ⟨E, hE, rfl⟩
    rw [mem_monoI_iff]
    refine ⟨ideal_iUnion_le_mem I (mem_hatPI_iff.mp (hℰsub hE)).1, fun k x hx ↦ ?_⟩
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨i, Nat.le_succ_of_le hi, hxi⟩
  · intro A hA
    rw [mem_monoI_iff_monotone] at hA
    let A' : ℕ → Set ℕ := fun n ↦ A n ∪ Set.Iic n
    have hA'mem : ∀ n : ℕ, A' n ∈ J :=
      fun n ↦ J.sup_mem (hA.1 n) (hJ.finite_mem (Set.finite_le_nat n))
    have hA'mono : Monotone A' := fun m n hmn x hx ↦ by
      rcases hx with hxA | hxI
      · exact Or.inl (hA.2 hmn hxA)
      · exact Or.inr (le_trans hxI hmn)
    have hA'cov : (⋃ n : ℕ, A' n) = Set.univ := by
      ext x
      simp only [mem_iUnion, mem_union, mem_Iic, mem_univ, iff_true, A']
      exact ⟨x, Or.inr le_rfl⟩
    obtain ⟨E, hE, hnot⟩ := hℰcov (disjDiff A') (partOfMonotone_mem_partI hA'mem hA'mono hA'cov)
    refine ⟨φ E, ⟨E, hE, rfl⟩, ?_⟩
    by_contra hfin
    rw [Set.not_infinite] at hfin
    obtain ⟨n₀, hn₀⟩ := hfin.bddAbove
    have hsub : (⋃ n : ℕ, disjDiff A' (n + 1) ∩ φ E n) ⊆
        ⋃ n ≤ n₀, disjDiff A' (n + 1) ∩ φ E n := by
      intro x hx
      obtain ⟨n, hxn, hxE⟩ := mem_iUnion.mp hx
      by_cases hn : n ≤ n₀
      · exact mem_iUnion₂.mpr ⟨n, hn, hxn, hxE⟩
      · exfalso
        have hlt : n₀ < n := Nat.lt_of_not_le hn
        have hEA : φ E n ⊆ A n := by
          by_contra hnotSub
          exact not_le_of_gt hlt (hn₀ hnotSub)
        exact hxn.2 (Or.inl (hEA hxE))
    have hmem_term : ∀ n : ℕ, (disjDiff A' (n + 1) ∩ φ E n) ∈ I ⊓ J := by
      intro n
      refine Order.Ideal.mem_inf.mpr ⟨?_, ?_⟩
      · exact I.lower inter_subset_right
          (ideal_iUnion_le_mem I (mem_hatPI_iff.mp (hℰsub hE)).1 n)
      · exact J.lower (inter_subset_left.trans Set.sdiff_subset) (hA'mem (n + 1))
    exact hnot ((I ⊓ J).lower hsub (ideal_iUnion_le_mem (I ⊓ J) hmem_term n₀))

private lemma bSigma_le_addOmega (I J : Order.Ideal (Set ℕ)) :
    bSigma I J ≤ addOmega I J := by
  rw [bSigma_def, addOmega_def]
  refine le_sInf ?_
  rintro _ ⟨𝒜, ⟨h𝒜sub, h𝒜cov⟩, rfl⟩
  let ψ : Set ℕ → (ℕ → Set ℕ) := fun A _ ↦ A
  refine (sInf_le (a := (#(ψ '' 𝒜) : WithTop Cardinal.{0})) ?_).trans
    (WithTop.coe_le_coe.mpr Cardinal.mk_image_le)
  refine ⟨ψ '' 𝒜, ⟨?_, ?_⟩, rfl⟩
  · rintro _ ⟨A, hA, rfl⟩
    exact mem_monoI_iff.mpr ⟨fun _ ↦ h𝒜sub hA, fun _ ↦ Subset.rfl⟩
  · intro B hB
    obtain ⟨A, hA, hnot⟩ := h𝒜cov B (mem_monoI_iff.mp hB).1
    refine ⟨ψ A, ⟨A, hA, rfl⟩, ?_⟩
    have huniv : {n : ℕ | ¬ ψ A n ⊆ B n} = Set.univ := by
      ext n
      simp [ψ, hnot n]
    rw [huniv]
    exact Set.infinite_univ

private lemma min_bSubS_addOmega_le_bSigma (I J : Order.Ideal (Set ℕ)) :
    min (bSubS (I ⊓ J) J I) (addOmega I J) ≤ bSigma I J := by
  refine withTop_card_le_of_forall_coe_lt fun κ hκ ↦ ?_
  rw [lt_min_iff, bSubS_def, addOmega_def, coe_lt_sInf_card_iff, coe_lt_sInf_card_iff] at hκ
  obtain ⟨hκs, hκa⟩ := hκ
  rw [bSigma_def, coe_lt_sInf_card_iff]
  rintro ℰ hℰcard ⟨hℰsub, hℰcov⟩
  let ℱ : Set (ℕ → Set ℕ) := disjDiff '' ℰ
  have hℱcard : #ℱ ≤ κ := Cardinal.mk_image_le.trans hℰcard
  have hℱnot := hκs ℱ hℱcard
  have hℱsub : ℱ ⊆ hatPI I := by
    rintro _ ⟨E, hE, rfl⟩
    exact disjDiff_mem_hatPI_of_mem_monoI (hℰsub hE)
  have hexB : ∃ B ∈ partI J, ∀ F ∈ ℱ, (⋃ n : ℕ, B (n + 1) ∩ ⋃ i ≤ n, F i) ∈ I ⊓ J := by
    by_contra hnone
    push Not at hnone
    exact hℱnot ⟨hℱsub, hnone⟩
  obtain ⟨B, hB, hBcov⟩ := hexB
  let G : (ℕ → Set ℕ) → Set ℕ := fun E ↦ ⋃ n : ℕ, B (n + 1) ∩ E n
  have hGmem : ∀ E ∈ ℰ, G E ∈ I := by
    intro E hE
    have hEmono := (mem_monoI_iff_monotone.mp (hℰsub hE)).2
    have heq : G E = ⋃ n : ℕ, B (n + 1) ∩ ⋃ i ≤ n, disjDiff E i := by
      refine iUnion_congr fun n ↦ ?_
      rw [iUnion_le_disjDiff_eq hEmono n]
    rw [heq]
    exact (Order.Ideal.mem_inf.mp (hBcov (disjDiff E) ⟨E, hE, rfl⟩)).1
  let 𝒢 : Set (Set ℕ) := G '' ℰ
  have h𝒢card : #𝒢 ≤ κ := Cardinal.mk_image_le.trans hℰcard
  have h𝒢not := hκa 𝒢 h𝒢card
  have h𝒢sub : 𝒢 ⊆ (I : Set (Set ℕ)) := by
    rintro _ ⟨E, hE, rfl⟩
    exact hGmem E hE
  have hexC : ∃ C : ℕ → Set ℕ, (∀ n : ℕ, C n ∈ J) ∧ ∀ S ∈ 𝒢, ∃ n : ℕ, S ⊆ C n := by
    by_contra hnone
    push Not at hnone
    exact h𝒢not ⟨h𝒢sub, hnone⟩
  obtain ⟨C, hCmem, hCcov⟩ := hexC
  let A : ℕ → Set ℕ := fun n ↦ ⋃ i ≤ n, (B i ∪ C i)
  have hA : A ∈ monoI J := by
    rw [mem_monoI_iff]
    have hBJ := (mem_hatPI_iff.mp (mem_partI_iff.mp hB).1).1
    refine ⟨ideal_iUnion_le_mem J (fun i ↦ J.sup_mem (hBJ i) (hCmem i)), fun k x hx ↦ ?_⟩
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨i, Nat.le_succ_of_le hi, hxi⟩
  obtain ⟨E, hE, hEinf⟩ := hℰcov A hA
  obtain ⟨nE, hnE⟩ := hCcov (G E) ⟨E, hE, rfl⟩
  have hEmono := (mem_monoI_iff_monotone.mp (hℰsub hE)).2
  have hsub : {n : ℕ | ¬ E n ⊆ A n} ⊆ Set.Iio nE := by
    intro n hn
    by_contra hnot
    have hle : nE ≤ n := Nat.le_of_not_lt hnot
    refine hn fun x hxE ↦ ?_
    obtain ⟨k, hxk⟩ := mem_iUnion.mp ((mem_partI_iff.mp hB).2 ▸ mem_univ x)
    by_cases hkn : k ≤ n
    · exact mem_iUnion₂.mpr ⟨k, hkn, Or.inl hxk⟩
    · obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
      have hnm : n ≤ m := by omega
      have hxG : x ∈ G E := mem_iUnion.mpr ⟨m, hxk, hEmono hnm hxE⟩
      exact mem_iUnion₂.mpr ⟨nE, hle, Or.inr (hnE hxG)⟩
  exact hEinf ((Set.finite_lt_nat nE).subset hsub)

/-- **Theorem 5.2(1)** (`thm:bsigma-leq-min-bs-and-add-omega`, `paper.tex:1239-1240`): for any
ideal $\mathcal{I}$ and free ideal $\mathcal{J}$ on $\mathbb{N}$,
$\mathfrak{b}_\sigma(\mathcal{I}, \mathcal{J}) =
\min\{\mathfrak{b}_s(\mathcal{I} \cap \mathcal{J}, \mathcal{J}, \mathcal{I}),
\mathrm{add}_\omega(\mathcal{I}, \mathcal{J})\}$. -/
theorem thm_bSigma_eq_min (I J : Order.Ideal (Set ℕ)) [J.IsFree] :
    bSigma I J = min (bSubS (I ⊓ J) J I) (addOmega I J) :=
  le_antisymm (le_min (bSigma_le_bSubS_inf I J) (bSigma_le_addOmega I J))
    (min_bSubS_addOmega_le_bSigma I J)

/-- **Theorem 5.2(2)** (`thm:bsigma-leq-min-bs-and-add-omega`, `paper.tex:1242-1243`): for any
free ideal $\mathcal{I}$ on $\mathbb{N}$, $\mathfrak{b}_\sigma(\mathcal{I}) =
\min\{\mathfrak{b}_s(\mathcal{I}), \mathrm{add}_\omega(\mathcal{I})\}$. -/
theorem thm_bSigmaOne_eq_min (I : Order.Ideal (Set ℕ)) [I.IsFree] :
    bSigmaOne I = min (bSubSOne I) (addOmegaOne I) := by
  simpa only [bSigmaOne_def, bSubSOne_def, addOmegaOne_def, inf_idem] using
    thm_bSigma_eq_min I I

end Theorem52

/-! ### 4. Proposition 5.3(1)(a--d): Bounds for $\mathfrak{b}_s$ (`paper.tex:1331-1339`) -/

section Proposition53

/-- **Proposition 5.3(1)(a)** (`paper.tex:1334`): for any ideal $\mathcal{I}$ and free ideal
$\mathcal{J}$ on $\mathbb{N}$ with $\mathcal{I} \not\subseteq \mathcal{J}$,
$\mathfrak{b}_s(\mathcal{I} \cap \mathcal{J}, \mathcal{J}, \mathcal{I}) = 1$. -/
theorem bSubS_inf_eq_one_of_not_le (I J : Order.Ideal (Set ℕ)) [J.IsFree]
    (hIJ : ¬ I ≤ J) : bSubS (I ⊓ J) J I = 1 := by
  refine le_antisymm ?_ (one_le_bSubS_of_isFree (I ⊓ J) J I)
  have hex : ∃ S : Set ℕ, S ∈ I ∧ S ∉ J := by
    by_contra hnone
    push Not at hnone
    exact hIJ fun S hS ↦ hnone S hS
  obtain ⟨S, hSI, hSJ⟩ := hex
  let E : ℕ → Set ℕ
    | 0 => S
    | _ + 1 => ∅
  have hE : E ∈ hatPI I := by
    rw [mem_hatPI_iff]
    refine ⟨fun n ↦ ?_, fun i j hij ↦ ?_⟩
    · cases n with
      | zero => exact hSI
      | succ k => exact I.bot_mem
    · cases i <;> cases j <;> simp [E] at hij ⊢
  rw [bSubS_def]
  have hle : sInf {(#ℰ : WithTop Cardinal.{0}) | (ℰ : Set (ℕ → Set ℕ))
      (_ : ℰ ⊆ hatPI I ∧ ∀ A ∈ partI J, ∃ E ∈ ℰ, (⋃ n : ℕ, A (n + 1) ∩ ⋃ k ≤ n, E k) ∉ I ⊓ J)}
      ≤ (#({E} : Set (ℕ → Set ℕ)) : WithTop Cardinal.{0}) := by
    refine sInf_le ⟨{E}, ⟨?_, fun A hA ↦ ?_⟩, rfl⟩
    · rintro F rfl
      exact hE
    · refine ⟨E, mem_singleton E, fun hmem ↦ hSJ ?_⟩
      have hmemJ : (⋃ n : ℕ, A (n + 1) ∩ ⋃ k ≤ n, E k) ∈ J := (Order.Ideal.mem_inf.mp hmem).2
      have hsub : S ⊆ A 0 ∪ ⋃ n : ℕ, A (n + 1) ∩ ⋃ k ≤ n, E k := by
        intro x hxS
        by_cases hx0 : x ∈ A 0
        · exact Or.inl hx0
        · obtain ⟨k, hxk⟩ := mem_iUnion.mp ((mem_partI_iff.mp hA).2 ▸ mem_univ x)
          obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = n + 1 :=
            Nat.exists_eq_succ_of_ne_zero (fun h ↦ hx0 (h ▸ hxk))
          exact Or.inr (mem_iUnion.mpr ⟨n, hxk, mem_iUnion₂.mpr ⟨0, Nat.zero_le n, hxS⟩⟩)
      exact J.lower hsub (J.sup_mem ((mem_hatPI_iff.mp (mem_partI_iff.mp hA).1).1 0) hmemJ)
  simpa only [Cardinal.mk_singleton, WithTop.coe_one] using hle

/-- **Proposition 5.3(1)(b)** (`paper.tex:1335`): if $\mathcal{I} \subseteq \mathcal{J}$, then
$\aleph_1 \le \mathfrak{b}_s(\mathcal{I} \cap \mathcal{J}, \mathcal{J}, \mathcal{I})$. -/
theorem aleph_one_le_bSubS_inf_of_le (I J : Order.Ideal (Set ℕ)) [hI : I.IsFree] [hJ : J.IsFree]
    (hIJ : I ≤ J) : (Cardinal.aleph 1 : WithTop Cardinal.{0}) ≤ bSubS (I ⊓ J) J I := by
  rw [bSubS_def]
  refine le_sInf ?_
  rintro _ ⟨ℰ, ⟨hℰsub, hℰcov⟩, rfl⟩
  rw [WithTop.coe_le_coe]
  by_contra! hlt
  rw [Cardinal.lt_aleph_one_iff, Cardinal.le_aleph0_iff_set_countable] at hlt
  rcases ℰ.eq_empty_or_nonempty with rfl | hne
  · obtain ⟨E, hE, _⟩ := hℰcov (fun n : ℕ ↦ ({n} : Set ℕ)) (singletonPart_mem_partI J)
    exact hE
  · obtain ⟨e, he⟩ := hlt.exists_surjective hne
    let E : ℕ → ℕ → Set ℕ := fun m ↦ (e m).1
    let C : ℕ → Set ℕ := fun k ↦ (⋃ m ≤ k, ⋃ i ≤ k, E m i) ∪ Set.Iic k
    have hCmemI : ∀ k : ℕ, C k ∈ I := fun k ↦
      I.sup_mem (ideal_iUnion_le_mem I
        (fun m ↦ ideal_iUnion_le_mem I (mem_hatPI_iff.mp (hℰsub (e m).2)).1 k) k)
        (hI.finite_mem (Set.finite_le_nat k))
    have hCmemJ : ∀ k : ℕ, C k ∈ J := fun k ↦ hIJ (hCmemI k)
    have hCmono : Monotone C := fun k₁ k₂ hk x hx ↦ by
      rcases hx with hxU | hxI
      · obtain ⟨m, hm, hxU'⟩ := mem_iUnion₂.mp hxU
        obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hxU'
        exact Or.inl (mem_iUnion₂.mpr ⟨m, hm.trans hk, mem_iUnion₂.mpr ⟨i, hi.trans hk, hxi⟩⟩)
      · exact Or.inr (le_trans hxI hk)
    have hCcov : (⋃ k : ℕ, C k) = Set.univ := by
      ext x
      simp only [mem_iUnion, mem_union, mem_Iic, mem_univ, iff_true, C]
      exact ⟨x, Or.inr le_rfl⟩
    let A : ℕ → Set ℕ := disjDiff C
    have hA : A ∈ partI J := partOfMonotone_mem_partI hCmemJ hCmono hCcov
    obtain ⟨E', hE', hnot⟩ := hℰcov A hA
    obtain ⟨m, hm⟩ := he ⟨E', hE'⟩
    have hE'eq : E' = E m := (congrArg Subtype.val hm).symm
    rw [hE'eq] at hnot
    have hsub : (⋃ n : ℕ, A (n + 1) ∩ ⋃ i ≤ n, E m i) ⊆ ⋃ n < m, C (n + 1) := by
      intro x hx
      obtain ⟨n, hxA, hxE⟩ := mem_iUnion.mp hx
      by_cases hnm : n < m
      · exact mem_iUnion₂.mpr ⟨n, hnm, hxA.1⟩
      · exfalso
        have hmn : m ≤ n := Nat.le_of_not_lt hnm
        obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hxE
        have hxCn : x ∈ C n := Or.inl (mem_iUnion₂.mpr ⟨m, hmn, mem_iUnion₂.mpr ⟨i, hi, hxi⟩⟩)
        exact hxA.2 hxCn
    have hUnion_mem : (⋃ n < m, C (n + 1)) ∈ I ⊓ J := by
      cases m with
      | zero =>
        have hemp : (⋃ n < 0, C (n + 1)) = ∅ := by ext x; simp
        rw [hemp]
        exact (I ⊓ J).bot_mem
      | succ m₀ =>
        have hsub' : (⋃ n < m₀ + 1, C (n + 1)) ⊆ ⋃ n ≤ m₀, C (n + 1) := by
          intro x hx
          obtain ⟨n, hn, hxn⟩ := mem_iUnion₂.mp hx
          exact mem_iUnion₂.mpr ⟨n, Nat.lt_succ_iff.mp hn, hxn⟩
        exact (I ⊓ J).lower hsub'
          (ideal_iUnion_le_mem (I ⊓ J) (fun n ↦ Order.Ideal.mem_inf.mpr ⟨hCmemI _, hCmemJ _⟩) m₀)
    exact hnot ((I ⊓ J).lower hsub hUnion_mem)

/-- **Proposition 5.3(1)(c)** (lower bound, `paper.tex:1336`):
$\aleph_1 \le \mathfrak{b}_s(\mathcal{I})$ for every free ideal $\mathcal{I}$ on $\mathbb{N}$. -/
theorem aleph_one_le_bSubSOne (I : Order.Ideal (Set ℕ)) [I.IsFree] :
    (Cardinal.aleph 1 : WithTop Cardinal.{0}) ≤ bSubSOne I := by
  simpa only [bSubSOne_def, inf_idem] using aleph_one_le_bSubS_inf_of_le I I le_rfl

/-- **Proposition 5.3(1)(c)** (upper bound, `paper.tex:1336`):
$\mathfrak{b}_s(\mathcal{I}) \le \mathfrak{c}$ for every free ideal $\mathcal{I}$ on
$\mathbb{N}$. -/
theorem bSubSOne_le_continuum (I : Order.Ideal (Set ℕ)) [hI : I.IsFree] :
    bSubSOne I ≤ (Cardinal.continuum.{0} : WithTop Cardinal.{0}) := by
  rw [bSubSOne_def, bSubS_def]
  have hle : sInf {(#ℰ : WithTop Cardinal.{0}) | (ℰ : Set (ℕ → Set ℕ))
      (_ : ℰ ⊆ hatPI I ∧ ∀ A ∈ partI I, ∃ E ∈ ℰ, (⋃ n : ℕ, A (n + 1) ∩ ⋃ k ≤ n, E k) ∉ I)}
      ≤ (#(hatPI I) : WithTop Cardinal.{0}) := by
    refine sInf_le ⟨hatPI I, ⟨Subset.rfl, fun A hA ↦ ?_⟩, rfl⟩
    let E : ℕ → Set ℕ := fun k ↦ A (k + 1)
    have hAp := mem_hatPI_iff.mp (mem_partI_iff.mp hA).1
    have hE : E ∈ hatPI I := by
      rw [mem_hatPI_iff]
      exact ⟨fun k ↦ hAp.1 (k + 1), fun i j hij ↦ hAp.2 (Nat.succ_ne_succ_iff.mpr hij)⟩
    refine ⟨E, hE, fun hmem ↦ ?_⟩
    have huniv : Set.univ ⊆ A 0 ∪ ⋃ n : ℕ, A (n + 1) ∩ ⋃ k ≤ n, E k := by
      intro x _
      by_cases hx0 : x ∈ A 0
      · exact Or.inl hx0
      · obtain ⟨k, hxk⟩ := mem_iUnion.mp ((mem_partI_iff.mp hA).2 ▸ mem_univ x)
        obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = n + 1 :=
          Nat.exists_eq_succ_of_ne_zero (fun h ↦ hx0 (h ▸ hxk))
        exact Or.inr (mem_iUnion.mpr ⟨n, hxk, mem_iUnion₂.mpr ⟨n, le_rfl, hxk⟩⟩)
    have htop : (⊤ : Set ℕ) ∈ I := I.lower huniv (I.sup_mem (hAp.1 0) hmem)
    exact hI.toIsProper.top_notMem htop
  refine hle.trans (WithTop.coe_le_coe.mpr ?_)
  refine (Cardinal.mk_subtype_le _).trans_eq ?_
  rw [Cardinal.mk_arrow, Cardinal.lift_id, Cardinal.mk_set, Cardinal.mk_denumerable ℕ,
    ← Cardinal.power_mul, Cardinal.lift_aleph0, Cardinal.aleph0_mul_aleph0,
    Cardinal.two_power_aleph0]

private lemma boundingNumber_le_bSubS_finite (J : Order.Ideal (Set ℕ)) [hJ : J.IsFree] :
    (Cardinal.boundingNumber : WithTop Cardinal.{0}) ≤
      bSubS (Order.Ideal.finite ℕ) J (Order.Ideal.finite ℕ) := by
  classical
  rw [bSubS_def]
  refine le_sInf ?_
  rintro _ ⟨ℰ, ⟨hℰsub, hℰcov⟩, rfl⟩
  rw [WithTop.coe_le_coe]
  by_contra! hlt
  let bE : ℰ → ℕ → ℕ := fun E i ↦
    (Order.Ideal.mem_finite.mp ((mem_hatPI_iff.mp (hℰsub E.2)).1 i)).toFinset.sup id
  let mE : ℰ → ℕ → ℕ := fun E n ↦ (Finset.range (n + 1)).sup (bE E) + 1
  let ℱ : Set (ℕ → ℕ) := Set.range mE
  have hℱcard : #ℱ < Cardinal.boundingNumber := Cardinal.mk_range_le.trans_lt hlt
  have hℱbdd : Topology.IsEventuallyBoundedSeq ℱ :=
    Cardinal.isEventuallyBoundedSeq_of_card_lt_boundingNumber hℱcard
  obtain ⟨g₀, hg₀⟩ := Topology.isEventuallyBoundedSeq_iff.mp hℱbdd
  let G : ℕ → ℕ := Nat.rec (g₀ 0 + 1) fun n prev ↦ max (prev + 1) (g₀ (n + 1))
  have hGstep : ∀ n : ℕ, G n < G (n + 1) := fun n ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self (G n)) (le_max_left _ _)
  have hGmono : StrictMono G := strictMono_nat_of_lt_succ hGstep
  have hg₀_le : ∀ n : ℕ, g₀ n ≤ G n := by
    intro n
    cases n with
    | zero => exact Nat.le_succ (g₀ 0)
    | succ k => exact le_max_right _ _
  let C : ℕ → Set ℕ := fun k ↦ Set.Iio (G k)
  have hCmem : ∀ k : ℕ, C k ∈ J := fun k ↦ hJ.finite_mem (Set.finite_lt_nat (G k))
  have hCmono : Monotone C := fun _ _ hmn _ hx ↦ lt_of_lt_of_le hx (hGmono.monotone hmn)
  have hCcov : (⋃ k : ℕ, C k) = Set.univ := by
    ext x
    simp only [mem_iUnion, mem_Iio, mem_univ, iff_true, C]
    exact ⟨x + 1, Nat.lt_of_le_of_lt (hGmono.id_le x) (hGmono (Nat.lt_succ_self x))⟩
  let A : ℕ → Set ℕ := disjDiff C
  obtain ⟨E, hE, hnot⟩ := hℰcov A (partOfMonotone_mem_partI hCmem hCmono hCcov)
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.mp (hg₀ (mE ⟨E, hE⟩) ⟨⟨E, hE⟩, rfl⟩)
  have hsub : (⋃ n : ℕ, A (n + 1) ∩ ⋃ i ≤ n, E i) ⊆ Set.Iio (G n₀) := by
    intro x hx
    obtain ⟨n, hxA, hxE⟩ := mem_iUnion.mp hx
    by_cases hn : n < n₀
    · exact lt_of_lt_of_le hxA.1 (hGmono.monotone (Nat.succ_le_of_lt hn))
    · exfalso
      have hle : n₀ ≤ n := Nat.le_of_not_lt hn
      obtain ⟨i, hin, hxi⟩ := mem_iUnion₂.mp hxE
      have hx_fin : x ∈
          (Order.Ideal.mem_finite.mp ((mem_hatPI_iff.mp (hℰsub hE)).1 i)).toFinset :=
        (Set.Finite.mem_toFinset _).mpr hxi
      have hx_sup : x ≤ bE ⟨E, hE⟩ i := Finset.le_sup (f := id) hx_fin
      have hx_le : bE ⟨E, hE⟩ i ≤ (Finset.range (n + 1)).sup (bE ⟨E, hE⟩) :=
        Finset.le_sup (f := bE ⟨E, hE⟩) (Finset.mem_range.mpr (Nat.lt_succ_of_le hin))
      have hlt_G : x < G n :=
        lt_of_lt_of_le (Nat.lt_succ_of_le (hx_sup.trans hx_le)) ((hn₀ n hle).trans (hg₀_le n))
      exact hxA.2 hlt_G
  exact hnot (Order.Ideal.mem_finite.mpr ((Set.finite_lt_nat (G n₀)).subset hsub))

private lemma bSubS_finite_le_boundingNumber (J : Order.Ideal (Set ℕ)) [hJ : J.IsFree] :
    bSubS (Order.Ideal.finite ℕ) J (Order.Ideal.finite ℕ) ≤
      (Cardinal.boundingNumber : WithTop Cardinal.{0}) := by
  classical
  obtain ⟨ℱ, hℱunb, hℱcard⟩ := Cardinal.exists_not_isEventuallyBoundedSeq_card_eq
  let F : (ℕ → ℕ) → ℕ → ℕ := fun f n ↦ (Finset.range (n + 1)).sup f + n
  have hF_mono : ∀ f : ℕ → ℕ, StrictMono (F f) := fun f ↦ strictMono_nat_of_lt_succ fun n ↦ by
    have hsup : (Finset.range (n + 1)).sup f ≤ (Finset.range (n + 1 + 1)).sup f :=
      Finset.sup_mono (Finset.range_mono (Nat.le_succ (n + 1)))
    dsimp only [F]
    omega
  have hf_le_F : ∀ (f : ℕ → ℕ) (n : ℕ), f n ≤ F f n := fun f n ↦
    (Finset.le_sup (f := f) (Finset.mem_range.mpr (Nat.lt_succ_self n))).trans
      (Nat.le_add_right _ n)
  let E : (ℕ → ℕ) → ℕ → Set ℕ
    | f, 0 => Set.Iic (F f 0)
    | f, k + 1 => Set.Ioc (F f k) (F f (k + 1))
  have hE_hatPI : ∀ f : ℕ → ℕ, E f ∈ hatPI (Order.Ideal.finite ℕ) := by
    intro f
    rw [mem_hatPI_iff]
    have hlt_disj : ∀ i j : ℕ, i < j → Disjoint (E f i) (E f j) := by
      intro i j hlt
      cases j with
      | zero => exact absurd hlt (Nat.not_lt_zero i)
      | succ m =>
        rw [Set.disjoint_left]
        intro x hxi hxm
        have hle : x ≤ F f m := by
          cases i with
          | zero => exact le_trans hxi ((hF_mono f).monotone (Nat.zero_le m))
          | succ k => exact le_trans hxi.2 ((hF_mono f).monotone (Nat.lt_succ_iff.mp hlt))
        exact not_lt_of_ge hle hxm.1
    refine ⟨fun n ↦ Order.Ideal.mem_finite.mpr ?_, fun i j hij ↦ ?_⟩
    · cases n with
      | zero => exact Set.finite_le_nat (F f 0)
      | succ k => exact (Set.finite_le_nat (F f (k + 1))).subset Set.Ioc_subset_Iic_self
    · exact (lt_or_gt_of_ne hij).elim (hlt_disj i j) fun h ↦ (hlt_disj j i h).symm
  have hE_iUnion : ∀ (f : ℕ → ℕ) (n : ℕ), (⋃ i ≤ n, E f i) = Set.Iic (F f n) := by
    intro f n
    induction n with
    | zero => rw [iUnion_le_zero]
    | succ k ih =>
      rw [iUnion_le_succ, ih]
      ext x
      simp only [mem_union, mem_Iic, E, mem_Ioc]
      constructor
      · rintro (hx | ⟨_, hx⟩)
        · exact hx.trans ((hF_mono f).monotone (Nat.le_succ k))
        · exact hx
      · intro hx
        by_cases hxk : x ≤ F f k
        · exact Or.inl hxk
        · exact Or.inr ⟨Nat.lt_of_not_le hxk, hx⟩
  rw [bSubS_def]
  refine (sInf_le (a := (#(E '' ℱ) : WithTop Cardinal.{0})) ?_).trans
    (WithTop.coe_le_coe.mpr (Cardinal.mk_image_le.trans_eq hℱcard))
  refine ⟨E '' ℱ, ⟨?_, fun A hA ↦ ?_⟩, rfl⟩
  · rintro _ ⟨f, _, rfl⟩
    exact hE_hatPI f
  · have hex_step : ∀ N M : ℕ, ∃ p : ℕ × ℕ, N < p.1 ∧ M < p.2 ∧ p.2 ∈ A p.1 := by
      intro N M
      have hbad : (⋃ j ≤ N, A j) ∪ Set.Iic M ∈ J :=
        J.sup_mem (ideal_iUnion_le_mem J (mem_hatPI_iff.mp (mem_partI_iff.mp hA).1).1 N)
          (hJ.finite_mem (Set.finite_le_nat M))
      have hne_top : ∃ a : ℕ, a ∉ (⋃ j ≤ N, A j) ∪ Set.Iic M := by
        by_contra hnone
        push Not at hnone
        have huniv : (⊤ : Set ℕ) = (⋃ j ≤ N, A j) ∪ Set.Iic M := by
          ext a
          simp [hnone a]
        exact hJ.toIsProper.top_notMem (huniv ▸ hbad)
      obtain ⟨a, ha⟩ := hne_top
      rw [mem_union, not_or, mem_Iic, not_le] at ha
      obtain ⟨k, hka⟩ := mem_iUnion.mp ((mem_partI_iff.mp hA).2 ▸ mem_univ a)
      have hNk : N < k := by
        by_contra hkn
        exact ha.1 (mem_iUnion₂.mpr ⟨k, Nat.le_of_not_gt hkn, hka⟩)
      exact ⟨(k, a), hNk, ha.2, hka⟩
    let p : ℕ → ℕ × ℕ := Nat.rec (Classical.choose (hex_step 0 0)) fun _ prev ↦
      Classical.choose (hex_step prev.1 prev.2)
    let k : ℕ → ℕ := fun m ↦ (p m).1
    let a : ℕ → ℕ := fun m ↦ (p m).2
    have hk_pos : ∀ m : ℕ, 1 ≤ k m := by
      intro m
      induction m with
      | zero => exact (Classical.choose_spec (hex_step 0 0)).1
      | succ r ih =>
        have hlt : k r < k (r + 1) := (Classical.choose_spec (hex_step (k r) (a r))).1
        omega
    have hk_mono : StrictMono k := strictMono_nat_of_lt_succ fun m ↦
      (Classical.choose_spec (hex_step (k m) (a m))).1
    have ha_mono : StrictMono a := strictMono_nat_of_lt_succ fun m ↦
      (Classical.choose_spec (hex_step (k m) (a m))).2.1
    have ha_mem : ∀ m : ℕ, a m ∈ A (k m) := by
      intro m
      cases m with
      | zero => exact (Classical.choose_spec (hex_step 0 0)).2.2
      | succ r => exact (Classical.choose_spec (hex_step (k r) (a r))).2.2
    have hex_m : ∀ j : ℕ, ∃ m : ℕ, j ≤ k m - 1 := fun j ↦ by
      refine ⟨j + 1, ?_⟩
      have hj : j + 1 ≤ k (j + 1) := hk_mono.id_le (j + 1)
      omega
    let m₀ : ℕ → ℕ := fun j ↦ Nat.find (hex_m j)
    let g : ℕ → ℕ := fun j ↦ a (m₀ j)
    obtain ⟨f, hf, hfreq⟩ := Topology.not_isEventuallyBoundedSeq_iff.mp hℱunb g
    refine ⟨E f, ⟨f, hf, rfl⟩, fun hfin ↦ ?_⟩
    rw [Order.Ideal.mem_finite] at hfin
    obtain ⟨M, hM⟩ := hfin.bddAbove
    obtain ⟨j, hjge, hjlt⟩ := Filter.frequently_atTop.mp hfreq (k M)
    let m : ℕ := m₀ j
    have hjm : j ≤ k m - 1 := Nat.find_spec (hex_m j)
    have hkm_pos : 1 ≤ k m := hk_pos m
    have hMm : M < m := by
      have hklt : k M < k m := by omega
      exact hk_mono.lt_iff_lt.mp hklt
    have hMa : M < a m := lt_of_lt_of_le hMm (ha_mono.id_le m)
    have ham_le : a m ≤ F f (k m - 1) := by
      have h1 : a m < f j := hjlt
      have h2 : f j ≤ F f j := hf_le_F f j
      have h3 : F f j ≤ F f (k m - 1) := (hF_mono f).monotone hjm
      omega
    have ham_in : a m ∈ ⋃ n : ℕ, A (n + 1) ∩ ⋃ i ≤ n, E f i := by
      refine mem_iUnion.mpr ⟨k m - 1, ?_, ?_⟩
      · have hkeq : k m - 1 + 1 = k m := Nat.sub_add_cancel hkm_pos
        rw [hkeq]
        exact ha_mem m
      · rw [hE_iUnion f (k m - 1)]
        exact ham_le
    exact not_lt_of_ge (hM ham_in) hMa

/-- **Proposition 5.3(1)(d)** (`paper.tex:1338`): for any free ideal $\mathcal{J}$ on
$\mathbb{N}$, $\mathfrak{b}_s(\mathrm{Fin}, \mathcal{J}, \mathrm{Fin}) = \mathfrak{b}$. -/
theorem bSubS_finite_eq_boundingNumber (J : Order.Ideal (Set ℕ)) [J.IsFree] :
    bSubS (Order.Ideal.finite ℕ) J (Order.Ideal.finite ℕ) =
      (Cardinal.boundingNumber : WithTop Cardinal.{0}) :=
  le_antisymm (bSubS_finite_le_boundingNumber J) (boundingNumber_le_bSubS_finite J)

/-- **Proposition 5.3(1)** (`prop:bounds-for-bs`, `paper.tex:1331-1339`): combined bounds for
$\mathfrak{b}_s$ on free ideals $\mathcal{I}, \mathcal{J}$ on $\mathbb{N}$. -/
theorem prop_bounds_for_bSubS (I J : Order.Ideal (Set ℕ)) [I.IsFree] [J.IsFree] :
    (¬ I ≤ J → bSubS (I ⊓ J) J I = 1) ∧
    (I ≤ J → (Cardinal.aleph 1 : WithTop Cardinal.{0}) ≤ bSubS (I ⊓ J) J I) ∧
    ((Cardinal.aleph 1 : WithTop Cardinal.{0}) ≤ bSubSOne I ∧
      bSubSOne I ≤ (Cardinal.continuum.{0} : WithTop Cardinal.{0})) ∧
    bSubS (Order.Ideal.finite ℕ) J (Order.Ideal.finite ℕ) =
      (Cardinal.boundingNumber : WithTop Cardinal.{0}) :=
  ⟨bSubS_inf_eq_one_of_not_le I J, aleph_one_le_bSubS_inf_of_le I J,
    ⟨aleph_one_le_bSubSOne I, bSubSOne_le_continuum I⟩, bSubS_finite_eq_boundingNumber J⟩

end Proposition53

end Papers.arxiv_2308_09557
