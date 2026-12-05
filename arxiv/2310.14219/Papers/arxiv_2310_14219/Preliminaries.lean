module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shu Liu and Chaoping Xing, "Nonlinear codes with low redundancy",
arXiv:2310.14219 (v1, 2023), https://arxiv.org/abs/2310.14219.
Original paper copyright (c) 2023 Shu Liu and Chaoping Xing, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.InformationTheory.Coding.MDSDefect

import Mathlib.LinearAlgebra.Projectivization.Cardinality

/-!
# Preliminaries for "Nonlinear codes with low redundancy" (`arXiv:2310.14219v1`)

This module formalizes the introductory definitions, coding-theoretic conventions, and preliminary
lemmas from Sections 1, 2.1, 2.2, 2.4, and 2.5 of Shu Liu and Chaoping Xing,
*"Nonlinear codes with low redundancy"* (`arXiv:2310.14219v1`). Section 2.3 (Singleton bound,
defect, Main Conjecture on MDS codes, and Lemma 2.1) is formalized in
`Papers.arxiv_2310_14219.Defect`.

## Main declarations

* `Papers.arxiv_2310_14219.IsQaryCode`, `Papers.arxiv_2310_14219.IsQaryDistCode`,
  `Papers.arxiv_2310_14219.IsExactQaryDistCode`, `Papers.arxiv_2310_14219.IsQaryLinearCode`.
* `Papers.arxiv_2310_14219.adversaryErrorRadius`,
  `Papers.arxiv_2310_14219.two_mul_adversaryErrorRadius_add_one_le`,
  `Papers.arxiv_2310_14219.eq_of_mem_hammingBall_adversaryErrorRadius`.
* `Papers.arxiv_2310_14219.zeroOutCoords`,
  `Papers.arxiv_2310_14219.hammingDist_le_hammingDist_zeroOutCoords_add_card`,
  `Papers.arxiv_2310_14219.hammingDist_zeroOutCoords_eq_sub_of_subset`,
  `Papers.arxiv_2310_14219.exists_isQaryDistCode_zeroOutCoords`,
  `Papers.arxiv_2310_14219.exists_isExactQaryDistCode_zeroOutCoords`.
* `Papers.arxiv_2310_14219.IsOptimalQaryCode`,
  `Papers.arxiv_2310_14219.exists_isOptimalQaryCode`,
  `Papers.arxiv_2310_14219.IsOptimalLinearCode`,
  `Papers.arxiv_2310_14219.isOptimalLinearCode_iff_logb`,
  `Papers.arxiv_2310_14219.exists_isOptimalLinearCode`,
  `Papers.arxiv_2310_14219.maxHammingCodeCard_anti_dist_paper`,
  `Papers.arxiv_2310_14219.maxHammingCodeCard_mono_length_paper`,
  `Papers.arxiv_2310_14219.normalizedMaxCodeSize`,
  `Papers.arxiv_2310_14219.normalizedMaxLinearCodeSize`,
  `Papers.arxiv_2310_14219.normalizedMaxLinearCodeSize_eq_maxLinearCodeDim`,
  `Papers.arxiv_2310_14219.minRedundancy_eq_sub_normalizedMaxCodeSize`,
  `Papers.arxiv_2310_14219.minLinearRedundancy_eq_sub_normalizedMaxLinearCodeSize`,
  `Papers.arxiv_2310_14219.minRedundancy_le_minLinearRedundancy_paper`.
* `Papers.arxiv_2310_14219.maxHammingCodeCard_hammingLength_three`,
  `Papers.arxiv_2310_14219.maxLinearCodeCard_hammingLength_three`,
  `Papers.arxiv_2310_14219.minRedundancy_hammingLength_three`,
  `Papers.arxiv_2310_14219.minLinearRedundancy_hammingLength_three`.
* `Papers.arxiv_2310_14219.lemma_2_2`, `Papers.arxiv_2310_14219.lemma_2_2_hammingMinDist`.
* `Papers.arxiv_2310_14219.grs_length_le_card`, `Papers.arxiv_2310_14219.grs_finrank`,
  `Papers.arxiv_2310_14219.grs_lemma`, `Papers.arxiv_2310_14219.grs_dual_identity`,
  `Papers.arxiv_2310_14219.isMDS_grs_dual`.

## Source correspondence

* `main.tex` (`arXiv:2310.14219v1`):
  * Section 1, line 247 (Hamming code optimality at $n = (q^r - 1)/(q - 1)$, $d = 3$):
    `maxHammingCodeCard_hammingLength_three`, `maxLinearCodeCard_hammingLength_three`,
    `minRedundancy_hammingLength_three`, `minLinearRedundancy_hammingLength_three`.
  * Section 2.1, lines 273–277: `IsQaryCode`, `IsQaryDistCode`, `IsExactQaryDistCode`,
    `IsQaryLinearCode`, `adversaryErrorRadius`, `eq_of_mem_hammingBall_adversaryErrorRadius`,
    `zeroOutCoords`, `exists_isQaryDistCode_zeroOutCoords`,
    `exists_isExactQaryDistCode_zeroOutCoords`.
  * Section 2.2, lines 278–298:
    `IsOptimalQaryCode`, `IsOptimalLinearCode`, `maxHammingCodeCard_anti_dist_paper`,
    `maxHammingCodeCard_mono_length_paper`, `normalizedMaxCodeSize`,
    `normalizedMaxLinearCodeSize`, `normalizedMaxLinearCodeSize_eq_maxLinearCodeDim`,
    `minRedundancy_eq_sub_normalizedMaxCodeSize`,
    `minLinearRedundancy_eq_sub_normalizedMaxLinearCodeSize`,
    `minRedundancy_le_minLinearRedundancy_paper`.
  * Section 2.4, lines 354–358: `lemma_2_2`, `lemma_2_2_hammingMinDist`.
  * Section 2.5, lines 360–373: `grs_length_le_card`, `grs_finrank`, `grs_lemma`,
    `grs_dual_identity`, `isMDS_grs_dual`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2310_14219

open Finset TauCeti

/-! ### 1. Section 2.1 — Code notations, adversary errors, and coordinate-zeroing propagation -/

section NotationsAndPropagation

/-- A finite subset `C : Finset (Fin n → Fin q)` is a $q$-ary $(n, M)$-code (`IsQaryCode C M`) if it
has cardinality `M`. -/
def IsQaryCode {q n : ℕ} (C : Finset (Fin n → Fin q)) (M : ℕ) : Prop :=
  C.card = M

/-- Definitional expansion of `IsQaryCode`. -/
theorem isQaryCode_def {q n : ℕ} (C : Finset (Fin n → Fin q)) (M : ℕ) :
    IsQaryCode C M = (C.card = M) :=
  rfl

@[simp, grind =]
theorem isQaryCode_iff {q n M : ℕ} {C : Finset (Fin n → Fin q)} :
    IsQaryCode C M ↔ C.card = M :=
  Iff.rfl

/-- A finite subset `C : Finset (Fin n → Fin q)` is a $q$-ary $(n, M, d)$-code with pairwise Hamming
separation at least `d` (`IsQaryDistCode C M d`) if `C.card = M` and every pair of distinct
codewords in `C` has Hamming distance at least `d`. -/
def IsQaryDistCode {q n : ℕ} (C : Finset (Fin n → Fin q)) (M d : ℕ) : Prop :=
  C.card = M ∧ ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y

/-- Definitional expansion of `IsQaryDistCode`. -/
theorem isQaryDistCode_def {q n : ℕ} (C : Finset (Fin n → Fin q)) (M d : ℕ) :
    IsQaryDistCode C M d = (C.card = M ∧ ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y) :=
  rfl

@[simp, grind =]
theorem isQaryDistCode_iff {q n M d : ℕ} {C : Finset (Fin n → Fin q)} :
    IsQaryDistCode C M d ↔ C.card = M ∧ ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y :=
  Iff.rfl

/-- A finite subset `C : Finset (Fin n → Fin q)` is a $q$-ary $(n, M, d)$-code with exact minimum
Hamming distance `d` (`IsExactQaryDistCode C M d`) if `C.card = M` and
`(C : Set (Fin n → Fin q)).hammingMinDist = d`. -/
def IsExactQaryDistCode {q n : ℕ} (C : Finset (Fin n → Fin q)) (M d : ℕ) : Prop :=
  C.card = M ∧ (C : Set (Fin n → Fin q)).hammingMinDist = d

/-- Definitional expansion of `IsExactQaryDistCode`. -/
theorem isExactQaryDistCode_def {q n : ℕ} (C : Finset (Fin n → Fin q)) (M d : ℕ) :
    IsExactQaryDistCode C M d = (C.card = M ∧ (C : Set (Fin n → Fin q)).hammingMinDist = d) :=
  rfl

@[simp, grind =]
theorem isExactQaryDistCode_iff {q n M d : ℕ} {C : Finset (Fin n → Fin q)} :
    IsExactQaryDistCode C M d ↔ C.card = M ∧ (C : Set (Fin n → Fin q)).hammingMinDist = d :=
  Iff.rfl

/-- Every exact $(n, M, d)_q$-code satisfies the pairwise distance threshold
`IsQaryDistCode C M d`. -/
theorem IsExactQaryDistCode.isQaryDistCode {q n M d : ℕ} {C : Finset (Fin n → Fin q)}
    (hC : IsExactQaryDistCode C M d) : IsQaryDistCode C M d :=
  ⟨hC.1, fun _ hx _ hy hne ↦ hC.2 ▸ Set.hammingMinDist_le hx hy hne⟩

/-- A linear code `C : LinearCode F (Fin n)` is an $[n, k, d]$-linear code over `F`
(`IsQaryLinearCode C k d`) if it has dimension `k` and exact minimum Hamming distance `d`. -/
def IsQaryLinearCode {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    (C : LinearCode F (Fin n)) (k d : ℕ) : Prop :=
  Module.finrank F C = k ∧ (C : Set (Fin n → F)).hammingMinDist = d

/-- Definitional expansion of `IsQaryLinearCode`. -/
theorem isQaryLinearCode_def {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    (C : LinearCode F (Fin n)) (k d : ℕ) :
    IsQaryLinearCode C k d =
      (Module.finrank F C = k ∧ (C : Set (Fin n → F)).hammingMinDist = d) :=
  rfl

@[simp, grind =]
theorem isQaryLinearCode_iff {F : Type*} [Field F] [DecidableEq F] {n k d : ℕ}
    {C : LinearCode F (Fin n)} :
    IsQaryLinearCode C k d ↔
      Module.finrank F C = k ∧ (C : Set (Fin n → F)).hammingMinDist = d :=
  Iff.rfl

/-- The adversary error-correction radius $\lfloor (d - 1)/2 \rfloor$ of a code with minimum Hamming
distance `d`. -/
def adversaryErrorRadius (d : ℕ) : ℕ :=
  (d - 1) / 2

/-- Definitional expansion of `adversaryErrorRadius`. -/
theorem adversaryErrorRadius_def (d : ℕ) :
    adversaryErrorRadius d = (d - 1) / 2 :=
  rfl

/-- For `1 ≤ d`, `2 * adversaryErrorRadius d + 1 ≤ d`. -/
theorem two_mul_adversaryErrorRadius_add_one_le {d : ℕ} (hd : 1 ≤ d) :
    2 * adversaryErrorRadius d + 1 ≤ d := by
  rw [adversaryErrorRadius_def]
  omega

/-- A code `C : Set (ι → α)` with minimum Hamming distance at least `d` (`1 ≤ d`) uniquely corrects
up to `adversaryErrorRadius d = (d - 1) / 2` adversary errors. -/
theorem eq_of_mem_hammingBall_adversaryErrorRadius
    {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]
    {C : Set (ι → α)} {d : ℕ} (hd1 : 1 ≤ d) (hd : d ≤ C.hammingMinDist)
    {c₁ c₂ y : ι → α} (hc₁ : c₁ ∈ C) (hc₂ : c₂ ∈ C)
    (hy₁ : y ∈ TauCeti.hammingBall c₁ (adversaryErrorRadius d))
    (hy₂ : y ∈ TauCeti.hammingBall c₂ (adversaryErrorRadius d)) :
    c₁ = c₂ :=
  TauCeti.eq_of_mem_hammingBall_of_two_mul_add_one_le_hammingMinDist
    ((two_mul_adversaryErrorRadius_add_one_le hd1).trans hd) hc₁ hc₂ hy₁ hy₂

/-- Coordinate-zeroing map on `Fin n → Fin q` that replaces every coordinate in `S` by `0` and
leaves coordinates outside `S` unchanged. -/
def zeroOutCoords {q n : ℕ} [NeZero q] (S : Finset (Fin n)) (x : Fin n → Fin q) :
    Fin n → Fin q :=
  fun i ↦ if i ∈ S then 0 else x i

/-- Definitional expansion of `zeroOutCoords`. -/
theorem zeroOutCoords_def {q n : ℕ} [NeZero q] (S : Finset (Fin n)) (x : Fin n → Fin q) :
    zeroOutCoords S x = fun i ↦ if i ∈ S then 0 else x i :=
  rfl

@[simp, grind =]
theorem zeroOutCoords_apply {q n : ℕ} [NeZero q] (S : Finset (Fin n)) (x : Fin n → Fin q)
    (i : Fin n) :
    zeroOutCoords S x i = if i ∈ S then 0 else x i :=
  rfl

/-- Zeroing out coordinates in `S` reduces the Hamming distance between any two words `x` and `y` by
at most `S.card`. -/
theorem hammingDist_le_hammingDist_zeroOutCoords_add_card {q n : ℕ} [NeZero q]
    (S : Finset (Fin n)) (x y : Fin n → Fin q) :
    hammingDist x y ≤ hammingDist (zeroOutCoords S x) (zeroOutCoords S y) + S.card := by
  have hsub :
      (Finset.univ.filter fun i : Fin n ↦ x i ≠ y i) ⊆
        (Finset.univ.filter fun i : Fin n ↦ zeroOutCoords S x i ≠ zeroOutCoords S y i) ∪ S := by
    intro i hi
    rw [Finset.mem_filter] at hi
    rw [Finset.mem_union, Finset.mem_filter]
    by_cases hiS : i ∈ S
    · exact Or.inr hiS
    · exact Or.inl ⟨Finset.mem_univ i, by simpa [zeroOutCoords, hiS] using hi.2⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

/-- When `x` and `y` differ at every coordinate of `S`, zeroing out `S` decreases their Hamming
distance by exactly `S.card`. -/
theorem hammingDist_zeroOutCoords_eq_sub_of_subset {q n : ℕ} [NeZero q]
    {S : Finset (Fin n)} {x y : Fin n → Fin q} (hS : ∀ i ∈ S, x i ≠ y i) :
    hammingDist (zeroOutCoords S x) (zeroOutCoords S y) = hammingDist x y - S.card := by
  have hflt :
      (Finset.univ.filter fun i : Fin n ↦ zeroOutCoords S x i ≠ zeroOutCoords S y i) =
        (Finset.univ.filter fun i : Fin n ↦ x i ≠ y i) \ S := by
    ext i
    rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter]
    by_cases hiS : i ∈ S <;> simp [zeroOutCoords, hiS]
  have hsub : S ⊆ Finset.univ.filter fun i : Fin n ↦ x i ≠ y i := by
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hS i hi⟩
  change (Finset.univ.filter fun i : Fin n ↦ zeroOutCoords S x i ≠ zeroOutCoords S y i).card =
    (Finset.univ.filter fun i : Fin n ↦ x i ≠ y i).card - S.card
  rw [hflt, Finset.card_sdiff_of_subset hsub]

/-- **Coordinate-zeroing distance propagation** (pairwise separation form): if `C` is a $q$-ary
$(n, M, d_1)$-code with `1 ≤ d ≤ d₁` and `d₁ - d ≤ n`, then zeroing out any subset `S` of
`d₁ - d` coordinates yields a $q$-ary $(n, M, d)$-code. -/
theorem exists_isQaryDistCode_zeroOutCoords {q n M d d₁ : ℕ} [NeZero q]
    {C : Finset (Fin n → Fin q)} (hC : IsQaryDistCode C M d₁)
    (hd1 : 1 ≤ d) (hdd : d ≤ d₁) (hd₁n : d₁ - d ≤ n) :
    ∃ S : Finset (Fin n), S.card = d₁ - d ∧ IsQaryDistCode (C.image (zeroOutCoords S)) M d := by
  have hcard_univ : d₁ - d ≤ (Finset.univ : Finset (Fin n)).card := by simpa using hd₁n
  obtain ⟨S, -, hS_card⟩ := Finset.exists_subset_card_eq hcard_univ
  have hinj : Set.InjOn (zeroOutCoords S) (C : Set (Fin n → Fin q)) := by
    intro x hx y hy hxy
    by_contra hne
    have hd₁_le := hC.2 x hx y hy hne
    have hbound := hammingDist_le_hammingDist_zeroOutCoords_add_card S x y
    rw [hxy, hammingDist_self, zero_add, hS_card] at hbound
    omega
  refine ⟨S, hS_card, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn hinj, hC.1]
  · intro u hu v hv huv
    rcases Finset.mem_image.mp hu with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.mp hv with ⟨y, hy, rfl⟩
    have hxy : x ≠ y := fun h ↦ huv (congrArg (zeroOutCoords S) h)
    have hd₁_le := hC.2 x hx y hy hxy
    have hbound := hammingDist_le_hammingDist_zeroOutCoords_add_card S x y
    omega

/-- **Coordinate-zeroing distance propagation** (exact minimum distance form): if `C` is a $q$-ary
$(n, M, d_1)$-code with exact minimum distance `d₁`, `2 ≤ M`, and `1 ≤ d ≤ d₁`, then choosing a
subset `S` of `d₁ - d` coordinates where a minimum-distance pair differs turns `C` into a $q$-ary
$(n, M, d)$-code with exact minimum distance `d`. -/
theorem exists_isExactQaryDistCode_zeroOutCoords {q n M d d₁ : ℕ} [NeZero q]
    {C : Finset (Fin n → Fin q)} (hC : IsExactQaryDistCode C M d₁)
    (hM : 2 ≤ M) (hd1 : 1 ≤ d) (hdd : d ≤ d₁) :
    ∃ S : Finset (Fin n),
      S.card = d₁ - d ∧ IsExactQaryDistCode (C.image (zeroOutCoords S)) M d := by
  have hcard_C : C.card = M := hC.1
  have hnt : (C : Set (Fin n → Fin q)).Nontrivial := by
    apply Finset.one_lt_card_iff_nontrivial.mp
    omega
  obtain ⟨x₀, hx₀, y₀, hy₀, hxy₀, hdist₀⟩ := Set.exists_hammingDist_eq_hammingMinDist hnt
  rw [hC.2] at hdist₀
  let D₀ : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ x₀ i ≠ y₀ i
  have hD₀_card : D₀.card = d₁ := hdist₀
  have hsub_le : d₁ - d ≤ D₀.card := by omega
  obtain ⟨S, hSD₀, hS_card⟩ := Finset.exists_subset_card_eq hsub_le
  have hinj : Set.InjOn (zeroOutCoords S) (C : Set (Fin n → Fin q)) := by
    intro x hx y hy hxy
    by_contra hne
    have hd₁_le : d₁ ≤ hammingDist x y := hC.2 ▸ Set.hammingMinDist_le hx hy hne
    have hbound := hammingDist_le_hammingDist_zeroOutCoords_add_card S x y
    rw [hxy, hammingDist_self, zero_add, hS_card] at hbound
    omega
  have hcard_img : (C.image (zeroOutCoords S)).card = M := by
    rw [Finset.card_image_of_injOn hinj, hC.1]
  have hnt_img : ((C.image (zeroOutCoords S) : Finset (Fin n → Fin q)) :
      Set (Fin n → Fin q)).Nontrivial := by
    apply Finset.one_lt_card_iff_nontrivial.mp
    omega
  refine ⟨S, hS_card, hcard_img, ?_⟩
  apply le_antisymm
  · have hdist_S : hammingDist (zeroOutCoords S x₀) (zeroOutCoords S y₀) = d := by
      rw [hammingDist_zeroOutCoords_eq_sub_of_subset
        (fun i hi ↦ (Finset.mem_filter.mp (hSD₀ hi)).2), hdist₀, hS_card]
      omega
    have hne_S : zeroOutCoords S x₀ ≠ zeroOutCoords S y₀ := by
      intro heq
      rw [heq, hammingDist_self] at hdist_S
      omega
    have hx₀_img : zeroOutCoords S x₀ ∈ (C.image (zeroOutCoords S) : Set (Fin n → Fin q)) :=
      Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hx₀)
    have hy₀_img : zeroOutCoords S y₀ ∈ (C.image (zeroOutCoords S) : Set (Fin n → Fin q)) :=
      Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hy₀)
    exact (Set.hammingMinDist_le hx₀_img hy₀_img hne_S).trans_eq hdist_S
  · rw [Set.le_hammingMinDist_iff hnt_img]
    intro u hu v hv huv
    rcases Finset.mem_image.mp hu with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.mp hv with ⟨y, hy, rfl⟩
    have hxy : x ≠ y := fun h ↦ huv (congrArg (zeroOutCoords S) h)
    have hd₁_le : d₁ ≤ hammingDist x y := hC.2 ▸ Set.hammingMinDist_le hx hy hxy
    have hbound := hammingDist_le_hammingDist_zeroOutCoords_add_card S x y
    omega

end NotationsAndPropagation

/-! ### 2. Section 2.2 & Section 1 — Optimal codes, redundancies, and Hamming code optimality -/

section OptimalCodesAndRedundancy

/-- A $q$-ary code `C : Finset (Fin n → Fin q)` with pairwise Hamming distance at least `d` is
**optimal** (`IsOptimalQaryCode C d`) if its cardinality attains $A_q(n, d)$
(`TauCeti.maxHammingCodeCard q n d`). -/
def IsOptimalQaryCode {q n : ℕ} (C : Finset (Fin n → Fin q)) (d : ℕ) : Prop :=
  (∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y) ∧ C.card = TauCeti.maxHammingCodeCard q n d

/-- Definitional expansion of `IsOptimalQaryCode`. -/
theorem isOptimalQaryCode_def {q n : ℕ} (C : Finset (Fin n → Fin q)) (d : ℕ) :
    IsOptimalQaryCode C d =
      ((∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y) ∧
        C.card = TauCeti.maxHammingCodeCard q n d) :=
  rfl

@[simp, grind =]
theorem isOptimalQaryCode_iff {q n d : ℕ} {C : Finset (Fin n → Fin q)} :
    IsOptimalQaryCode C d ↔
      (∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y) ∧
        C.card = TauCeti.maxHammingCodeCard q n d :=
  Iff.rfl

/-- For every alphabet size `q`, block length `n`, and distance threshold `d`, there exists an
optimal $q$-ary code `C : Finset (Fin n → Fin q)`. -/
theorem exists_isOptimalQaryCode (q n d : ℕ) :
    ∃ C : Finset (Fin n → Fin q), IsOptimalQaryCode C d :=
  TauCeti.exists_hammingCode_card_eq_maxHammingCodeCard q n d

/-- A linear code `C : LinearCode F (Fin n)` with pairwise Hamming distance at least `d` is
**optimal** (`IsOptimalLinearCode C d`) if its dimension attains $k_q(n, d)$
(`TauCeti.maxLinearCodeDim F n d`). -/
def IsOptimalLinearCode {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    (C : LinearCode F (Fin n)) (d : ℕ) : Prop :=
  (∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y) ∧
    Module.finrank F C = TauCeti.maxLinearCodeDim F n d

/-- Definitional expansion of `IsOptimalLinearCode`. -/
theorem isOptimalLinearCode_def {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    (C : LinearCode F (Fin n)) (d : ℕ) :
    IsOptimalLinearCode C d =
      ((∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y) ∧
        Module.finrank F C = TauCeti.maxLinearCodeDim F n d) :=
  rfl

@[simp, grind =]
theorem isOptimalLinearCode_iff {F : Type*} [Field F] [DecidableEq F] {n d : ℕ}
    {C : LinearCode F (Fin n)} :
    IsOptimalLinearCode C d ↔
      (∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y) ∧
        Module.finrank F C = TauCeti.maxLinearCodeDim F n d :=
  Iff.rfl

/-- Over a finite field `F`, a linear code `C : LinearCode F (Fin n)` is optimal for distance `d`
if and only if it has pairwise distance at least `d` and dimension equal to
$\log_{|F|} K_{|F|}(n, d)$. -/
theorem isOptimalLinearCode_iff_logb {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n d : ℕ} {C : LinearCode F (Fin n)} :
    IsOptimalLinearCode C d ↔
      (∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y) ∧
        (Module.finrank F C : ℝ) =
          Real.logb (Fintype.card F) (TauCeti.maxLinearCodeCard F n d : ℝ) := by
  rw [isOptimalLinearCode_iff, TauCeti.logb_maxLinearCodeCard, Nat.cast_inj]

/-- For every field `F`, block length `n`, and distance threshold `d`, there exists an optimal
linear code `C : LinearCode F (Fin n)`. -/
theorem exists_isOptimalLinearCode (F : Type*) [Field F] [DecidableEq F] (n d : ℕ) :
    ∃ C : LinearCode F (Fin n), IsOptimalLinearCode C d :=
  TauCeti.exists_linearCode_finrank_eq_maxLinearCodeDim F n d

/-- $A_q(n, d)$ is antitone in the minimum distance $d$ (Section 2.2, line 291). -/
theorem maxHammingCodeCard_anti_dist_paper (q n : ℕ) {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) :
    TauCeti.maxHammingCodeCard q n d₂ ≤ TauCeti.maxHammingCodeCard q n d₁ :=
  TauCeti.maxHammingCodeCard_anti_dist q n hd

/-- $A_q(n, d)$ is monotone in the block length $n$ for $q \ge 1$ (Section 2.2, line 291). -/
theorem maxHammingCodeCard_mono_length_paper {q : ℕ} (hq : 1 ≤ q) {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂)
    (d : ℕ) :
    TauCeti.maxHammingCodeCard q n₁ d ≤ TauCeti.maxHammingCodeCard q n₂ d :=
  TauCeti.maxHammingCodeCard_mono_length hq hn d

/-- The normalized maximum $q$-ary code size $a_q(n, d) = \log_q A_q(n, d)$. -/
noncomputable def normalizedMaxCodeSize (q n d : ℕ) : ℝ :=
  Real.logb q (TauCeti.maxHammingCodeCard q n d : ℝ)

/-- Definitional expansion of `normalizedMaxCodeSize`. -/
theorem normalizedMaxCodeSize_def (q n d : ℕ) :
    normalizedMaxCodeSize q n d = Real.logb q (TauCeti.maxHammingCodeCard q n d : ℝ) :=
  rfl

/-- The normalized maximum linear code size $k_q(n, d) = \log_q K_q(n, d)$ over a finite field
`F`. -/
noncomputable def normalizedMaxLinearCodeSize (F : Type*) [Field F] [Fintype F] (n d : ℕ) : ℝ :=
  Real.logb (Fintype.card F) (TauCeti.maxLinearCodeCard F n d : ℝ)

/-- Definitional expansion of `normalizedMaxLinearCodeSize`. -/
theorem normalizedMaxLinearCodeSize_def (F : Type*) [Field F] [Fintype F] (n d : ℕ) :
    normalizedMaxLinearCodeSize F n d =
      Real.logb (Fintype.card F) (TauCeti.maxLinearCodeCard F n d : ℝ) :=
  rfl

/-- The normalized maximum linear code size $k_q(n, d) = \log_q K_q(n, d)$ is always the integer
dimension `TauCeti.maxLinearCodeDim F n d`. -/
@[simp]
theorem normalizedMaxLinearCodeSize_eq_maxLinearCodeDim
    (F : Type*) [Field F] [Fintype F] (n d : ℕ) :
    normalizedMaxLinearCodeSize F n d = (TauCeti.maxLinearCodeDim F n d : ℝ) :=
  TauCeti.logb_maxLinearCodeCard F n d

/-- The minimal nonlinear redundancy $r_q(n, d)$ equals $n - a_q(n, d)$. -/
theorem minRedundancy_eq_sub_normalizedMaxCodeSize (q n d : ℕ) :
    TauCeti.minRedundancy q n d = (n : ℝ) - normalizedMaxCodeSize q n d :=
  rfl

/-- The minimal linear redundancy $r_q^L(n, d)$ equals $n - k_q(n, d)$. -/
theorem minLinearRedundancy_eq_sub_normalizedMaxLinearCodeSize
    (F : Type*) [Field F] [Fintype F] (n d : ℕ) :
    TauCeti.minLinearRedundancy F n d = (n : ℝ) - normalizedMaxLinearCodeSize F n d :=
  rfl

/-- Minimal nonlinear redundancy never exceeds minimal linear redundancy:
$r_q(n, d) \le r_q^L(n, d)$. -/
theorem minRedundancy_le_minLinearRedundancy_paper
    (F : Type*) [Field F] [Fintype F] (n d : ℕ) :
    TauCeti.minRedundancy (Fintype.card F) n d ≤ TauCeti.minLinearRedundancy F n d :=
  TauCeti.minRedundancy_le_minLinearRedundancy F n d

private lemma geom_sum_ge_rank (q r : ℕ) (hq : 1 ≤ q) :
    r ≤ ∑ i ∈ Finset.range r, q ^ i := by
  calc r = ∑ _i ∈ Finset.range r, 1 := by simp
    _ ≤ ∑ i ∈ Finset.range r, q ^ i :=
      Finset.sum_le_sum fun i _ ↦ Nat.one_le_pow i q hq

private lemma hammingLength_code_bounds (F : Type*) [Field F] [Fintype F]
    {r : ℕ} (hr : 2 ≤ r) :
    Fintype.card F ^ ((∑ i ∈ Finset.range r, Fintype.card F ^ i) - r) ≤
        TauCeti.maxLinearCodeCard F (∑ i ∈ Finset.range r, Fintype.card F ^ i) 3 ∧
      TauCeti.maxHammingCodeCard (Fintype.card F)
          (∑ i ∈ Finset.range r, Fintype.card F ^ i) 3 ≤
        Fintype.card F ^ ((∑ i ∈ Finset.range r, Fintype.card F ^ i) - r) := by
  classical
  let V := Fin r → F
  let _ : Fintype (Projectivization F V) := Fintype.ofFinite _
  let n := ∑ i ∈ Finset.range r, Fintype.card F ^ i
  have hcard_PV : Fintype.card (Projectivization F V) = n := by
    rw [Fintype.card_eq_nat_card,
      Projectivization.card_of_finrank F V (Module.finrank_fin_fun (R := F)),
      Nat.card_eq_fintype_card]
  let e : Fin n ≃ Projectivization F V := (Fintype.equivFinOfCardEq hcard_PV).symm
  let C : LinearCode F (Fin n) := TauCeti.reindex (TauCeti.projectiveHammingCode F V) e
  have hparams := TauCeti.parameters_projectiveHammingCode_fin (F := F) hr
  have hd : (C : Set (Fin n → F)).hammingMinDist = 3 := by
    rw [TauCeti.hammingMinDist_reindex]
    exact hparams.2.1
  have hdim : Module.finrank F C = n - r := by
    rw [TauCeti.finrank_reindex]
    exact hparams.1
  have hcard_C : Nat.card C = Fintype.card F ^ (n - r) := by
    rw [Module.natCard_eq_pow_finrank (K := F), Nat.card_eq_fintype_card, hdim]
  constructor
  · rw [← hcard_C]
    exact TauCeti.natCard_le_maxLinearCodeCard_of_le_hammingMinDist (by omega)
  · have hsp := TauCeti.maxHammingCodeCard_mul_hammingBallVolume_le (Fintype.card F) n 1
    have hperf := TauCeti.natCard_projectiveHammingCode_mul_hammingBallVolume_one (F := F) (V := V)
    rw [TauCeti.natCard_projectiveHammingCode, hcard_PV, Module.finrank_fin_fun] at hperf
    rw [← hperf] at hsp
    exact Nat.le_of_mul_le_mul_right hsp (TauCeti.hammingBallVolume_pos _ _ _)

/-- **Optimality of Hamming codes for $A_q(n, 3)$** (Section 1, line 247): for any finite field `F`
and `2 ≤ r`, at the projective Hamming block length
$n_r = \sum_{i = 0}^{r - 1} |F|^i = (|F|^r - 1)/(|F| - 1)$, the maximal nonlinear code size
$A_{|F|}(n_r, 3)$ equals $|F|^{n_r - r}$. -/
theorem maxHammingCodeCard_hammingLength_three
    (F : Type*) [Field F] [Fintype F] {r : ℕ} (hr : 2 ≤ r) :
    TauCeti.maxHammingCodeCard (Fintype.card F)
        (∑ i ∈ Finset.range r, Fintype.card F ^ i) 3 =
      Fintype.card F ^ ((∑ i ∈ Finset.range r, Fintype.card F ^ i) - r) := by
  obtain ⟨hlb, hub⟩ := hammingLength_code_bounds F hr
  exact le_antisymm hub
    (hlb.trans (TauCeti.maxLinearCodeCard_le_maxHammingCodeCard F _ 3))

/-- **Optimality of Hamming codes for $K_q(n, 3)$** (Section 1, line 247): for any finite field `F`
and `2 ≤ r`, at block length $n_r = \sum_{i = 0}^{r - 1} |F|^i$, the maximal linear code size
$K_{|F|}(n_r, 3)$ equals $|F|^{n_r - r}$. -/
theorem maxLinearCodeCard_hammingLength_three
    (F : Type*) [Field F] [Fintype F] {r : ℕ} (hr : 2 ≤ r) :
    TauCeti.maxLinearCodeCard F (∑ i ∈ Finset.range r, Fintype.card F ^ i) 3 =
      Fintype.card F ^ ((∑ i ∈ Finset.range r, Fintype.card F ^ i) - r) := by
  obtain ⟨hlb, hub⟩ := hammingLength_code_bounds F hr
  exact le_antisymm
    ((TauCeti.maxLinearCodeCard_le_maxHammingCodeCard F _ 3).trans hub) hlb

/-- At the Hamming block length $n_r = \sum_{i = 0}^{r - 1} |F|^i$ (`2 ≤ r`), the minimal nonlinear
redundancy $r_{|F|}(n_r, 3)$ is exactly `r`. -/
theorem minRedundancy_hammingLength_three
    (F : Type*) [Field F] [Fintype F] {r : ℕ} (hr : 2 ≤ r) :
    TauCeti.minRedundancy (Fintype.card F)
        (∑ i ∈ Finset.range r, Fintype.card F ^ i) 3 = (r : ℝ) := by
  have hq : (1 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.one_lt_card
  have hr_le : r ≤ ∑ i ∈ Finset.range r, Fintype.card F ^ i :=
    geom_sum_ge_rank (Fintype.card F) r Fintype.card_pos
  rw [TauCeti.minRedundancy_def, maxHammingCodeCard_hammingLength_three F hr,
    Nat.cast_pow, Real.logb_pow, Real.logb_self_eq_one hq, mul_one, Nat.cast_sub hr_le]
  ring

/-- At the Hamming block length $n_r = \sum_{i = 0}^{r - 1} |F|^i$ (`2 ≤ r`), the minimal linear
redundancy $r_{|F|}^L(n_r, 3)$ is exactly `r`. -/
theorem minLinearRedundancy_hammingLength_three
    (F : Type*) [Field F] [Fintype F] {r : ℕ} (hr : 2 ≤ r) :
    TauCeti.minLinearRedundancy F
        (∑ i ∈ Finset.range r, Fintype.card F ^ i) 3 = (r : ℝ) := by
  have hq : (1 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.one_lt_card
  have hr_le : r ≤ ∑ i ∈ Finset.range r, Fintype.card F ^ i :=
    geom_sum_ge_rank (Fintype.card F) r Fintype.card_pos
  rw [TauCeti.minLinearRedundancy_def, maxLinearCodeCard_hammingLength_three F hr,
    Nat.cast_pow, Real.logb_pow, Real.logb_self_eq_one hq, mul_one, Nat.cast_sub hr_le]
  ring

end OptimalCodesAndRedundancy

/-! ### 3. Section 2.4 — Erasure errors and minimum distance (Lemma 2.2) -/

section ErasureErrors

/-- **Erasure-correction characterization of pairwise Hamming distance** (`\label{lem:2.2}`,
line 356): for `1 ≤ d` and `d - 1 ≤ n`, a $q$-ary code `C : Set (Fin n → Fin q)` can correct
`d - 1` erasure errors if and only if every pair of distinct codewords in `C` has Hamming distance
at least `d`. -/
theorem lemma_2_2 {q n d : ℕ} {C : Set (Fin n → Fin q)} (hd1 : 1 ≤ d) (hd : d - 1 ≤ n) :
    TauCeti.CanCorrectErasures C (d - 1) ↔ ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y :=
  TauCeti.canCorrectErasures_iff_le_hammingDist hd1 (by simpa using hd)

/-- **Erasure-correction characterization of minimum Hamming distance** (`\label{lem:2.2}`,
line 356): for a nontrivial $q$-ary code `C : Set (Fin n → Fin q)` with `1 ≤ d` and `d - 1 ≤ n`,
`C` can correct `d - 1` erasure errors if and only if `d ≤ C.hammingMinDist`. -/
theorem lemma_2_2_hammingMinDist {q n d : ℕ} {C : Set (Fin n → Fin q)}
    (hC : C.Nontrivial) (hd1 : 1 ≤ d) (hd : d - 1 ≤ n) :
    TauCeti.CanCorrectErasures C (d - 1) ↔ d ≤ C.hammingMinDist :=
  TauCeti.canCorrectErasures_iff_le_hammingMinDist hC hd1 (by simpa using hd)

end ErasureErrors

/-! ### 4. Section 2.5 — Generalized Reed–Solomon codes and dual GRS codes -/

section GeneralizedReedSolomon

/-- The block length `n` of a Generalized Reed–Solomon code over a finite field `F` with pairwise
distinct evaluation points `α : Fin n → F` satisfies `n ≤ |F|` (Section 2.5, line 366). -/
theorem grs_length_le_card {F : Type*} [Fintype F] {n : ℕ} {α : Fin n → F}
    (hα : Function.Injective α) :
    n ≤ Fintype.card F := by
  simpa using Fintype.card_le_of_injective α hα

/-- For any `0 ≤ k ≤ n`, `TauCeti.grsCode α v k` has dimension `k` (Section 2.5, line 366). -/
theorem grs_finrank {F : Type*} [Field F] {n k : ℕ} {α : Fin n → F}
    (hα : Function.Injective α) (v : Fin n → Fˣ) (hk : k ≤ n) :
    Module.finrank F (TauCeti.grsCode α v k) = k :=
  TauCeti.finrank_grsCode hα v (by rwa [Fintype.card_fin])

/-- **Parameters and MDS property of Generalized Reed–Solomon codes** (Section 2.5, line 365): for
pairwise distinct evaluation points `α : Fin n → F`, nonzero multipliers `v : Fin n → Fˣ`, and
`0 < k < n`, `TauCeti.grsCode α v k` has dimension `k`, minimum Hamming distance `n - k + 1`, and
is Maximum Distance Separable (`TauCeti.IsMDS`). -/
theorem grs_lemma {F : Type*} [Field F] [DecidableEq F] {n k : ℕ} {α : Fin n → F}
    (hα : Function.Injective α) (v : Fin n → Fˣ) (hk0 : 0 < k) (hkn : k < n) :
    Module.finrank F (TauCeti.grsCode α v k) = k ∧
      (TauCeti.grsCode α v k : Set (Fin n → F)).hammingMinDist = n - k + 1 ∧
      TauCeti.IsMDS (TauCeti.grsCode α v k) := by
  have hk1 : 1 ≤ k := by omega
  have hkle : k ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
  refine ⟨TauCeti.finrank_grsCode hα v hkle, ?_, TauCeti.isMDS_grsCode hα v hk1 hkle⟩
  simpa using TauCeti.hammingMinDist_grsCode hα v hk1 hkle

/-- **Euclidean dual of a Generalized Reed–Solomon code** (Section 2.5, lines 369–371): for
pairwise distinct evaluation points `α : Fin n → F`, nonzero multipliers `v : Fin n → Fˣ`, and
`k ≤ n`, the Euclidean dual of `TauCeti.grsCode α v k` is
`TauCeti.grsCode α (TauCeti.grsDualMultiplier hα v) (n - k)`, where the dual multipliers
`u_i = TauCeti.grsDualMultiplier hα v i` satisfy
$u_i^{-1} = v_i \prod_{j \ne i} (\alpha_i - \alpha_j)$. -/
theorem grs_dual_identity {F : Type*} [Field F] {n k : ℕ} {α : Fin n → F}
    (hα : Function.Injective α) (v : Fin n → Fˣ) (hk : k ≤ n) :
    Submodule.euclideanDual (TauCeti.grsCode α v k) =
        TauCeti.grsCode α (TauCeti.grsDualMultiplier hα v) (n - k) ∧
      ∀ i : Fin n,
        ((TauCeti.grsDualMultiplier hα v i : F))⁻¹ =
          (v i : F) * ∏ j ∈ Finset.univ.erase i, (α i - α j) := by
  have hkle : k ≤ Fintype.card (Fin n) := by rwa [Fintype.card_fin]
  refine ⟨by simpa using TauCeti.euclideanDual_grsCode hα v hkle, fun i ↦ ?_⟩
  rw [TauCeti.coe_grsDualMultiplier, TauCeti.coe_grsNodalUnit, Units.val_inv_eq_inv_val,
    mul_inv, inv_inv, ← Finset.prod_inv_distrib]
  simp

/-- The Euclidean dual of a Generalized Reed–Solomon code `TauCeti.grsCode α v k` (`0 < k < n`) is
Maximum Distance Separable (Section 2.5, line 371). -/
theorem isMDS_grs_dual {F : Type*} [Field F] [DecidableEq F] {n k : ℕ} {α : Fin n → F}
    (hα : Function.Injective α) (v : Fin n → Fˣ) (hk0 : 0 < k) (hkn : k < n) :
    TauCeti.IsMDS (Submodule.euclideanDual (TauCeti.grsCode α v k)) := by
  rw [(grs_dual_identity hα v hkn.le).1]
  have hnk1 : 1 ≤ n - k := by omega
  have hnkle : n - k ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
  exact TauCeti.isMDS_grsCode hα (TauCeti.grsDualMultiplier hα v) hnk1 hnkle

end GeneralizedReedSolomon

end Papers.arxiv_2310_14219
