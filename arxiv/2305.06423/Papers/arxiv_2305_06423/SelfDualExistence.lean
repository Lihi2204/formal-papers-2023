module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emma Andrade, Jessalyn Bolkema, Thomas
   Dexter, Harrison Eggers, Victoria Luongo, Felice Manganiello, Luke Szramowski, "CSS-T Codes
   from Reed Muller Codes", arXiv:2305.06423 (v2), https://arxiv.org/abs/2305.06423, DOI:
   https://doi.org/10.1109/JSAIT.2025.3583217. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.CSSCode.CSST
public import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomial
public import Papers.arxiv_2305_06423.Defs

import PaperLib.InformationTheory.Coding.SchurProduct.RelativeHull
import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import Mathlib.Tactic.FinCases

/-!
# Self-Dual Subcode Existence and Punctured/Shortened CSS-T Criterion

Formalization of the first half of Section 4 of Andrade et al., *CSS-T
Codes From Reed Muller Codes* (`arXiv:2305.06423v2`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2305_06423.odd_qBinom_two`: the binary Gaussian binomial coefficient
  $\binom{n}{k}_2$ is odd whenever $k \le n$.
* `Papers.arxiv_2305_06423.card_submodule_finrank_eq_qBinom`: the number of $k$-dimensional
  subspaces of an $n$-dimensional vector space over a finite field $\mathbb{F}_q$ equals
  $\binom{n}{k}_q$, recalled from `Submodule.natCard_finrank_eq`.
* `Papers.arxiv_2305_06423.exists_subcode_isSelfDual_iff`: Proposition 9,
  showing that a binary linear code $C$ of length $n$ contains a self-dual subcode if and only if
  $n$ is even and $C^\perp \subseteq C$.
* `Papers.arxiv_2305_06423.exists_subcode_isSelfDual_witness`: non-degenerate witness for
  Proposition 9 using $\mathrm{RM}(1, 3) \subseteq \mathrm{RM}(2, 3)$ of length $2^3 = 8$.
* `Papers.arxiv_2305_06423.isCSSTPair_iff_puncture_le_shorten`,
  `Papers.arxiv_2305_06423.isCSSTPair_iff_punctureDel_le_shortenDel`, and
  `isCSSTCode_iff_punctureDel_le_shortenDel`: Corollary 12, characterizing CSS-T pairs $(C_1,
  C_2)$ and CSS codes
  `cssCodeOfPair h` by $\mathrm{punct}(C_1, \overline{\mathrm{supp}(x)}) \subseteq
  \mathrm{short}(C_1^\perp, \overline{\mathrm{supp}(x)})$ for all $x \in C_2$.
* `Papers.arxiv_2305_06423.isCSSTPair_iff_mul_mem_euclideanDual`: coordinatewise product
  criterion $x \cdot y \in C_1^\perp$ for all $x \in C_2$ and $y \in C_1$.
* `Papers.arxiv_2305_06423.isCSSTPair_iff_quantumCoding`: bridge connecting Definition 1
  (`Papers.arxiv_2305_06423.IsCSSTPair`) to `QuantumCoding.IsCSSTPair` in `PaperLib`.

## Source correspondence

* Section 4 (`main-3.tex`, lines 230–280): Proposition 9 and
  Corollary 12.
-/

public section

namespace Papers.arxiv_2305_06423

open Matrix Module Submodule TauCeti

section GaussianBinomialCounting

/-- The binary Gaussian binomial coefficient `qBinom 2 n k` is odd whenever `k ≤ n`. -/
theorem odd_qBinom_two {n k : ℕ} (hkn : k ≤ n) : Odd (qBinom 2 n k) := by
  induction n generalizing k with
  | zero =>
    obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hkn
    exact odd_one
  | succ n ih =>
    cases k with
    | zero => exact odd_one
    | succ k =>
      rcases Nat.eq_or_lt_of_le (Nat.le_of_succ_le_succ hkn) with rfl | hlt
      · rw [qBinom_self]
        exact odd_one
      · rw [qBinom_succ_succ]
        have heven : Even (2 ^ (k + 1) * qBinom 2 n (k + 1)) :=
          (even_two.pow_of_ne_zero (Nat.succ_ne_zero k)).mul_right _
        exact heven.add_odd (ih (Nat.le_of_lt hlt))

/-- The number of `k`-dimensional subspaces of a finite-dimensional vector space `V` over a
finite field `F` equals `qBinom (Fintype.card F) (Module.finrank F V) k`. -/
theorem card_submodule_finrank_eq_qBinom
    {F V : Type*} [Field F] [Fintype F] [AddCommGroup V] [Module F V] [Module.Finite F V]
    (k : ℕ) :
    Nat.card {W : Submodule F V // Module.finrank F W = k} =
      qBinom (Fintype.card F) (Module.finrank F V) k := by
  rw [Submodule.natCard_finrank_eq k, Nat.card_eq_fintype_card]

end GaussianBinomialCounting

section SelfDualExistence

private theorem even_card_of_fixedPointFree_involutive
    {α : Type*} [Fintype α] {f : α → α} (hf : Function.Involutive f)
    (hfix : ∀ x : α, f x ≠ x) : Even (Fintype.card α) := by
  classical
  have hsub : ∀ s : Finset α, (∀ x ∈ s, f x ∈ s) → Even s.card := by
    intro s
    induction hcard : s.card using Nat.strong_induction_on generalizing s with
    | ind m ih =>
      intro hs
      rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
      · simp at hcard
        exact ⟨0, by omega⟩
      · have hfx : f x ∈ s := hs x hx
        have hne : f x ≠ x := hfix x
        let s' := (s.erase x).erase (f x)
        have hfx_mem : f x ∈ s.erase x := Finset.mem_erase.mpr ⟨hne, hfx⟩
        have hs'_card : s.card = s'.card + 2 := by
          have h1 := Finset.card_erase_add_one hx
          have h2 := Finset.card_erase_add_one hfx_mem
          dsimp [s']
          omega
        have hs'_inv : ∀ y ∈ s', f y ∈ s' := by
          intro y hy
          simp only [s', Finset.mem_erase] at hy ⊢
          rcases hy with ⟨hyfx, hyx, hys⟩
          refine ⟨fun hfyfx ↦ hyx (hf.injective hfyfx), fun hfyx ↦ hyfx ?_, hs y hys⟩
          rw [← hfyx, hf y]
        rw [← hcard, hs'_card]
        exact (ih s'.card (by omega) s' rfl hs'_inv).add ⟨1, rfl⟩
  exact hsub Finset.univ (fun _ _ ↦ Finset.mem_univ _)

private theorem exists_fixedPoint_of_odd_natCard
    {α : Type*} [Finite α] {f : α → α} (hf : Function.Involutive f)
    (hodd : Odd (Nat.card α)) : ∃ x : α, f x = x := by
  let _ := Fintype.ofFinite α
  by_contra h
  push Not at h
  have heven : Even (Nat.card α) := by
    rw [Nat.card_eq_fintype_card]
    exact even_card_of_fixedPointFree_involutive hf h
  exact (Nat.not_odd_iff_even.mpr heven) hodd

/-- Proposition 9: a binary linear code `C` of length `n` contains a
self-dual subcode if and only if `n` is even and `C⊥ ≤ C`. -/
theorem exists_subcode_isSelfDual_iff {ι : Type*} [Fintype ι] (C : LinearCode (ZMod 2) ι) :
    (∃ D : LinearCode (ZMod 2) ι, D ≤ C ∧ D.IsSelfDual) ↔
      Even (Fintype.card ι) ∧ C.euclideanDual ≤ C := by
  constructor
  · rintro ⟨D, hDC, hD⟩
    refine ⟨?_, (Submodule.euclideanDual_antitone hDC).trans (hD.euclideanDual_eq.le.trans hDC)⟩
    rw [← hD.two_mul_finrank_eq_card]
    exact even_two_mul _
  · rintro ⟨heven, hdualC⟩
    let n := Fintype.card ι
    let k := Module.finrank (ZMod 2) C
    obtain ⟨m, hm⟩ := heven
    have hdim_add : k + Module.finrank (ZMod 2) C.euclideanDual = n :=
      Submodule.finrank_add_finrank_euclideanDual C
    have hdim_le : Module.finrank (ZMod 2) C.euclideanDual ≤ k :=
      Submodule.finrank_mono hdualC
    let d := n / 2 - Module.finrank (ZMod 2) C.euclideanDual
    let S :=
      {W : LinearCode (ZMod 2) ι //
        C.euclideanDual ≤ W ∧ W ≤ C ∧
          Module.finrank (ZMod 2) W = Module.finrank (ZMod 2) C.euclideanDual + d}
    have hcardS : Odd (Nat.card S) := by
      rw [Submodule.natCard_le_and_le_and_finrank_eq hdualC d, Nat.card_zmod]
      have htop :
          Module.finrank (ZMod 2) C - Module.finrank (ZMod 2) C.euclideanDual = 2 * k - n := by
        change k - Module.finrank (ZMod 2) C.euclideanDual = 2 * k - n
        omega
      have hbot : d = k - n / 2 := by omega
      rw [htop, hbot]
      exact odd_qBinom_two (by omega)
    let σ : S → S := fun W ↦
      ⟨W.1.euclideanDual,
        Submodule.euclideanDual_antitone W.2.2.1,
        (Submodule.euclideanDual_antitone W.2.1).trans
          (by rw [Submodule.euclideanDual_euclideanDual]),
        by
          have h := Submodule.finrank_add_finrank_euclideanDual W.1
          rw [W.2.2.2] at h
          omega⟩
    have hσ_inv : Function.Involutive σ := fun W ↦
      Subtype.ext (Submodule.euclideanDual_euclideanDual W.1)
    obtain ⟨W, hW⟩ := exists_fixedPoint_of_odd_natCard hσ_inv hcardS
    exact ⟨W.1, W.2.2.1, Submodule.isSelfDual_iff.mpr (congrArg Subtype.val hW).symm⟩

/-- Unconditional non-degenerate witness for Proposition 9:
`C = rmCode 2 3` is a `[8, 7]` binary linear code with `C⊥ = rmCode 0 3 ≤ C` containing the
`[8, 4]` self-dual subcode `D = rmCode 1 3`. -/
theorem exists_subcode_isSelfDual_witness :
    ∃ C : LinearCode (ZMod 2) (Fin 3 → ZMod 2),
      0 < Module.finrank (ZMod 2) C ∧
        Module.finrank (ZMod 2) C < Fintype.card (Fin 3 → ZMod 2) ∧
        Even (Fintype.card (Fin 3 → ZMod 2)) ∧
        C.euclideanDual ≤ C ∧
        ∃ D : LinearCode (ZMod 2) (Fin 3 → ZMod 2), D ≤ C ∧ D.IsSelfDual := by
  refine ⟨rmCode 2 3, ?_, ?_, ?_, ?_, rmCode 1 3, rmCode_mono (by decide) 3, ?_⟩
  · rw [finrank_rmCode]
    decide
  · rw [finrank_rmCode, Fintype.card_fun, Fintype.card_fin, ZMod.card]
    decide
  · rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]
    decide
  · rw [euclideanDual_rmCode (by decide : 2 < 3)]
    exact rmCode_mono (by decide) 3
  · exact Submodule.isSelfDual_iff.mpr (euclideanDual_rmCode (by decide : 1 < 3)).symm

end SelfDualExistence

section CSSTCharacterizations

private theorem extend_restrict_supportSet_eq_mul {ι : Type*} (x y : ι → ZMod 2) :
    Subtype.val.extend (fun j : supportSet x ↦ y j) 0 = fun i ↦ x i * y i := by
  ext i
  by_cases hi : i ∈ supportSet x
  · have hxi : x i = 1 := by
      have hne : x i ≠ 0 := hi
      generalize x i = a at hne ⊢
      fin_cases a
      · exact absurd rfl hne
      · rfl
    rw [Subtype.val_injective.extend_apply (fun j : supportSet x ↦ y j) 0 ⟨i, hi⟩, hxi, one_mul]
  · have hxi : x i = 0 := by
      by_contra hne
      exact hi hne
    rw [Function.extend_val_apply' hi, Pi.zero_apply, hxi, zero_mul]

private theorem puncture_le_shorten_congr_set {F ι : Type*} [Field F] [Fintype ι]
    (C : LinearCode F ι) {s t : Set ι} (hst : s = t) :
    (TauCeti.puncture C s ≤ TauCeti.shorten C.euclideanDual s) ↔
      (TauCeti.puncture C t ≤ TauCeti.shorten C.euclideanDual t) := by
  subst hst
  rfl

/-- Corollary 12: a CSS pair `(C₁, C₂)` is a CSS-T pair if and only if for
every `x ∈ C₂`, puncturing `C₁` to `supportSet x` is contained in shortening `C₁⊥` to
`supportSet x`. -/
theorem isCSSTPair_iff_puncture_le_shorten {ι : Type*} [Fintype ι]
    {C₁ C₂ : LinearCode (ZMod 2) ι} (h : CSSPair C₁ C₂) :
    IsCSSTPair C₁ C₂ ↔
      ∀ x ∈ C₂, TauCeti.puncture C₁ (supportSet x) ≤
        TauCeti.shorten C₁.euclideanDual (supportSet x) := by
  constructor
  · intro hCSST x hx
    obtain ⟨D, hD_le, hD_sd⟩ := hCSST.2.2 x hx
    have hself :=
      (exists_subcode_isSelfDual_iff (TauCeti.shorten C₁.euclideanDual (supportSet x))).mp
        ⟨D, hD_le, hD_sd⟩
    rw [TauCeti.euclideanDual_shorten, Submodule.euclideanDual_euclideanDual] at hself
    exact hself.2
  · intro hpunct
    have heven : TauCeti.BinaryCode.IsEven C₂ := by
      rw [TauCeti.BinaryCode.isEven_iff]
      intro x hx
      have hx₁ : x ∈ C₁ := h hx
      have hy : (fun j : supportSet x ↦ x j) ∈ TauCeti.puncture C₁ (supportSet x) :=
        TauCeti.mem_puncture.mpr ⟨x, hx₁, fun _ ↦ rfl⟩
      have hshort : (fun j : supportSet x ↦ x j) ∈
          TauCeti.shorten C₁.euclideanDual (supportSet x) :=
        hpunct x hx hy
      rw [TauCeti.mem_shorten_iff_extend_mem, extend_restrict_supportSet_eq_mul] at hshort
      have hxx : (fun i ↦ x i * x i) = x := by
        ext i
        generalize x i = a
        fin_cases a <;> rfl
      rw [hxx] at hshort
      have hdot : x ⬝ᵥ x = 0 := Submodule.mem_euclideanDual.mp hshort x hx₁
      rw [TauCeti.dotProduct_self_eq_hammingNorm, ZMod.natCast_eq_zero_iff_even] at hdot
      exact hdot
    refine ⟨h, heven, fun x hx ↦ ?_⟩
    rw [exists_subcode_isSelfDual_iff]
    refine ⟨?_, ?_⟩
    · rw [card_supportSet]
      exact TauCeti.BinaryCode.isEven_iff.mp heven x hx
    · rw [TauCeti.euclideanDual_shorten, Submodule.euclideanDual_euclideanDual]
      exact hpunct x hx

/-- Deleted-coordinate formulation of Corollary 12: a CSS pair `(C₁, C₂)` is
a CSS-T pair if and only if `punctureDel C₁ (supportSet x)ᶜ ≤ shortenDel C₁⊥ (supportSet x)ᶜ`
for every `x ∈ C₂`. -/
theorem isCSSTPair_iff_punctureDel_le_shortenDel {ι : Type*} [Fintype ι]
    {C₁ C₂ : LinearCode (ZMod 2) ι} (h : CSSPair C₁ C₂) :
    IsCSSTPair C₁ C₂ ↔
      ∀ x ∈ C₂, punctureDel C₁ (supportSet x)ᶜ ≤
        shortenDel C₁.euclideanDual (supportSet x)ᶜ := by
  rw [isCSSTPair_iff_puncture_le_shorten h]
  refine forall₂_congr fun x _ ↦ ?_
  have h1 : punctureDel C₁ (supportSet x)ᶜ = TauCeti.puncture C₁ (supportSet x)ᶜᶜ :=
    punctureDel_def C₁ (supportSet x)ᶜ
  have h2 : shortenDel C₁.euclideanDual (supportSet x)ᶜ =
      TauCeti.shorten C₁.euclideanDual (supportSet x)ᶜᶜ :=
    shortenDel_def C₁.euclideanDual (supportSet x)ᶜ
  rw [h1, h2]
  exact puncture_le_shorten_congr_set C₁ (compl_compl (supportSet x)).symm

/-- Quantum-code deleted-coordinate formulation of Corollary 12:
`cssCodeOfPair h` is a CSS-T code if and only if
`punctureDel C₁ (supportSet x)ᶜ ≤ shortenDel C₁⊥ (supportSet x)ᶜ` for every `x ∈ C₂`. -/
theorem isCSSTCode_iff_punctureDel_le_shortenDel {ι : Type*} [Fintype ι]
    {C₁ C₂ : LinearCode (ZMod 2) ι} (h : CSSPair C₁ C₂) :
    IsCSSTCode (cssCodeOfPair h) ↔
      ∀ x ∈ C₂, punctureDel C₁ (supportSet x)ᶜ ≤
        shortenDel C₁.euclideanDual (supportSet x)ᶜ := by
  rw [isCSSTCode_cssCodeOfPair_iff, isCSSTPair_iff_punctureDel_le_shortenDel h]

/-- Coordinatewise product characterization of CSS-T pairs: a CSS pair `(C₁, C₂)` is a CSS-T
pair if and only if for all `x ∈ C₂` and `y ∈ C₁`, the coordinatewise product `fun i ↦ x i * y i`
belongs to `C₁⊥`. -/
theorem isCSSTPair_iff_mul_mem_euclideanDual {ι : Type*} [Fintype ι]
    {C₁ C₂ : LinearCode (ZMod 2) ι} (h : CSSPair C₁ C₂) :
    IsCSSTPair C₁ C₂ ↔
      ∀ x ∈ C₂, ∀ y ∈ C₁, (fun i ↦ x i * y i) ∈ C₁.euclideanDual := by
  rw [isCSSTPair_iff_puncture_le_shorten h]
  refine forall₂_congr fun x _ ↦ ?_
  constructor
  · intro hp y hy
    have hy_punct : (fun j : supportSet x ↦ y j) ∈ TauCeti.puncture C₁ (supportSet x) :=
      TauCeti.mem_puncture.mpr ⟨y, hy, fun _ ↦ rfl⟩
    have hy_short := hp hy_punct
    rw [TauCeti.mem_shorten_iff_extend_mem, extend_restrict_supportSet_eq_mul] at hy_short
    exact hy_short
  · intro hmul z hz
    obtain ⟨y, hy, hyz⟩ := TauCeti.mem_puncture.mp hz
    have hzeq : z = fun j : supportSet x ↦ y j := funext fun j ↦ (hyz j).symm
    rw [TauCeti.mem_shorten_iff_extend_mem, hzeq, extend_restrict_supportSet_eq_mul]
    exact hmul y hy

/-- Bridge connecting Definition 1 (`Papers.arxiv_2305_06423.IsCSSTPair`) to the canonical
Schur-square formulation `QuantumCoding.IsCSSTPair` in `PaperLib`. -/
theorem isCSSTPair_iff_quantumCoding {ι : Type*} [Fintype ι]
    {C₁ C₂ : LinearCode (ZMod 2) ι} :
    IsCSSTPair C₁ C₂ ↔ QuantumCoding.IsCSSTPair C₁ C₂ := by
  have hswap : ∀ u w x : ι → ZMod 2, (u * w) ⬝ᵥ x = (x * w) ⬝ᵥ u := by
    intro u w x
    simp only [dotProduct, Pi.mul_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_assoc, mul_comm (w i) (x i), mul_comm (u i)]
  rw [QuantumCoding.isCSSTPair_def]
  constructor
  · intro h
    refine ⟨h.1, fun x hx ↦ ?_⟩
    refine Submodule.mem_euclideanDual_schurSquare_iff.mpr fun u hu w hw ↦ ?_
    have hmul : (fun i ↦ x i * w i) ∈ C₁.euclideanDual :=
      (isCSSTPair_iff_mul_mem_euclideanDual h.1).mp h x hx w hw
    rw [hswap u w x]
    exact Submodule.mem_euclideanDual'.mp hmul u hu
  · rintro ⟨hCSS, hschur⟩
    refine (isCSSTPair_iff_mul_mem_euclideanDual hCSS).mpr fun x hx w hw ↦ ?_
    refine Submodule.mem_euclideanDual'.mpr fun u hu ↦ ?_
    change (x * w) ⬝ᵥ u = 0
    rw [← hswap u w x]
    exact Submodule.mem_euclideanDual_schurSquare_iff.mp (hschur hx) u hu w hw

end CSSTCharacterizations

end Papers.arxiv_2305_06423
