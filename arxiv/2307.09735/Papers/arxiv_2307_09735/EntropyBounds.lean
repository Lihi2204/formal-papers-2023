module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Boris Ryabko, "Reduction of the secret key length in the perfect cipher by data compression and
randomisation", arXiv:2307.09735 (v1), https://arxiv.org/abs/2307.09735v1. Original paper copyright
(c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.InformationTheory.Coding.DirectAccess.BinaryWord
public import PaperLib.InformationTheory.Coding.DirectAccess.TrimmedCode
public import PaperLib.InformationTheory.Entropy.SourceCoding
public import Papers.arxiv_2307_09735.TrimmedCode

/-!
# Shannon Entropy, Optimal Prefix-Free Codes, and Trimmed-Code Length Bounds

Formalization of Section 2.2 ("Data compression and the Shannon entropy", lines 127–133) of Boris
Ryabko, *"Reduction of the secret key length in the perfect cipher by data compression and
randomisation"*, `arXiv:2307.09735v1`.

Transporting the canonical `PaperLib.InformationTheory.DirectAccess.TrimmedCode` API
(`InformationTheory.IsOptimalPrefixFreeCode`, `InformationTheory.exists_isOptimalPrefixFreeCode`,
`InformationTheory.expectedCodeLength_trimmedCode_le`, and the Shannon/trimmed-code bounds) from
`Fin L` to arbitrary finite message spaces `M`, we formalize:
- Shannon's converse lower bound $h(p) \le L(p, |\phi|)$ for any binary prefix-free code
  (`pmfEntropyBase_two_le_expectedCodeLength`).
- Trimmed-code average length overhead bound $L(p, |\phi^{\mathrm{tr}}|) \le L(p, |\phi|) + 1$
  (`expectedCodeLength_trimmedCode_le`).
- Optimal (minimum-average-length / Huffman) binary prefix-free codes on any finite message space
  `M` (`IsOptimalCode`, `exists_isOptimalCode`), proving that every optimal prefix-free code has
  average length in $[h(p), h(p) + 1)$ whenever $p$ is not a point mass on a nontrivial alphabet
  (and in $[h(p), h(p) + 1]$ for arbitrary $p$), and that its trimmed code $\phi^{\mathrm{tr}}$
  has average length in $[h(p), h(p) + 2)$ (resp. $[h(p), h(p) + 2]$) while achieving exact
  maximum codeword length $\lceil \log_2 |M| \rceil + 1$.
- Worst-case optimal codeword length $|M| - 1$: for every finite message space `M` with
  `2 ≤ Fintype.card M` (and every block space `Fin n → A` with `2 ≤ Fintype.card A ^ n`), there
  exists a full-support dyadic distribution `p : PMF M` for which **every** optimal prefix-free
  code attains Shannon entropy and has maximum codeword length `Fintype.card M - 1`
  (`exists_pmf_forall_isOptimalCode_maxCodeLength_eq_card_sub_one`,
  `exists_pmf_block_forall_isOptimalCode_maxCodeLength_eq_card_sub_one`).

## Main declarations

- `Papers.arxiv_2307_09735.pmfEntropyBase_two_le_expectedCodeLength`
- `Papers.arxiv_2307_09735.expectedCodeLength_trimmedCode_le`
- `Papers.arxiv_2307_09735.IsOptimalCode`
- `Papers.arxiv_2307_09735.exists_isOptimalCode`
- `Papers.arxiv_2307_09735.IsOptimalCode.entropy_le_expectedCodeLength`
- `Papers.arxiv_2307_09735.IsOptimalCode.expectedCodeLength_le_entropy_add_one`
- `Papers.arxiv_2307_09735.IsOptimalCode.expectedCodeLength_lt_entropy_add_one_of_ne_pure`
- `Papers.arxiv_2307_09735.IsOptimalCode.expectedCodeLength_lt_entropy_add_one_of_pos`
- `Papers.arxiv_2307_09735.IsOptimalCode.trimmedCode_expectedCodeLength_le`
- `Papers.arxiv_2307_09735.IsOptimalCode.trimmedCode_expectedCodeLength_lt_of_ne_pure`
- `Papers.arxiv_2307_09735.exists_isOptimalCode_and_trimmedCode_bounds_of_ne_pure`
- `Papers.arxiv_2307_09735.exists_isOptimalCode_and_trimmedCode_bounds`
- `Papers.arxiv_2307_09735.exists_pmf_forall_isOptimalCode_maxCodeLength_eq_card_sub_one`
- `Papers.arxiv_2307_09735.exists_pmf_block_forall_isOptimalCode_maxCodeLength_eq_card_sub_one`

## Source correspondence

In `main.tex` (`arXiv:2307.09735v1`, Section 2.2, lines 127–133):
- Shannon entropy lower bound, optimal (Huffman) code $[h(p), h(p)+1)$ & trimmed-code $h(p)+2$
  bounds, and worst-case optimal codeword length $|A^n| - 1$:
  `pmfEntropyBase_two_le_expectedCodeLength`, `expectedCodeLength_trimmedCode_le`,
  `IsOptimalCode`, `isOptimalCode_def`, `isOptimalCode_iff_isOptimalPrefixFreeCode`,
  `exists_isOptimalCode`, `IsOptimalCode.entropy_le_expectedCodeLength`,
  `IsOptimalCode.expectedCodeLength_le_entropy_add_one`,
  `IsOptimalCode.expectedCodeLength_lt_entropy_add_one_of_ne_pure`,
  `IsOptimalCode.expectedCodeLength_lt_entropy_add_one_of_pos`,
  `IsOptimalCode.trimmedCode_expectedCodeLength_le`,
  `IsOptimalCode.trimmedCode_expectedCodeLength_lt_of_ne_pure`,
  `exists_isOptimalCode_and_trimmedCode_bounds_of_ne_pure`,
  `exists_isOptimalCode_and_trimmedCode_bounds`,
  `exists_pmf_forall_isOptimalCode_maxCodeLength_eq_card_sub_one`,
  `exists_pmf_block_forall_isOptimalCode_maxCodeLength_eq_card_sub_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_09735

open InformationTheory
open PaperLib
open scoped BigOperators ENNReal

section TransportHelpers

private lemma pmf_map_equiv_apply {M N : Type*} (e : M ≃ N) (p : PMF M) (y : N) :
    p.map e y = p (e.symm y) := by
  classical
  rw [PMF.map_apply, tsum_eq_single (e.symm y)]
  · simp
  · intro x hx
    exact ite_eq_right fun h ↦ hx (e.injective (by simpa using h.symm))

private lemma expectedCodeLength_map_equiv {M N : Type*} [Fintype M] [Fintype N] (e : M ≃ N)
    (p : PMF M) (f : M → ℕ) :
    expectedCodeLength (p.map e) (fun y ↦ f (e.symm y)) = expectedCodeLength p f := by
  rw [expectedCodeLength_def, expectedCodeLength_def]
  have hcongr : ∑ y : N, (p.map e y).toReal * (f (e.symm y) : ℝ) =
      ∑ y : N, (p (e.symm y)).toReal * (f (e.symm y) : ℝ) :=
    Finset.sum_congr rfl fun y _ ↦ by rw [pmf_map_equiv_apply]
  rw [hcongr]
  exact e.symm.sum_comp fun m : M ↦ (p m).toReal * (f m : ℝ)

private lemma pmfEntropyBase_map_equiv {M N : Type*} [Fintype M] [Fintype N] (e : M ≃ N)
    (D : ℕ) (p : PMF M) :
    pmfEntropyBase D (p.map e) = pmfEntropyBase D p := by
  rw [pmfEntropyBase_def, pmfEntropyBase_def]
  congr 1
  have hcongr : ∑ y : N, Real.negMulLog (p.map e y).toReal =
      ∑ y : N, Real.negMulLog (p (e.symm y)).toReal :=
    Finset.sum_congr rfl fun y _ ↦ by rw [pmf_map_equiv_apply]
  rw [hcongr]
  exact e.symm.sum_comp fun m : M ↦ Real.negMulLog (p m).toReal

private lemma exists_two_ne_zero_of_ne_one {M : Type*} {p : PMF M} (hp : ∀ m : M, p m ≠ 1) :
    ∃ m₁ m₂ : M, m₁ ≠ m₂ ∧ p m₁ ≠ 0 ∧ p m₂ ≠ 0 := by
  obtain ⟨m₁, hm₁⟩ := p.support_nonempty
  have hm₁_ne : p m₁ ≠ 0 := (PMF.mem_support_iff p m₁).mp hm₁
  by_contra h
  push Not at h
  have hsupp : p.support = {m₁} := by
    ext m
    constructor
    · intro hm
      by_contra hne
      exact (PMF.mem_support_iff p m).mp hm (h m₁ m (Ne.symm hne) hm₁_ne)
    · intro hm
      rwa [Set.mem_singleton_iff.mp hm]
  exact hp m₁ ((PMF.apply_eq_one_iff p m₁).mpr hsupp)

end TransportHelpers

section EntropyBounds

/-- **Shannon entropy lower bound for binary prefix-free codes**: for any `p : PMF M` and any
injective prefix-free binary code `φ : M → List Bool`, the base-2 Shannon entropy
`pmfEntropyBase 2 p` is a lower bound on the average codeword length
`expectedCodeLength p (fun m ↦ (φ m).length)`. -/
theorem pmfEntropyBase_two_le_expectedCodeLength {M : Type*} [Fintype M] (p : PMF M)
    {φ : M → List Bool} (hφ : IsPrefixFreeCode φ) :
    pmfEntropyBase 2 p ≤ expectedCodeLength p (fun m ↦ (φ m).length) := by
  simpa [Fintype.card_bool] using hφ.pmfEntropyBase_le_expectedCodeLength (by simp) p

/-- Trimming increases the average codeword length under any `p : PMF M` by at most `1` bit,
transported directly from `InformationTheory.expectedCodeLength_trimmedCode_le`. -/
theorem expectedCodeLength_trimmedCode_le {M : Type*} [Fintype M] {L : ℕ} (e : M ≃ Fin L)
    (p : PMF M) (φ : M → List Bool) :
    expectedCodeLength p (fun m ↦ (trimmedCode e φ m).length) ≤
      expectedCodeLength p (fun m ↦ (φ m).length) + 1 := by
  have h1 : expectedCodeLength (p.map e)
      (fun i : Fin L ↦ (InformationTheory.trimmedCode (φ ∘ e.symm) i).length) =
      expectedCodeLength p (fun m ↦ (trimmedCode e φ m).length) := by
    simpa [Function.comp_def, trimmedCode_def] using
      expectedCodeLength_map_equiv e p (fun m ↦ (trimmedCode e φ m).length)
  have h2 : expectedCodeLength (p.map e) (fun i : Fin L ↦ ((φ ∘ e.symm) i).length) =
      expectedCodeLength p (fun m ↦ (φ m).length) :=
    expectedCodeLength_map_equiv e p (fun m ↦ (φ m).length)
  rw [← h1, ← h2]
  exact InformationTheory.expectedCodeLength_trimmedCode_le (p.map e) (φ ∘ e.symm)

/-- A binary prefix-free code `φ : M → List Bool` is optimal (minimum average codeword length,
as achieved by Huffman coding) for `p : PMF M` if it is prefix-free and minimizes
`expectedCodeLength p (fun m ↦ (φ m).length)` over all binary prefix-free codes on `M`. -/
def IsOptimalCode {M : Type*} [Fintype M] (p : PMF M) (φ : M → List Bool) : Prop :=
  IsPrefixFreeCode φ ∧
    ∀ ψ : M → List Bool, IsPrefixFreeCode ψ →
      expectedCodeLength p (fun m ↦ (φ m).length) ≤
        expectedCodeLength p (fun m ↦ (ψ m).length)

/-- Definitional unfolding of `IsOptimalCode`. -/
lemma isOptimalCode_def {M : Type*} [Fintype M] (p : PMF M) (φ : M → List Bool) :
    IsOptimalCode p φ =
      (IsPrefixFreeCode φ ∧
        ∀ ψ : M → List Bool, IsPrefixFreeCode ψ →
          expectedCodeLength p (fun m ↦ (φ m).length) ≤
            expectedCodeLength p (fun m ↦ (ψ m).length)) := by
  rw [IsOptimalCode]

/-- Equivalence between `IsOptimalCode p φ` on an arbitrary finite message space `M` and the
canonical `InformationTheory.IsOptimalPrefixFreeCode` on `Fin L` via `e : M ≃ Fin L`. -/
theorem isOptimalCode_iff_isOptimalPrefixFreeCode {M : Type*} [Fintype M] {L : ℕ} (e : M ≃ Fin L)
    (p : PMF M) (φ : M → List Bool) :
    IsOptimalCode p φ ↔ InformationTheory.IsOptimalPrefixFreeCode (p.map e) (φ ∘ e.symm) := by
  rw [isOptimalCode_def, InformationTheory.isOptimalPrefixFreeCode_def]
  constructor
  · rintro ⟨hφ, hmin⟩
    refine ⟨hφ.comp_equiv e.symm, fun c' hc' ↦ ?_⟩
    have hψ : IsPrefixFreeCode (c' ∘ e) := hc'.comp_equiv e
    have hφ_eq : expectedCodeLength (p.map e) (fun i ↦ ((φ ∘ e.symm) i).length) =
        expectedCodeLength p (fun m ↦ (φ m).length) :=
      expectedCodeLength_map_equiv e p (fun m ↦ (φ m).length)
    have hc'_eq : expectedCodeLength (p.map e) (fun i ↦ (c' i).length) =
        expectedCodeLength p (fun m ↦ (c' (e m)).length) := by
      simpa [Function.comp_def] using
        expectedCodeLength_map_equiv e p (fun m ↦ (c' (e m)).length)
    rw [hφ_eq, hc'_eq]
    exact hmin (c' ∘ e) hψ
  · rintro ⟨hφ, hmin⟩
    refine ⟨by simpa [Function.comp_def] using hφ.comp_equiv e, fun ψ hψ ↦ ?_⟩
    have hφ_eq : expectedCodeLength (p.map e) (fun i ↦ ((φ ∘ e.symm) i).length) =
        expectedCodeLength p (fun m ↦ (φ m).length) :=
      expectedCodeLength_map_equiv e p (fun m ↦ (φ m).length)
    have hψ_eq : expectedCodeLength (p.map e) (fun i ↦ ((ψ ∘ e.symm) i).length) =
        expectedCodeLength p (fun m ↦ (ψ m).length) :=
      expectedCodeLength_map_equiv e p (fun m ↦ (ψ m).length)
    rw [← hφ_eq, ← hψ_eq]
    exact hmin (ψ ∘ e.symm) (hψ.comp_equiv e.symm)

/-- Existence of a minimum-average-length (optimal / Huffman) binary prefix-free code on any
finite message space `M` for any distribution `p : PMF M`, transported directly from
`InformationTheory.exists_isOptimalPrefixFreeCode`. -/
theorem exists_isOptimalCode {M : Type*} [Fintype M] (p : PMF M) :
    ∃ φ : M → List Bool, IsOptimalCode p φ := by
  let e := Fintype.equivFin M
  obtain ⟨c, hc⟩ := InformationTheory.exists_isOptimalPrefixFreeCode (p.map e)
  refine ⟨c ∘ e, (isOptimalCode_iff_isOptimalPrefixFreeCode e p (c ∘ e)).mpr ?_⟩
  simpa [Function.comp_def] using hc

/-- Every optimal prefix-free code satisfies Shannon's lower bound $h(p) \le L(p, |\phi|)$. -/
theorem IsOptimalCode.entropy_le_expectedCodeLength {M : Type*} [Fintype M] {p : PMF M}
    {φ : M → List Bool} (hφ : IsOptimalCode p φ) :
    pmfEntropyBase 2 p ≤ expectedCodeLength p (fun m ↦ (φ m).length) :=
  pmfEntropyBase_two_le_expectedCodeLength p hφ.1

/-- For any `p : PMF M` on a finite message space `M` (with no support restriction), every optimal
prefix-free code satisfies $L(p, |\phi|) \le h(p) + 1$. -/
theorem IsOptimalCode.expectedCodeLength_le_entropy_add_one {M : Type*} [Fintype M] {p : PMF M}
    {φ : M → List Bool} (hφ : IsOptimalCode p φ) :
    expectedCodeLength p (fun m ↦ (φ m).length) ≤ pmfEntropyBase 2 p + 1 := by
  by_cases hcard : 2 ≤ Fintype.card M
  · let e := Fintype.equivFin M
    have hopt := (isOptimalCode_iff_isOptimalPrefixFreeCode e p φ).mp hφ
    have hle := hopt.expectedCodeLength_le_entropy_add_one hcard
    dsimp only [Function.comp_apply] at hle
    rwa [expectedCodeLength_map_equiv e p (fun m ↦ (φ m).length),
      pmfEntropyBase_map_equiv e 2 p] at hle
  · have : Subsingleton M := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have hnil : IsPrefixFreeCode (fun _ : M ↦ ([] : List Bool)) :=
      isPrefixFreeCode_iff_forall_prefix.mpr fun m₁ m₂ _ ↦ Subsingleton.elim m₁ m₂
    have hle0 : expectedCodeLength p (fun m ↦ (φ m).length) ≤ 0 := by
      simpa [expectedCodeLength_def] using hφ.2 (fun _ ↦ []) hnil
    have hent_nn : 0 ≤ pmfEntropyBase 2 p := pmfEntropyBase_nonneg 2 p
    linarith

/-- **Section 2.2, line 131**: for any distribution `p : PMF M` that is not a point mass on a
nontrivial alphabet (`(∀ m, p m ≠ 1) ∨ Subsingleton M`), every optimal (Huffman) prefix-free code
has average codeword length strictly below $h(p) + 1$ (hence in $[h(p), h(p) + 1)$). -/
theorem IsOptimalCode.expectedCodeLength_lt_entropy_add_one_of_ne_pure {M : Type*} [Fintype M]
    {p : PMF M} (hp : (∀ m : M, p m ≠ 1) ∨ Subsingleton M) {φ : M → List Bool}
    (hφ : IsOptimalCode p φ) :
    expectedCodeLength p (fun m ↦ (φ m).length) < pmfEntropyBase 2 p + 1 := by
  rcases hp with hp_ne_one | hsub
  · let e := Fintype.equivFin M
    obtain ⟨m₁, m₂, hne, hm₁, hm₂⟩ := exists_two_ne_zero_of_ne_one hp_ne_one
    have hsupp : ∃ i₁ i₂ : Fin (Fintype.card M),
        i₁ ≠ i₂ ∧ (p.map e) i₁ ≠ 0 ∧ (p.map e) i₂ ≠ 0 := by
      refine ⟨e m₁, e m₂, e.injective.ne hne, ?_, ?_⟩
      · simpa [pmf_map_equiv_apply] using hm₁
      · simpa [pmf_map_equiv_apply] using hm₂
    have hopt := (isOptimalCode_iff_isOptimalPrefixFreeCode e p φ).mp hφ
    have hlt := hopt.expectedCodeLength_lt_entropy_add_one hsupp
    dsimp only [Function.comp_apply] at hlt
    rwa [expectedCodeLength_map_equiv e p (fun m ↦ (φ m).length),
      pmfEntropyBase_map_equiv e 2 p] at hlt
  · have hnil : IsPrefixFreeCode (fun _ : M ↦ ([] : List Bool)) :=
      isPrefixFreeCode_iff_forall_prefix.mpr fun m₁ m₂ _ ↦ Subsingleton.elim m₁ m₂
    have hle0 : expectedCodeLength p (fun m ↦ (φ m).length) ≤ 0 := by
      simpa [expectedCodeLength_def] using hφ.2 (fun _ ↦ []) hnil
    have hent_nn : 0 ≤ pmfEntropyBase 2 p := pmfEntropyBase_nonneg 2 p
    linarith

/-- For any full-support distribution `p : PMF M`, every optimal prefix-free code has average
codeword length strictly below $h(p) + 1$. -/
theorem IsOptimalCode.expectedCodeLength_lt_entropy_add_one_of_pos {M : Type*} [Fintype M]
    {p : PMF M} (hp : ∀ m : M, p m ≠ 0) {φ : M → List Bool} (hφ : IsOptimalCode p φ) :
    expectedCodeLength p (fun m ↦ (φ m).length) < pmfEntropyBase 2 p + 1 := by
  by_cases hsub : Subsingleton M
  · exact hφ.expectedCodeLength_lt_entropy_add_one_of_ne_pure (Or.inr hsub)
  · refine hφ.expectedCodeLength_lt_entropy_add_one_of_ne_pure (Or.inl fun m hm1 ↦ ?_)
    have hsupp : p.support = {m} := (PMF.apply_eq_one_iff p m).mp hm1
    have hnt : Nontrivial M := not_subsingleton_iff_nontrivial.mp hsub
    obtain ⟨m', hm'⟩ := exists_ne m
    have hmem : m' ∈ p.support := (PMF.mem_support_iff p m').mpr (hp m')
    rw [hsupp, Set.mem_singleton_iff] at hmem
    exact hm' hmem

/-- **Section 2.2, line 132**: trimming any optimal prefix-free code `φ` yields a prefix-free code
whose average codeword length lies in $[h(p), h(p) + 2]$. -/
theorem IsOptimalCode.trimmedCode_expectedCodeLength_le {M : Type*} [Fintype M] {L : ℕ}
    (e : M ≃ Fin L) {p : PMF M} {φ : M → List Bool} (hφ : IsOptimalCode p φ) :
    pmfEntropyBase 2 p ≤ expectedCodeLength p (fun m ↦ (trimmedCode e φ m).length) ∧
      expectedCodeLength p (fun m ↦ (trimmedCode e φ m).length) ≤ pmfEntropyBase 2 p + 2 :=
  ⟨pmfEntropyBase_two_le_expectedCodeLength p (isPrefixFreeCode_trimmedCode e hφ.1),
    (expectedCodeLength_trimmedCode_le e p φ).trans
      (by linarith [hφ.expectedCodeLength_le_entropy_add_one])⟩

/-- For any non-point-mass (or subsingleton) distribution `p : PMF M`, trimming any optimal
prefix-free code `φ` yields a prefix-free code with average codeword length strictly below
$h(p) + 2$. -/
theorem IsOptimalCode.trimmedCode_expectedCodeLength_lt_of_ne_pure {M : Type*} [Fintype M] {L : ℕ}
    (e : M ≃ Fin L) {p : PMF M} (hp : (∀ m : M, p m ≠ 1) ∨ Subsingleton M) {φ : M → List Bool}
    (hφ : IsOptimalCode p φ) :
    pmfEntropyBase 2 p ≤ expectedCodeLength p (fun m ↦ (trimmedCode e φ m).length) ∧
      expectedCodeLength p (fun m ↦ (trimmedCode e φ m).length) < pmfEntropyBase 2 p + 2 :=
  ⟨pmfEntropyBase_two_le_expectedCodeLength p (isPrefixFreeCode_trimmedCode e hφ.1),
    (expectedCodeLength_trimmedCode_le e p φ).trans_lt
      (by linarith [hφ.expectedCodeLength_lt_entropy_add_one_of_ne_pure hp])⟩

/-- **Section 2.2 combined existence theorem (strict `[h(p), h(p)+1)` / `< h(p)+2`)**: for any
non-point-mass (or subsingleton) distribution `p : PMF M` on a nonempty finite message space `M`,
there exists an optimal (minimum-average-length) prefix-free code `φ` with average length in
$[h(p), h(p) + 1)$ whose trimmed code `trimmedCodeFintype φ` is prefix-free, has exact maximum
codeword length `Nat.clog 2 (Fintype.card M) + 1`, and has average length in $[h(p), h(p) + 2)$. -/
theorem exists_isOptimalCode_and_trimmedCode_bounds_of_ne_pure {M : Type*} [Fintype M]
    {p : PMF M} (hp : (∀ m : M, p m ≠ 1) ∨ Subsingleton M) :
    ∃ φ : M → List Bool, IsOptimalCode p φ ∧
      pmfEntropyBase 2 p ≤ expectedCodeLength p (fun m ↦ (φ m).length) ∧
      expectedCodeLength p (fun m ↦ (φ m).length) < pmfEntropyBase 2 p + 1 ∧
      IsPrefixFreeCode (trimmedCodeFintype φ) ∧
      maxCodeLength (trimmedCodeFintype φ) = Nat.clog 2 (Fintype.card M) + 1 ∧
      pmfEntropyBase 2 p ≤ expectedCodeLength p (fun m ↦ (trimmedCodeFintype φ m).length) ∧
      expectedCodeLength p (fun m ↦ (trimmedCodeFintype φ m).length) <
        pmfEntropyBase 2 p + 2 := by
  have : Nonempty M := ⟨p.support_nonempty.choose⟩
  obtain ⟨φ, hφ⟩ := exists_isOptimalCode p
  have hfun : trimmedCodeFintype φ = trimmedCode (Fintype.equivFin M) φ := by
    funext m; exact trimmedCodeFintype_def φ m
  obtain ⟨hlo_tr, hhi_tr⟩ := hφ.trimmedCode_expectedCodeLength_lt_of_ne_pure (Fintype.equivFin M) hp
  refine ⟨φ, hφ, hφ.entropy_le_expectedCodeLength,
    hφ.expectedCodeLength_lt_entropy_add_one_of_ne_pure hp,
    isPrefixFreeCode_trimmedCodeFintype hφ.1,
    maxCodeLength_trimmedCodeFintype_eq hφ.1, ?_, ?_⟩ <;> rw [hfun]
  · exact hlo_tr
  · exact hhi_tr

/-- **Section 2.2 combined existence theorem (unconditional `≤ h(p)+1` / `≤ h(p)+2`)**: for any
distribution `p : PMF M` on a finite message space `M` (with no support restriction), there exists
an optimal prefix-free code `φ` with average length in $[h(p), h(p) + 1]$ whose trimmed code
`trimmedCodeFintype φ` is prefix-free, has exact maximum codeword length
`Nat.clog 2 (Fintype.card M) + 1`, and has average length in $[h(p), h(p) + 2]$. -/
theorem exists_isOptimalCode_and_trimmedCode_bounds {M : Type*} [Fintype M] (p : PMF M) :
    ∃ φ : M → List Bool, IsOptimalCode p φ ∧
      pmfEntropyBase 2 p ≤ expectedCodeLength p (fun m ↦ (φ m).length) ∧
      expectedCodeLength p (fun m ↦ (φ m).length) ≤ pmfEntropyBase 2 p + 1 ∧
      IsPrefixFreeCode (trimmedCodeFintype φ) ∧
      maxCodeLength (trimmedCodeFintype φ) = Nat.clog 2 (Fintype.card M) + 1 ∧
      pmfEntropyBase 2 p ≤ expectedCodeLength p (fun m ↦ (trimmedCodeFintype φ m).length) ∧
      expectedCodeLength p (fun m ↦ (trimmedCodeFintype φ m).length) ≤
        pmfEntropyBase 2 p + 2 := by
  have : Nonempty M := ⟨p.support_nonempty.choose⟩
  obtain ⟨φ, hφ⟩ := exists_isOptimalCode p
  have hfun : trimmedCodeFintype φ = trimmedCode (Fintype.equivFin M) φ := by
    funext m; exact trimmedCodeFintype_def φ m
  obtain ⟨hlo_tr, hhi_tr⟩ := hφ.trimmedCode_expectedCodeLength_le (Fintype.equivFin M)
  refine ⟨φ, hφ, hφ.entropy_le_expectedCodeLength, hφ.expectedCodeLength_le_entropy_add_one,
    isPrefixFreeCode_trimmedCodeFintype hφ.1,
    maxCodeLength_trimmedCodeFintype_eq hφ.1, ?_, ?_⟩ <;> rw [hfun]
  · exact hlo_tr
  · exact hhi_tr

/-! ### Worst-case optimal (Huffman) codeword length $|M| - 1$ (Section 2.2, line 132) -/

private lemma dyadic_unary_sum_eq_one :
    ∀ L : ℕ, 2 ≤ L →
      ∑ i : Fin L, (1 / (2 : ℝ)) ^ (if i.val + 1 < L then i.val + 1 else L - 1) = 1
  | 0, h => by omega
  | 1, h => by omega
  | 2, _ => by
    rw [Fin.sum_univ_two]
    norm_num
  | L + 3, _ => by
    have ih := dyadic_unary_sum_eq_one (L + 2) (by omega)
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    rw [Fin.sum_univ_castSucc] at ih
    have hhead :
        ∑ i : Fin (L + 1),
          (1 / (2 : ℝ)) ^
            (if ((i.castSucc : Fin (L + 2)).castSucc : Fin (L + 3)).val + 1 < L + 3 then
              ((i.castSucc : Fin (L + 2)).castSucc : Fin (L + 3)).val + 1
            else L + 3 - 1) =
        ∑ i : Fin (L + 1),
          (1 / (2 : ℝ)) ^
            (if (i.castSucc : Fin (L + 2)).val + 1 < L + 2 then
              (i.castSucc : Fin (L + 2)).val + 1
            else L + 2 - 1) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi1 : i.val + 1 < L + 2 := by omega
      have hi2 : i.val + 1 < L + 3 := by omega
      simp [hi1, hi2]
    have hlast_ih :
        (1 / (2 : ℝ)) ^
          (if (Fin.last (L + 1) : Fin (L + 2)).val + 1 < L + 2 then
            (Fin.last (L + 1) : Fin (L + 2)).val + 1
          else L + 2 - 1) = (1 / (2 : ℝ)) ^ (L + 1) := by
      simp
    have hpenult :
        (1 / (2 : ℝ)) ^
          (if ((Fin.last (L + 1) : Fin (L + 2)).castSucc : Fin (L + 3)).val + 1 < L + 3 then
            ((Fin.last (L + 1) : Fin (L + 2)).castSucc : Fin (L + 3)).val + 1
          else L + 3 - 1) = (1 / (2 : ℝ)) ^ (L + 2) := by
      simp
    have hlast :
        (1 / (2 : ℝ)) ^
          (if (Fin.last (L + 2) : Fin (L + 3)).val + 1 < L + 3 then
            (Fin.last (L + 2) : Fin (L + 3)).val + 1
          else L + 3 - 1) = (1 / (2 : ℝ)) ^ (L + 2) := by
      simp
    rw [hhead, hpenult, hlast]
    rw [hlast_ih] at ih
    have htwo : (1 / (2 : ℝ)) ^ (L + 2) + (1 / (2 : ℝ)) ^ (L + 2) = (1 / (2 : ℝ)) ^ (L + 1) := by
      rw [pow_succ]
      ring
    linarith

/-- **Section 2.2, line 132 (worst-case Huffman codeword length $|M| - 1$)**: on any finite
message space `M` with `2 ≤ Fintype.card M`, there exists a full-support dyadic probability
distribution `p : PMF M` ($p(m_i) = 2^{-(i+1)}$ for $0 \le i < |M| - 1$ and
$p(m_{|M|-1}) = 2^{-(|M|-1)}$) for which **every** optimal (minimum-average-length) prefix-free
code `φ : M → List Bool` attains Shannon entropy $L(p, |\phi|) = h(p)$ and has maximum codeword
length `maxCodeLength φ = Fintype.card M - 1`. -/
theorem exists_pmf_forall_isOptimalCode_maxCodeLength_eq_card_sub_one {M : Type*} [Fintype M]
    (hcard : 2 ≤ Fintype.card M) :
    ∃ p : PMF M,
      (∀ m : M, p m ≠ 0) ∧
      (∃ φ : M → List Bool, IsOptimalCode p φ ∧ maxCodeLength φ = Fintype.card M - 1) ∧
      (∀ φ : M → List Bool, IsOptimalCode p φ →
        expectedCodeLength p (fun m ↦ (φ m).length) = pmfEntropyBase 2 p ∧
          maxCodeLength φ = Fintype.card M - 1) := by
  let L := Fintype.card M
  let e := Fintype.equivFin M
  let len : Fin L → ℕ := fun i ↦ if i.val + 1 < L then i.val + 1 else L - 1
  let w : Fin L → ℝ≥0∞ := fun i ↦ ENNReal.ofReal ((1 / (2 : ℝ)) ^ len i)
  have hw_nonneg : ∀ i : Fin L, 0 ≤ (1 / (2 : ℝ)) ^ len i := fun i ↦ by positivity
  have hw_sum : ∑ i : Fin L, w i = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hw_nonneg i, dyadic_unary_sum_eq_one L hcard,
      ENNReal.ofReal_one]
  let pFin : PMF (Fin L) := PMF.ofFintype w hw_sum
  let p : PMF M := pFin.map e.symm
  have hp_apply : ∀ m : M, p m = w (e m) := fun m ↦ by
    simpa [p, pFin] using pmf_map_equiv_apply e.symm pFin m
  have hp_toReal : ∀ m : M, (p m).toReal = (1 / (2 : ℝ)) ^ len (e m) := fun m ↦ by
    rw [hp_apply m]
    exact ENNReal.toReal_ofReal (hw_nonneg (e m))
  have hp_pos : ∀ m : M, p m ≠ 0 := fun m ↦ by
    rw [hp_apply m]
    exact ENNReal.ofReal_ne_zero_iff.mpr (by positivity)
  let φ₀ : M → List Bool := unaryTreeCode L ∘ e
  have hφ₀_pf : IsPrefixFreeCode φ₀ := (isPrefixFreeCode_unaryTreeCode L).comp_equiv e
  have hφ₀_len : ∀ m : M, (φ₀ m).length = len (e m) := fun m ↦ unaryTreeCode_length L (e m)
  have hφ₀_Kraft : ∑ m : M, (1 / (2 : ℝ)) ^ (φ₀ m).length ≤ 1 := by
    simpa [Fintype.card_bool] using hφ₀_pf.sum_one_div_card_pow_length_le_one
  have hφ₀_ent : expectedCodeLength p (fun m ↦ (φ₀ m).length) = pmfEntropyBase 2 p :=
    (expectedCodeLength_eq_pmfEntropyBase_iff (by norm_num) p hφ₀_Kraft).mpr fun m ↦ by
      simp [hp_toReal m, hφ₀_len m]
  have hφ₀_opt : IsOptimalCode p φ₀ :=
    ⟨hφ₀_pf, fun ψ hψ ↦ hφ₀_ent.le.trans (pmfEntropyBase_two_le_expectedCodeLength p hψ)⟩
  have hφ₀_max : maxCodeLength φ₀ = L - 1 := by
    refine le_antisymm ?_ ?_
    · rw [maxCodeLength_def]
      refine Finset.sup_le fun m _ ↦ ?_
      rw [hφ₀_len m]
      dsimp only [len]
      split_ifs with h <;> omega
    · let mLast : M := e.symm ⟨L - 1, by omega⟩
      have hmLast : (φ₀ mLast).length = L - 1 := by
        have hnot : ¬ (L - 1 + 1 < L) := by omega
        simp [hφ₀_len mLast, len, mLast, hnot]
      exact hmLast ▸ length_le_maxCodeLength φ₀ mLast
  have hall : ∀ φ : M → List Bool, IsOptimalCode p φ →
      expectedCodeLength p (fun m ↦ (φ m).length) = pmfEntropyBase 2 p ∧
        maxCodeLength φ = L - 1 := fun φ hφ ↦ by
    have hent : expectedCodeLength p (fun m ↦ (φ m).length) = pmfEntropyBase 2 p :=
      le_antisymm ((hφ.2 φ₀ hφ₀_pf).trans hφ₀_ent.le) hφ.entropy_le_expectedCodeLength
    have hKraft : ∑ m : M, (1 / (2 : ℝ)) ^ (φ m).length ≤ 1 := by
      simpa [Fintype.card_bool] using hφ.1.sum_one_div_card_pow_length_le_one
    have hpow_eq := (expectedCodeLength_eq_pmfEntropyBase_iff (by norm_num) p hKraft).mp hent
    have hlen_eq : ∀ m : M, (φ m).length = (φ₀ m).length := fun m ↦ by
      have h1 : (1 / (2 : ℝ)) ^ (φ m).length = (1 / (2 : ℝ)) ^ (φ₀ m).length := by
        simpa [hp_toReal m, hφ₀_len m] using (hpow_eq m).symm
      exact (pow_right_strictAnti₀ (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)).injective h1
    have hmax : maxCodeLength φ = maxCodeLength φ₀ := by
      rw [maxCodeLength_def, maxCodeLength_def]
      congr 1
      funext m
      exact hlen_eq m
    exact ⟨hent, hmax.trans hφ₀_max⟩
  exact ⟨p, hp_pos, ⟨φ₀, hφ₀_opt, hφ₀_max⟩, hall⟩

/-- Block-message specialization of `exists_pmf_forall_isOptimalCode_maxCodeLength_eq_card_sub_one`
to $M = A^n$ (`Fin n → A`): whenever `2 ≤ Fintype.card A ^ n`, there exists a full-support
distribution `p : PMF (Fin n → A)` for which every optimal prefix-free code attains Shannon
entropy and has maximum codeword length `Fintype.card A ^ n - 1`. -/
theorem exists_pmf_block_forall_isOptimalCode_maxCodeLength_eq_card_sub_one {A : Type*} [Fintype A]
    (n : ℕ) (hcard : 2 ≤ Fintype.card A ^ n) :
    ∃ p : PMF (Fin n → A),
      (∀ m : Fin n → A, p m ≠ 0) ∧
      (∀ φ : (Fin n → A) → List Bool, IsOptimalCode p φ →
        expectedCodeLength p (fun m ↦ (φ m).length) = pmfEntropyBase 2 p ∧
          maxCodeLength φ = Fintype.card A ^ n - 1) := by
  have hcard' : 2 ≤ Fintype.card (Fin n → A) := by simpa [Fintype.card_fun, Fintype.card_fin]
  obtain ⟨p, hp, _, hall⟩ :=
    exists_pmf_forall_isOptimalCode_maxCodeLength_eq_card_sub_one (M := Fin n → A) hcard'
  exact ⟨p, hp, by simpa [Fintype.card_fun, Fintype.card_fin] using hall⟩

end EntropyBounds

end Papers.arxiv_2307_09735

end
