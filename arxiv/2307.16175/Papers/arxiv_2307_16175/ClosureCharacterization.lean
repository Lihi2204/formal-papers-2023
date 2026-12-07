module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sabri Najafi, Shaban Ghalandarzadeh, Arezou Ranjbar Nejad Esfahani, Fateme Olia,
"phi-delta-S-primary submodule", arXiv:2307.16175v1 (2023-07-30),
https://arxiv.org/abs/2307.16175v1. Original paper copyright (c) 2023 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5;
see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2307_16175.Defs
public import Papers.arxiv_2307_16175.MultiplicationModule

/-!
# Closure Properties and Ideal/Multiplication-Module Characterizations

This module formalizes Section 2 Part 1 of `arXiv:2307.16175v1` (`main.tex:231-316`) strictly
inside `namespace Papers.arxiv_2307_16175` under standard Lean axioms, building on `Defs.lean`
and `MultiplicationModule.lean`:

- Auxiliary evaluation and subtype-restriction API for `SubmoduleReduction`.
- Residual submodules `colonElem` $(N :_M r)$ and `colonIdeal` $(N :_M I)$.
- Closure of $\phi$-$\delta$-$S$-primarity under directed suprema (`iSup_of_directed`), finite
  intersections (`finset_inf`, `inf`), scalar residuals (`colonElem`), ideal residuals
  (`colonIdeal`), and submodule restrictions (`inf_comap_subtype`).
- Three-way TFAE characterization (`isPhiDeltaSPrimary_tfae`) and ideal-submodule product form
  (`isPhiDeltaSPrimary_iff_forall_ideal_mul_submodule`).
- Multiplication-module characterization (`isPhiDeltaSPrimary_iff_mulMod_of_isMultiplication`).
- Scalar-residual dichotomies (`colonElem_mul_eq_or_eq`, `colonElem_mul_eq_union`).

## Main declarations

- `SubmoduleReduction.evalSet_eq_coe_of_eq_some`,
  `SubmoduleReduction.exists_eq_some_of_mem_evalSet`, `SubmoduleReduction.restrictSubtype`,
  `SubmoduleReduction.mem_evalSet_restrictSubtype_iff`.
- `colonElem`, `colonElem_def`, `mem_colonElem_iff`, `le_colonElem`, `colonElem_mono`,
  `colonElem_le_colonElem_mul`, `colonElem_colon_univ`.
- `colonIdeal`, `colonIdeal_def`, `mem_colonIdeal_iff`, `le_colonIdeal`, `colonIdeal_mono`,
  `colonIdeal_colon_univ`.
- `IsPhiDeltaSPrimary.iSup_of_directed`, `IsPhiDeltaSPrimary.finset_inf`,
  `IsPhiDeltaSPrimary.inf`, `IsPhiDeltaSPrimary.colonElem`, `IsPhiDeltaSPrimary.colonIdeal`,
  `isPhiDeltaSPrimary_tfae`, `isPhiDeltaSPrimary_iff_forall_ideal_mul_submodule`,
  `isPhiDeltaSPrimary_iff_mulMod_of_isMultiplication`,
  `IsPhiDeltaSPrimary.colonElem_mul_eq_or_eq`, `IsPhiDeltaSPrimary.colonElem_mul_eq_union`,
  `IsPhiDeltaSPrimary.inf_comap_subtype`.

## Source correspondence

- `main.tex` (`arXiv:2307.16175v1`, Section 2, lines 231--316):
  - Proposition 2.11 (`main.tex:231-235`):
    `IsPhiDeltaSPrimary.iSup_of_directed`.
  - Proposition 2.12 (`main.tex:240-245`): `IsPhiDeltaSPrimary.finset_inf`,
    `IsPhiDeltaSPrimary.inf`.
  - Proposition 2.14 (`main.tex:260-265`): `IsPhiDeltaSPrimary.colonElem`.
  - Proposition 2.15 (`main.tex:268-273`): `IsPhiDeltaSPrimary.colonIdeal`.
  - Theorem 2.16 (`main.tex:275-288`): `isPhiDeltaSPrimary_tfae`,
    `isPhiDeltaSPrimary_iff_forall_ideal_mul_submodule` (with repaired clause `(2')`).
  - Theorem 2.17 (`main.tex:290-293`): `isPhiDeltaSPrimary_iff_mulMod_of_isMultiplication`
    (with fixed $s \in S$ across both sides).
  - Theorem 2.18 (`main.tex:296-302`): `IsPhiDeltaSPrimary.colonElem_mul_eq_or_eq`.
  - Proposition 2.19 (`main.tex:304-309`): `IsPhiDeltaSPrimary.colonElem_mul_eq_union`.
  - Proposition 2.20 (`main.tex:310-316`): `IsPhiDeltaSPrimary.inf_comap_subtype`.

## Formalization Notes

See `README.md#formalization-notes` for:
- Theorem 2.16 clause `(2)` (`main.tex:278`): printed
  $a \in R \setminus \delta((N:M):s)$ instead of $a \in R \setminus (\delta(N:M):s)$, i.e.,
  $s a \notin \delta(N :_R M)$; repaired to `(2')` in `isPhiDeltaSPrimary_tfae` (consistent with
  the paper's proof at `main.tex:284`).
- Theorem 2.17 clause `(2)` (`main.tex:290`): printed `there is a s ∈ S` inside `∀ L N`, which
  breaks `(2) ⇒ (1)` when $s$ varies with $L, N$; repaired by keeping the fixed $s \in S$ from `(1)`
  across both sides in `isPhiDeltaSPrimary_iff_mulMod_of_isMultiplication`.
-/

public section

namespace Papers.arxiv_2307_16175

open Submodule

/-! ### Helper evaluation and restriction API for `SubmoduleReduction` -/

namespace SubmoduleReduction

section EvalAPI

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- If `φ N = some L`, then `φ.evalSet N` equals the underlying set of `L`. -/
theorem evalSet_eq_coe_of_eq_some {φ : SubmoduleReduction R M} {N L : Submodule R M}
    (h : φ N = some L) : φ.evalSet N = (L : Set M) := by
  rw [evalSet_def, h, optToSet_some]

/-- If `m ∈ φ.evalSet N`, then `φ N = some L` for some submodule `L` containing `m`. -/
theorem exists_eq_some_of_mem_evalSet {φ : SubmoduleReduction R M} {N : Submodule R M} {m : M}
    (hm : m ∈ φ.evalSet N) : ∃ L : Submodule R M, φ N = some L ∧ m ∈ L := by
  cases h : φ N with
  | none =>
    rw [evalSet_def, h, optToSet_none] at hm
    exact False.elim hm
  | some L =>
    rw [evalSet_def, h, optToSet_some] at hm
    exact ⟨L, rfl, hm⟩

private theorem mem_optToSet_map_comap_iff {φ : SubmoduleReduction R M} {K : Submodule R M}
    {L : Submodule R K} {k : K} :
    k ∈ optToSet ((φ (L.map K.subtype)).map (Submodule.comap K.subtype)) ↔
      (k : M) ∈ φ.evalSet (L.map K.subtype) := by
  rw [evalSet_def]
  cases h : φ (L.map K.subtype) with
  | none =>
    simp only [Option.map_none, optToSet_none, Set.mem_empty_iff_false]
  | some P =>
    simp only [Option.map_some, optToSet_some, SetLike.mem_coe, Submodule.mem_comap,
      Submodule.coe_subtype]

/-- Restricts a submodule reduction `φ` on `M` to a submodule `K ≤ M`, mapping `L ≤ K` to the
preimage in `K` of `φ(L)` whenever `φ(L)` is a submodule. -/
@[expose]
def restrictSubtype (φ : SubmoduleReduction R M) (K : Submodule R M) :
    SubmoduleReduction R K where
  toFun L := (φ (L.map K.subtype)).map (Submodule.comap K.subtype)
  mono' {L₁ L₂} hL k hk := by
    rw [mem_optToSet_map_comap_iff] at hk ⊢
    exact φ.evalSet_mono (Submodule.map_mono hL) hk
  le_apply' L k hk := by
    rw [mem_optToSet_map_comap_iff] at hk
    have hk_map : (k : M) ∈ L.map K.subtype := φ.evalSet_subset (L.map K.subtype) hk
    obtain ⟨k', hk'L, hk'eq⟩ := Submodule.mem_map.mp hk_map
    exact Subtype.ext hk'eq ▸ hk'L

/-- Pointwise evaluation of `restrictSubtype`. -/
@[simp]
theorem restrictSubtype_apply (φ : SubmoduleReduction R M) (K : Submodule R M)
    (L : Submodule R K) :
    φ.restrictSubtype K L = (φ (L.map K.subtype)).map (Submodule.comap K.subtype) :=
  rfl

/-- Membership characterization in `(φ.restrictSubtype K).evalSet L`. -/
@[simp]
theorem mem_evalSet_restrictSubtype_iff {φ : SubmoduleReduction R M} {K : Submodule R M}
    {L : Submodule R K} {k : K} :
    k ∈ (φ.restrictSubtype K).evalSet L ↔ (k : M) ∈ φ.evalSet (L.map K.subtype) := by
  rw [evalSet_def, restrictSubtype_apply, mem_optToSet_map_comap_iff]

end EvalAPI

end SubmoduleReduction

/-! ### Residual submodules `(N :_M r)` and `(N :_M I)` -/

section ResidualSubmodules

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- The scalar residual submodule $(N :_M r) = \{m \in M \mid r \cdot m \in N\}$. -/
@[expose]
def colonElem (N : Submodule R M) (r : R) : Submodule R M where
  carrier := {m : M | r • m ∈ N}
  zero_mem' := by simpa only [Set.mem_ofPred_eq, smul_zero] using N.zero_mem
  add_mem' {x y} hx hy := by
    change r • (x + y) ∈ N
    rw [smul_add]
    exact N.add_mem hx hy
  smul_mem' a x hx := by
    change r • (a • x) ∈ N
    rw [smul_comm]
    exact N.smul_mem a hx

/-- Carrier-set definition of `colonElem`. -/
theorem colonElem_def (N : Submodule R M) (r : R) :
    (colonElem N r : Set M) = {m : M | r • m ∈ N} :=
  rfl

/-- Membership characterization for `colonElem`. -/
@[simp, grind =]
theorem mem_colonElem_iff {N : Submodule R M} {r : R} {m : M} :
    m ∈ colonElem N r ↔ r • m ∈ N :=
  Iff.rfl

/-- Every submodule `N` is contained in `colonElem N r`. -/
theorem le_colonElem (N : Submodule R M) (r : R) : N ≤ colonElem N r :=
  fun _ hm ↦ N.smul_mem r hm

/-- Monotonicity of `colonElem` in the submodule argument. -/
theorem colonElem_mono {N₁ N₂ : Submodule R M} (h : N₁ ≤ N₂) (r : R) :
    colonElem N₁ r ≤ colonElem N₂ r :=
  fun _ hm ↦ h hm

/-- Inclusion `(N :_M r₁) ≤ (N :_M r₁ r₂)`. -/
theorem colonElem_le_colonElem_mul (N : Submodule R M) (r₁ r₂ : R) :
    colonElem N r₁ ≤ colonElem N (r₁ * r₂) := by
  intro m hm
  rw [mem_colonElem_iff, mul_comm, mul_smul]
  exact N.smul_mem r₂ hm

/-- Full-module colon ideal of `colonElem N r`. -/
@[simp]
theorem colonElem_colon_univ (N : Submodule R M) (r : R) :
    (colonElem N r).colon Set.univ = (N.colon Set.univ).colon {r} := by
  ext a
  simp only [mem_colon_univ_iff, mem_colonElem_iff, mem_colon_singleton, smul_eq_mul]
  refine ⟨fun h m ↦ ?_, fun h m ↦ ?_⟩
  · rw [mul_comm, mul_smul]
    exact h m
  · rw [← mul_smul, mul_comm]
    exact h m

/-- The ideal residual submodule $(N :_M I) = \{m \in M \mid I \cdot m \subseteq N\}$. -/
@[expose]
def colonIdeal (N : Submodule R M) (I : Ideal R) : Submodule R M where
  carrier := {m : M | ∀ a ∈ I, a • m ∈ N}
  zero_mem' a _ := by simpa only [Set.mem_ofPred_eq, smul_zero] using N.zero_mem
  add_mem' {x y} hx hy a ha := by
    change a • (x + y) ∈ N
    rw [smul_add]
    exact N.add_mem (hx a ha) (hy a ha)
  smul_mem' r x hx a ha := by
    rw [smul_comm]
    exact N.smul_mem r (hx a ha)

/-- Carrier-set definition of `colonIdeal`. -/
theorem colonIdeal_def (N : Submodule R M) (I : Ideal R) :
    (colonIdeal N I : Set M) = {m : M | ∀ a ∈ I, a • m ∈ N} :=
  rfl

/-- Membership characterization for `colonIdeal`. -/
@[simp, grind =]
theorem mem_colonIdeal_iff {N : Submodule R M} {I : Ideal R} {m : M} :
    m ∈ colonIdeal N I ↔ ∀ a ∈ I, a • m ∈ N :=
  Iff.rfl

/-- Every submodule `N` is contained in `colonIdeal N I`. -/
theorem le_colonIdeal (N : Submodule R M) (I : Ideal R) : N ≤ colonIdeal N I :=
  fun _ hm a _ ↦ N.smul_mem a hm

/-- Monotonicity of `colonIdeal` in the submodule argument. -/
theorem colonIdeal_mono {N₁ N₂ : Submodule R M} (h : N₁ ≤ N₂) (I : Ideal R) :
    colonIdeal N₁ I ≤ colonIdeal N₂ I :=
  fun _ hm a ha ↦ h (hm a ha)

/-- Full-module colon ideal of `colonIdeal N I`. -/
@[simp]
theorem colonIdeal_colon_univ (N : Submodule R M) (I : Ideal R) :
    (colonIdeal N I).colon Set.univ = (N.colon Set.univ).colon (I : Set R) := by
  ext r
  rw [Submodule.mem_colon_univ_iff, Submodule.mem_colon]
  simp only [mem_colonIdeal_iff, SetLike.mem_coe, Submodule.mem_colon_univ_iff, smul_eq_mul]
  refine ⟨fun h a ha m ↦ ?_, fun h m a ha ↦ ?_⟩
  · rw [mul_comm, mul_smul]
    exact h m a ha
  · rw [← mul_smul, mul_comm]
    exact h a ha m

end ResidualSubmodules

/-! ### Closure under directed suprema, finite intersections, and residuals -/

section ClosureProperties

private lemma ne_top_of_disjoint_expansion {R M : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] {δ : IdealExpansion R} {S : Submonoid R} {N : Submodule R M}
    (hdisj : Disjoint (δ (N.colon Set.univ) : Set R) (S : Set R)) : N ≠ ⊤ := by
  intro htop
  have h1 : (1 : R) ∈ δ (N.colon Set.univ) := by
    rw [htop, top_colon, IdealExpansion.apply_top]
    exact Submodule.mem_top
  exact Set.disjoint_left.mp hdisj h1 S.one_mem

section CommSemiringClosure

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- Directed nonempty suprema of $\phi$-$\delta$-$S$-primary submodules associated to $s \in S$ are
$\phi$-$\delta$-$S$-primary associated to $s \in S$, provided $\delta(\bigcup N_i :_R M)$ is
disjoint from $S$. -/
theorem IsPhiDeltaSPrimary.iSup_of_directed {ι : Type*} [Nonempty ι]
    {φ : SubmoduleReduction R M} {δ : IdealExpansion R} {S : Submonoid R}
    {N : ι → Submodule R M} (hdir : Directed (· ≤ ·) N) {s : S}
    (hN : ∀ i : ι, IsPhiDeltaSPrimary φ δ S (N i) s)
    (hdisj : Disjoint (δ ((⨆ i, N i).colon Set.univ) : Set R) (S : Set R)) :
    IsPhiDeltaSPrimary φ δ S (⨆ i, N i) s := by
  refine ⟨ne_top_of_disjoint_expansion hdisj, hdisj, fun {a m} ham hnot ↦ ?_⟩
  rw [Submodule.mem_iSup_of_directed N hdir] at ham
  obtain ⟨j, hj⟩ := ham
  have hle : N j ≤ ⨆ i, N i := le_iSup N j
  have hnot_j : a • m ∉ φ.evalSet (N j) := fun hm ↦ hnot (φ.evalSet_mono hle hm)
  rcases (hN j).2.2 hj hnot_j with hsa | hsm
  · exact Or.inl (δ.mono (Submodule.colon_mono hle Set.Subset.rfl) hsa)
  · exact Or.inr (hle hsm)

private lemma finset_inf_eq_of_eq {α ι : Type*} [SemilatticeInf α] [OrderTop α]
    {t : Finset ι} {i₀ : ι} (hi₀ : i₀ ∈ t) {f : ι → α}
    (heq : ∀ i ∈ t, f i = f i₀) : t.inf f = f i₀ :=
  le_antisymm (Finset.inf_le hi₀) (Finset.le_inf fun i hi ↦ (heq i hi).ge)

/-- Nonempty finite intersections of $\phi$-$\delta$-$S$-primary submodules associated to $s \in S$
are $\phi$-$\delta$-$S$-primary associated to $s \in S$ when $\phi$ and $\delta$ satisfy the
intersection property and $\phi(N_i)$, $\delta(N_i :_R M)$ are constant across the family. -/
theorem IsPhiDeltaSPrimary.finset_inf {ι : Type*} {φ : SubmoduleReduction R M}
    {δ : IdealExpansion R} {S : Submonoid R} (hφ : φ.HasInterProp) (hδ : δ.HasInterProp)
    {t : Finset ι} (ht : t.Nonempty) {N : ι → Submodule R M} {s : S}
    (hprim : ∀ i ∈ t, IsPhiDeltaSPrimary φ δ S (N i) s)
    (hφ_eq : ∀ i ∈ t, ∀ j ∈ t, φ (N i) = φ (N j))
    (hδ_eq : ∀ i ∈ t, ∀ j ∈ t, δ ((N i).colon Set.univ) = δ ((N j).colon Set.univ)) :
    IsPhiDeltaSPrimary φ δ S (t.inf N) s := by
  obtain ⟨i₀, hi₀⟩ := ht
  have ht_ne : t.Nonempty := ⟨i₀, hi₀⟩
  have hδ_inf : δ ((t.inf N).colon Set.univ) = δ ((N i₀).colon Set.univ) := by
    rw [Submodule.colon_finsetInf, hδ.finset_inf ht_ne]
    exact finset_inf_eq_of_eq hi₀ fun i hi ↦ hδ_eq i hi i₀ hi₀
  have hdisj : Disjoint (δ ((t.inf N).colon Set.univ) : Set R) (S : Set R) := by
    rw [hδ_inf]
    exact (hprim i₀ hi₀).2.1
  have hne : t.inf N ≠ ⊤ := ne_top_of_disjoint_expansion hdisj
  refine ⟨hne, hdisj, fun {a m} ham hnot ↦ ?_⟩
  by_cases hsa : (s : R) * a ∈ δ ((t.inf N).colon Set.univ)
  · exact Or.inl hsa
  · refine Or.inr ?_
    rw [Submodule.mem_finsetInf] at ham ⊢
    intro i hi
    have hami : a • m ∈ N i := ham i hi
    have hnot_i : a • m ∉ φ.evalSet (N i) := by
      intro hmem
      apply hnot
      rw [hφ.finset_inf ht_ne, Set.mem_iInter₂]
      intro j hj
      rw [SubmoduleReduction.evalSet_def, hφ_eq j hj i hi, ← SubmoduleReduction.evalSet_def]
      exact hmem
    have hsa_i : (s : R) * a ∉ δ ((N i).colon Set.univ) := by
      rwa [hδ_eq i hi i₀ hi₀, ← hδ_inf]
    exact ((hprim i hi).2.2 hami hnot_i).resolve_left hsa_i

/-- Binary intersection of two $\phi$-$\delta$-$S$-primary submodules associated to $s \in S$
under the intersection property and matching $\phi(N_i)$ and $\delta(N_i :_R M)$. -/
theorem IsPhiDeltaSPrimary.inf {φ : SubmoduleReduction R M} {δ : IdealExpansion R}
    {S : Submonoid R} (hφ : φ.HasInterProp) (hδ : δ.HasInterProp)
    {N₁ N₂ : Submodule R M} {s : S} (h₁ : IsPhiDeltaSPrimary φ δ S N₁ s)
    (h₂ : IsPhiDeltaSPrimary φ δ S N₂ s) (hφ_eq : φ N₁ = φ N₂)
    (hδ_eq : δ (N₁.colon Set.univ) = δ (N₂.colon Set.univ)) :
    IsPhiDeltaSPrimary φ δ S (N₁ ⊓ N₂) s := by
  have hδ_inf : δ ((N₁ ⊓ N₂).colon Set.univ) = δ (N₁.colon Set.univ) := by
    rw [Submodule.inf_colon, hδ, hδ_eq, inf_idem]
  have hdisj : Disjoint (δ ((N₁ ⊓ N₂).colon Set.univ) : Set R) (S : Set R) := hδ_inf ▸ h₁.2.1
  refine ⟨ne_top_of_disjoint_expansion hdisj, hdisj, fun {a m} ham hnot ↦ ?_⟩
  by_cases hsa : (s : R) * a ∈ δ ((N₁ ⊓ N₂).colon Set.univ)
  · exact Or.inl hsa
  · have hφ_eval : φ.evalSet N₁ = φ.evalSet N₂ := by
      rw [SubmoduleReduction.evalSet_def, hφ_eq, ← SubmoduleReduction.evalSet_def]
    have hnot₁ : a • m ∉ φ.evalSet N₁ := by
      intro hmem
      apply hnot
      rw [hφ]
      exact ⟨hmem, hφ_eval ▸ hmem⟩
    have hnot₂ : a • m ∉ φ.evalSet N₂ := hφ_eval ▸ hnot₁
    have hsa₁ : (s : R) * a ∉ δ (N₁.colon Set.univ) := hδ_inf ▸ hsa
    have hsa₂ : (s : R) * a ∉ δ (N₂.colon Set.univ) := hδ_eq ▸ hsa₁
    exact Or.inr ⟨((h₁.2.2 ham.1 hnot₁).resolve_left hsa₁),
      ((h₂.2.2 ham.2 hnot₂).resolve_left hsa₂)⟩

/-- Scalar residual $(N :_M r)$ of a $\phi$-$\delta$-$S$-primary submodule $N$ associated to
$s \in S$ is $\phi$-$\delta$-$S$-primary associated to $s \in S$. -/
theorem IsPhiDeltaSPrimary.colonElem {φ : SubmoduleReduction R M} {δ : IdealExpansion R}
    {S : Submonoid R} {N : Submodule R M} {s : S} (hN : IsPhiDeltaSPrimary φ δ S N s)
    {r : R} (hr : r ∉ δ (N.colon Set.univ))
    (hφ : {m : M | r • m ∈ φ.evalSet N} ⊆ φ.evalSet (arxiv_2307_16175.colonElem N r))
    (hdisj :
      Disjoint (δ ((arxiv_2307_16175.colonElem N r).colon Set.univ) : Set R) (S : Set R)) :
    IsPhiDeltaSPrimary φ δ S (arxiv_2307_16175.colonElem N r) s := by
  have hne : arxiv_2307_16175.colonElem N r ≠ ⊤ := fun htop ↦
    hr (δ.le_apply _ (mem_colon_univ_iff.mpr fun m ↦ mem_colonElem_iff.mp (htop ▸ mem_top)))
  refine ⟨hne, hdisj, fun {a m} ham hnot ↦ ?_⟩
  have harm : a • (r • m) ∈ N := by
    rw [smul_comm]
    exact mem_colonElem_iff.mp ham
  have harm_not : a • (r • m) ∉ φ.evalSet N := by
    intro hmem
    apply hnot
    apply hφ
    rw [Set.mem_ofPred_eq, smul_comm]
    exact hmem
  rcases hN.2.2 harm harm_not with hsa | hsrm
  · exact Or.inl (δ.mono (Submodule.colon_mono (le_colonElem N r) Set.Subset.rfl) hsa)
  · rw [smul_comm] at hsrm
    exact Or.inr (mem_colonElem_iff.mpr hsrm)

end CommSemiringClosure

end ClosureProperties

/-! ### Characterization Theorem 2.16, ideal residual, and multiplication modules -/

section Characterizations

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

private lemma isPhiDeltaSPrimary_imp_colonElem_dichotomy {φ : SubmoduleReduction R M}
    {δ : IdealExpansion R} {S : Submonoid R} {N : Submodule R M} {s : S}
    (hN : IsPhiDeltaSPrimary φ δ S N s) {a : R} (ha : (s : R) * a ∉ δ (N.colon Set.univ)) :
    colonElem N a ≤ colonElem N (s : R) ∨
      (colonElem N a : Set M) = {m : M | a • m ∈ φ.evalSet N} := by
  rw [or_iff_not_imp_right]
  intro hne m₁ hm₁
  have hsub : {m : M | a • m ∈ φ.evalSet N} ⊆ (colonElem N a : Set M) :=
    fun x hx ↦ mem_colonElem_iff.mpr (φ.evalSet_subset N hx)
  have hnot_sub : ¬ (colonElem N a : Set M) ⊆ {m : M | a • m ∈ φ.evalSet N} :=
    fun h ↦ hne (Set.Subset.antisymm h hsub)
  rw [Set.not_subset] at hnot_sub
  obtain ⟨m₂, hm₂, hm₂_not⟩ := hnot_sub
  have hm₂_not' : a • m₂ ∉ φ.evalSet N := hm₂_not
  by_cases hm₁_not : a • m₁ ∉ φ.evalSet N
  · exact mem_colonElem_iff.mpr ((hN.2.2 hm₁ hm₁_not).resolve_left ha)
  · rw [not_not] at hm₁_not
    obtain ⟨L, hL, hm₁L⟩ := SubmoduleReduction.exists_eq_some_of_mem_evalSet hm₁_not
    have heval : φ.evalSet N = (L : Set M) :=
      SubmoduleReduction.evalSet_eq_coe_of_eq_some hL
    have hm₂L_not : a • m₂ ∉ L := by
      rwa [← SetLike.mem_coe, ← heval]
    have hsum_not : a • (m₁ + m₂) ∉ φ.evalSet N := by
      rw [heval, SetLike.mem_coe, smul_add]
      intro hsum
      apply hm₂L_not
      simpa only [add_sub_cancel_left] using L.sub_mem hsum hm₁L
    have hsum_mem : a • (m₁ + m₂) ∈ N := (colonElem N a).add_mem hm₁ hm₂
    have hs_sum : (s : R) • (m₁ + m₂) ∈ N := (hN.2.2 hsum_mem hsum_not).resolve_left ha
    have hs_m₂ : (s : R) • m₂ ∈ N := (hN.2.2 hm₂ hm₂_not').resolve_left ha
    rw [mem_colonElem_iff]
    rw [smul_add] at hs_sum
    simpa only [add_sub_cancel_right] using N.sub_mem hs_sum hs_m₂

private lemma colonElem_dichotomy_imp_ideal_mul {φ : SubmoduleReduction R M}
    {δ : IdealExpansion R} {S : Submonoid R} {N : Submodule R M} {s : S}
    (h2 : ∀ a : R, (s : R) * a ∉ δ (N.colon Set.univ) →
      colonElem N a ≤ colonElem N (s : R) ∨
        (colonElem N a : Set M) = {m : M | a • m ∈ φ.evalSet N})
    (I : Ideal R) (K : Submodule R M) (hIK : I • K ≤ N)
    (hnot : ¬ ((I • K : Submodule R M) : Set M) ⊆ φ.evalSet N) :
    (∀ a ∈ I, (s : R) * a ∈ δ (N.colon Set.univ)) ∨ (∀ k ∈ K, (s : R) • k ∈ N) := by
  by_contra hneg
  rw [not_or] at hneg
  rcases hneg with ⟨hI, hK⟩
  push Not at hI hK
  obtain ⟨a₀, ha₀I, ha₀_not⟩ := hI
  obtain ⟨k₀, hk₀K, hk₀_not⟩ := hK
  have hK_not_le : ¬ K ≤ colonElem N (s : R) := fun h ↦ hk₀_not (h hk₀K)
  have hgood : ∀ b ∈ I, (s : R) * b ∉ δ (N.colon Set.univ) →
      ∀ k ∈ K, b • k ∈ φ.evalSet N := by
    intro b hbI hb_not k hkK
    have hK_le_b : K ≤ colonElem N b := fun x hxK ↦ hIK (Submodule.smul_mem_smul hbI hxK)
    rcases h2 b hb_not with hle | heq
    · exact False.elim (hK_not_le (hK_le_b.trans hle))
    · have hk_mem : k ∈ (colonElem N b : Set M) := hK_le_b hkK
      rw [heq] at hk_mem
      exact hk_mem
  have ha₀k₀ : a₀ • k₀ ∈ φ.evalSet N := hgood a₀ ha₀I ha₀_not k₀ hk₀K
  obtain ⟨L, hL, _⟩ := SubmoduleReduction.exists_eq_some_of_mem_evalSet ha₀k₀
  have heval : φ.evalSet N = (L : Set M) := SubmoduleReduction.evalSet_eq_coe_of_eq_some hL
  have hIK_L : I • K ≤ L := by
    refine Submodule.smul_le.mpr fun b hbI k hkK ↦ ?_
    by_cases hb_not : (s : R) * b ∉ δ (N.colon Set.univ)
    · have hbk := hgood b hbI hb_not k hkK
      rwa [heval] at hbk
    · rw [not_not] at hb_not
      have hba₀_not : (s : R) * (b + a₀) ∉ δ (N.colon Set.univ) := by
        intro hmem
        apply ha₀_not
        rw [mul_add] at hmem
        have hsub := (δ (N.colon Set.univ)).sub_mem hmem hb_not
        simpa only [add_sub_cancel_left] using hsub
      have hsum_mem : (b + a₀) • k ∈ L := by
        have hmem := hgood (b + a₀) (I.add_mem hbI ha₀I) hba₀_not k hkK
        rwa [heval] at hmem
      have ha₀_mem : a₀ • k ∈ L := by
        have hmem := hgood a₀ ha₀I ha₀_not k hkK
        rwa [heval] at hmem
      rw [add_smul] at hsum_mem
      simpa only [add_sub_cancel_right] using L.sub_mem hsum_mem ha₀_mem
  exact hnot (fun x hx ↦ heval.symm ▸ hIK_L hx)

private lemma ideal_mul_imp_isPhiDeltaSPrimary {φ : SubmoduleReduction R M}
    {δ : IdealExpansion R} {S : Submonoid R} {N : Submodule R M} {s : S}
    (hN : N ≠ ⊤) (hdisj : Disjoint (δ (N.colon Set.univ) : Set R) (S : Set R))
    (h3 : ∀ (I : Ideal R) (K : Submodule R M), I • K ≤ N →
      ¬ ((I • K : Submodule R M) : Set M) ⊆ φ.evalSet N →
      (∀ a ∈ I, (s : R) * a ∈ δ (N.colon Set.univ)) ∨ (∀ k ∈ K, (s : R) • k ∈ N)) :
    IsPhiDeltaSPrimary φ δ S N s := by
  refine ⟨hN, hdisj, fun {a m} ham hnot ↦ ?_⟩
  have hIK_le : Ideal.span {a} • Submodule.span R {m} ≤ N := by
    refine Submodule.smul_le.mpr fun r hr x hx ↦ ?_
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hr
    obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.mp hx
    have heq : (a * c) • (d • m) = (c * d) • (a • m) := by
      rw [← mul_smul, ← mul_smul]
      congr 1
      ring
    rw [heq]
    exact N.smul_mem (c * d) ham
  have hIK_not : ¬ ((Ideal.span {a} • Submodule.span R {m} : Submodule R M) : Set M) ⊆
      φ.evalSet N := by
    intro hsub
    exact hnot (hsub (Submodule.smul_mem_smul (Ideal.mem_span_singleton_self a)
      (Submodule.mem_span_singleton_self m)))
  rcases h3 (Ideal.span {a}) (Submodule.span R {m}) hIK_le hIK_not with hI | hK
  · exact Or.inl (hI a (Ideal.mem_span_singleton_self a))
  · exact Or.inr (hK m (Submodule.mem_span_singleton_self m))

/-- **Theorem 2.16 (repaired `(2')`)**: Characterization of $\phi$-$\delta$-$S$-primarity
in terms of scalar residuals `(colonElem N a)` for $a \in R \setminus (\delta(N :_R M) : s)$ and
ideal-submodule products `I • K ≤ N`. -/
theorem isPhiDeltaSPrimary_tfae {φ : SubmoduleReduction R M} {δ : IdealExpansion R}
    {S : Submonoid R} {N : Submodule R M} {s : S} (hN : N ≠ ⊤)
    (hdisj : Disjoint (δ (N.colon Set.univ) : Set R) (S : Set R)) :
    List.TFAE
      [IsPhiDeltaSPrimary φ δ S N s,
       ∀ a : R, (s : R) * a ∉ δ (N.colon Set.univ) →
         colonElem N a ≤ colonElem N (s : R) ∨
           (colonElem N a : Set M) = {m : M | a • m ∈ φ.evalSet N},
       ∀ (I : Ideal R) (K : Submodule R M), I • K ≤ N →
         ¬ ((I • K : Submodule R M) : Set M) ⊆ φ.evalSet N →
         (∀ a ∈ I, (s : R) * a ∈ δ (N.colon Set.univ)) ∨ (∀ k ∈ K, (s : R) • k ∈ N)] := by
  tfae_have 1 → 2 := fun h _ ha ↦ isPhiDeltaSPrimary_imp_colonElem_dichotomy h ha
  tfae_have 2 → 3 := fun h I K hIK hnot ↦ colonElem_dichotomy_imp_ideal_mul h I K hIK hnot
  tfae_have 3 → 1 := fun h ↦ ideal_mul_imp_isPhiDeltaSPrimary hN hdisj h
  tfae_finish

/-- Equivalence `(1) ↔ (3)` from Theorem 2.16: characterization of
$\phi$-$\delta$-$S$-primarity via ideal-submodule products `I • K ≤ N`. -/
theorem isPhiDeltaSPrimary_iff_forall_ideal_mul_submodule {φ : SubmoduleReduction R M}
    {δ : IdealExpansion R} {S : Submonoid R} {N : Submodule R M} {s : S} (hN : N ≠ ⊤)
    (hdisj : Disjoint (δ (N.colon Set.univ) : Set R) (S : Set R)) :
    IsPhiDeltaSPrimary φ δ S N s ↔
      ∀ (I : Ideal R) (K : Submodule R M), I • K ≤ N →
        ¬ ((I • K : Submodule R M) : Set M) ⊆ φ.evalSet N →
        (∀ a ∈ I, (s : R) * a ∈ δ (N.colon Set.univ)) ∨ (∀ k ∈ K, (s : R) • k ∈ N) :=
  (isPhiDeltaSPrimary_tfae hN hdisj).out 1 3

/-- Ideal residual $(N :_M I)$ of a $\phi$-$\delta$-$S$-primary submodule $N$ associated to
$s \in S$ is $\phi$-$\delta$-$S$-primary associated to $s \in S$. -/
theorem IsPhiDeltaSPrimary.colonIdeal {φ : SubmoduleReduction R M} {δ : IdealExpansion R}
    {S : Submonoid R} {N : Submodule R M} {s : S} (hN : IsPhiDeltaSPrimary φ δ S N s)
    {I : Ideal R} (hI : ¬ I ≤ δ (N.colon Set.univ))
    (hφ : {m : M | ∀ r ∈ I, r • m ∈ φ.evalSet N} ⊆ φ.evalSet (arxiv_2307_16175.colonIdeal N I))
    (hδ : (δ (N.colon Set.univ)).colon (I : Set R) ≤ δ ((N.colon Set.univ).colon (I : Set R)))
    (hdisj :
      Disjoint (δ ((arxiv_2307_16175.colonIdeal N I).colon Set.univ) : Set R) (S : Set R)) :
    IsPhiDeltaSPrimary φ δ S (arxiv_2307_16175.colonIdeal N I) s := by
  have hne : arxiv_2307_16175.colonIdeal N I ≠ ⊤ := fun htop ↦
    hI fun r hr ↦ δ.le_apply _ (mem_colon_univ_iff.mpr fun m ↦
      mem_colonIdeal_iff.mp (htop ▸ mem_top) r hr)
  refine ⟨hne, hdisj, fun {a m} ham hnot ↦ ?_⟩
  have hJ_le : Ideal.span {a} * I ≤ N.colon {m} := by
    refine Ideal.mul_le.mpr fun x hx r hr ↦ ?_
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hx
    rw [mem_colon_singleton, mul_comm a c, mul_assoc, mul_smul, mul_smul, smul_comm a r m]
    exact N.smul_mem c (mem_colonIdeal_iff.mp ham r hr)
  have hJK_le : (Ideal.span {a} * I) • Submodule.span R {m} ≤ N := by
    refine Submodule.smul_le.mpr fun z hz y hy ↦ ?_
    obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.mp hy
    rw [smul_comm]
    exact N.smul_mem d (mem_colon_singleton.mp (hJ_le hz))
  have hJK_not : ¬ (((Ideal.span {a} * I) • Submodule.span R {m} : Submodule R M) : Set M) ⊆
      φ.evalSet N := by
    intro hsub
    apply hnot
    apply hφ
    intro r hr
    have hmem : (a * r) • m ∈ (Ideal.span {a} * I) • Submodule.span R {m} :=
      Submodule.smul_mem_smul (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self a) hr)
        (Submodule.mem_span_singleton_self m)
    rw [Set.mem_ofPred_eq, ← mul_smul, mul_comm r a]
    exact hsub hmem
  rcases (isPhiDeltaSPrimary_iff_forall_ideal_mul_submodule hN.1 hN.2.1).mp hN
      (Ideal.span {a} * I) (Submodule.span R {m}) hJK_le hJK_not with hleft | hright
  · refine Or.inl ?_
    rw [colonIdeal_colon_univ]
    refine hδ (mem_colon.mpr fun r hr ↦ ?_)
    have hmem := hleft (a * r) (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self a) hr)
    simpa only [smul_eq_mul, mul_assoc] using hmem
  · exact Or.inr (le_colonIdeal N I (hright m (Submodule.mem_span_singleton_self m)))

/-- **Theorem 2.17 (`main.tex:290-293`, repaired fixed $s \in S$)**: Over a multiplication
$R$-module $M$ with $\delta_R(P :_R M) = (\delta P :_R M)$ and
$\delta_R(P :_R M) \cap S = \emptyset$, $P$ is $\phi$-$\delta_R$-$S$-primary associated to
$s \in S$ iff whenever `mulMod L N ≤ P` and `mulMod L N ⊈ φ.evalSet P`, either
`(s : R) • N ≤ δ P` or `(s : R) • L ≤ P`. -/
theorem isPhiDeltaSPrimary_iff_mulMod_of_isMultiplication [IsMultiplicationModule R M]
    {φ : SubmoduleReduction R M} {δ : SubmoduleExpansion R M} {δ_R : IdealExpansion R}
    {S : Submonoid R} {P : Submodule R M} {s : S}
    (hδ : δ_R (P.colon Set.univ) = (δ P).colon Set.univ)
    (hdisj : Disjoint (δ_R (P.colon Set.univ) : Set R) (S : Set R)) :
    IsPhiDeltaSPrimary φ δ_R S P s ↔
      ∀ L N : Submodule R M, mulMod L N ≤ P →
        ¬ ((mulMod L N : Submodule R M) : Set M) ⊆ φ.evalSet P →
        (∀ n ∈ N, (s : R) • n ∈ δ P) ∨ (∀ l ∈ L, (s : R) • l ∈ P) := by
  have hP_ne : P ≠ ⊤ := ne_top_of_disjoint_expansion hdisj
  rw [isPhiDeltaSPrimary_iff_forall_ideal_mul_submodule hP_ne hdisj]
  constructor
  · intro h L N hLN hnot
    have hmul_eq : N.colon Set.univ • L = mulMod L N := by
      rw [← mulMod_def, mulMod_comm]
    rcases h (N.colon Set.univ) L (hmul_eq ▸ hLN) (hmul_eq ▸ hnot) with hcol | hL
    · refine Or.inl fun n hn ↦ ?_
      rw [← colon_univ_smul_top_eq N] at hn
      refine Submodule.smul_induction_on hn (fun a ha m _ ↦ ?_) fun u v hu hv ↦ by
        rw [smul_add]
        exact (δ P).add_mem hu hv
      have hsa : (s : R) * a ∈ (δ P).colon Set.univ := hδ ▸ hcol a ha
      rw [smul_comm, ← mul_smul, mul_comm a (s : R)]
      exact mem_colon_univ_iff.mp hsa m
    · exact Or.inr hL
  · intro h I K hIK hnot
    have hmul_eq : mulMod K (I • (⊤ : Submodule R M)) = I • K := by
      rw [mulMod_eq_smul_smul_top (colon_univ_smul_top_eq K).symm rfl, Ideal.mul_comm,
        mul_smul, colon_univ_smul_top_eq K]
    rcases h K (I • (⊤ : Submodule R M)) (hmul_eq ▸ hIK) (hmul_eq ▸ hnot) with hI | hK
    · refine Or.inl fun a ha ↦ ?_
      rw [hδ, mem_colon_univ_iff]
      intro m
      rw [mul_smul]
      exact hI (a • m) (Submodule.smul_mem_smul ha mem_top)
    · exact Or.inr hK

/-- For $a \notin (\delta(N :_R M) : s^2)$, either `(colonElem N ((s : R) * a) : Set M)` equals
`{m | ((s : R) * a) • m ∈ φ.evalSet N}` or `colonElem N ((s : R) * a) = colonElem N (s : R)`. -/
theorem IsPhiDeltaSPrimary.colonElem_mul_eq_or_eq {φ : SubmoduleReduction R M}
    {δ : IdealExpansion R} {S : Submonoid R} {N : Submodule R M} {s : S}
    (hN : IsPhiDeltaSPrimary φ δ S N s) {a : R}
    (ha : (s : R) ^ 2 * a ∉ δ (N.colon Set.univ)) :
    (arxiv_2307_16175.colonElem N ((s : R) * a) : Set M) =
        {m : M | ((s : R) * a) • m ∈ φ.evalSet N} ∨
      arxiv_2307_16175.colonElem N ((s : R) * a) =
        arxiv_2307_16175.colonElem N (s : R) := by
  have hsa : (s : R) * ((s : R) * a) ∉ δ (N.colon Set.univ) := by
    simpa only [sq, mul_assoc] using ha
  rcases isPhiDeltaSPrimary_imp_colonElem_dichotomy hN hsa with hle | heq
  · exact Or.inr (le_antisymm hle (colonElem_le_colonElem_mul N (s : R) a))
  · exact Or.inl heq

/-- For $a \notin (\sqrt{\delta(N :_R M)} : s)$, `(colonElem N ((s : R) * a) : Set M)` is the
union of `{m | ((s : R) * a) • m ∈ φ.evalSet N}` and `(colonElem N (s : R) : Set M)`. -/
theorem IsPhiDeltaSPrimary.colonElem_mul_eq_union {φ : SubmoduleReduction R M}
    {δ : IdealExpansion R} {S : Submonoid R} {N : Submodule R M} {s : S}
    (hN : IsPhiDeltaSPrimary φ δ S N s) {a : R}
    (ha : (s : R) * a ∉ (δ (N.colon Set.univ)).radical) :
    (arxiv_2307_16175.colonElem N ((s : R) * a) : Set M) =
      {m : M | ((s : R) * a) • m ∈ φ.evalSet N} ∪
        (arxiv_2307_16175.colonElem N (s : R) : Set M) := by
  have ha2 : (s : R) ^ 2 * a ∉ δ (N.colon Set.univ) := by
    intro hmem
    apply ha
    refine ⟨2, ?_⟩
    have hpow : ((s : R) * a) ^ 2 = a * ((s : R) ^ 2 * a) := by ring
    rw [hpow]
    exact (δ (N.colon Set.univ)).mul_mem_left a hmem
  have hsub : {m : M | ((s : R) * a) • m ∈ φ.evalSet N} ∪
        (arxiv_2307_16175.colonElem N (s : R) : Set M) ⊆
      (arxiv_2307_16175.colonElem N ((s : R) * a) : Set M) := by
    refine Set.union_subset (fun m hm ↦ ?_) (fun m hm ↦ colonElem_le_colonElem_mul N (s : R) a hm)
    exact mem_colonElem_iff.mpr (φ.evalSet_subset N hm)
  refine Set.Subset.antisymm ?_ hsub
  rcases hN.colonElem_mul_eq_or_eq ha2 with heq | heq
  · rw [heq]
    exact Set.subset_union_left
  · rw [heq]
    exact Set.subset_union_right

end Characterizations

/-! ### Restriction of $\phi$-$\delta$-$S$-primary submodules to a submodule $K \le M$ -/

section SubmoduleRestriction

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- If $N$ is $\phi$-$\delta$-$S$-primary in $M$ associated to $s \in S$ and $K \le M$ satisfies
$K \not\le N$, $\delta(N :_R K) \cap S = \emptyset$, and $\phi(N \cap K) = \phi(N)$, then
$N \cap K$ (viewed in $K$) is $(\phi|_K)$-$\delta$-$S$-primary associated to $s \in S$. -/
theorem IsPhiDeltaSPrimary.inf_comap_subtype {φ : SubmoduleReduction R M}
    {δ : IdealExpansion R} {S : Submonoid R} {N K : Submodule R M} {s : S}
    (hN : IsPhiDeltaSPrimary φ δ S N s) (hKN : ¬ K ≤ N)
    (hdisj : Disjoint (δ (N.colon (K : Set M)) : Set R) (S : Set R))
    (hφ : φ.evalSet (N ⊓ K) = φ.evalSet N) :
    IsPhiDeltaSPrimary (φ.restrictSubtype K) δ S ((N ⊓ K).comap K.subtype) s := by
  have hcol : ((N ⊓ K).comap K.subtype).colon Set.univ = N.colon (K : Set M) := by
    ext r
    rw [Submodule.mem_colon_univ_iff, Submodule.mem_colon]
    simp only [Submodule.mem_comap, Submodule.coe_subtype, Submodule.mem_inf, SetLike.mem_coe]
    refine ⟨fun h k hkK ↦ (h ⟨k, hkK⟩).1, fun h k ↦ ?_⟩
    exact ⟨h k.1 k.2, K.smul_mem r k.2⟩
  have hne : (N ⊓ K).comap K.subtype ≠ ⊤ := by
    intro htop
    apply hKN
    intro k hkK
    have hmem : (⟨k, hkK⟩ : K) ∈ (N ⊓ K).comap K.subtype := htop ▸ mem_top
    exact hmem.1
  have hdisj' : Disjoint (δ (((N ⊓ K).comap K.subtype).colon Set.univ) : Set R) (S : Set R) := by
    rwa [hcol]
  refine ⟨hne, hdisj', fun {a k} hak hnot ↦ ?_⟩
  have hakN : a • (k : M) ∈ N := (Submodule.mem_comap.mp hak).1
  have hmap : ((N ⊓ K).comap K.subtype).map K.subtype = N ⊓ K := by
    rw [Submodule.map_comap_subtype, inf_comm, inf_assoc, inf_idem, inf_comm]
  have hak_not : a • (k : M) ∉ φ.evalSet N := by
    intro hmem
    apply hnot
    rw [SubmoduleReduction.mem_evalSet_restrictSubtype_iff, hmap, hφ]
    exact hmem
  rcases hN.2.2 hakN hak_not with hsa | hsk
  · refine Or.inl ?_
    rw [hcol]
    exact δ.mono (Submodule.colon_mono le_rfl (Set.subset_univ _)) hsa
  · refine Or.inr ?_
    exact Submodule.mem_comap.mpr ⟨hsk, K.smul_mem (s : R) k.2⟩

end SubmoduleRestriction

end Papers.arxiv_2307_16175
