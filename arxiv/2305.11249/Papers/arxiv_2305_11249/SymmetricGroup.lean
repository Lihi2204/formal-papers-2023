module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernat Bassols-Cornudella, Francesco
   Viganò, "Binomial Cayley Graphs and Applications to Dynamics on Finite Spaces",
   arXiv:2305.11249, https://arxiv.org/abs/2305.11249, DOI: https://doi.org/10.5802/alco.361.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2305_11249.SymmetricGroupCrop
public import TauCeti.RepresentationTheory.Symmetric.Specht.MurnaghanNakayama

import TauCeti.RepresentationTheory.Symmetric.Specht.Extremes

/-!
# Spectra, Subgroups, Laplacian, and Rank of Binomial Cayley Graphs on $S_m$

Formalization of Section 3.1 Theorem 3.1 (`\label{theorem.MNrule}`) and Section 3.2
(Lemmas 3.7–3.8, Theorem 3.9, Remarks 3.10–3.11, Corollary 3.12) of Bernat Bassols-Cornudella
and Francesco Viganò, *Binomial Cayley Graphs and Applications to Dynamics on Finite Spaces*
(`accepted_arxiv.tex`), over Mathlib, `TauCeti`,
`Papers.«arxiv-2305.11249».WeightedCayley`, and `Papers.«arxiv-2305.11249».SymmetricGroupCrop`.

The RSK / longest increasing subsequence results (Theorems 3.13–3.15) and the representation-based
character expansion (Section 3.3) appear in `Papers.«arxiv-2305.11249».SymmetricGroupRSK`.

## Main declarations

- Murnaghan–Nakayama on disjoint cycles: `spechtChar_disjoint_cycle_mul`,
  `spechtChar_cycle_mul_of_isCycle`.
- Subgroup embedding $S_{m-k} \hookrightarrow S_m$: `permEmbedLeft`,
  `permEmbedLeft_injective`, `fixedPointWeight_permEmbedLeft`, `partition_parts_permEmbedLeft`,
  `partition_parts_permEmbedLeft_succ`.
- Binomial weight reduction & subgroup character sum: `sum_fixedPointWeight_eq_classFunction`,
  `sum_character_fixedPointWeight_eq`, `sum_character_fixedPointWeight_eq_div`,
  `sum_permEmbedLeft_spechtChar`, `sum_permEmbedLeft_character_spechtModuleℂ`.
- Spectrum, multiplicities, integrality, bounds, Laplacian, and rank: `symBinomialEigenvalue`,
  `symBinomialEigenvalueReal`, `cayleyEigenvalue_fixedPointWeight_binomial`,
  `hasEigenvalue_rightWalkMatrix_fixedPointWeight`,
  `hasEigenvalue_realRightWalkMatrix_fixedPointWeight`,
  `finrank_eigenspace_realRightWalkMatrix_fixedPointWeight`,
  `finrank_eigenspace_realRightWalkMatrix_fixedPointWeight_ge`,
  `exists_int_eq_symBinomialEigenvalue`, `symBinomialEigenvalueReal_bounds`,
  `symBinomialEigenvalueReal_indiscrete`, `exists_symBinomialEigenvalueReal_eq_zero_iff`,
  `symBinomialLaplacian`, `posSemidef_symBinomialLaplacian`,
  `weightedDegree_binomial_fixedPointWeight`, `eigenvalue_le_weightedDegree_of_laplacian`,
  `finrank_ker_realRightWalkMatrix_fixedPointWeight`, `rank_realRightWalkMatrix_fixedPointWeight`,
  `finrank_ker_rightWalkMatrix_fixedPointWeight`, `rank_rightWalkMatrix_fixedPointWeight`.

## Source correspondence

- `accepted_arxiv.tex`:
  - Section 3.1 Theorem 3.1 (`\label{theorem.MNrule}`, lines 331–337):
    `spechtChar_disjoint_cycle_mul`, `spechtChar_cycle_mul_of_isCycle`.
  - Section 3.2 subgroup embedding $S_{m-k} \hookrightarrow S_m$:
    `permEmbedLeft`, `permEmbedLeft_injective`, `fixedPointWeight_permEmbedLeft`,
    `partition_parts_permEmbedLeft`, `partition_parts_permEmbedLeft_succ`.
  - Section 3.2 Lemma 3.7 (`\label{lemma.change_the_binomial}`, lines 386–412):
    `sum_fixedPointWeight_eq_classFunction`, `sum_character_fixedPointWeight_eq`,
    `sum_character_fixedPointWeight_eq_div`.
  - Section 3.2 Lemma 3.8 (`\label{lemma.sum_characters_Sm-k_crop}`, lines 414–423):
    `sum_permEmbedLeft_spechtChar`, `sum_permEmbedLeft_character_spechtModuleℂ`.
  - Section 3.2 Theorem 3.9 (`\label{theorem.eigenvalues_binomial_Cayley_graph_Sm}`, lines 425–461):
    `symBinomialEigenvalue`, `symBinomialEigenvalueReal`,
    `cayleyEigenvalue_fixedPointWeight_binomial`,
    `hasEigenvalue_rightWalkMatrix_fixedPointWeight`,
    `hasEigenvalue_realRightWalkMatrix_fixedPointWeight`,
    `finrank_eigenspace_realRightWalkMatrix_fixedPointWeight`,
    `finrank_eigenspace_realRightWalkMatrix_fixedPointWeight_ge`,
    `exists_int_eq_symBinomialEigenvalue`, `symBinomialEigenvalueReal_bounds`.
  - Section 3.2 Remark 3.10 (`\label{remark.inequalities_saturated_Sm}`, lines 444–446):
    `symBinomialEigenvalueReal_indiscrete`, `exists_symBinomialEigenvalueReal_eq_zero_iff`.
  - Section 3.2 Remark 3.11 (`\label{remark.laplacian_Sm}`, lines 463–478):
    `symBinomialLaplacian`, `posSemidef_symBinomialLaplacian`,
    `weightedDegree_binomial_fixedPointWeight`, `eigenvalue_le_weightedDegree_of_laplacian`.
  - Section 3.2 Corollary 3.12 (`\label{corollary.rank_binomial_Cayley_graphs_Sm}`, lines 480–492):
    `finrank_ker_realRightWalkMatrix_fixedPointWeight`, `rank_realRightWalkMatrix_fixedPointWeight`,
    `finrank_ker_rightWalkMatrix_fixedPointWeight`, `rank_rightWalkMatrix_fixedPointWeight`.
-/

@[expose] public section

namespace Papers.arxiv_2305_11249

open RepresentationTheory

open scoped BigOperators Matrix

/-! ### 1. Murnaghan–Nakayama Rule on Disjoint Cycles -/

section MurnaghanNakayama

private lemma isCycleOn_of_pow_reach {m : ℕ} (S : Finset (Fin m)) (γ : Equiv.Perm (Fin m))
    (hγsupp : γ.support ⊆ S) (hγtrans : ∀ x ∈ S, ∀ y ∈ S, ∃ j : ℕ, (γ ^ j) x = y) :
    γ.IsCycleOn (S : Set (Fin m)) := by
  refine ⟨γ.bijOn fun x ↦ ?_, fun x hx y hy ↦ ?_⟩
  · constructor
    · intro hgx
      by_contra hxS
      have hfix : γ x = x := Equiv.Perm.notMem_support.mp fun h ↦ hxS (hγsupp h)
      rw [hfix] at hgx
      exact hxS hgx
    · intro hxS
      by_contra hgx
      have hfix : γ⁻¹ (γ x) = γ x := Equiv.Perm.notMem_support.mp fun h ↦ by
        rw [Equiv.Perm.support_inv] at h
        exact hgx (hγsupp h)
      have hfix' : x = γ x := by
        simpa using hfix
      exact hgx (hfix' ▸ hxS)
  · obtain ⟨j, hj⟩ := hγtrans x hx y hy
    exact ⟨(j : ℤ), by simpa using hj⟩

private lemma cycleType_of_isCycleOn_finset {m d : ℕ} (hd : 0 < d) (S : Finset (Fin m))
    (hS : S.card = d) (γ : Equiv.Perm (Fin m)) (hγsupp : γ.support ⊆ S)
    (hγtrans : ∀ x ∈ S, ∀ y ∈ S, ∃ j : ℕ, (γ ^ j) x = y) :
    (d = 1 ∧ γ = 1) ∨ (2 ≤ d ∧ γ.IsCycle ∧ γ.support = S) := by
  have hon := isCycleOn_of_pow_reach S γ hγsupp hγtrans
  rcases Nat.lt_trichotomy d 1 with hd0 | rfl | hd2
  · omega
  · left
    refine ⟨rfl, ?_⟩
    have hsub : (S : Set (Fin m)).Subsingleton := Finset.card_le_one.mp hS.le
    have h1 : ∀ x ∈ S, γ x = x := fun x hx ↦
      hsub (hon.apply_mem_iff.mpr hx) hx
    ext x
    by_cases hx : x ∈ S
    · exact congrArg Fin.val (h1 x hx)
    · exact congrArg Fin.val (Equiv.Perm.notMem_support.mp fun h ↦ hx (hγsupp h))
  · right
    have hnt : (S : Set (Fin m)).Nontrivial :=
      Finset.one_lt_card.mp (hS.symm ▸ hd2)
    have hsupp : γ.support = S := by
      apply Finset.Subset.antisymm hγsupp
      intro x hx
      rw [Equiv.Perm.mem_support]
      exact hon.apply_ne hnt hx
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    have ha' : γ a ≠ a := Equiv.Perm.mem_support.mp (hsupp ▸ ha)
    have hcyc : γ.IsCycle := by
      refine ⟨a, ha', fun y hy ↦ hon.2 ha ?_⟩
      change y ∈ S
      rwa [← hsupp, Equiv.Perm.mem_support]
    exact ⟨hd2, hcyc, hsupp⟩

/-- Partition parts and Murnaghan–Nakayama rule for a permutation `γ * π` factored as a single
cycle `γ` on `S` of size `d > 0` (including the `d = 1` fixed-point case `γ = 1`) and a
permutation `π` fixing every element of `S` and acting on the complement as `π'`. -/
theorem spechtChar_disjoint_cycle_mul {m d : ℕ} (hd : 0 < d) (S : Finset (Fin m))
    (hS : S.card = d) (γ π : Equiv.Perm (Fin m)) (hγsupp : γ.support ⊆ S)
    (hγtrans : ∀ x ∈ S, ∀ y ∈ S, ∃ j : ℕ, (γ ^ j) x = y)
    (hπfix : ∀ x ∈ S, π x = x)
    (e : {x : Fin m // x ∉ S} ≃ Fin (m - d)) (π' : Equiv.Perm (Fin (m - d)))
    (hπ' : ∀ x : {x : Fin m // x ∉ S}, π' (e x) = e ⟨π x.1, fun hm ↦ by
      have hfx : π x.1 = x.1 := π.injective (hπfix (π x.1) hm)
      exact x.2 (hfx ▸ hm)⟩)
    (μ : m.Partition) [DecidablePred fun τ : (m - d).Partition ↦
      (YoungDiagram.ofPartition μ).IsRimHook (YoungDiagram.ofPartition τ)] :
    (γ * π).partition.parts = d ::ₘ π'.partition.parts ∧
      TauCeti.spechtChar μ (γ * π) =
        ∑ τ ∈ Finset.univ.filter (fun τ : (m - d).Partition ↦
          (YoungDiagram.ofPartition μ).IsRimHook (YoungDiagram.ofPartition τ)),
          (-1) ^ ((YoungDiagram.ofPartition μ).rimHookHeight (YoungDiagram.ofPartition τ)) *
            TauCeti.spechtChar τ π' := by
  classical
  have hπsupp : π.support ⊆ Sᶜ := fun x hx ↦
    Finset.mem_compl.mpr fun hxS ↦ Equiv.Perm.mem_support.mp hx (hπfix x hxS)
  have hdisj : Equiv.Perm.Disjoint γ π :=
    Equiv.Perm.disjoint_iff_disjoint_support.mpr
      (Finset.disjoint_left.mpr fun x hxγ hxπ ↦ (Finset.mem_compl.mp (hπsupp hxπ)) (hγsupp hxγ))
  let f : Fin (m - d) ≃ {x : Fin m // x ∉ S} := e.symm
  have hπ_ext : π'.extendDomain f = π := by
    ext x
    by_cases hx : x ∉ S
    · have h1 := Equiv.Perm.extendDomain_apply_subtype π' f hx
      have heq : f.symm ⟨x, hx⟩ = e ⟨x, hx⟩ := rfl
      rw [h1, heq, hπ' ⟨x, hx⟩]
      simp [f]
    · rw [Equiv.Perm.extendDomain_apply_not_subtype π' f hx]
      exact congrArg Fin.val (hπfix x (not_not.mp hx)).symm
  have hct_π : π.cycleType = π'.cycleType := by
    rw [← hπ_ext, Equiv.Perm.cycleType_extendDomain f]
  have hsupp_card_π : π.support.card = π'.support.card := by
    rw [← hπ_ext, Equiv.Perm.card_support_extend_domain f]
  have hπ'_le : π'.support.card ≤ m - d := by
    simpa [Fintype.card_fin] using Finset.card_le_univ π'.support
  have hdm : d ≤ m := by simpa [hS, Fintype.card_fin] using Finset.card_le_univ S
  have hparts : (γ * π).partition.parts = d ::ₘ π'.partition.parts := by
    rcases cycleType_of_isCycleOn_finset hd S hS γ hγsupp hγtrans with
      ⟨rfl, rfl⟩ | ⟨_, hcyc, hsupp⟩
    · rw [one_mul, Equiv.Perm.parts_partition, Equiv.Perm.parts_partition, hct_π, hsupp_card_π,
        Fintype.card_fin, Fintype.card_fin]
      have hsub : m - π'.support.card = (m - 1 - π'.support.card) + 1 := by omega
      rw [hsub, Multiset.replicate_add, Multiset.replicate_one, ← add_assoc,
        Multiset.add_comm _ {1}, ← Multiset.singleton_add]
    · rw [Equiv.Perm.parts_partition, Equiv.Perm.parts_partition, hdisj.cycleType_mul,
        hcyc.cycleType, hsupp, hS, hct_π, hdisj.card_support_mul, hsupp, hS, hsupp_card_π,
        Fintype.card_fin, Fintype.card_fin]
      have hsub : m - (d + π'.support.card) = m - d - π'.support.card := by omega
      rw [hsub, Multiset.singleton_add, Multiset.cons_add]
  refine ⟨hparts, ?_⟩
  convert TauCeti.spechtChar_eq_sum_rimHook μ (γ * π) π' hparts

/-- Specialization of `spechtChar_disjoint_cycle_mul` to a cycle `γ.IsCycle` of length `d ≥ 2`
and a permutation `π` fixing `γ.support`. -/
theorem spechtChar_cycle_mul_of_isCycle {m d : ℕ} (hd : 2 ≤ d) (γ π : Equiv.Perm (Fin m))
    (hcyc : γ.IsCycle) (hcard : γ.support.card = d) (hπfix : ∀ x ∈ γ.support, π x = x)
    (e : {x : Fin m // x ∉ γ.support} ≃ Fin (m - d)) (π' : Equiv.Perm (Fin (m - d)))
    (hπ' : ∀ x : {x : Fin m // x ∉ γ.support}, π' (e x) = e ⟨π x.1, fun hm ↦ by
      have hfx : π x.1 = x.1 := π.injective (hπfix (π x.1) hm)
      exact x.2 (hfx ▸ hm)⟩)
    (μ : m.Partition) [DecidablePred fun τ : (m - d).Partition ↦
      (YoungDiagram.ofPartition μ).IsRimHook (YoungDiagram.ofPartition τ)] :
    (γ * π).partition.parts = d ::ₘ π'.partition.parts ∧
      TauCeti.spechtChar μ (γ * π) =
        ∑ τ ∈ Finset.univ.filter (fun τ : (m - d).Partition ↦
          (YoungDiagram.ofPartition μ).IsRimHook (YoungDiagram.ofPartition τ)),
          (-1) ^ ((YoungDiagram.ofPartition μ).rimHookHeight (YoungDiagram.ofPartition τ)) *
            TauCeti.spechtChar τ π' :=
  spechtChar_disjoint_cycle_mul (by omega) γ.support hcard γ π (Finset.Subset.refl _)
    (fun x hx y hy ↦ hcyc.exists_pow_eq (Equiv.Perm.mem_support.mp hx)
      (Equiv.Perm.mem_support.mp hy))
    hπfix e π' hπ' μ

end MurnaghanNakayama

/-! ### 2. Subgroup Embedding $S_n \hookrightarrow S_m$ Fixing the Last $m - n$ Points -/

section PermEmbedLeft

/-- Canonical group monomorphism $S_n \hookrightarrow S_m$ (`n ≤ m`) acting as `σ` on
`{0, …, n - 1}` and fixing `{n, …, m - 1}`. -/
def permEmbedLeft {n m : ℕ} (h : n ≤ m) : Equiv.Perm (Fin n) →* Equiv.Perm (Fin m) :=
  Equiv.Perm.extendDomainHom (Fin.castLEEmb h).toEquivRange

theorem permEmbedLeft_def {n m : ℕ} (h : n ≤ m) :
    permEmbedLeft h = Equiv.Perm.extendDomainHom (Fin.castLEEmb h).toEquivRange := (rfl)

@[simp, grind =]
theorem permEmbedLeft_apply_lt {n m : ℕ} (h : n ≤ m) (σ : Equiv.Perm (Fin n)) (i : Fin m)
    (hi : i.1 < n) : permEmbedLeft h σ i = Fin.castLE h (σ ⟨i.1, hi⟩) := by
  have hmem : i ∈ Set.range (Fin.castLEEmb h) := ⟨⟨i.1, hi⟩, Fin.ext rfl⟩
  rw [permEmbedLeft_def, Equiv.Perm.extendDomainHom_apply,
    Equiv.Perm.extendDomain_apply_subtype σ (Fin.castLEEmb h).toEquivRange hmem]
  have hsymm : (Fin.castLEEmb h).toEquivRange.symm ⟨i, hmem⟩ = ⟨i.1, hi⟩ := by
    apply (Fin.castLEEmb h).toEquivRange.injective
    rw [Equiv.apply_symm_apply]
    rfl
  rw [hsymm]
  rfl

@[grind =]
theorem permEmbedLeft_apply_castLE {n m : ℕ} (h : n ≤ m) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    permEmbedLeft h σ (Fin.castLE h i) = Fin.castLE h (σ i) := by
  simp [permEmbedLeft_apply_lt h σ (Fin.castLE h i) i.isLt]

@[simp, grind =]
theorem permEmbedLeft_apply_le {n m : ℕ} (h : n ≤ m) (σ : Equiv.Perm (Fin n)) (i : Fin m)
    (hi : n ≤ i.1) : permEmbedLeft h σ i = i := by
  have hnot : i ∉ Set.range (Fin.castLEEmb h) := by
    rintro ⟨j, rfl⟩
    exact absurd j.isLt (not_lt.mpr hi)
  exact Equiv.Perm.extendDomain_apply_not_subtype σ (Fin.castLEEmb h).toEquivRange hnot

theorem permEmbedLeft_injective {n m : ℕ} (h : n ≤ m) :
    Function.Injective (permEmbedLeft h) :=
  Equiv.Perm.extendDomainHom_injective _

theorem permEmbedLeft_comp {n k m : ℕ} (hnk : n ≤ k) (hkm : k ≤ m)
    (σ : Equiv.Perm (Fin n)) :
    permEmbedLeft hkm (permEmbedLeft hnk σ) = permEmbedLeft (hnk.trans hkm) σ := by
  ext i
  by_cases hin : i.1 < n
  · simp [permEmbedLeft_apply_lt, hin, (hin.trans_le hnk)]
  · by_cases hik : i.1 < k
    · have hle : n ≤ i.1 := not_lt.mp hin
      simp [permEmbedLeft_apply_lt, hik, hle]
    · have hle1 : k ≤ i.1 := not_lt.mp hik
      have hle2 : n ≤ i.1 := hnk.trans hle1
      simp [permEmbedLeft_apply_le, hle1, hle2]

@[simp, grind =]
theorem fixedPointWeight_permEmbedLeft {n m : ℕ} (h : n ≤ m) (σ : Equiv.Perm (Fin n)) :
    fixedPointWeight m (permEmbedLeft h σ) = fixedPointWeight n σ + (m - n) := by
  classical
  rw [fixedPointWeight_def, fixedPointWeight_def]
  have hsplit : (Finset.univ.filter fun x : Fin m ↦ permEmbedLeft h σ x = x) =
      (Finset.univ.filter fun x : Fin n ↦ σ x = x).map (Fin.castLEEmb h) ∪
        Finset.univ.filter fun x : Fin m ↦ n ≤ x.1 := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Fin.castLEEmb_apply]
    constructor
    · intro hx
      by_cases hlt : x.1 < n
      · left
        refine ⟨⟨x.1, hlt⟩, ?_, Fin.ext rfl⟩
        rw [permEmbedLeft_apply_lt h σ x hlt] at hx
        exact Fin.ext (by simpa using congrArg Fin.val hx)
      · exact Or.inr (not_lt.mp hlt)
    · rintro (⟨y, hy, rfl⟩ | hge)
      · rw [permEmbedLeft_apply_castLE, hy]
      · exact permEmbedLeft_apply_le h σ x hge
  have hdisj : Disjoint ((Finset.univ.filter fun x : Fin n ↦ σ x = x).map (Fin.castLEEmb h))
      (Finset.univ.filter fun x : Fin m ↦ n ≤ x.1) := by
    rw [Finset.disjoint_left]
    rintro x hx1 hx2
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.castLEEmb_apply] at hx1 hx2
    obtain ⟨y, _, rfl⟩ := hx1
    exact absurd y.isLt (not_lt.mpr hx2)
  have htail : (Finset.univ.filter fun x : Fin m ↦ n ≤ x.1).card = m - n := by
    let emb : {j : ℕ // j ∈ Finset.Ico n m} ↪ Fin m :=
      ⟨fun j ↦ ⟨j.1, (Finset.mem_Ico.mp j.2).2⟩, fun a b hab ↦
        Subtype.ext (congrArg Fin.val hab)⟩
    rw [show (Finset.univ.filter fun x : Fin m ↦ n ≤ x.1) =
        (Finset.Ico n m).attach.map emb by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Finset.mem_attach,
        Subtype.exists, Finset.mem_Ico, emb]
      exact ⟨fun hx ↦ ⟨x.1, ⟨hx, x.isLt⟩, Fin.ext rfl⟩,
        fun ⟨j, ⟨hj1, _⟩, hjx⟩ ↦ hjx ▸ hj1⟩]
    rw [Finset.card_map, Finset.card_attach, Nat.card_Ico]
  rw [hsplit, Finset.card_union_of_disjoint hdisj, Finset.card_map, htail]

theorem partition_parts_permEmbedLeft {n m : ℕ} (h : n ≤ m) (σ : Equiv.Perm (Fin n)) :
    (permEmbedLeft h σ).partition.parts = σ.partition.parts + Multiset.replicate (m - n) 1 := by
  classical
  rw [Equiv.Perm.parts_partition, Equiv.Perm.parts_partition, permEmbedLeft_def,
    Equiv.Perm.extendDomainHom_apply, Equiv.Perm.cycleType_extendDomain,
    Equiv.Perm.card_support_extend_domain, Fintype.card_fin, Fintype.card_fin]
  have hle : σ.support.card ≤ n := by simpa using Finset.card_le_univ σ.support
  have hsub : m - σ.support.card = (n - σ.support.card) + (m - n) := by omega
  rw [hsub, Multiset.replicate_add, add_assoc]

theorem partition_parts_permEmbedLeft_succ {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (permEmbedLeft (Nat.le_succ n) σ).partition.parts = 1 ::ₘ σ.partition.parts := by
  rw [partition_parts_permEmbedLeft, show n.succ - n = 1 by omega, Multiset.replicate_one,
    add_comm, Multiset.singleton_add]

end PermEmbedLeft

/-! ### 3. Binomial Weight Reduction -/

section LemmaChangeTheBinomial

private lemma zPart_eq_zPart_add_replicate_one {m k : ℕ} (_hk : k ≤ m)
    (ν : (m - k).Partition) (μ : m.Partition)
    (hparts : μ.parts = ν.parts + Multiset.replicate k 1) :
    TauCeti.zPart μ * Nat.factorial (μ.parts.count 1 - k) =
      TauCeti.zPart ν * Nat.factorial (μ.parts.count 1) := by
  classical
  have hcount1 : μ.parts.count 1 = ν.parts.count 1 + k := by
    rw [hparts, Multiset.count_add, Multiset.count_replicate_self]
  have hcount_ne : ∀ i : ℕ, i ≠ 1 → μ.parts.count i = ν.parts.count i := fun i hi ↦ by
    rw [hparts, Multiset.count_add, Multiset.count_replicate, ite_eq_right hi.symm, add_zero]
  set S : Finset ℕ := insert 1 (μ.parts.toFinset ∪ ν.parts.toFinset)
  have hμS : μ.parts.toFinset ⊆ S := fun i hi ↦
    Finset.mem_insert_of_mem (Finset.mem_union_left _ hi)
  have hνS : ν.parts.toFinset ⊆ S := fun i hi ↦
    Finset.mem_insert_of_mem (Finset.mem_union_right _ hi)
  have h1S : (1 : ℕ) ∈ S := Finset.mem_insert_self 1 _
  have hμ_prod : TauCeti.zPart μ =
      Nat.factorial (μ.parts.count 1) *
        ∏ i ∈ S.erase 1, i ^ μ.parts.count i * Nat.factorial (μ.parts.count i) := by
    rw [TauCeti.zPart_eq_prod_of_subset μ hμS, ← Finset.mul_prod_erase S _ h1S, one_pow, one_mul]
  have hν_prod : TauCeti.zPart ν =
      Nat.factorial (ν.parts.count 1) *
        ∏ i ∈ S.erase 1, i ^ ν.parts.count i * Nat.factorial (ν.parts.count i) := by
    rw [TauCeti.zPart_eq_prod_of_subset ν hνS, ← Finset.mul_prod_erase S _ h1S, one_pow, one_mul]
  have htail : (∏ i ∈ S.erase 1, i ^ μ.parts.count i * Nat.factorial (μ.parts.count i)) =
      ∏ i ∈ S.erase 1, i ^ ν.parts.count i * Nat.factorial (ν.parts.count i) :=
    Finset.prod_congr rfl fun i hi ↦ by
      rw [hcount_ne i (Finset.mem_erase.mp hi).1]
  rw [hμ_prod, hν_prod, htail, hcount1, Nat.add_sub_cancel]
  ring

private lemma card_fiber_partition_mul_choose {m k f : ℕ} (hkf : k ≤ f) (hfm : f ≤ m)
    (ν : (m - k).Partition) (hν1 : ν.parts.count 1 = f - k)
    (μ : m.Partition) (hμ : μ.parts = ν.parts + Multiset.replicate k 1) :
    Nat.choose f k * Fintype.card {σ : Equiv.Perm (Fin m) // σ.partition.parts = μ.parts} =
      Nat.choose m k *
        Fintype.card {σ : Equiv.Perm (Fin (m - k)) // σ.partition.parts = ν.parts} := by
  have hz := zPart_eq_zPart_add_replicate_one (hkf.trans hfm) ν μ hμ
  have hμ1 : μ.parts.count 1 = f := by
    rw [hμ, Multiset.count_add, Multiset.count_replicate_self, hν1]
    omega
  rw [hμ1] at hz
  have hcardμ := TauCeti.card_partition_parts_mul_zPart_fin m μ
  have hcardν := TauCeti.card_partition_parts_mul_zPart_fin (m - k) ν
  rw [Nat.card_eq_fintype_card] at hcardμ hcardν
  have hzμ_pos : 0 < TauCeti.zPart μ := TauCeti.zPart_pos μ
  have hzν_pos : 0 < TauCeti.zPart ν := TauCeti.zPart_pos ν
  have hch_f : Nat.choose f k * Nat.factorial k * Nat.factorial (f - k) = Nat.factorial f := by
    rw [Nat.choose_mul_factorial_mul_factorial hkf]
  have hch_m : Nat.choose m k * Nat.factorial k * Nat.factorial (m - k) = Nat.factorial m := by
    rw [Nat.choose_mul_factorial_mul_factorial (hkf.trans hfm)]
  set cμ := Fintype.card {σ : Equiv.Perm (Fin m) // σ.partition.parts = μ.parts}
  set cν := Fintype.card {σ : Equiv.Perm (Fin (m - k)) // σ.partition.parts = ν.parts}
  have hkpos : 0 < Nat.factorial k * Nat.factorial (f - k) :=
    mul_pos (Nat.factorial_pos k) (Nat.factorial_pos (f - k))
  have hmpos : 0 < Nat.factorial (m - k) := Nat.factorial_pos (m - k)
  have hbig : (Nat.choose f k * cμ) * (TauCeti.zPart μ * (TauCeti.zPart ν *
      (Nat.factorial k * Nat.factorial (f - k) * Nat.factorial (m - k)))) =
      (Nat.choose m k * cν) * (TauCeti.zPart μ * (TauCeti.zPart ν *
      (Nat.factorial k * Nat.factorial (f - k) * Nat.factorial (m - k)))) := by
    have h1 : (Nat.choose f k * cμ) * (TauCeti.zPart μ * (TauCeti.zPart ν *
        (Nat.factorial k * Nat.factorial (f - k) * Nat.factorial (m - k)))) =
        Nat.factorial m * Nat.factorial f * TauCeti.zPart ν * Nat.factorial (m - k) := by
      calc (Nat.choose f k * cμ) * (TauCeti.zPart μ * (TauCeti.zPart ν *
            (Nat.factorial k * Nat.factorial (f - k) * Nat.factorial (m - k))))
          = (cμ * TauCeti.zPart μ) * (Nat.choose f k * Nat.factorial k * Nat.factorial (f - k)) *
              TauCeti.zPart ν * Nat.factorial (m - k) := by ring
        _ = Nat.factorial m * Nat.factorial f * TauCeti.zPart ν * Nat.factorial (m - k) := by
            rw [hcardμ, hch_f]
    have h2 : (Nat.choose m k * cν) * (TauCeti.zPart μ * (TauCeti.zPart ν *
        (Nat.factorial k * Nat.factorial (f - k) * Nat.factorial (m - k)))) =
        Nat.factorial m * Nat.factorial f * TauCeti.zPart ν * Nat.factorial (m - k) := by
      calc (Nat.choose m k * cν) * (TauCeti.zPart μ * (TauCeti.zPart ν *
            (Nat.factorial k * Nat.factorial (f - k) * Nat.factorial (m - k))))
          = (Nat.choose m k * Nat.factorial k * Nat.factorial (m - k)) *
              ((cν * TauCeti.zPart ν) * TauCeti.zPart μ * Nat.factorial (f - k)) := by ring
        _ = Nat.factorial m * (Nat.factorial (m - k) * (TauCeti.zPart μ *
              Nat.factorial (f - k))) := by rw [hch_m, hcardν]; ring
        _ = Nat.factorial m * (Nat.factorial (m - k) * (TauCeti.zPart ν *
              Nat.factorial f)) := by rw [hz]
        _ = Nat.factorial m * Nat.factorial f * TauCeti.zPart ν * Nat.factorial (m - k) := by ring
    exact h1.trans h2.symm
  exact Nat.eq_of_mul_eq_mul_right (mul_pos hzμ_pos (mul_pos hzν_pos (mul_pos hkpos hmpos))) hbig

private lemma count_one_partition_eq_fixedPointWeight {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    σ.partition.parts.count 1 = fixedPointWeight n σ := by
  classical
  have h1 : (1 : ℕ) ∉ σ.cycleType := fun h ↦ by
    simpa using Equiv.Perm.two_le_of_mem_cycleType h
  rw [Equiv.Perm.parts_partition, Multiset.count_add, Multiset.count_eq_zero_of_notMem h1,
    Multiset.count_replicate_self, zero_add, fixedPointWeight_def]
  have hcomp : Finset.univ.filter (fun x : Fin n ↦ σ x = x) = σ.supportᶜ := by
    ext x; simp [Equiv.Perm.mem_support]
  rw [hcomp, Finset.card_compl, Fintype.card_fin]

private lemma partition_split_replicate_one {m k : ℕ} (hk : k ≤ m)
    {μ : m.Partition} (hcount : k ≤ μ.parts.count 1) :
    ∃ ν : (m - k).Partition, μ.parts = ν.parts + Multiset.replicate k 1 := by
  classical
  let q : Multiset ℕ := μ.parts - Multiset.replicate k 1
  have hle : Multiset.replicate k 1 ≤ μ.parts := by
    rw [Multiset.le_iff_count]
    intro a
    rw [Multiset.count_replicate]
    split_ifs with ha
    · subst ha; exact hcount
    · exact Nat.zero_le _
  have hadd : μ.parts = q + Multiset.replicate k 1 := (tsub_add_cancel_of_le hle).symm
  have hq_pos : ∀ {i}, i ∈ q → 0 < i := fun hi ↦
    μ.parts_pos (Multiset.mem_of_le (Multiset.sub_le_self μ.parts (Multiset.replicate k 1)) hi)
  have hq_sum : q.sum = m - k := by
    have hsum := congrArg Multiset.sum hadd
    rw [μ.parts_sum, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one] at hsum
    omega
  exact ⟨⟨q, hq_pos, hq_sum⟩, hadd⟩

/-- Binomial weight reduction (class-function form): for every class function `χ` on
`S_m` (with values in an `AddCommMonoid` `M`) and `k ≤ f ≤ m`,
`Nat.choose f k • ∑_{F(σ)=f} χ(σ) = Nat.choose m k • ∑_{F(σ)=f-k} χ(permEmbedLeft _ σ)`. -/
theorem sum_fixedPointWeight_eq_classFunction {m k f : ℕ} (hkf : k ≤ f) (hfm : f ≤ m)
    {M : Type*} [AddCommMonoid M] (χ : Equiv.Perm (Fin m) → M)
    (hconj : ∀ σ τ : Equiv.Perm (Fin m), χ (τ * σ * τ⁻¹) = χ σ) :
    Nat.choose f k •
        ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin m) ↦ fixedPointWeight m σ = f), χ σ =
      Nat.choose m k •
        ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (m - k)) ↦
            fixedPointWeight (m - k) σ = f - k),
          χ (permEmbedLeft (Nat.sub_le m k) σ) := by
  classical
  have hval : ∀ {n : ℕ} (ν : n.Partition) (g : Equiv.Perm (Fin n) → M) (c : M),
      (∀ σ : Equiv.Perm (Fin n), σ.partition.parts = ν.parts → g σ = c) →
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ σ.partition.parts = ν.parts), g σ =
        Fintype.card {σ : Equiv.Perm (Fin n) // σ.partition.parts = ν.parts} • c := by
    intro n ν g c hc
    rw [Finset.sum_congr rfl fun σ hσ ↦ hc σ (Finset.mem_filter.mp hσ).2, Finset.sum_const,
      Fintype.card_subtype]
  have hrep : ∀ μ : m.Partition, ∃ cμ : M,
      ∀ σ : Equiv.Perm (Fin m), σ.partition.parts = μ.parts → χ σ = cμ := by
    intro μ
    obtain ⟨σ₀, hσ₀⟩ := TauCeti.exists_perm_partition_eq (α := Fin m)
      (Equiv.cast (congrArg Nat.Partition (Fintype.card_fin m).symm) μ)
    have hσ₀_parts : σ₀.partition.parts = μ.parts := by
      rw [hσ₀, TauCeti.parts_equivCast (Fintype.card_fin m).symm]
    refine ⟨χ σ₀, fun σ hσ ↦ ?_⟩
    have hpart_eq : σ₀.partition = σ.partition := Nat.Partition.ext (hσ₀_parts.trans hσ.symm)
    obtain ⟨τ, hτ⟩ := isConj_iff.mp (Equiv.Perm.partition_eq_of_isConj.mpr hpart_eq)
    rw [← hτ]
    exact hconj σ₀ τ
  choose rep hrep_spec using hrep
  have hlhs_fiber :
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin m) ↦ fixedPointWeight m σ = f), χ σ =
      ∑ μ ∈ Finset.univ.filter (fun μ : m.Partition ↦ μ.parts.count 1 = f),
        Fintype.card {σ : Equiv.Perm (Fin m) // σ.partition.parts = μ.parts} • rep μ := by
    have hm_map : ∀ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin m) ↦ fixedPointWeight m σ = f),
        Equiv.cast (congrArg Nat.Partition (Fintype.card_fin m)) σ.partition ∈
          Finset.univ.filter (fun μ : m.Partition ↦ μ.parts.count 1 = f) := by
      intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      rw [TauCeti.parts_equivCast (Fintype.card_fin m), count_one_partition_eq_fixedPointWeight, hσ]
    rw [← Finset.sum_fiberwise_of_maps_to hm_map]
    refine Finset.sum_congr rfl fun μ hμ ↦ ?_
    have hfilt : (Finset.univ.filter (fun σ : Equiv.Perm (Fin m) ↦
          fixedPointWeight m σ = f)).filter
        (fun σ : Equiv.Perm (Fin m) ↦
          Equiv.cast (congrArg Nat.Partition (Fintype.card_fin m)) σ.partition = μ) =
        Finset.univ.filter (fun σ : Equiv.Perm (Fin m) ↦ σ.partition.parts = μ.parts) := by
      ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.Partition.ext_iff]
      rw [TauCeti.parts_equivCast (Fintype.card_fin m)]
      refine ⟨And.right, fun h ↦ ⟨?_, h⟩⟩
      rw [← count_one_partition_eq_fixedPointWeight, h]
      exact (Finset.mem_filter.mp hμ).2
    rw [hfilt]
    exact hval μ χ (rep μ) (hrep_spec μ)
  have hrep_embed : ∀ (μ : m.Partition) (ν : (m - k).Partition),
      μ.parts = ν.parts + Multiset.replicate k 1 →
      ∀ σ : Equiv.Perm (Fin (m - k)), σ.partition.parts = ν.parts →
      χ (permEmbedLeft (Nat.sub_le m k) σ) = rep μ := by
    intro μ ν hμν σ hσ
    apply hrep_spec μ
    rw [partition_parts_permEmbedLeft, hσ, show m - (m - k) = k by omega, hμν]
  have hrhs_fiber :
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (m - k)) ↦
          fixedPointWeight (m - k) σ = f - k), χ (permEmbedLeft (Nat.sub_le m k) σ) =
      ∑ ν ∈ Finset.univ.filter (fun ν : (m - k).Partition ↦ ν.parts.count 1 = f - k),
        ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (m - k)) ↦
            σ.partition.parts = ν.parts),
          χ (permEmbedLeft (Nat.sub_le m k) σ) := by
    have hm_map : ∀ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (m - k)) ↦
          fixedPointWeight (m - k) σ = f - k),
        Equiv.cast (congrArg Nat.Partition (Fintype.card_fin (m - k))) σ.partition ∈
          Finset.univ.filter (fun ν : (m - k).Partition ↦ ν.parts.count 1 = f - k) := by
      intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      rw [TauCeti.parts_equivCast (Fintype.card_fin (m - k)),
        count_one_partition_eq_fixedPointWeight, hσ]
    rw [← Finset.sum_fiberwise_of_maps_to hm_map]
    refine Finset.sum_congr rfl fun ν hν ↦ ?_
    have hfilt : (Finset.univ.filter (fun σ : Equiv.Perm (Fin (m - k)) ↦
          fixedPointWeight (m - k) σ = f - k)).filter
        (fun σ : Equiv.Perm (Fin (m - k)) ↦
          Equiv.cast (congrArg Nat.Partition (Fintype.card_fin (m - k))) σ.partition = ν) =
        Finset.univ.filter (fun σ : Equiv.Perm (Fin (m - k)) ↦
          σ.partition.parts = ν.parts) := by
      ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.Partition.ext_iff]
      rw [TauCeti.parts_equivCast (Fintype.card_fin (m - k))]
      refine ⟨And.right, fun h ↦ ⟨?_, h⟩⟩
      rw [← count_one_partition_eq_fixedPointWeight, h]
      exact (Finset.mem_filter.mp hν).2
    rw [hfilt]
  let addK (ν : (m - k).Partition) : m.Partition :=
    { parts := ν.parts + Multiset.replicate k 1
      parts_pos := fun hi ↦ by
        rcases Multiset.mem_add.mp hi with hi | hi
        · exact ν.parts_pos hi
        · rw [Multiset.eq_of_mem_replicate hi]; exact Nat.one_pos
      parts_sum := by
        rw [Multiset.sum_add, ν.parts_sum, Multiset.sum_replicate, smul_eq_mul, mul_one]
        omega }
  have haddK_parts : ∀ ν : (m - k).Partition,
      (addK ν).parts = ν.parts + Multiset.replicate k 1 := fun _ ↦ rfl
  have haddK_bij :
      ∑ μ ∈ Finset.univ.filter (fun μ : m.Partition ↦ μ.parts.count 1 = f),
        (Nat.choose f k * Fintype.card {σ : Equiv.Perm (Fin m) // σ.partition.parts = μ.parts}) •
          rep μ =
      ∑ ν ∈ Finset.univ.filter (fun ν : (m - k).Partition ↦ ν.parts.count 1 = f - k),
        (Nat.choose f k *
          Fintype.card {σ : Equiv.Perm (Fin m) // σ.partition.parts = (addK ν).parts}) •
          rep (addK ν) := by
    refine (Finset.sum_bij (fun ν _ ↦ addK ν) (fun ν hν ↦ ?_) (fun ν₁ _ ν₂ _ h ↦ ?_)
      (fun μ hμ ↦ ?_) (fun _ _ ↦ rfl)).symm
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hν ⊢
      rw [haddK_parts, Multiset.count_add, Multiset.count_replicate_self, hν]
      omega
    · apply Nat.Partition.ext
      have hp := congrArg Nat.Partition.parts h
      rw [haddK_parts, haddK_parts] at hp
      exact add_right_cancel hp
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hμ
      obtain ⟨ν, hν⟩ := partition_split_replicate_one (hkf.trans hfm) (hμ ▸ hkf)
      refine ⟨ν, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        Nat.Partition.ext ((haddK_parts ν).trans hν.symm)⟩
      have hc := congrArg (Multiset.count 1) hν
      rw [hμ, Multiset.count_add, Multiset.count_replicate_self] at hc
      omega
  have hnsmul_sum : ∀ {ι : Type} (s : Finset ι) (c : ℕ) (g : ι → M),
      c • ∑ x ∈ s, g x = ∑ x ∈ s, c • g x := by
    intro ι s c g
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, nsmul_add, ih]
  have hsmul_lhs :
      Nat.choose f k • ∑ μ ∈ Finset.univ.filter (fun μ : m.Partition ↦ μ.parts.count 1 = f),
          Fintype.card {σ : Equiv.Perm (Fin m) // σ.partition.parts = μ.parts} • rep μ =
        ∑ ν ∈ Finset.univ.filter (fun ν : (m - k).Partition ↦ ν.parts.count 1 = f - k),
          (Nat.choose f k *
            Fintype.card {σ : Equiv.Perm (Fin m) // σ.partition.parts = (addK ν).parts}) •
            rep (addK ν) := by
    rw [hnsmul_sum]
    simp_rw [smul_smul]
    exact haddK_bij
  have hsmul_rhs :
      Nat.choose m k • ∑ ν ∈ Finset.univ.filter (fun ν : (m - k).Partition ↦
          ν.parts.count 1 = f - k),
          ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (m - k)) ↦
            σ.partition.parts = ν.parts), χ (permEmbedLeft (Nat.sub_le m k) σ) =
        ∑ ν ∈ Finset.univ.filter (fun ν : (m - k).Partition ↦ ν.parts.count 1 = f - k),
          Nat.choose m k • ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (m - k)) ↦
            σ.partition.parts = ν.parts), χ (permEmbedLeft (Nat.sub_le m k) σ) :=
    hnsmul_sum _ _ _
  rw [hlhs_fiber, hrhs_fiber, hsmul_lhs, hsmul_rhs]
  refine Finset.sum_congr rfl fun ν hν ↦ ?_
  have hν_count : ν.parts.count 1 = f - k := (Finset.mem_filter.mp hν).2
  have hsum_ν : ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (m - k)) ↦
        σ.partition.parts = ν.parts), χ (permEmbedLeft (Nat.sub_le m k) σ) =
      Fintype.card {σ : Equiv.Perm (Fin (m - k)) // σ.partition.parts = ν.parts} •
        rep (addK ν) := by
    rw [Finset.sum_congr rfl fun σ hσ ↦ hrep_embed (addK ν) ν (haddK_parts ν) σ
        (Finset.mem_filter.mp hσ).2, Finset.sum_const, Fintype.card_subtype]
  rw [hsum_ν, smul_smul,
    card_fiber_partition_mul_choose hkf hfm ν hν_count (addK ν) (haddK_parts ν)]

/-- Binomial weight reduction (multiplicative character form over `ℂ`): for any `ρ` of `S_m`
over `ℂ` and `k ≤ f ≤ m`, `(Nat.choose f k : ℂ) * ∑_{F(σ)=f} χ(σ) =
(Nat.choose m k : ℂ) * ∑_{F(σ)=f-k} χ(permEmbedLeft _ σ)`. -/
theorem sum_character_fixedPointWeight_eq {m : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (Equiv.Perm (Fin m)) V) {k f : ℕ} (hkf : k ≤ f) (hfm : f ≤ m) :
    (Nat.choose f k : ℂ) *
        ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin m) ↦ fixedPointWeight m σ = f),
          ρ.character σ =
      (Nat.choose m k : ℂ) *
        ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (m - k)) ↦
            fixedPointWeight (m - k) σ = f - k),
          ρ.character (permEmbedLeft (Nat.sub_le m k) σ) := by
  simpa only [nsmul_eq_mul] using sum_fixedPointWeight_eq_classFunction hkf hfm ρ.character
    (fun σ τ ↦ ρ.char_conj σ τ)

/-- Binomial weight reduction (division form over `ℂ`): since `k ≤ f` guarantees `0 < f.choose k`,
division by zero occurs. -/
theorem sum_character_fixedPointWeight_eq_div {m : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (Equiv.Perm (Fin m)) V) {k f : ℕ} (hkf : k ≤ f) (hfm : f ≤ m) :
    ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin m) ↦ fixedPointWeight m σ = f),
        ρ.character σ =
      ((Nat.choose m k : ℂ) / (Nat.choose f k : ℂ)) *
        ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (m - k)) ↦
            fixedPointWeight (m - k) σ = f - k),
          ρ.character (permEmbedLeft (Nat.sub_le m k) σ) := by
  have hpos : (Nat.choose f k : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos hkf).ne'
  rw [eq_comm, div_mul_eq_mul_div, div_eq_iff hpos, eq_comm, mul_comm]
  exact sum_character_fixedPointWeight_eq ρ hkf hfm

end LemmaChangeTheBinomial

/-! ### 4. Subgroup Character Sum and `Crop(μ, k)` -/

section LemmaSumCharactersCrop

private lemma sum_spechtChar_eq_ite_indiscrete (n : ℕ) (τ : n.Partition) :
    ∑ σ : Equiv.Perm (Fin n), TauCeti.spechtChar τ σ =
      if τ = Nat.Partition.indiscrete n then (Nat.factorial n : ℤ) else 0 := by
  have hrow := TauCeti.symmetricCharacterTable_row_orthogonality τ (Nat.Partition.indiscrete n)
  have hclass :
      ∑ ν : n.Partition, ((Nat.factorial n / TauCeti.zPart ν : ℕ) : ℤ) *
          TauCeti.symmetricCharacterTable n τ ν *
          TauCeti.symmetricCharacterTable n (Nat.Partition.indiscrete n) ν =
        ∑ σ : Equiv.Perm (Fin n), TauCeti.spechtChar τ σ := by
    symm
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun σ : Equiv.Perm (Fin n) ↦
        (Equiv.cast (congrArg Nat.Partition (Fintype.card_fin n)) σ.partition))
      (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [TauCeti.symmetricCharacterTable_indiscrete, mul_one,
      TauCeti.symmetricCharacterTable_apply]
    have hfilt : Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦
          Equiv.cast (congrArg Nat.Partition (Fintype.card_fin n)) σ.partition = ν) =
        Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ σ.partition.parts = ν.parts) := by
      ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.Partition.ext_iff]
      rw [TauCeti.parts_equivCast (Fintype.card_fin n)]
    rw [hfilt]
    have hcon : ∀ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦
          σ.partition.parts = ν.parts),
        TauCeti.spechtChar τ σ = TauCeti.spechtCharValue τ ν := fun σ hσ ↦ by
      rw [TauCeti.spechtChar_eq_value]
      congr 1
      apply Nat.Partition.ext
      rw [TauCeti.parts_partitionEquivConjClasses_symm_mk]
      exact (Finset.mem_filter.mp hσ).2
    rw [Finset.sum_congr rfl hcon, Finset.sum_const, nsmul_eq_mul]
    have hcard := TauCeti.card_partition_parts_div_zPart_fin n ν
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hcard
    rw [hcard, mul_comm]
  rw [← hclass, hrow]

private lemma rimHookHeight_eq_zero_of_card_succ {D E : YoungDiagram}
    (h : D.IsRimHook E) (hc : E.card + 1 = D.card) : D.rimHookHeight E = 0 := by
  have hlt := h.card_add_rimHookHeight_lt
  omega

/-- For `μ : m.Partition` and `k ≤ m`, summing `TauCeti.spechtChar μ` over the
embedded subgroup `S_{m - k} ≤ S_m` equals `(m - k)! * Crop(μ, k)`. -/
theorem sum_permEmbedLeft_spechtChar :
    ∀ (k m : ℕ), k ≤ m → ∀ (μ : m.Partition),
      ∑ σ : Equiv.Perm (Fin (m - k)),
          TauCeti.spechtChar μ (permEmbedLeft (Nat.sub_le m k) σ) =
        (Nat.factorial (m - k) : ℤ) * (crop μ k : ℤ) := by
  intro k
  induction k with
  | zero =>
    intro m _ μ
    have hfun : ∀ σ : Equiv.Perm (Fin (m - 0)),
        TauCeti.spechtChar μ (permEmbedLeft (Nat.sub_le m 0) σ) = TauCeti.spechtChar μ σ := by
      intro σ
      apply TauCeti.spechtChar_eq_of_partition_eq
      apply Nat.Partition.ext
      rw [partition_parts_permEmbedLeft, show m - (m - 0) = 0 by omega,
        Multiset.replicate_zero, add_zero]
    simp only [Nat.sub_zero] at hfun ⊢
    rw [Finset.sum_congr rfl fun σ _ ↦ hfun σ, sum_spechtChar_eq_ite_indiscrete m μ, crop_zero]
    split_ifs <;> simp
  | succ k ih =>
    intro m hkm μ
    have hm1 : 1 ≤ m := by omega
    have hk_le : k ≤ m - 1 := by omega
    have hsub : m - (k + 1) = (m - 1) - k := by omega
    let eCast : Fin (m - (k + 1)) ≃ Fin ((m - 1) - k) := finCongr hsub
    have hperm_eq : ∀ σ : Equiv.Perm (Fin (m - (k + 1))),
        permEmbedLeft (Nat.sub_le m (k + 1)) σ =
          permEmbedLeft (Nat.sub_le m 1)
            (permEmbedLeft (Nat.sub_le (m - 1) k) (eCast.permCongr σ)) := by
      intro σ
      ext i
      by_cases hi : i.1 < m - (k + 1)
      · have hi1 : i.1 < m - 1 := by omega
        have hi2 : (⟨i.1, hi1⟩ : Fin (m - 1)).1 < (m - 1) - k := by dsimp; omega
        rw [permEmbedLeft_apply_lt _ _ i hi, permEmbedLeft_apply_lt _ _ i hi1,
          permEmbedLeft_apply_lt _ _ ⟨i.1, hi1⟩ hi2]
        have harg : (⟨(⟨i.1, hi1⟩ : Fin (m - 1)).1, hi2⟩ : Fin ((m - 1) - k)) =
            eCast ⟨i.1, hi⟩ := Fin.ext rfl
        rw [harg]
        simp only [Equiv.permCongr_apply]
        rfl
      · have hle : m - (k + 1) ≤ i.1 := not_lt.mp hi
        rw [permEmbedLeft_apply_le _ _ i hle]
        by_cases hi1 : i.1 < m - 1
        · have hle2 : (m - 1) - k ≤ (⟨i.1, hi1⟩ : Fin (m - 1)).1 := by dsimp; omega
          rw [permEmbedLeft_apply_lt _ _ i hi1, permEmbedLeft_apply_le _ _ ⟨i.1, hi1⟩ hle2]
          rfl
        · rw [permEmbedLeft_apply_le _ _ i (not_lt.mp hi1)]
    let S1 : Finset (Fin m) := {⟨m - 1, by omega⟩}
    let eComp : {x : Fin m // x ∉ S1} ≃ Fin (m - 1) :=
      { toFun x := ⟨x.1.1, by
          have hx : x.1.1 ≠ m - 1 := fun heq ↦ x.2 (Finset.mem_singleton.mpr (Fin.ext heq))
          omega⟩
        invFun y := ⟨⟨y.1, by omega⟩, fun hy ↦ by
          have := congrArg Fin.val (Finset.mem_singleton.mp hy)
          dsimp at this
          omega⟩
        left_inv x := Subtype.ext (Fin.ext rfl)
        right_inv y := Fin.ext rfl }
    let _ : DecidablePred (fun τ : (m - 1).Partition ↦
        (YoungDiagram.ofPartition μ).IsRimHook (YoungDiagram.ofPartition τ)) :=
      Classical.decPred _
    have hMN : ∀ π : Equiv.Perm (Fin (m - 1)),
        TauCeti.spechtChar μ (permEmbedLeft (Nat.sub_le m 1) π) =
          ∑ τ ∈ Finset.univ.filter (fun τ : (m - 1).Partition ↦
              (YoungDiagram.ofPartition μ).IsRimHook (YoungDiagram.ofPartition τ)),
            TauCeti.spechtChar τ π := by
      intro π
      have hres := spechtChar_disjoint_cycle_mul (m := m) (d := 1) Nat.one_pos S1
        (Finset.card_singleton _) 1 (permEmbedLeft (Nat.sub_le m 1) π)
        (by simp) (fun x hx y hy ↦ ⟨0, by
          rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy]; rfl⟩)
        (fun x hx ↦ permEmbedLeft_apply_le _ _ x (by
          rw [Finset.mem_singleton.mp hx]))
        eComp π (fun x ↦ by
          have hlt : x.1.1 < m - 1 := by
            have hne : x.1.1 ≠ m - 1 := fun heq ↦ x.2 (Finset.mem_singleton.mpr (Fin.ext heq))
            omega
          apply Fin.ext
          change (π ⟨x.1.1, hlt⟩).1 = (permEmbedLeft (Nat.sub_le m 1) π x.1).1
          rw [permEmbedLeft_apply_lt _ _ x.1 hlt]; rfl) μ
      rw [one_mul] at hres
      rw [hres.2]
      refine Finset.sum_congr rfl fun τ hτ ↦ ?_
      have hrim : (YoungDiagram.ofPartition μ).IsRimHook (YoungDiagram.ofPartition τ) :=
        (Finset.mem_filter.mp hτ).2
      have hcard : (YoungDiagram.ofPartition τ).card + 1 = (YoungDiagram.ofPartition μ).card := by
        rw [YoungDiagram.card_ofPartition, YoungDiagram.card_ofPartition]; omega
      rw [rimHookHeight_eq_zero_of_card_succ hrim hcard, pow_zero, one_mul]
    classical
    calc ∑ σ : Equiv.Perm (Fin (m - (k + 1))),
            TauCeti.spechtChar μ (permEmbedLeft (Nat.sub_le m (k + 1)) σ)
        = ∑ σ : Equiv.Perm (Fin (m - (k + 1))),
            TauCeti.spechtChar μ (permEmbedLeft (Nat.sub_le m 1)
              (permEmbedLeft (Nat.sub_le (m - 1) k) (eCast.permCongr σ))) :=
          Finset.sum_congr rfl fun σ _ ↦ by rw [hperm_eq]
      _ = ∑ π : Equiv.Perm (Fin ((m - 1) - k)),
            TauCeti.spechtChar μ (permEmbedLeft (Nat.sub_le m 1)
              (permEmbedLeft (Nat.sub_le (m - 1) k) π)) :=
          Fintype.sum_equiv eCast.permCongr _ _ fun _ ↦ rfl
      _ = ∑ π : Equiv.Perm (Fin ((m - 1) - k)),
            ∑ τ ∈ Finset.univ.filter (fun τ : (m - 1).Partition ↦
                (YoungDiagram.ofPartition μ).IsRimHook (YoungDiagram.ofPartition τ)),
              TauCeti.spechtChar τ (permEmbedLeft (Nat.sub_le (m - 1) k) π) :=
          Finset.sum_congr rfl fun π _ ↦ hMN _
      _ = ∑ τ ∈ Finset.univ.filter (fun τ : (m - 1).Partition ↦
              (YoungDiagram.ofPartition μ).IsRimHook (YoungDiagram.ofPartition τ)),
            ∑ π : Equiv.Perm (Fin ((m - 1) - k)),
              TauCeti.spechtChar τ (permEmbedLeft (Nat.sub_le (m - 1) k) π) :=
          Finset.sum_comm
      _ = ∑ τ ∈ Finset.univ.filter (fun τ : (m - 1).Partition ↦
              (YoungDiagram.ofPartition μ).IsRimHook (YoungDiagram.ofPartition τ)),
            (Nat.factorial ((m - 1) - k) : ℤ) * (crop τ k : ℤ) :=
          Finset.sum_congr rfl fun τ _ ↦ ih (m - 1) hk_le τ
      _ = (Nat.factorial ((m - 1) - k) : ℤ) * ∑ τ ∈ Finset.univ.filter (fun τ : (m - 1).Partition ↦
              (YoungDiagram.ofPartition μ).IsRimHook (YoungDiagram.ofPartition τ)),
            (crop τ k : ℤ) := (Finset.mul_sum ..).symm
      _ = (Nat.factorial (m - (k + 1)) : ℤ) * (crop μ (k + 1) : ℤ) := by
          rw [← hsub, crop_succ_eq_sum_rimHook hkm μ, Nat.cast_sum]

/-- Complex character cast of `sum_permEmbedLeft_spechtChar` for
`(TauCeti.spechtModuleℂ μ).character`. -/
theorem sum_permEmbedLeft_character_spechtModuleℂ {m k : ℕ} (hk : k ≤ m) (μ : m.Partition) :
    ∑ σ : Equiv.Perm (Fin (m - k)),
        (TauCeti.spechtModuleℂ μ).character (permEmbedLeft (Nat.sub_le m k) σ) =
      ((Nat.factorial (m - k) * crop μ k : ℕ) : ℂ) := by
  have h := congrArg (Int.cast (R := ℂ)) (sum_permEmbedLeft_spechtChar k m hk μ)
  push_cast at h
  simpa [TauCeti.character_spechtModuleℂ_intCast] using h

end LemmaSumCharactersCrop

/-! ### 5. Eigenvalues, Multiplicities, Integrality, and Bounds -/

section TheoremEigenvalues

/-- The closed-form complex eigenvalue
$\lambda_\mu = \frac{\binom{m}{k}(m-k)!\,\mathrm{Crop}(\mu, k)}{\chi^\mu(\mathrm{id})}$
of the `k`-th binomial Cayley graph on `S_m` associated with `μ : m.Partition`. -/
noncomputable def symBinomialEigenvalue (m k : ℕ) (μ : m.Partition) : ℂ :=
  ((Nat.choose m k * Nat.factorial (m - k) * crop μ k : ℕ) : ℂ) /
    ((TauCeti.spechtChar μ 1 : ℤ) : ℂ)

/-- Real-valued version of `symBinomialEigenvalue`. -/
noncomputable def symBinomialEigenvalueReal (m k : ℕ) (μ : m.Partition) : ℝ :=
  ((Nat.choose m k * Nat.factorial (m - k) * crop μ k : ℕ) : ℝ) /
    ((TauCeti.spechtChar μ 1 : ℤ) : ℝ)

theorem symBinomialEigenvalue_def (m k : ℕ) (μ : m.Partition) :
    symBinomialEigenvalue m k μ =
      ((Nat.choose m k * Nat.factorial (m - k) * crop μ k : ℕ) : ℂ) /
        ((TauCeti.spechtChar μ 1 : ℤ) : ℂ) :=
  (rfl)

theorem symBinomialEigenvalueReal_def (m k : ℕ) (μ : m.Partition) :
    symBinomialEigenvalueReal m k μ =
      ((Nat.choose m k * Nat.factorial (m - k) * crop μ k : ℕ) : ℝ) /
        ((TauCeti.spechtChar μ 1 : ℤ) : ℝ) :=
  (rfl)

@[simp]
theorem ofReal_symBinomialEigenvalueReal (m k : ℕ) (μ : m.Partition) :
    (symBinomialEigenvalueReal m k μ : ℂ) = symBinomialEigenvalue m k μ := by
  rw [symBinomialEigenvalueReal_def, symBinomialEigenvalue_def]
  push_cast
  rfl

@[simp]
theorem re_symBinomialEigenvalue (m k : ℕ) (μ : m.Partition) :
    (symBinomialEigenvalue m k μ).re = symBinomialEigenvalueReal m k μ := by
  rw [← ofReal_symBinomialEigenvalueReal, Complex.ofReal_re]

/-- Alternative `Crop` ratio formula $\frac{\mathrm{Crop}(\mu, k)/k!}{\mathrm{Crop}(\mu, m)/m!}$
when `k ≤ m`. -/
theorem symBinomialEigenvalue_eq_crop_div_factorial {m k : ℕ} (hk : k ≤ m) (μ : m.Partition) :
    symBinomialEigenvalue m k μ =
      ((crop μ k : ℂ) / (Nat.factorial k : ℂ)) / ((crop μ m : ℂ) / (Nat.factorial m : ℂ)) := by
  rw [symBinomialEigenvalue_def, ← crop_self_eq_spechtChar_one μ]
  have hk0 : (Nat.factorial k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hm0 : (Nat.factorial m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hcm0 : (crop μ m : ℂ) ≠ 0 := by
    have hpos : (0 : ℤ) < (crop μ m : ℤ) := by
      rw [crop_self_eq_spechtChar_one]
      exact TauCeti.spechtChar_one_pos μ
    exact Nat.cast_ne_zero.mpr (by omega)
  have hch : (Nat.choose m k * Nat.factorial (m - k) : ℂ) * (Nat.factorial k : ℂ) =
      (Nat.factorial m : ℂ) := by
    have h1 := Nat.choose_mul_factorial_mul_factorial hk
    rw [mul_assoc, mul_comm (Nat.factorial k), ← mul_assoc] at h1
    exact_mod_cast h1
  rw [eq_div_iff (div_ne_zero hcm0 hm0)]
  push_cast
  have hcm' : ((crop μ m : ℕ) : ℂ) ≠ 0 := hcm0
  field_simp [hk0, hm0, hcm']
  calc (Nat.choose m k : ℂ) * (Nat.factorial (m - k) : ℂ) * (crop μ k : ℂ) *
        (Nat.factorial k : ℂ)
      = ((Nat.choose m k * Nat.factorial (m - k) : ℂ) * (Nat.factorial k : ℂ)) *
          (crop μ k : ℂ) := by ring
    _ = (Nat.factorial m : ℂ) * (crop μ k : ℂ) := by rw [hch]
    _ = (crop μ k : ℂ) * (Nat.factorial m : ℂ) := by ring

private lemma cayleyEigenvalue_fixedPointWeight_binomial_gt {m k : ℕ} (hmk : m < k)
    (μ : m.Partition) :
    cayleyEigenvalue (fun σ ↦ (binomialWeight (fixedPointWeight m) k σ : ℂ))
        (TauCeti.spechtModuleℂ μ).ρ = 0 := by
  rw [cayleyEigenvalue_def]
  have hsum : ∑ σ : Equiv.Perm (Fin m),
      (binomialWeight (fixedPointWeight m) k σ : ℂ) *
        (TauCeti.spechtModuleℂ μ).character σ = 0 := by
    refine Finset.sum_eq_zero fun σ _ ↦ ?_
    have hlt : fixedPointWeight m σ < k := (fixedPointWeight_le m σ).trans_lt hmk
    rw [binomialWeight_eq_zero_of_lt hlt]
    simp
  change (∑ σ : Equiv.Perm (Fin m),
      (binomialWeight (fixedPointWeight m) k σ : ℂ) *
        (TauCeti.spechtModuleℂ μ).character σ) / _ = 0
  rw [hsum, zero_div]

/-- Eigenvalue formula: the Cayley eigenvalue of
`binomialWeight (fixedPointWeight m) k` at `(TauCeti.spechtModuleℂ μ).ρ` equals
`symBinomialEigenvalue m k μ` for all `m, k : ℕ` (including `k > m`, where both sides are `0`). -/
theorem cayleyEigenvalue_fixedPointWeight_binomial (m k : ℕ) (μ : m.Partition) :
    cayleyEigenvalue (fun σ ↦ (binomialWeight (fixedPointWeight m) k σ : ℂ))
        (TauCeti.spechtModuleℂ μ).ρ =
      symBinomialEigenvalue m k μ := by
  rcases lt_or_ge m k with hmk | hk
  · rw [cayleyEigenvalue_fixedPointWeight_binomial_gt hmk μ, symBinomialEigenvalue_def,
      crop_eq_zero_of_lt μ hmk]
    simp
  · rw [cayleyEigenvalue_def, symBinomialEigenvalue_def]
    have hfin : (Module.finrank ℂ (TauCeti.spechtModuleℂ μ) : ℂ) =
        ((TauCeti.spechtChar μ 1 : ℤ) : ℂ) := by
      rw [TauCeti.finrank_spechtModuleℂ, ← Int.cast_natCast (R := ℂ), ← TauCeti.spechtChar_one μ]
    change (∑ σ : Equiv.Perm (Fin m),
        ((binomialWeight (fixedPointWeight m) k σ : ℕ) : ℂ) *
          (TauCeti.spechtModuleℂ μ).character σ) /
        (Module.finrank ℂ (TauCeti.spechtModuleℂ μ) : ℂ) = _
    rw [hfin]
    congr 1
    have hpartition :
        ∑ σ : Equiv.Perm (Fin m),
            ((binomialWeight (fixedPointWeight m) k σ : ℕ) : ℂ) *
              (TauCeti.spechtModuleℂ μ).character σ =
          ∑ f ∈ Finset.Icc 0 m,
            ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin m) ↦ fixedPointWeight m σ = f),
              (Nat.choose f k : ℂ) * (TauCeti.spechtModuleℂ μ).character σ := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fixedPointWeight m) (t := Finset.Icc 0 m)
          (fun σ _ ↦ Finset.mem_Icc.mpr ⟨Nat.zero_le _, fixedPointWeight_le m σ⟩)]
      refine Finset.sum_congr rfl fun f _ ↦ Finset.sum_congr rfl fun σ hσ ↦ ?_
      rw [binomialWeight_apply, (Finset.mem_filter.mp hσ).2]
    have hsplit : Finset.Icc 0 m = Finset.Ico 0 k ∪ Finset.Icc k m := by
      ext f
      simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ico]
      omega
    have hdisj : Disjoint (Finset.Ico 0 k) (Finset.Icc k m) := by
      rw [Finset.disjoint_left]
      intro f hf1 hf2
      simp only [Finset.mem_Ico, Finset.mem_Icc] at hf1 hf2
      omega
    have hzero_low :
        ∑ f ∈ Finset.Ico 0 k,
            ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin m) ↦ fixedPointWeight m σ = f),
              (Nat.choose f k : ℂ) * (TauCeti.spechtModuleℂ μ).character σ = 0 := by
      refine Finset.sum_eq_zero fun f hf ↦ Finset.sum_eq_zero fun σ _ ↦ ?_
      rw [Nat.choose_eq_zero_of_lt (Finset.mem_Ico.mp hf).2]
      simp
    have hhigh :
        ∑ f ∈ Finset.Icc k m,
            ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin m) ↦ fixedPointWeight m σ = f),
              (Nat.choose f k : ℂ) * (TauCeti.spechtModuleℂ μ).character σ =
          (Nat.choose m k : ℂ) *
            ∑ σ : Equiv.Perm (Fin (m - k)),
              (TauCeti.spechtModuleℂ μ).character (permEmbedLeft (Nat.sub_le m k) σ) := by
      have hterm : ∀ f ∈ Finset.Icc k m,
          ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin m) ↦ fixedPointWeight m σ = f),
              (Nat.choose f k : ℂ) * (TauCeti.spechtModuleℂ μ).character σ =
            (Nat.choose m k : ℂ) *
              ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (m - k)) ↦
                  fixedPointWeight (m - k) σ = f - k),
                (TauCeti.spechtModuleℂ μ).character (permEmbedLeft (Nat.sub_le m k) σ) := by
        intro f hf
        rw [← Finset.mul_sum]
        exact sum_character_fixedPointWeight_eq (TauCeti.spechtModuleℂ μ).ρ
          (Finset.mem_Icc.mp hf).1 (Finset.mem_Icc.mp hf).2
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      congr 1
      have himg : ∀ σ : Equiv.Perm (Fin (m - k)),
          fixedPointWeight (m - k) σ + k ∈ Finset.Icc k m := fun σ ↦
        Finset.mem_Icc.mpr ⟨Nat.le_add_left k _,
          by have := fixedPointWeight_le (m - k) σ; omega⟩
      symm
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun σ ↦ fixedPointWeight (m - k) σ + k)
          (t := Finset.Icc k m) (fun σ _ ↦ himg σ)]
      refine Finset.sum_congr rfl fun f hf ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hkf := (Finset.mem_Icc.mp hf).1
      omega
    rw [hpartition, hsplit, Finset.sum_union hdisj, hzero_low, zero_add, hhigh,
      sum_permEmbedLeft_character_spechtModuleℂ hk μ]
    push_cast
    ring

/-- Complex eigenvalue: `symBinomialEigenvalue m k μ` is an eigenvalue of
`Matrix.toLin' (TauCeti.rightWalkMatrix ...)`. -/
theorem hasEigenvalue_rightWalkMatrix_fixedPointWeight (m k : ℕ) (μ : m.Partition) :
    Module.End.HasEigenvalue
      (Matrix.toLin' (TauCeti.rightWalkMatrix
        (fun σ : Equiv.Perm (Fin m) ↦ (binomialWeight (fixedPointWeight m) k σ : ℂ))))
      (symBinomialEigenvalue m k μ) := by
  have hirr : Representation.IsIrreducible (TauCeti.spechtModuleℂ μ).ρ :=
    spechtModuleℂ_isIrreducible μ
  rw [← cayleyEigenvalue_fixedPointWeight_binomial m k μ]
  exact hasEigenvalue_rightWalkMatrix_of_isNormalWeight
    (binomialWeight (fixedPointWeight m) k) (TauCeti.spechtModuleℂ μ).ρ

/-- Real eigenvalue: `symBinomialEigenvalueReal m k μ` is an eigenvalue of
`Matrix.toLin' (realRightWalkMatrix ...)`. -/
theorem hasEigenvalue_realRightWalkMatrix_fixedPointWeight (m k : ℕ) (μ : m.Partition) :
    Module.End.HasEigenvalue
      (Matrix.toLin' (realRightWalkMatrix
        (fun σ : Equiv.Perm (Fin m) ↦ (binomialWeight (fixedPointWeight m) k σ : ℝ))))
      (symBinomialEigenvalueReal m k μ) := by
  have hirr : Representation.IsIrreducible (TauCeti.spechtModuleℂ μ).ρ :=
    spechtModuleℂ_isIrreducible μ
  rw [← re_symBinomialEigenvalue m k μ, ← cayleyEigenvalue_fixedPointWeight_binomial m k μ]
  exact hasEigenvalue_realRightWalkMatrix_of_isNormalWeight
    (binomialWeight (fixedPointWeight m) k) (TauCeti.spechtModuleℂ μ).ρ

/-- Exact real multiplicity: the `ν`-eigenspace dimension of the real
adjacency matrix equals the sum of `(TauCeti.spechtChar μ 1).natAbs ^ 2` over partitions `μ`
with `symBinomialEigenvalueReal m k μ = ν`. -/
theorem finrank_eigenspace_realRightWalkMatrix_fixedPointWeight (m k : ℕ) (ν : ℝ) :
    Module.finrank ℝ (Module.End.eigenspace
        (Matrix.toLin' (realRightWalkMatrix
          (fun σ : Equiv.Perm (Fin m) ↦ (binomialWeight (fixedPointWeight m) k σ : ℝ)))) ν) =
      ∑ μ ∈ Finset.univ.filter (fun μ : m.Partition ↦ symBinomialEigenvalueReal m k μ = ν),
        (TauCeti.spechtChar μ 1).natAbs ^ 2 := by
  classical
  have hirr : ∀ μ : m.Partition, Representation.IsIrreducible (TauCeti.spechtModuleℂ μ).ρ :=
    fun μ ↦ spechtModuleℂ_isIrreducible μ
  rw [finrank_eigenspace_realRightWalkMatrix_of_isNormalWeight
    (binomialWeight (fixedPointWeight m) k)
    (fun μ : m.Partition ↦ (TauCeti.spechtModuleℂ μ).ρ)
    (pairwise_isEmpty_equiv_spechtModuleℂ m) (card_partition_eq_card_conjClasses m) ν]
  refine Finset.sum_congr (by
    ext μ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      cayleyEigenvalue_fixedPointWeight_binomial, re_symBinomialEigenvalue]) fun μ _ ↦ ?_
  have h1 : Module.finrank ℂ (TauCeti.spechtModuleℂ μ) = (TauCeti.spechtChar μ 1).natAbs := by
    rw [TauCeti.finrank_spechtModuleℂ, ← Int.natAbs_natCast (Module.finrank ℚ _),
      ← TauCeti.spechtChar_one μ]
  rw [h1]

/-- Multiplicity lower bound: the eigenspace of
`symBinomialEigenvalueReal m k μ` has real dimension at least
`(TauCeti.spechtChar μ 1).natAbs ^ 2`. -/
theorem finrank_eigenspace_realRightWalkMatrix_fixedPointWeight_ge (m k : ℕ) (μ : m.Partition) :
    (TauCeti.spechtChar μ 1).natAbs ^ 2 ≤
      Module.finrank ℝ (Module.End.eigenspace
        (Matrix.toLin' (realRightWalkMatrix
          (fun σ : Equiv.Perm (Fin m) ↦ (binomialWeight (fixedPointWeight m) k σ : ℝ))))
        (symBinomialEigenvalueReal m k μ)) := by
  classical
  rw [finrank_eigenspace_realRightWalkMatrix_fixedPointWeight]
  exact Finset.single_le_sum
    (fun (ν : m.Partition) _ ↦ Nat.zero_le ((TauCeti.spechtChar ν 1).natAbs ^ 2))
    (Finset.mem_filter.mpr ⟨Finset.mem_univ μ, rfl⟩)

/-- Integrality: every `symBinomialEigenvalue m k μ` is an integer. -/
theorem exists_int_eq_symBinomialEigenvalue (m k : ℕ) (μ : m.Partition) :
    ∃ z : ℤ, (z : ℂ) = symBinomialEigenvalue m k μ := by
  have hirr : Representation.IsIrreducible (TauCeti.spechtModuleℂ μ).ρ :=
    spechtModuleℂ_isIrreducible μ
  let ω : Equiv.Perm (Fin m) → ℤ := fun σ ↦ (binomialWeight (fixedPointWeight m) k σ : ℤ)
  have hconj : ∀ s t : Equiv.Perm (Fin m), ω (t * s * t⁻¹) = ω s := fun s t ↦ by
    dsimp only [ω]
    congr 1
    exact (IsNormalWeight.binomialWeight (instIsNormalWeightFixedPointWeight m) k).conj_eq s t
  have hrat : ∀ g : Equiv.Perm (Fin m),
      (TauCeti.spechtModuleℂ μ).character g ∈ Set.range ((↑) : ℚ → ℂ) := fun g ↦
    ⟨(TauCeti.spechtChar μ g : ℚ), by
      rw [TauCeti.character_spechtModuleℂ_intCast]
      norm_cast⟩
  have heig := exists_int_eq_cayleyEigenvalue_of_rat_char hconj
    (TauCeti.spechtModuleℂ μ).ρ hrat
  simpa only [ω, Int.cast_natCast, cayleyEigenvalue_fixedPointWeight_binomial] using heig

/-- Spectral bounds:
`0 ≤ symBinomialEigenvalueReal m k μ ≤ Nat.choose m k * (m - k)!`. -/
theorem symBinomialEigenvalueReal_bounds (m k : ℕ) (μ : m.Partition) :
    0 ≤ symBinomialEigenvalueReal m k μ ∧
      symBinomialEigenvalueReal m k μ ≤ ((Nat.choose m k * Nat.factorial (m - k) : ℕ) : ℝ) := by
  rw [symBinomialEigenvalueReal_def]
  have hdeg_pos : (0 : ℝ) < ((TauCeti.spechtChar μ 1 : ℤ) : ℝ) :=
    Int.cast_pos.mpr (TauCeti.spechtChar_one_pos μ)
  have hle : crop μ k ≤ crop μ m := crop_le_crop_self μ
  have hcrop : (crop μ k : ℝ) ≤ ((TauCeti.spechtChar μ 1 : ℤ) : ℝ) := by
    have h1 : (crop μ k : ℤ) ≤ (crop μ m : ℤ) := Int.ofNat_le.mpr hle
    rw [crop_self_eq_spechtChar_one μ] at h1
    exact_mod_cast h1
  refine ⟨div_nonneg (Nat.cast_nonneg _) hdeg_pos.le, ?_⟩
  rw [div_le_iff₀ hdeg_pos]
  push_cast
  exact mul_le_mul_of_nonneg_left hcrop (by positivity)

/-- Upper bound saturation: the trivial partition `Nat.Partition.indiscrete m` always
achieves the upper bound `Nat.choose m k * (m - k)!` when `k ≤ m` (and `0` when `m < k`, matching
`Nat.choose m k = 0`). -/
theorem symBinomialEigenvalueReal_indiscrete (m k : ℕ) :
    symBinomialEigenvalueReal m k (Nat.Partition.indiscrete m) =
      ((Nat.choose m k * Nat.factorial (m - k) : ℕ) : ℝ) := by
  rw [symBinomialEigenvalueReal_def, TauCeti.spechtChar_indiscrete]
  rcases lt_or_ge m k with hmk | hk
  · rw [Nat.choose_eq_zero_of_lt hmk, crop_eq_zero_of_lt _ hmk]
    simp
  · rw [crop_indiscrete hk]
    simp

private lemma symBinomialEigenvalueReal_eq_zero_iff {m k : ℕ} (hk : k ≤ m) (μ : m.Partition) :
    symBinomialEigenvalueReal m k μ = 0 ↔ (YoungDiagram.ofPartition μ).rowLen 0 < m - k := by
  rw [symBinomialEigenvalueReal_def, div_eq_zero_iff]
  have hdeg : ((TauCeti.spechtChar μ 1 : ℤ) : ℝ) ≠ 0 :=
    (Int.cast_pos.mpr (TauCeti.spechtChar_one_pos μ)).ne'
  have hch : (Nat.choose m k * Nat.factorial (m - k) : ℝ) ≠ 0 := by
    positivity [Nat.choose_pos hk, Nat.factorial_pos (m - k)]
  rw [or_iff_left hdeg]
  push_cast
  rw [mul_eq_zero, or_iff_right hch, Nat.cast_eq_zero, crop_eq_zero_iff μ hk]

/-- Zero-eigenvalue saturation: for `k ≤ m`, there exists `μ : m.Partition` with
`symBinomialEigenvalueReal m k μ = 0` if and only if `k < m - 1`, witnessed by the sign partition
`TauCeti.Nat.Partition.ones m`. -/
theorem exists_symBinomialEigenvalueReal_eq_zero_iff {m k : ℕ} (hk : k ≤ m) :
    (∃ μ : m.Partition, symBinomialEigenvalueReal m k μ = 0) ↔ k < m - 1 := by
  constructor
  · rintro ⟨μ, hμ⟩
    have hlt := (symBinomialEigenvalueReal_eq_zero_iff hk μ).mp hμ
    have hpos : 0 < (YoungDiagram.ofPartition μ).rowLen 0 := by
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · omega
      · have hne : (YoungDiagram.ofPartition μ).card ≠ 0 := by
          rw [YoungDiagram.card_ofPartition]; omega
        rw [← Nat.pos_iff_ne_zero] at hne
        obtain ⟨c, hc⟩ := Finset.card_pos.mp hne
        exact YoungDiagram.mem_iff_lt_rowLen.mp
          ((YoungDiagram.ofPartition μ).up_left_mem (Nat.zero_le c.1) (Nat.zero_le c.2)
            ((YoungDiagram.mem_cells _).mp hc))
    omega
  · intro hlt
    refine ⟨TauCeti.Nat.Partition.ones m, (symBinomialEigenvalueReal_eq_zero_iff hk _).mpr ?_⟩
    have hle := YoungDiagram.rowLen_ofPartition_ones_le_one m 0
    omega

end TheoremEigenvalues

/-! ### 6. Graph Laplacian and Rank/Kernel Dimensions -/

section LaplacianAndRank

/-- The combinatorial Laplacian of the `k`-th binomial Cayley graph on `S_m`. -/
noncomputable def symBinomialLaplacian (m k : ℕ) :
    Matrix (Equiv.Perm (Fin m)) (Equiv.Perm (Fin m)) ℝ :=
  (weightedDegree (fun σ ↦ (binomialWeight (fixedPointWeight m) k σ : ℝ))) • 1 -
    realRightWalkMatrix
      (fun σ : Equiv.Perm (Fin m) ↦ (binomialWeight (fixedPointWeight m) k σ : ℝ))

theorem symBinomialLaplacian_def (m k : ℕ) :
    symBinomialLaplacian m k =
      (weightedDegree (fun σ ↦ (binomialWeight (fixedPointWeight m) k σ : ℝ))) • 1 -
        realRightWalkMatrix
          (fun σ : Equiv.Perm (Fin m) ↦ (binomialWeight (fixedPointWeight m) k σ : ℝ)) :=
  (rfl)

/-- Laplacian positive semidefiniteness: for any nonnegative symmetric weight `ω : G → ℕ` (and in
particular `binomialWeight (fixedPointWeight m) k`), the weighted Laplacian `d • 1 - A` is
positive semidefinite. -/
theorem posSemidef_symBinomialLaplacian (m k : ℕ) :
    (symBinomialLaplacian m k).PosSemidef := by
  classical
  let ω : Equiv.Perm (Fin m) → ℝ :=
    fun σ ↦ (binomialWeight (fixedPointWeight m) k σ : ℝ)
  have hinv : ∀ σ : Equiv.Perm (Fin m), ω σ⁻¹ = ω σ := fun σ ↦ by
    dsimp only [ω]
    congr 1
    exact (IsNormalWeight.binomialWeight (instIsNormalWeightFixedPointWeight m) k).inv_eq σ
  have hHermA : (realRightWalkMatrix ω).IsHermitian :=
    isHermitian_realRightWalkMatrix hinv
  have hHermL : (symBinomialLaplacian m k).IsHermitian := by
    rw [symBinomialLaplacian_def]
    exact (Matrix.isHermitian_one.smul (IsSelfAdjoint.all (weightedDegree ω))).sub hHermA
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHermL fun x ↦ ?_
  have hquad : star x ⬝ᵥ (symBinomialLaplacian m k *ᵥ x) =
      (1 / 2 : ℝ) * ∑ g : Equiv.Perm (Fin m), ∑ r : Equiv.Perm (Fin m),
        ω r * (x g - x (r * g)) ^ 2 := by
    rw [symBinomialLaplacian_def, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, star_trivial]
    have hdeg_sum : weightedDegree ω * (x ⬝ᵥ x) =
        ∑ g : Equiv.Perm (Fin m), ∑ r : Equiv.Perm (Fin m), ω r * (x g) ^ 2 := by
      rw [weightedDegree_def, dotProduct, Finset.sum_mul, Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun g _ ↦ by rw [sq]
    have hshift :
        ∑ g : Equiv.Perm (Fin m), ∑ r : Equiv.Perm (Fin m), ω r * (x (r * g)) ^ 2 =
          ∑ g : Equiv.Perm (Fin m), ∑ r : Equiv.Perm (Fin m), ω r * (x g) ^ 2 := by
      calc ∑ g : Equiv.Perm (Fin m), ∑ r : Equiv.Perm (Fin m), ω r * (x (r * g)) ^ 2
          = ∑ r : Equiv.Perm (Fin m), ∑ g : Equiv.Perm (Fin m), ω r * (x (r * g)) ^ 2 :=
            Finset.sum_comm
        _ = ∑ r : Equiv.Perm (Fin m), ∑ g : Equiv.Perm (Fin m), ω r * (x g) ^ 2 :=
            Finset.sum_congr rfl fun r _ ↦
              Fintype.sum_equiv (Equiv.mulLeft r) _ _ fun _ ↦ rfl
        _ = ∑ g : Equiv.Perm (Fin m), ∑ r : Equiv.Perm (Fin m), ω r * (x g) ^ 2 :=
            Finset.sum_comm
    have hwalk : x ⬝ᵥ (realRightWalkMatrix ω *ᵥ x) =
        ∑ g : Equiv.Perm (Fin m), ∑ r : Equiv.Perm (Fin m), ω r * x g * x (r * g) := by
      rw [dotProduct]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      rw [realRightWalkMatrix_mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ by ring
    have hexpand :
        ∑ g : Equiv.Perm (Fin m), ∑ r : Equiv.Perm (Fin m), ω r * (x g - x (r * g)) ^ 2 =
          (∑ g, ∑ r, ω r * (x g) ^ 2) + (∑ g, ∑ r, ω r * (x (r * g)) ^ 2) -
            2 * ∑ g, ∑ r, ω r * x g * x (r * g) := by
      have hsub : ∀ g r : Equiv.Perm (Fin m),
          ω r * (x g - x (r * g)) ^ 2 =
            (ω r * (x g) ^ 2 + ω r * (x (r * g)) ^ 2) - 2 * (ω r * x g * x (r * g)) := fun g r ↦ by
        ring
      simp_rw [hsub, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    change weightedDegree ω • (x ⬝ᵥ x) -
        x ⬝ᵥ (realRightWalkMatrix ω *ᵥ x) = _
    rw [hexpand, hshift, ← hdeg_sum, ← hwalk, smul_eq_mul]
    ring
  rw [hquad]
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun g _ ↦ Finset.sum_nonneg fun r _ ↦
    mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))

/-- Weighted degree of
`binomialWeight (fixedPointWeight m) k` equals `Nat.choose m k * (m - k)!`. -/
theorem weightedDegree_binomial_fixedPointWeight (m k : ℕ) :
    weightedDegree (binomialWeight (fixedPointWeight m) k) =
      Nat.choose m k * Nat.factorial (m - k) := by
  have heig := cayleyEigenvalue_fixedPointWeight_binomial m k (Nat.Partition.indiscrete m)
  have hre : (cayleyEigenvalue
      (fun σ ↦ (binomialWeight (fixedPointWeight m) k σ : ℂ))
      (TauCeti.spechtModuleℂ (Nat.Partition.indiscrete m)).ρ).re =
      ((Nat.choose m k * Nat.factorial (m - k) : ℕ) : ℝ) := by
    rw [heig, re_symBinomialEigenvalue, symBinomialEigenvalueReal_indiscrete]
  have htriv : ∀ σ : Equiv.Perm (Fin m),
      (TauCeti.spechtModuleℂ (Nat.Partition.indiscrete m)).character σ = 1 := fun σ ↦ by
    rw [TauCeti.character_spechtModuleℂ_intCast, TauCeti.spechtChar_indiscrete]
    simp
  have hfin : Module.finrank ℂ (TauCeti.spechtModuleℂ (Nat.Partition.indiscrete m)) = 1 := by
    rw [TauCeti.finrank_spechtModuleℂ, TauCeti.finrank_spechtModule_indiscrete]
  rw [cayleyEigenvalue_def] at hre
  change ((∑ σ : Equiv.Perm (Fin m),
      ((binomialWeight (fixedPointWeight m) k σ : ℕ) : ℂ) *
        (TauCeti.spechtModuleℂ (Nat.Partition.indiscrete m)).character σ) /
      (Module.finrank ℂ (TauCeti.spechtModuleℂ (Nat.Partition.indiscrete m)) : ℂ)).re = _ at hre
  simp only [htriv, mul_one, hfin, Nat.cast_one, div_one] at hre
  have hdegC : (∑ σ : Equiv.Perm (Fin m),
      ((binomialWeight (fixedPointWeight m) k σ : ℕ) : ℂ)) =
      ((weightedDegree (binomialWeight (fixedPointWeight m) k) : ℕ) : ℂ) := by
    rw [weightedDegree_def, Nat.cast_sum]
  rw [hdegC, Complex.natCast_re] at hre
  exact Nat.cast_injective hre

/-- Eigenvalue upper bound from Laplacian positive semidefiniteness: every real eigenvalue of
`realRightWalkMatrix` for `binomialWeight (fixedPointWeight m) k` is at most
`Nat.choose m k * (m - k)!`. -/
theorem eigenvalue_le_weightedDegree_of_laplacian (m k : ℕ) {ν : ℝ}
    (hν : Module.End.HasEigenvalue (Matrix.toLin' (realRightWalkMatrix
      (fun σ : Equiv.Perm (Fin m) ↦ (binomialWeight (fixedPointWeight m) k σ : ℝ)))) ν) :
    ν ≤ ((Nat.choose m k * Nat.factorial (m - k) : ℕ) : ℝ) := by
  obtain ⟨v, hv_eig, hv0⟩ := hν.exists_hasEigenvector
  have hv_mul : realRightWalkMatrix
      (fun σ : Equiv.Perm (Fin m) ↦ (binomialWeight (fixedPointWeight m) k σ : ℝ)) *ᵥ v =
      ν • v := by
    simpa [Matrix.toLin'_apply] using hv_eig
  have hpsd := (posSemidef_symBinomialLaplacian m k).dotProduct_mulVec_nonneg v
  have hdegR : weightedDegree
      (fun σ : Equiv.Perm (Fin m) ↦ (binomialWeight (fixedPointWeight m) k σ : ℝ)) =
      ((Nat.choose m k * Nat.factorial (m - k) : ℕ) : ℝ) := by
    rw [weightedDegree_def, ← Nat.cast_sum, ← weightedDegree_def,
      weightedDegree_binomial_fixedPointWeight]
  rw [symBinomialLaplacian_def, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hv_mul,
    dotProduct_sub, dotProduct_smul, dotProduct_smul, star_trivial, smul_eq_mul, smul_eq_mul,
    hdegR, sub_nonneg] at hpsd
  have hvv : 0 < v ⬝ᵥ v :=
    lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i))
      (fun h ↦ hv0 (dotProduct_self_eq_zero.mp h.symm))
  exact le_of_mul_le_mul_right hpsd hvv

/-- Real kernel dimension: for `k ≤ m`, the kernel dimension of the real
adjacency matrix equals `∑ μ with (YoungDiagram.ofPartition μ).rowLen 0 < m - k, (χ^μ(1))^2`. -/
theorem finrank_ker_realRightWalkMatrix_fixedPointWeight {m k : ℕ} (hk : k ≤ m) :
    Module.finrank ℝ (LinearMap.ker (Matrix.toLin' (realRightWalkMatrix
        (fun σ : Equiv.Perm (Fin m) ↦ (binomialWeight (fixedPointWeight m) k σ : ℝ))))) =
      ∑ μ ∈ Finset.univ.filter (fun μ : m.Partition ↦
          (YoungDiagram.ofPartition μ).rowLen 0 < m - k),
        (TauCeti.spechtChar μ 1).natAbs ^ 2 := by
  classical
  rw [← Module.End.eigenspace_zero, finrank_eigenspace_realRightWalkMatrix_fixedPointWeight m k 0]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext μ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and,
    symBinomialEigenvalueReal_eq_zero_iff hk μ]

/-- Real rank: for `k ≤ m`, the rank of the real adjacency matrix equals
`∑ μ with m - k ≤ (YoungDiagram.ofPartition μ).rowLen 0, (χ^μ(1))^2`. -/
theorem rank_realRightWalkMatrix_fixedPointWeight {m k : ℕ} (hk : k ≤ m) :
    Matrix.rank (realRightWalkMatrix
        (fun σ : Equiv.Perm (Fin m) ↦ (binomialWeight (fixedPointWeight m) k σ : ℝ))) =
      ∑ μ ∈ Finset.univ.filter (fun μ : m.Partition ↦
          m - k ≤ (YoungDiagram.ofPartition μ).rowLen 0),
        (TauCeti.spechtChar μ 1).natAbs ^ 2 := by
  classical
  let ωℝ : Equiv.Perm (Fin m) → ℝ :=
    fun σ ↦ (binomialWeight (fixedPointWeight m) k σ : ℝ)
  let A : Matrix (Equiv.Perm (Fin m)) (Equiv.Perm (Fin m)) ℝ := realRightWalkMatrix ωℝ
  have hrk : Matrix.rank A + Module.finrank ℝ (LinearMap.ker (Matrix.toLin' A)) =
      Nat.factorial m := by
    rw [Matrix.rank, ← Matrix.toLin'_apply',
      LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' A), Module.finrank_pi,
      Fintype.card_perm, Fintype.card_fin]
  have htot :
      (∑ μ ∈ Finset.univ.filter (fun μ : m.Partition ↦
          m - k ≤ (YoungDiagram.ofPartition μ).rowLen 0),
          (TauCeti.spechtChar μ 1).natAbs ^ 2) +
        (∑ μ ∈ Finset.univ.filter (fun μ : m.Partition ↦
            (YoungDiagram.ofPartition μ).rowLen 0 < m - k),
          (TauCeti.spechtChar μ 1).natAbs ^ 2) = Nat.factorial m := by
    rw [← Finset.sum_union]
    · have hunion : Finset.univ.filter (fun μ : m.Partition ↦
          m - k ≤ (YoungDiagram.ofPartition μ).rowLen 0) ∪
          Finset.univ.filter (fun μ : m.Partition ↦
            (YoungDiagram.ofPartition μ).rowLen 0 < m - k) = Finset.univ := by
        ext μ
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        exact iff_true_intro (le_or_gt (m - k) ((YoungDiagram.ofPartition μ).rowLen 0))
      rw [hunion, ← TauCeti.sum_finrank_spechtModule_sq m]
      refine Finset.sum_congr rfl fun μ _ ↦ ?_
      have h1 : (TauCeti.spechtChar μ 1).natAbs =
          Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) μ) := by
        rw [TauCeti.spechtChar_one]; exact Int.natAbs_natCast _
      rw [h1]
    · rw [Finset.disjoint_left]
      intro μ h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      omega
  have hker := finrank_ker_realRightWalkMatrix_fixedPointWeight hk
  change Module.finrank ℝ (LinearMap.ker (Matrix.toLin' A)) = _ at hker
  rw [hker] at hrk
  change Matrix.rank A = _
  omega

/-- Complex kernel dimension: for `k ≤ m`, the kernel dimension of the complex
adjacency matrix equals `∑ μ with (YoungDiagram.ofPartition μ).rowLen 0 < m - k, (χ^μ(1))^2`. -/
theorem finrank_ker_rightWalkMatrix_fixedPointWeight {m k : ℕ} (hk : k ≤ m) :
    Module.finrank ℂ (LinearMap.ker (Matrix.toLin' (TauCeti.rightWalkMatrix
        (fun σ : Equiv.Perm (Fin m) ↦ (binomialWeight (fixedPointWeight m) k σ : ℂ))))) =
      ∑ μ ∈ Finset.univ.filter (fun μ : m.Partition ↦
          (YoungDiagram.ofPartition μ).rowLen 0 < m - k),
        (TauCeti.spechtChar μ 1).natAbs ^ 2 := by
  let ωℝ : Equiv.Perm (Fin m) → ℝ :=
    fun σ ↦ (binomialWeight (fixedPointWeight m) k σ : ℝ)
  have hmap : (realRightWalkMatrix ωℝ).map Complex.ofReal =
      TauCeti.rightWalkMatrix (fun σ ↦ (binomialWeight (fixedPointWeight m) k σ : ℂ)) := by
    simp [ωℝ]
  rw [← hmap, ← Module.End.eigenspace_zero, ← Complex.ofReal_zero,
    finrank_eigenspace_realMatrix_map_ofReal, Module.End.eigenspace_zero]
  exact finrank_ker_realRightWalkMatrix_fixedPointWeight hk

/-- Complex rank: for `k ≤ m`, the rank of the complex adjacency matrix equals
`∑ μ with m - k ≤ (YoungDiagram.ofPartition μ).rowLen 0, (χ^μ(1))^2`. -/
theorem rank_rightWalkMatrix_fixedPointWeight {m k : ℕ} (hk : k ≤ m) :
    Matrix.rank (TauCeti.rightWalkMatrix
        (fun σ : Equiv.Perm (Fin m) ↦ (binomialWeight (fixedPointWeight m) k σ : ℂ))) =
      ∑ μ ∈ Finset.univ.filter (fun μ : m.Partition ↦
          m - k ≤ (YoungDiagram.ofPartition μ).rowLen 0),
        (TauCeti.spechtChar μ 1).natAbs ^ 2 := by
  classical
  let ωℂ : Equiv.Perm (Fin m) → ℂ :=
    fun σ ↦ (binomialWeight (fixedPointWeight m) k σ : ℂ)
  let A : Matrix (Equiv.Perm (Fin m)) (Equiv.Perm (Fin m)) ℂ := TauCeti.rightWalkMatrix ωℂ
  let B : Matrix (Equiv.Perm (Fin m)) (Equiv.Perm (Fin m)) ℝ :=
    realRightWalkMatrix (fun σ ↦ (binomialWeight (fixedPointWeight m) k σ : ℝ))
  have hrk : Matrix.rank A + Module.finrank ℂ (LinearMap.ker (Matrix.toLin' A)) =
      Nat.factorial m := by
    rw [Matrix.rank, ← Matrix.toLin'_apply',
      LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' A), Module.finrank_pi,
      Fintype.card_perm, Fintype.card_fin]
  have hker := finrank_ker_rightWalkMatrix_fixedPointWeight hk
  change Module.finrank ℂ (LinearMap.ker (Matrix.toLin' A)) = _ at hker
  have hrkℝ : Matrix.rank B + Module.finrank ℝ (LinearMap.ker (Matrix.toLin' B)) =
      Nat.factorial m := by
    rw [Matrix.rank, ← Matrix.toLin'_apply',
      LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' B), Module.finrank_pi,
      Fintype.card_perm, Fintype.card_fin]
  rw [finrank_ker_realRightWalkMatrix_fixedPointWeight hk,
    rank_realRightWalkMatrix_fixedPointWeight hk] at hrkℝ
  rw [hker] at hrk
  change Matrix.rank A = _
  omega

end LaplacianAndRank

end Papers.arxiv_2305_11249
