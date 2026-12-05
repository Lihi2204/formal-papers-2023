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
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.Discrete

/-!
# Vojtáš Relations and Ideal Convergence on Baire and Cantor Spaces (`arXiv:2308.09557v1`)

This module formalizes Section 7 (Proposition 7.2, Theorem 7.3, and the literal-projection
erratum counterexample) and Lemma 8.1 of Rafał Filipów and Adam Kwela, *Spaces not distinguishing
ideal pointwise and $\sigma$-uniform convergence* (`arXiv:2308.09557v1`), under standard Lean
axioms:

1. **Proposition 7.2** (`paper.tex:2022-2034`): `succeqPred` ($\succeq$) is a preorder on
   `ι → ℕ` (`succeqPred_refl`, `succeqPred_trans`, `isPreorder_succeqPred`).
2. **Theorem 7.3** (`paper.tex:2050-2091`): Identifications of the combinatorial cardinals
   $\mathfrak{b}_\sigma(\mathcal{I}, \mathcal{J})$, $\mathrm{add}_\omega(\mathcal{I},
   \mathcal{J})$, and $\mathfrak{b}_s(\mathcal{I}, \mathcal{J}, \mathcal{K})$ as Vojtáš bounding
   numbers (`thm_bSigma_eq_vojtasB`, `thm_addOmega_eq_vojtasB`, `thm_bSubS_eq_vojtasB_ge`,
   `thm_bSubS_eq_vojtasB_gt`).
3. **Section 7 literal-projection erratum counterexample** (`paper.tex:1987`):
   `VojtasRel.ofLiteralProj` and `erratum_sec7_literal_proj_counterexample`, showing that using
   literal projection domain/range instead of Vojtáš's prescribed domain/range breaks Theorem 7.3(3)
   when $\mathcal{I}, \mathcal{J}, \mathcal{K}$ are free ideals with $\mathcal{K} \not\subseteq
   \mathcal{I}$.
4. **Lemma 8.1** (`paper.tex:2108-2299`): Characterizations of ideal pointwise,
   $\sigma$-uniform, and quasi-normal convergence for `baireRecip` ($f_n(x) = \frac{1}{x(n)+1}$ on
   $\omega^\omega$) and `cantorCoord` ($g_n(x) = x(n)$ on $2^\omega$) in terms of $\mathcal{D}_I$,
   $\mathcal{C}_J$, and boundedness in the Vojtáš relations of Section 7.

## Main declarations

- `Papers.arxiv_2308_09557.succeqPred_refl`, `Papers.arxiv_2308_09557.succeqPred_trans`,
  `Papers.arxiv_2308_09557.isPreorder_succeqPred`
- `Papers.arxiv_2308_09557.thm_bSigma_eq_vojtasB`,
  `Papers.arxiv_2308_09557.thm_addOmega_eq_vojtasB`,
  `Papers.arxiv_2308_09557.thm_bSubS_eq_vojtasB_ge`,
  `Papers.arxiv_2308_09557.thm_bSubS_eq_vojtasB_gt`
- `Papers.arxiv_2308_09557.VojtasRel.ofLiteralProj`,
  `Papers.arxiv_2308_09557.erratum_sec7_literal_proj_counterexample`
- `Papers.arxiv_2308_09557.baireRecip`, `Papers.arxiv_2308_09557.continuous_baireRecip`,
  `Papers.arxiv_2308_09557.cantorCoord`, `Papers.arxiv_2308_09557.continuous_cantorCoord`
- `Papers.arxiv_2308_09557.lem_baireRecip_pointwise_iff`,
  `Papers.arxiv_2308_09557.lem_baireRecip_sigmaUniform_iff`,
  `Papers.arxiv_2308_09557.lem_cantorCoord_quasiNormal_iff`,
  `Papers.arxiv_2308_09557.lem_cantorCoord_sigmaUniform_iff`,
  `Papers.arxiv_2308_09557.lem_baireRecip_pointwise_iff'`,
  `Papers.arxiv_2308_09557.lem_baireRecip_quasiNormal_iff`

## Source correspondence

`paper.tex` (`arXiv:2308.09557v1`):
- Proposition 7.2 (`paper.tex:2022-2034`): `succeqPred_refl`, `succeqPred_trans`,
  `isPreorder_succeqPred`.
- Theorem 7.3 (`\label{thm:bs-ideal-as-Vojtas-b}`, `paper.tex:2050-2091`):
  `thm_bSigma_eq_vojtasB`, `thm_addOmega_eq_vojtasB`, `thm_bSubS_eq_vojtasB_ge`,
  `thm_bSubS_eq_vojtasB_gt`.
- Section 7 definition (`paper.tex:1987`): `VojtasRel.ofLiteralProj`,
  `erratum_sec7_literal_proj_counterexample`.
- Lemma 8.1 (`\label{lemma-space}`, `paper.tex:2108-2299`): `baireRecip`, `cantorCoord`, and the
  six `lem_*_iff` theorems.
-/

public section

universe u

namespace Papers.arxiv_2308_09557

open Filter Function Order PaperLib Set
open scoped Cardinal Topology

/-! ### 1. Proposition 7.2: Preorder Structure of $\succeq$ (`paper.tex:2022-2034`) -/

section PreorderSucceq

/-- Reflexivity of $\succeq$ on `ι → ℕ` (Proposition 7.2, `paper.tex:2022-2026`). -/
theorem succeqPred_refl {ι : Type u} (x : ι → ℕ) : succeqPred x x := by
  rw [succeqPred_iff]
  have hemp : {m : ℕ | ∃ i : ι, x i ≤ m ∧ m < x i} = ∅ := by
    ext m
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists, not_and, not_lt]
    intro i hi
    exact hi
  rw [hemp]
  exact finite_empty

/-- Transitivity of $\succeq$ on `ι → ℕ` (Proposition 7.2, `paper.tex:2022-2034`). -/
theorem succeqPred_trans {ι : Type u} {x y z : ι → ℕ}
    (hxy : succeqPred x y) (hyz : succeqPred y z) : succeqPred x z := by
  rw [succeqPred_iff] at hxy hyz ⊢
  have hunion : ({m : ℕ | ∃ i : ι, x i ≤ m ∧ m < y i} ∪
      {m : ℕ | ∃ i : ι, y i ≤ m ∧ m < z i}).Finite := hxy.union hyz
  obtain ⟨N, hN⟩ := hunion.bddAbove
  refine (finite_le_nat N).subset ?_
  rintro m ⟨i, hxi, hmz⟩
  by_contra hlt
  have hNm : N < m := Nat.lt_of_not_le hlt
  by_cases hym : y i ≤ m
  · have hm : m ∈ {m : ℕ | ∃ i : ι, x i ≤ m ∧ m < y i} ∪
        {m : ℕ | ∃ i : ι, y i ≤ m ∧ m < z i} := Or.inr ⟨i, hym, hmz⟩
    exact absurd (hN hm) (not_le_of_gt hNm)
  · have hm : m ∈ {m : ℕ | ∃ i : ι, x i ≤ m ∧ m < y i} ∪
        {m : ℕ | ∃ i : ι, y i ≤ m ∧ m < z i} := Or.inl ⟨i, hxi, Nat.lt_of_not_le hym⟩
    exact absurd (hN hm) (not_le_of_gt hNm)

/-- The relation $\succeq$ is a preorder on `ι → ℕ` (Proposition 7.2, `paper.tex:2022-2034`). -/
theorem isPreorder_succeqPred (ι : Type u) : IsPreorder (ι → ℕ) succeqPred := by
  refine
    { refl := succeqPred_refl
      trans := fun _ _ _ h1 h2 ↦ succeqPred_trans h1 h2 }

end PreorderSucceq

/-! ### 2. Theorem 7.3: Combinatorial Cardinals as Vojtáš Bounding Numbers
(`paper.tex:2050-2091`) -/

section Theorem73

/-- Given a sequence `A : ℕ → Set ℕ`, assign to each `n : ℕ` the least index `k` with
`n ∈ A k ∪ {k}`. This matches the partition $B_k = (A_k \cup \{k\}) \setminus \bigcup_{i < k} B_i$
from `paper.tex:2075, 2082, 2160`. -/
private noncomputable def funcFromSeq (A : ℕ → Set ℕ) (n : ℕ) : ℕ := by
  classical
  exact Nat.find (⟨n, Or.inr rfl⟩ : ∃ k : ℕ, n ∈ A k ∪ {k})

private theorem funcFromSeq_mem_dSet {I : Order.Ideal (Set ℕ)} [hI : I.IsFree]
    {A : ℕ → Set ℕ} (hA : ∀ k : ℕ, A k ∈ I) : funcFromSeq A ∈ dSet I := by
  classical
  rw [mem_dSet_iff]
  intro k
  have hsup : A k ∪ {k} ∈ I := I.sup_mem (hA k) (hI.singleton_mem k)
  refine I.lower ?_ hsup
  intro n hn
  simp only [mem_preimage, mem_singleton_iff] at hn
  have hspec := Nat.find_spec (⟨n, Or.inr rfl⟩ : ∃ j : ℕ, n ∈ A j ∪ {j})
  change Nat.find (⟨n, Or.inr rfl⟩ : ∃ j : ℕ, n ∈ A j ∪ {j}) = k at hn
  rwa [hn] at hspec

private theorem funcFromSeq_le_of_mem {A : ℕ → Set ℕ} {k n : ℕ} (hn : n ∈ A k) :
    funcFromSeq A n ≤ k := by
  classical
  exact Nat.find_min' (⟨n, Or.inr rfl⟩ : ∃ j : ℕ, n ∈ A j ∪ {j}) (Or.inl hn)

/-- Theorem 7.3(1) (`paper.tex:2059, 2071-2085`): for free ideals $\mathcal{I}, \mathcal{J}$ on
$\mathbb{N}$, $\mathfrak{b}_\sigma(\mathcal{I}, \mathcal{J}) =
\mathfrak{b}(\succeq \cap (\mathcal{D}_{\mathcal{I}} \times \mathcal{D}_{\mathcal{J}}))$. -/
theorem thm_bSigma_eq_vojtasB (I J : Order.Ideal (Set ℕ)) [I.IsFree] [J.IsFree] :
    bSigma I J = vojtasB ((succeqRel ℕ).restrict (dSet I) (dSet J)) := by
  apply le_antisymm
  · rw [bSigma_def, vojtasB_def]
    refine le_sInf ?_
    rintro c ⟨B, hB, rfl⟩
    rw [isVojtasUnbounded_iff, VojtasRel.restrict_dom, VojtasRel.restrict_ran,
      succeqRel_dom, succeqRel_ran, univ_inter, univ_inter] at hB
    let φ : (ℕ → ℕ) → (ℕ → Set ℕ) := fun x k ↦ {n : ℕ | x n ≤ k}
    refine (sInf_le (a := (#(φ '' B) : WithTop Cardinal.{0})) ?_).trans
      (WithTop.coe_le_coe.mpr Cardinal.mk_image_le)
    refine ⟨φ '' B, ⟨?_, ?_⟩, rfl⟩
    · rintro _ ⟨x, hx, rfl⟩
      rw [mem_monoI_iff]
      refine ⟨fun k ↦ (mem_dSet_iff_sublevel.mp (hB.1 hx)) k, fun k n hn ↦ ?_⟩
      exact le_trans hn (Nat.le_succ k)
    · intro A hA
      rw [mem_monoI_iff] at hA
      let g : ℕ → ℕ := funcFromSeq A
      have hg : g ∈ dSet J := funcFromSeq_mem_dSet hA.1
      obtain ⟨x, hxB, hnot⟩ := hB.2 g hg
      rw [VojtasRel.restrict_rel, succeqRel_rel, succeqPred_iff] at hnot
      refine ⟨φ x, ⟨x, hxB, rfl⟩, Set.Infinite.mono ?_ hnot⟩
      rintro m ⟨n, hxn, hmg⟩ hsub
      have hn : n ∈ A m := hsub hxn
      exact not_lt_of_ge (funcFromSeq_le_of_mem hn) hmg
  · rw [bSigma_def, vojtasB_def]
    refine le_sInf ?_
    rintro c ⟨ℰ, ⟨hℰsub, hℰunb⟩, rfl⟩
    refine (sInf_le (a := (#(funcFromSeq '' ℰ) : WithTop Cardinal.{0})) ?_).trans
      (WithTop.coe_le_coe.mpr Cardinal.mk_image_le)
    refine ⟨funcFromSeq '' ℰ, ?_, rfl⟩
    rw [isVojtasUnbounded_iff, VojtasRel.restrict_dom, VojtasRel.restrict_ran,
      succeqRel_dom, succeqRel_ran, univ_inter, univ_inter]
    refine ⟨?_, ?_⟩
    · rintro _ ⟨E, hE, rfl⟩
      exact funcFromSeq_mem_dSet (mem_monoI_iff.mp (hℰsub hE)).1
    · intro g hg
      let A : ℕ → Set ℕ := fun k ↦ {n : ℕ | g n ≤ k}
      have hA : A ∈ monoI J := by
        rw [mem_monoI_iff]
        exact ⟨fun k ↦ mem_dSet_iff_sublevel.mp hg k, fun k n hn ↦ le_trans hn (Nat.le_succ k)⟩
      obtain ⟨E, hE, hinf⟩ := hℰunb A hA
      refine ⟨funcFromSeq E, ⟨E, hE, rfl⟩, ?_⟩
      rw [VojtasRel.restrict_rel, succeqRel_rel, succeqPred_iff]
      refine hinf.mono ?_
      intro k hk
      rw [mem_ofPred_eq, not_subset] at hk
      obtain ⟨n, hnE, hnA⟩ := hk
      exact ⟨n, funcFromSeq_le_of_mem hnE, Nat.lt_of_not_le hnA⟩

private noncomputable def setToBool (A : Set ℕ) : ℕ → Bool := by
  classical
  exact fun n ↦ decide (n ∈ A)

private def boolToSet (x : ℕ → Bool) : Set ℕ :=
  {n : ℕ | x n = true}

private theorem setToBool_mem_cSet_iff {I : Order.Ideal (Set ℕ)} {A : Set ℕ} :
    setToBool A ∈ cSet I ↔ A ∈ I := by
  classical
  rw [mem_cSet_iff]
  have heq : {n : ℕ | setToBool A n = true} = A := by
    ext n
    simp [setToBool]
  rw [heq]

private theorem boolToSet_mem_iff {I : Order.Ideal (Set ℕ)} {x : ℕ → Bool} :
    boolToSet x ∈ I ↔ x ∈ cSet I := by
  rw [mem_cSet_iff]
  rfl

private theorem subset_iff_setToBool_le {A B : Set ℕ} :
    A ⊆ B ↔ ∀ n : ℕ, setToBool A n ≤ setToBool B n := by
  classical
  simp only [setToBool, Bool.le_iff_imp, decide_eq_true_eq, Set.subset_def]

private theorem boolToSet_subset_iff_le {x y : ℕ → Bool} :
    boolToSet x ⊆ boolToSet y ↔ ∀ n : ℕ, x n ≤ y n := by
  simp only [boolToSet, Set.subset_def, mem_ofPred_eq]
  constructor
  · intro h n
    cases hx : x n
    · exact Bool.false_le _
    · simp [h n hx]
  · intro h n hx
    have hle := h n
    rw [hx] at hle
    exact Bool.eq_true_of_true_le hle

/-- Theorem 7.3(2) (`paper.tex:2061, 2087-2088`): for ideals $\mathcal{I}, \mathcal{J}$ on
$\mathbb{N}$, $\mathrm{add}_\omega(\mathcal{I}, \mathcal{J}) =
\mathfrak{b}(\le^\omega \cap (\mathcal{C}_{\mathcal{I}} \times
(\mathcal{C}_{\mathcal{J}})^\omega))$. -/
theorem thm_addOmega_eq_vojtasB (I J : Order.Ideal (Set ℕ)) :
    addOmega I J = vojtasB ((leOmegaRel ℕ).restrict (cSet I) (cSetSeq J)) := by
  apply le_antisymm
  · rw [addOmega_def, vojtasB_def]
    refine le_sInf ?_
    rintro c ⟨B, hB, rfl⟩
    rw [isVojtasUnbounded_iff, VojtasRel.restrict_dom, VojtasRel.restrict_ran,
      leOmegaRel_dom, leOmegaRel_ran, univ_inter, univ_inter] at hB
    refine (sInf_le (a := (#(boolToSet '' B) : WithTop Cardinal.{0})) ?_).trans
      (WithTop.coe_le_coe.mpr Cardinal.mk_image_le)
    refine ⟨boolToSet '' B, ⟨?_, ?_⟩, rfl⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact boolToSet_mem_iff.mpr (hB.1 hx)
    · intro S hS
      let y : ℕ → ℕ → Bool := fun k ↦ setToBool (S k)
      have hy : y ∈ cSetSeq J := mem_cSetSeq_iff.mpr fun k ↦ setToBool_mem_cSet_iff.mpr (hS k)
      obtain ⟨x, hxB, hnot⟩ := hB.2 y hy
      rw [VojtasRel.restrict_rel, leOmegaRel_rel, not_exists] at hnot
      refine ⟨boolToSet x, ⟨x, hxB, rfl⟩, fun k hsub ↦ hnot k ?_⟩
      intro n
      have hsub' : boolToSet x ⊆ boolToSet (y k) := by
        simpa [y, boolToSet, setToBool] using hsub
      exact boolToSet_subset_iff_le.mp hsub' n
  · rw [addOmega_def, vojtasB_def]
    refine le_sInf ?_
    rintro c ⟨𝒜, ⟨h𝒜sub, h𝒜unb⟩, rfl⟩
    refine (sInf_le (a := (#(setToBool '' 𝒜) : WithTop Cardinal.{0})) ?_).trans
      (WithTop.coe_le_coe.mpr Cardinal.mk_image_le)
    refine ⟨setToBool '' 𝒜, ?_, rfl⟩
    rw [isVojtasUnbounded_iff, VojtasRel.restrict_dom, VojtasRel.restrict_ran,
      leOmegaRel_dom, leOmegaRel_ran, univ_inter, univ_inter]
    refine ⟨?_, ?_⟩
    · rintro _ ⟨A, hA, rfl⟩
      exact setToBool_mem_cSet_iff.mpr (h𝒜sub hA)
    · intro y hy
      obtain ⟨A, hA, hnot⟩ := h𝒜unb (fun k ↦ boolToSet (y k))
        (fun k ↦ boolToSet_mem_iff.mpr (mem_cSetSeq_iff.mp hy k))
      refine ⟨setToBool A, ⟨A, hA, rfl⟩, ?_⟩
      rw [VojtasRel.restrict_rel, leOmegaRel_rel, not_exists]
      intro k hle
      refine hnot k ?_
      intro n hn
      have hle' := hle n
      have htrue : setToBool A n = true := by
        classical
        simp [setToBool, hn]
      rw [htrue] at hle'
      exact Bool.eq_true_of_true_le hle'

/-- Theorem 7.3(3a) (`paper.tex:2063-2064, 2090`): for ideals $\mathcal{I}, \mathcal{J},
\mathcal{K}$ on $\mathbb{N}$ with $\mathcal{K}$ free,
$\mathfrak{b}_s(\mathcal{I}, \mathcal{J}, \mathcal{K}) =
\mathfrak{b}(\ge_{\mathcal{I}} \cap (\mathcal{D}_{\mathcal{K}} \times \mathcal{D}_{\mathcal{J}}))$.
-/
theorem thm_bSubS_eq_vojtasB_ge (I J K : Order.Ideal (Set ℕ)) [hK : K.IsFree] :
    bSubS I J K = vojtasB ((geIdealRel I).restrict (dSet K) (dSet J)) := by
  apply le_antisymm
  · rw [bSubS_def, vojtasB_def]
    refine le_sInf ?_
    rintro c ⟨B, hB, rfl⟩
    rw [isVojtasUnbounded_iff, VojtasRel.restrict_dom, VojtasRel.restrict_ran,
      geIdealRel_dom, geIdealRel_ran, univ_inter, univ_inter] at hB
    let φ : (ℕ → ℕ) → (ℕ → Set ℕ) := fun x k ↦ x ⁻¹' {k}
    refine (sInf_le (a := (#(φ '' B) : WithTop Cardinal.{0})) ?_).trans
      (WithTop.coe_le_coe.mpr Cardinal.mk_image_le)
    refine ⟨φ '' B, ⟨?_, ?_⟩, rfl⟩
    · rintro _ ⟨x, hx, rfl⟩
      rw [mem_hatPI_iff]
      refine ⟨mem_dSet_iff.mp (hB.1 hx), fun i j hij ↦ ?_⟩
      rw [Function.onFun, Set.disjoint_left]
      intro n hni hnj
      simp only [φ, mem_preimage, mem_singleton_iff] at hni hnj
      exact hij (hni.symm.trans hnj)
    · intro A hA
      rw [mem_partI_iff, mem_hatPI_iff] at hA
      classical
      have hex : ∀ n : ℕ, ∃ k : ℕ, n ∈ A k := fun n ↦ mem_iUnion.mp (hA.2 ▸ mem_univ n)
      let y : ℕ → ℕ := fun n ↦ Nat.find (hex n)
      have hy_iff : ∀ n k : ℕ, y n = k ↔ n ∈ A k := by
        intro n k
        constructor
        · intro h
          have hspec := Nat.find_spec (hex n)
          change Nat.find (hex n) = k at h
          rwa [h] at hspec
        · intro hnk
          have hspec := Nat.find_spec (hex n)
          by_contra hne
          exact Set.disjoint_left.mp (hA.1.2 hne) hspec hnk
      have hyJ : y ∈ dSet J := by
        rw [mem_dSet_iff]
        intro k
        have heq : y ⁻¹' {k} = A k := by
          ext n
          simp only [mem_preimage, mem_singleton_iff]
          exact hy_iff n k
        rw [heq]
        exact hA.1.1 k
      obtain ⟨x, hxB, hnot⟩ := hB.2 y hyJ
      rw [VojtasRel.restrict_rel, geIdealRel_rel] at hnot
      refine ⟨φ x, ⟨x, hxB, rfl⟩, ?_⟩
      have heq : (⋃ m : ℕ, A (m + 1) ∩ ⋃ k ≤ m, φ x k) = {n : ℕ | x n < y n} := by
        ext n
        simp only [mem_iUnion, mem_inter_iff, mem_ofPred_eq, φ, mem_preimage, mem_singleton_iff]
        constructor
        · rintro ⟨m, hAm, k, hkm, hxk⟩
          have hym : y n = m + 1 := (hy_iff n (m + 1)).mpr hAm
          omega
        · intro hlt
          refine ⟨y n - 1, (hy_iff n (y n - 1 + 1)).mp (by omega), x n, by omega, rfl⟩
      rwa [heq]
  · rw [bSubS_def, vojtasB_def]
    refine le_sInf ?_
    rintro c ⟨ℰ, ⟨hℰsub, hℰunb⟩, rfl⟩
    classical
    let ψ : (ℕ → Set ℕ) → (ℕ → ℕ) := fun E n ↦
      if h : ∃ k : ℕ, n ∈ E k then Nat.find h else n
    refine (sInf_le (a := (#(ψ '' ℰ) : WithTop Cardinal.{0})) ?_).trans
      (WithTop.coe_le_coe.mpr Cardinal.mk_image_le)
    refine ⟨ψ '' ℰ, ?_, rfl⟩
    rw [isVojtasUnbounded_iff, VojtasRel.restrict_dom, VojtasRel.restrict_ran,
      geIdealRel_dom, geIdealRel_ran, univ_inter, univ_inter]
    refine ⟨?_, ?_⟩
    · rintro _ ⟨E, hE, rfl⟩
      rw [mem_dSet_iff]
      intro r
      have hEr : E r ∈ K := (mem_hatPI_iff.mp (hℰsub hE)).1 r
      have hsup : E r ∪ {r} ∈ K := K.sup_mem hEr (hK.singleton_mem r)
      refine K.lower ?_ hsup
      intro n hn
      simp only [mem_preimage, mem_singleton_iff, ψ] at hn
      split_ifs at hn with hex
      · have hspec := Nat.find_spec hex
        rw [hn] at hspec
        exact Or.inl hspec
      · exact Or.inr hn
    · intro y hy
      let A : ℕ → Set ℕ := fun k ↦ y ⁻¹' {k}
      have hA : A ∈ partI J := by
        rw [mem_partI_iff, mem_hatPI_iff]
        refine ⟨⟨mem_dSet_iff.mp hy, fun i j hij ↦ ?_⟩, ?_⟩
        · rw [Function.onFun, Set.disjoint_left]
          intro n hni hnj
          simp only [A, mem_preimage, mem_singleton_iff] at hni hnj
          exact hij (hni.symm.trans hnj)
        · ext n
          simp only [mem_iUnion, A, mem_preimage, mem_singleton_iff, mem_univ, iff_true]
          exact ⟨y n, rfl⟩
      obtain ⟨E, hE, hnotI⟩ := hℰunb A hA
      refine ⟨ψ E, ⟨E, hE, rfl⟩, ?_⟩
      rw [VojtasRel.restrict_rel, geIdealRel_rel]
      intro hmem
      refine hnotI (I.lower ?_ hmem)
      intro n hn
      simp only [mem_iUnion, mem_inter_iff, A, mem_preimage, mem_singleton_iff] at hn
      obtain ⟨m, hym, k, hkm, hnk⟩ := hn
      have hex : ∃ j : ℕ, n ∈ E j := ⟨k, hnk⟩
      have hle : ψ E n ≤ k := by
        simp only [ψ, dite_eq_left hex]
        exact Nat.find_min' hex hnk
      change ψ E n < y n
      omega

/-- Theorem 7.3(3b) (`paper.tex:2065, 2090`): if $\mathcal{J} \cap \mathcal{K} \subseteq
\mathcal{I}$ with $\mathcal{K}$ free, then $\mathfrak{b}_s(\mathcal{I}, \mathcal{J}, \mathcal{K}) =
\mathfrak{b}(>_{\mathcal{I}} \cap (\mathcal{D}_{\mathcal{K}} \times \mathcal{D}_{\mathcal{J}}))$.
-/
theorem thm_bSubS_eq_vojtasB_gt (I J K : Order.Ideal (Set ℕ)) [K.IsFree] (hJKI : J ⊓ K ≤ I) :
    bSubS I J K = vojtasB ((gtIdealRel I).restrict (dSet K) (dSet J)) := by
  rw [thm_bSubS_eq_vojtasB_ge I J K]
  apply le_antisymm
  · rw [vojtasB_def, vojtasB_def]
    refine le_sInf ?_
    rintro c ⟨B, hB, rfl⟩
    refine sInf_le ⟨B, ?_, rfl⟩
    rw [isVojtasUnbounded_iff, VojtasRel.restrict_dom, VojtasRel.restrict_ran,
      gtIdealRel_dom, gtIdealRel_ran, univ_inter, univ_inter] at hB
    rw [isVojtasUnbounded_iff, VojtasRel.restrict_dom, VojtasRel.restrict_ran,
      geIdealRel_dom, geIdealRel_ran, univ_inter, univ_inter]
    refine ⟨hB.1, fun y hy ↦ ?_⟩
    let y' : ℕ → ℕ := fun n ↦ y n - 1
    have hy' : y' ∈ dSet J := by
      rw [mem_dSet_iff]
      intro k
      cases k with
      | zero =>
        have heq : y' ⁻¹' {0} = y ⁻¹' {0} ∪ y ⁻¹' {1} := by
          ext n
          simp only [mem_preimage, mem_singleton_iff, mem_union, y']
          omega
        rw [heq]
        exact J.sup_mem (mem_dSet_iff.mp hy 0) (mem_dSet_iff.mp hy 1)
      | succ k =>
        have heq : y' ⁻¹' {k + 1} = y ⁻¹' {k + 2} := by
          ext n
          simp only [mem_preimage, mem_singleton_iff, y']
          omega
        rw [heq]
        exact mem_dSet_iff.mp hy (k + 2)
    obtain ⟨x, hxB, hnot⟩ := hB.2 y' hy'
    rw [VojtasRel.restrict_rel, gtIdealRel_rel] at hnot
    refine ⟨x, hxB, ?_⟩
    rw [VojtasRel.restrict_rel, geIdealRel_rel]
    intro hlt
    have hzero : x ⁻¹' {0} ∩ y ⁻¹' {0} ∈ I := by
      refine hJKI ⟨?_, ?_⟩
      · exact J.lower inter_subset_right (mem_dSet_iff.mp hy 0)
      · exact K.lower inter_subset_left (mem_dSet_iff.mp (hB.1 hxB) 0)
    refine hnot (I.lower ?_ (I.sup_mem hlt hzero))
    intro n hn
    simp only [mem_ofPred_eq, y'] at hn
    simp only [mem_union, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_singleton_iff]
    omega
  · rw [vojtasB_def, vojtasB_def]
    refine le_sInf ?_
    rintro c ⟨B, hB, rfl⟩
    refine sInf_le ⟨B, ?_, rfl⟩
    rw [isVojtasUnbounded_iff, VojtasRel.restrict_dom, VojtasRel.restrict_ran,
      geIdealRel_dom, geIdealRel_ran, univ_inter, univ_inter] at hB
    rw [isVojtasUnbounded_iff, VojtasRel.restrict_dom, VojtasRel.restrict_ran,
      gtIdealRel_dom, gtIdealRel_ran, univ_inter, univ_inter]
    refine ⟨hB.1, fun y hy ↦ ?_⟩
    obtain ⟨x, hxB, hnot⟩ := hB.2 y hy
    rw [VojtasRel.restrict_rel, geIdealRel_rel] at hnot
    refine ⟨x, hxB, ?_⟩
    rw [VojtasRel.restrict_rel, gtIdealRel_rel]
    intro hle
    exact hnot (I.lower (fun n (hn : x n < y n) ↦ Nat.le_of_lt hn) hle)

end Theorem73

/-! ### 3. Section 7 Literal-Projection Erratum Counterexample (`paper.tex:1987`) -/

section LiteralProjErratum

/-- Literal projection version of a Vojtáš relation (`paper.tex:1987`): shrinks `dom` and `ran`
to elements participating in at least one related pair. -/
def VojtasRel.ofLiteralProj {α β : Type u} (R : VojtasRel α β) : VojtasRel α β where
  dom := {x ∈ R.dom | ∃ y ∈ R.ran, R.rel x y}
  ran := {y ∈ R.ran | ∃ x ∈ R.dom, R.rel x y}
  relSet := R.relSet

@[simp, grind =]
theorem VojtasRel.ofLiteralProj_dom {α β : Type u} (R : VojtasRel α β) :
    R.ofLiteralProj.dom = {x ∈ R.dom | ∃ y ∈ R.ran, R.rel x y} := by rfl

@[simp, grind =]
theorem VojtasRel.ofLiteralProj_ran {α β : Type u} (R : VojtasRel α β) :
    R.ofLiteralProj.ran = {y ∈ R.ran | ∃ x ∈ R.dom, R.rel x y} := by rfl

@[simp, grind =]
theorem VojtasRel.ofLiteralProj_rel {α β : Type u} (R : VojtasRel α β) (x : α) (y : β) :
    R.ofLiteralProj.rel x y ↔ R.rel x y := by
  rw [VojtasRel.rel_iff, VojtasRel.rel_iff]
  rfl

/-- Ideal of subsets of `ℕ` having finite intersection with a fixed set `S : Set ℕ`. -/
private def finOnIdeal (S : Set ℕ) : Order.Ideal (Set ℕ) where
  carrier := {A : Set ℕ | (A ∩ S).Finite}
  lower' := fun {_ _} hsub hB ↦ hB.subset (inter_subset_inter_left S hsub)
  nonempty' := ⟨∅, by simp⟩
  directed' := fun A hA B hB ↦ ⟨A ∪ B, by
    change ((A ∪ B) ∩ S).Finite
    rw [union_inter_distrib_right]
    exact hA.union hB, subset_union_left, subset_union_right⟩

private theorem finOnIdeal_isFree {S : Set ℕ} (hS : S.Infinite) : (finOnIdeal S).IsFree := by
  rw [Order.Ideal.isFree_iff_finite_subset_mem]
  refine ⟨⟨?_⟩, fun A hA ↦ hA.subset inter_subset_left⟩
  intro htop
  have huniv : (Set.univ : Set ℕ) ∈ finOnIdeal S :=
    SetLike.mem_coe.mp (htop ▸ mem_univ Set.univ)
  change (Set.univ ∩ S).Finite at huniv
  rw [univ_inter] at huniv
  exact hS huniv

/-- Counterexample witnessing the literal-projection erratum in Section 7 (`paper.tex:1987`):
for `I = Fin`, `K = {S | (S ∩ Odd).Finite}`, and `J = {S | (S ∩ Even).Finite}`, all three ideals
are free, `bSubS I J K = 1` and `vojtasB ((geIdealRel I).restrict (dSet K) (dSet J)) = 1`, whereas
passing to the literal projection domain/range raises the bounding number to at least `ℵ₀`. -/
theorem erratum_sec7_literal_proj_counterexample :
    ∃ (I J K : Order.Ideal (Set ℕ)), I.IsFree ∧ J.IsFree ∧ K.IsFree ∧
      bSubS I J K = 1 ∧
      vojtasB ((geIdealRel I).restrict (dSet K) (dSet J)) = 1 ∧
      (ℵ₀ : WithTop Cardinal.{0}) ≤
        vojtasB (((geIdealRel I).restrict (dSet K) (dSet J)).ofLiteralProj) ∧
      vojtasB (((geIdealRel I).restrict (dSet K) (dSet J)).ofLiteralProj) ≠ bSubS I J K := by
  classical
  let I : Order.Ideal (Set ℕ) := Order.Ideal.finite ℕ
  let J : Order.Ideal (Set ℕ) := finOnIdeal {n : ℕ | Even n}
  let K : Order.Ideal (Set ℕ) := finOnIdeal {n : ℕ | Odd n}
  have hEvenInf : ({n : ℕ | Even n} : Set ℕ).Infinite :=
    infinite_of_injective_forall_mem (f := fun k : ℕ ↦ 2 * k)
      (fun a b hab ↦ by dsimp only at hab; omega) (fun k ↦ ⟨k, by omega⟩)
  have hOddInf : ({n : ℕ | Odd n} : Set ℕ).Infinite :=
    infinite_of_injective_forall_mem (f := fun k : ℕ ↦ 2 * k + 1)
      (fun a b hab ↦ by dsimp only at hab; omega) (fun k ↦ ⟨k, rfl⟩)
  have hI : I.IsFree := Order.Ideal.isFree_finite_nat
  have hJ : J.IsFree := finOnIdeal_isFree hEvenInf
  have hK : K.IsFree := finOnIdeal_isFree hOddInf
  let R : VojtasRel (ℕ → ℕ) (ℕ → ℕ) := (geIdealRel I).restrict (dSet K) (dSet J)
  have hR_one : vojtasB R = 1 := by
    apply le_antisymm
    · rw [vojtasB_def]
      let x₀ : ℕ → ℕ := fun n ↦ if Even n then 0 else n
      have hx₀K : x₀ ∈ dSet K := by
        rw [mem_dSet_iff]
        intro k
        change (x₀ ⁻¹' {k} ∩ {n : ℕ | Odd n}).Finite
        refine (finite_singleton k).subset ?_
        rintro n ⟨hnk, hodd⟩
        simp only [mem_preimage, mem_singleton_iff, x₀] at hnk
        have hneven : ¬ Even n := Nat.not_even_iff_odd.mpr hodd
        rw [ite_eq_right hneven] at hnk
        exact hnk
      have hunb : IsVojtasUnbounded R {x₀} := by
        rw [isVojtasUnbounded_iff]
        refine ⟨by simp [R, hx₀K], fun y hy ↦ ?_⟩
        simp only [R, VojtasRel.restrict_ran, geIdealRel_ran, univ_inter] at hy
        refine ⟨x₀, mem_singleton x₀, ?_⟩
        simp only [R, VojtasRel.restrict_rel, geIdealRel_rel]
        change {n : ℕ | x₀ n < y n} ∉ Order.Ideal.finite ℕ
        rw [Order.Ideal.mem_finite]
        have hfin : (y ⁻¹' {0} ∩ {n : ℕ | Even n}).Finite := mem_dSet_iff.mp hy 0
        refine (hEvenInf.sdiff hfin).mono ?_
        rintro n ⟨heven, hnot0⟩
        have hy0 : y n ≠ 0 := fun h0 ↦ hnot0 ⟨h0, heven⟩
        change (if Even n then 0 else n) < y n
        split_ifs with h
        · omega
        · exact absurd heven h
      have hcard : (#({x₀} : Set (ℕ → ℕ)) : WithTop Cardinal.{0}) = 1 := by
        simp
      rw [← hcard]
      exact sInf_le ⟨{x₀}, hunb, rfl⟩
    · rw [vojtasB_def]
      refine le_sInf ?_
      rintro c ⟨B, hB, rfl⟩
      rw [isVojtasUnbounded_iff] at hB
      have hidJ : (id : ℕ → ℕ) ∈ R.ran := by
        simp only [R, VojtasRel.restrict_ran, geIdealRel_ran, univ_inter, mem_dSet_iff]
        intro k
        exact hJ.singleton_mem k
      obtain ⟨x, hxB, _⟩ := hB.2 id hidJ
      have hne : (#B : Cardinal.{0}) ≠ 0 := Cardinal.mk_ne_zero_iff.mpr ⟨⟨x, hxB⟩⟩
      exact WithTop.coe_le_coe.mpr (Cardinal.one_le_iff_ne_zero.mpr hne)
  have hbSubS_one : bSubS I J K = 1 := by
    rw [thm_bSubS_eq_vojtasB_ge I J K, hR_one]
  have haleph : (ℵ₀ : WithTop Cardinal.{0}) ≤ vojtasB R.ofLiteralProj := by
    rw [vojtasB_def]
    refine le_sInf ?_
    rintro c ⟨B, hB, rfl⟩
    have hBinf : B.Infinite := by
      intro hBfin
      rw [isVojtasUnbounded_iff] at hB
      have hBfinI : ∀ x ∈ B, x ∈ dSet I := by
        intro x hxB
        have hxdom := hB.1 hxB
        simp only [VojtasRel.ofLiteralProj_dom, R, VojtasRel.restrict_dom, VojtasRel.restrict_ran,
          VojtasRel.restrict_rel, geIdealRel_dom, geIdealRel_ran, geIdealRel_rel, univ_inter,
          mem_ofPred_eq] at hxdom
        obtain ⟨hxK, y, hyJ, hltFin⟩ := hxdom
        rw [Order.Ideal.mem_finite] at hltFin
        rw [mem_dSet_iff]
        intro k
        change x ⁻¹' {k} ∈ Order.Ideal.finite ℕ
        rw [Order.Ideal.mem_finite]
        have h1 : (x ⁻¹' {k} ∩ {n : ℕ | Odd n}).Finite := mem_dSet_iff.mp hxK k
        have h2 : ({n : ℕ | y n ≤ k} ∩ {n : ℕ | Even n}).Finite :=
          mem_dSet_iff_sublevel.mp hyJ k
        refine ((hltFin.union h1).union h2).subset ?_
        intro n hnk
        simp only [mem_preimage, mem_singleton_iff] at hnk
        by_cases hev : Even n
        · by_cases hlt : x n < y n
          · exact Or.inl (Or.inl hlt)
          · exact Or.inr ⟨by change y n ≤ k; omega, hev⟩
        · exact Or.inl (Or.inr ⟨hnk, Nat.odd_iff.mpr (by
            have := Nat.even_or_odd n
            rcases this with h | h
            · exact absurd h hev
            · exact Nat.odd_iff.mp h)⟩)
      let S : Finset (ℕ → ℕ) := insert (id : ℕ → ℕ) hBfin.toFinset
      have hSne : S.Nonempty := Finset.insert_nonempty (id : ℕ → ℕ) hBfin.toFinset
      let y : ℕ → ℕ := fun n ↦ S.inf' hSne (fun x ↦ x n)
      have hyI : y ∈ dSet I := by
        rw [mem_dSet_iff]
        intro k
        change y ⁻¹' {k} ∈ Order.Ideal.finite ℕ
        rw [Order.Ideal.mem_finite]
        have hSfin : (⋃ x ∈ (S : Set (ℕ → ℕ)), x ⁻¹' {k}).Finite := by
          refine S.finite_toSet.biUnion fun x hx ↦ ?_
          rw [Finset.mem_coe, Finset.mem_insert, Set.Finite.mem_toFinset] at hx
          rcases hx with rfl | hxB
          · exact finite_singleton k
          · exact Order.Ideal.mem_finite.mp (mem_dSet_iff.mp (hBfinI x hxB) k)
        refine hSfin.subset ?_
        intro n hny
        simp only [mem_preimage, mem_singleton_iff, y] at hny
        obtain ⟨x, hxS, hxeq⟩ := Finset.exists_mem_eq_inf' hSne (fun x ↦ x n)
        exact mem_biUnion hxS (by simp [← hxeq, hny])
      have hyJ : y ∈ dSet J := by
        rw [mem_dSet_iff]
        exact fun k ↦ hJ.finite_mem (Order.Ideal.mem_finite.mp (mem_dSet_iff.mp hyI k))
      have hyK : y ∈ dSet K := by
        rw [mem_dSet_iff]
        exact fun k ↦ hK.finite_mem (Order.Ideal.mem_finite.mp (mem_dSet_iff.mp hyI k))
      have hyran : y ∈ R.ofLiteralProj.ran := by
        simp only [VojtasRel.ofLiteralProj_ran, R, VojtasRel.restrict_dom, VojtasRel.restrict_ran,
          VojtasRel.restrict_rel, geIdealRel_dom, geIdealRel_ran, geIdealRel_rel, univ_inter,
          mem_ofPred_eq]
        refine ⟨hyJ, y, hyK, ?_⟩
        have hemp : {n : ℕ | y n < y n} = ∅ := by ext n; simp
        rw [hemp]
        exact I.bot_mem
      obtain ⟨x, hxB, hnot⟩ := hB.2 y hyran
      simp only [VojtasRel.ofLiteralProj_rel, R, VojtasRel.restrict_rel, geIdealRel_rel] at hnot
      have hemp : {n : ℕ | x n < y n} = ∅ := by
        ext n
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
        have hxS : x ∈ S := Finset.mem_insert_of_mem (hBfin.mem_toFinset.mpr hxB)
        exact Finset.inf'_le (fun f ↦ f n) hxS
      rw [hemp] at hnot
      exact hnot I.bot_mem
    have : Infinite B := hBinf.to_subtype
    exact WithTop.coe_le_coe.mpr (Cardinal.aleph0_le_mk B)
  have hne : vojtasB R.ofLiteralProj ≠ bSubS I J K := by
    rw [hbSubS_one]
    intro heq
    rw [heq] at haleph
    exact not_lt_of_ge haleph (WithTop.coe_lt_coe.mpr Cardinal.one_lt_aleph0)
  exact ⟨I, J, K, hI, hJ, hK, hbSubS_one, hR_one, haleph, hne⟩

end LiteralProjErratum

/-! ### 4. Lemma 8.1: Concrete Sequences on Baire and Cantor Spaces (`paper.tex:2108-2299`) -/

section Lemma81

/-- The concrete continuous sequence $f_n(x) = \frac{1}{x(n)+1}$ on Baire space $\omega^\omega$
(Lemma 8.1(1) and (3), `paper.tex:2115, 2135`). -/
noncomputable def baireRecip (n : ℕ) (x : ℕ → ℕ) : ℝ :=
  1 / ((x n : ℝ) + 1)

@[simp, grind =]
theorem baireRecip_apply (n : ℕ) (x : ℕ → ℕ) :
    baireRecip n x = 1 / ((x n : ℝ) + 1) := by rfl

/-- Continuity of `baireRecip n : (ℕ → ℕ) → ℝ` for every `n : ℕ`. -/
theorem continuous_baireRecip (n : ℕ) : Continuous (baireRecip n) := by
  have hfun : baireRecip n = fun x : ℕ → ℕ ↦ (1 : ℝ) / ((x n : ℝ) + 1) := by
    ext x
    exact baireRecip_apply n x
  rw [hfun]
  refine continuous_const.div ?_ (fun x ↦ by positivity)
  exact ((continuous_of_discreteTopology.comp (continuous_apply n)).add continuous_const)

/-- The concrete continuous sequence $g_n(x) = x(n)$ on Cantor space $2^\omega$
(Lemma 8.1(2), `paper.tex:2125-2126`). -/
noncomputable def cantorCoord (n : ℕ) (x : ℕ → Bool) : ℝ :=
  if x n then 1 else 0

@[simp, grind =]
theorem cantorCoord_apply (n : ℕ) (x : ℕ → Bool) :
    cantorCoord n x = if x n then 1 else 0 := by rfl

/-- Continuity of `cantorCoord n : (ℕ → Bool) → ℝ` for every `n : ℕ`. -/
theorem continuous_cantorCoord (n : ℕ) : Continuous (cantorCoord n) := by
  have hfun : cantorCoord n =
      (fun b : Bool ↦ if b then (1 : ℝ) else 0) ∘ (fun x : ℕ → Bool ↦ x n) := by
    ext x
    exact cantorCoord_apply n x
  rw [hfun]
  exact continuous_of_discreteTopology.comp (continuous_apply n)

private theorem baireRecip_pos (n : ℕ) (x : ℕ → ℕ) : 0 < baireRecip n x := by
  rw [baireRecip_apply]
  positivity

private theorem abs_baireRecip (n : ℕ) (x : ℕ → ℕ) :
    |baireRecip n x| = 1 / ((x n : ℝ) + 1) := by
  rw [abs_of_pos (baireRecip_pos n x), baireRecip_apply]

/-- Lemma 8.1(1)(a) (`paper.tex:2119, 2146-2149`): for every $x \in \omega^\omega$,
$f_n(x) \to^{\mathcal{I}} 0 \iff x \in \mathcal{D}_{\mathcal{I}}$. -/
theorem lem_baireRecip_pointwise_iff (I : Order.Ideal (Set ℕ)) (x : ℕ → ℕ) :
    IdealTendstoZero I (fun n ↦ baireRecip n x) ↔ x ∈ dSet I := by
  rw [idealTendstoZero_iff, mem_dSet_iff_sublevel]
  constructor
  · intro hx k
    have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    have hmem := hx (1 / ((k : ℝ) + 1)) hpos
    refine I.lower ?_ hmem
    intro n hn
    change x n ≤ k at hn
    change |baireRecip n x| ≥ 1 / ((k : ℝ) + 1)
    rw [abs_baireRecip]
    have hle : (x n : ℝ) + 1 ≤ (k : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hn 1
    exact one_div_le_one_div_of_le (by positivity) hle
  · intro hx ε hε
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    refine I.lower ?_ (hx k)
    intro n hn
    change |baireRecip n x| ≥ ε at hn
    rw [abs_baireRecip] at hn
    change x n ≤ k
    by_contra hlt
    have hge : (k : ℝ) + 1 ≤ (x n : ℝ) + 1 := by
      have : k + 1 ≤ x n := Nat.lt_of_not_le hlt
      exact_mod_cast le_trans this (Nat.le_succ (x n))
    have hdiv : 1 / ((x n : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) hge
    linarith

/-- Lemma 8.1(1)(b) (`paper.tex:2120, 2151-2165`): for $X \subseteq \mathcal{D}_{\mathcal{I}}$ and
a free ideal $\mathcal{K}$, $f_n \restriction X \to^{\mathcal{K}\text{-}\sigma\text{-u}} 0$ iff
$X$ is bounded in $\succeq \cap (\mathcal{D}_{\mathcal{I}} \times \mathcal{D}_{\mathcal{K}})$. -/
theorem lem_baireRecip_sigmaUniform_iff (I K : Order.Ideal (Set ℕ)) [K.IsFree]
    {X : Set (ℕ → ℕ)} (hX : X ⊆ dSet I) :
    TendstoIdealSigmaUniform K (seqRestrict baireRecip X) ↔
      IsVojtasBounded ((succeqRel ℕ).restrict (dSet I) (dSet K)) X := by
  constructor
  · intro hsu
    rw [isVojtasBounded_iff, VojtasRel.restrict_dom, VojtasRel.restrict_ran,
      succeqRel_dom, succeqRel_ran, univ_inter, univ_inter]
    refine ⟨hX, ?_⟩
    rw [tendstoIdealSigmaUniform_iff] at hsu
    obtain ⟨Xk, hcov, hunif⟩ := hsu
    let Amk : ℕ → ℕ → Set ℕ := fun m k ↦
      {n : ℕ | ∃ x ∈ Xk m, |seqRestrict baireRecip X n x| ≥ 1 / ((k : ℝ) + 1)}
    have hAmk : ∀ m k : ℕ, Amk m k ∈ K := fun m k ↦ hunif m (1 / ((k : ℝ) + 1)) (by positivity)
    let Ak : ℕ → Set ℕ := fun k ↦ ⋃ i ≤ k, Amk i k
    have hAk : ∀ k : ℕ, Ak k ∈ K := by
      intro k
      induction k with
      | zero =>
        have heq : Ak 0 = Amk 0 0 := by ext n; simp [Ak]
        rw [heq]
        exact hAmk 0 0
      | succ k _ =>
        have hstep : ∀ r : ℕ, (⋃ i ≤ r, Amk i (k + 1)) ∈ K := by
          intro r
          induction r with
          | zero =>
            have heq : (⋃ i ≤ 0, Amk i (k + 1)) = Amk 0 (k + 1) := by ext n; simp
            rw [heq]
            exact hAmk 0 (k + 1)
          | succ r ihr =>
            have heq : (⋃ i ≤ r + 1, Amk i (k + 1)) =
                (⋃ i ≤ r, Amk i (k + 1)) ∪ Amk (r + 1) (k + 1) := by
              ext n
              simp only [mem_iUnion, mem_union]
              constructor
              · rintro ⟨i, hi, hni⟩
                rcases Nat.le_succ_iff.mp hi with h | rfl
                · exact Or.inl ⟨i, h, hni⟩
                · exact Or.inr hni
              · rintro (⟨i, hi, hni⟩ | hn)
                · exact ⟨i, Nat.le_succ_of_le hi, hni⟩
                · exact ⟨r + 1, le_refl _, hn⟩
            rw [heq]
            exact K.sup_mem ihr (hAmk (r + 1) (k + 1))
        exact hstep (k + 1)
    let g : ℕ → ℕ := funcFromSeq Ak
    have hg : g ∈ dSet K := funcFromSeq_mem_dSet hAk
    refine ⟨g, hg, fun x hxX ↦ ?_⟩
    rw [VojtasRel.restrict_rel, succeqRel_rel, succeqPred_iff]
    obtain ⟨m, hxm⟩ := mem_iUnion.mp (hcov ▸ mem_univ (⟨x, hxX⟩ : X))
    refine (finite_le_nat m).subset ?_
    rintro m' ⟨n, hxn, hm'g⟩
    by_contra hlt
    have hmm' : m ≤ m' := Nat.le_of_lt (Nat.lt_of_not_le hlt)
    have hnnot : n ∉ Ak m' := fun hnA ↦ not_lt_of_ge (funcFromSeq_le_of_mem hnA) hm'g
    have hnAm' : n ∈ Amk m m' := by
      refine ⟨⟨x, hxX⟩, hxm, ?_⟩
      rw [seqRestrict_apply, abs_baireRecip]
      have hle : (x n : ℝ) + 1 ≤ (m' : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hxn 1
      exact one_div_le_one_div_of_le (by positivity) hle
    exact hnnot (mem_iUnion.mpr ⟨m, mem_iUnion.mpr ⟨hmm', hnAm'⟩⟩)
  · intro hbd
    rw [isVojtasBounded_iff, VojtasRel.restrict_dom, VojtasRel.restrict_ran,
      succeqRel_dom, succeqRel_ran, univ_inter, univ_inter] at hbd
    obtain ⟨_, g, hgK, hgb⟩ := hbd
    rw [tendstoIdealSigmaUniform_iff]
    let Xk : ℕ → Set X := fun m ↦ {x : X | ∀ n r : ℕ, x.1 n ≤ r → r < g n → r < m}
    refine ⟨Xk, ?_, fun m ε hε ↦ ?_⟩
    · ext x
      simp only [mem_iUnion, mem_univ, iff_true, Xk, mem_ofPred_eq]
      have hfin : {r : ℕ | ∃ n : ℕ, x.1 n ≤ r ∧ r < g n}.Finite := by
        simpa [VojtasRel.restrict_rel, succeqRel_rel, succeqPred_iff] using hgb x.1 x.2
      obtain ⟨M, hM⟩ := hfin.bddAbove
      exact ⟨M + 1, fun n r h1 h2 ↦ Nat.lt_succ_of_le (hM ⟨n, h1, h2⟩)⟩
    · obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
      have hsub : {n : ℕ | g n ≤ max m k} ∈ K := mem_dSet_iff_sublevel.mp hgK (max m k)
      refine K.lower ?_ hsub
      rintro n ⟨x, hxXm, hge⟩
      rw [seqRestrict_apply, abs_baireRecip] at hge
      change g n ≤ max m k
      by_contra hgt
      have hgm : m < g n := lt_of_le_of_lt (le_max_left m k) (Nat.lt_of_not_le hgt)
      have hgk : k < g n := lt_of_le_of_lt (le_max_right m k) (Nat.lt_of_not_le hgt)
      have hgx : g n ≤ x.1 n := by
        by_contra hlt
        have hr : g n - 1 < m := hxXm n (g n - 1) (by omega) (by omega)
        omega
      have hkx : (k : ℝ) + 1 ≤ (x.1 n : ℝ) + 1 := by
        exact_mod_cast Nat.add_le_add_right (le_trans (Nat.le_of_lt hgk) hgx) 1
      have hdiv : 1 / ((x.1 n : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) hkx
      linarith

/-- Lemma 8.1(2)(a) (`paper.tex:2129, 2168-2193`): for $X \subseteq 2^\omega$ and a free ideal
$\mathcal{J}$, $g_n \restriction X \to^{\mathcal{J}\text{-qn}} 0 \iff X \subseteq
\mathcal{C}_{\mathcal{J}}$. -/
theorem lem_cantorCoord_quasiNormal_iff (J : Order.Ideal (Set ℕ)) [hJ : J.IsFree]
    (X : Set (ℕ → Bool)) :
    TendstoIdealQuasiNormal J (seqRestrict cantorCoord X) ↔ X ⊆ cSet J := by
  rw [tendstoIdealQuasiNormal_iff]
  constructor
  · rintro ⟨ε, _, hε0, hdom⟩ x hxX
    rw [mem_cSet_iff]
    have hA : {n : ℕ | |ε n| ≥ 1 / 2} ∈ J := (idealTendstoZero_iff.mp hε0) (1 / 2) (by norm_num)
    refine J.lower ?_ (J.sup_mem (hdom ⟨x, hxX⟩) hA)
    intro n hn
    change x n = true at hn
    by_cases hle : ε n ≤ 1
    · left
      change |seqRestrict cantorCoord X n ⟨x, hxX⟩| ≥ ε n
      simp only [seqRestrict_apply, cantorCoord_apply, hn, ↓reduceIte, abs_one]
      exact hle
    · right
      change |ε n| ≥ 1 / 2
      rw [abs_of_pos (by linarith)]
      linarith
  · intro hX
    let ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
    refine ⟨ε, fun n ↦ by positivity, ?_, fun x ↦ ?_⟩
    · rw [idealTendstoZero_iff]
      intro δ hδ
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
      refine hJ.finite_mem ((finite_le_nat k).subset ?_)
      intro n hn
      change |ε n| ≥ δ at hn
      rw [abs_of_pos (by positivity : 0 < ε n)] at hn
      change n ≤ k
      by_contra hgt
      have hle : (k : ℝ) + 1 ≤ (n : ℝ) + 1 := by
        exact_mod_cast Nat.add_le_add_right (Nat.le_of_lt (Nat.lt_of_not_le hgt)) 1
      have hdiv : 1 / ((n : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) hle
      linarith
    · refine J.lower ?_ (mem_cSet_iff.mp (hX x.2))
      intro n hn
      change |seqRestrict cantorCoord X n x| ≥ ε n at hn
      change x.1 n = true
      rw [seqRestrict_apply, cantorCoord_apply] at hn
      cases hx : x.1 n
      · simp only [hx, Bool.false_eq_true, ↓reduceIte, abs_zero] at hn
        have hpos : 0 < ε n := by positivity
        linarith
      · rfl

/-- Lemma 8.1(2)(b) (`paper.tex:2130, 2197-2230`): for $X \subseteq \mathcal{C}_{\mathcal{J}}$,
$g_n \restriction X \to^{\mathcal{K}\text{-}\sigma\text{-u}} 0$ iff $X$ is bounded in
$\le^\omega \cap (\mathcal{C}_{\mathcal{J}} \times (\mathcal{C}_{\mathcal{K}})^\omega)$. -/
theorem lem_cantorCoord_sigmaUniform_iff (J K : Order.Ideal (Set ℕ))
    {X : Set (ℕ → Bool)} (hX : X ⊆ cSet J) :
    TendstoIdealSigmaUniform K (seqRestrict cantorCoord X) ↔
      IsVojtasBounded ((leOmegaRel ℕ).restrict (cSet J) (cSetSeq K)) X := by
  rw [tendstoIdealSigmaUniform_iff, isVojtasBounded_iff, VojtasRel.restrict_dom,
    VojtasRel.restrict_ran, leOmegaRel_dom, leOmegaRel_ran, univ_inter, univ_inter]
  constructor
  · rintro ⟨Xk, hcov, hunif⟩
    refine ⟨hX, ?_⟩
    let Ak : ℕ → Set ℕ := fun k ↦
      {n : ℕ | ∃ x ∈ Xk k, |seqRestrict cantorCoord X n x| ≥ 1 / 2}
    have hAk : ∀ k : ℕ, Ak k ∈ K := fun k ↦ hunif k (1 / 2) (by norm_num)
    let y : ℕ → ℕ → Bool := fun k ↦ setToBool (Ak k)
    have hy : y ∈ cSetSeq K := mem_cSetSeq_iff.mpr fun k ↦ setToBool_mem_cSet_iff.mpr (hAk k)
    refine ⟨y, hy, fun x hxX ↦ ?_⟩
    rw [VojtasRel.restrict_rel, leOmegaRel_rel]
    obtain ⟨k, hxk⟩ := mem_iUnion.mp (hcov ▸ mem_univ (⟨x, hxX⟩ : X))
    refine ⟨k, fun n ↦ ?_⟩
    cases hxn : x n
    · exact Bool.false_le _
    · have hnAk : n ∈ Ak k := by
        refine ⟨⟨x, hxX⟩, hxk, ?_⟩
        simp only [seqRestrict_apply, cantorCoord_apply, hxn, ↓reduceIte, abs_one]
        norm_num
      have hyn : y k n = true := by
        classical
        simp [y, setToBool, hnAk]
      rw [hyn]
  · rintro ⟨_, y, hy, hyb⟩
    let Xk : ℕ → Set X := fun k ↦ {x : X | ∀ n : ℕ, x.1 n ≤ y k n}
    refine ⟨Xk, ?_, fun k ε hε ↦ ?_⟩
    · ext x
      simp only [mem_iUnion, mem_univ, iff_true, Xk, mem_ofPred_eq]
      have hx := hyb x.1 x.2
      rwa [VojtasRel.restrict_rel, leOmegaRel_rel] at hx
    · refine K.lower ?_ (mem_cSet_iff.mp (mem_cSetSeq_iff.mp hy k))
      rintro n ⟨x, hxk, hge⟩
      rw [seqRestrict_apply, cantorCoord_apply] at hge
      change y k n = true
      cases hxn : x.1 n
      · simp only [hxn, Bool.false_eq_true, ↓reduceIte, abs_zero] at hge
        linarith
      · have hle := hxk n
        rw [hxn] at hle
        exact Bool.eq_true_of_true_le hle

/-- Lemma 8.1(3)(a) (`paper.tex:2138, 2232`): pointwise characterization for $h_n = f_n$. -/
theorem lem_baireRecip_pointwise_iff' (I : Order.Ideal (Set ℕ)) (x : ℕ → ℕ) :
    IdealTendstoZero I (fun n ↦ baireRecip n x) ↔ x ∈ dSet I := by
  exact lem_baireRecip_pointwise_iff I x

/-- Lemma 8.1(3)(b) (`paper.tex:2139, 2236-2299`): for $X \subseteq \mathcal{D}_{\mathcal{I}}$,
$h_n \restriction X \to^{\mathcal{J}\text{-qn}} 0$ iff $X$ is bounded in
$\ge_{\mathcal{J}} \cap (\mathcal{D}_{\mathcal{I}} \times \mathcal{D}_{\mathcal{J}})$. -/
theorem lem_baireRecip_quasiNormal_iff (I J : Order.Ideal (Set ℕ))
    {X : Set (ℕ → ℕ)} (hX : X ⊆ dSet I) :
    TendstoIdealQuasiNormal J (seqRestrict baireRecip X) ↔
      IsVojtasBounded ((geIdealRel J).restrict (dSet I) (dSet J)) X := by
  rw [tendstoIdealQuasiNormal_iff, isVojtasBounded_iff, VojtasRel.restrict_dom,
    VojtasRel.restrict_ran, geIdealRel_dom, geIdealRel_ran, univ_inter, univ_inter]
  constructor
  · rintro ⟨ε, hpos, hε0, hdom⟩
    refine ⟨hX, ?_⟩
    let y : ℕ → ℕ := fun n ↦ ⌊1 / ε n - 1⌋₊
    have hyJ : y ∈ dSet J := by
      rw [mem_dSet_iff_sublevel]
      intro k
      have hmem := (idealTendstoZero_iff.mp hε0) (1 / ((k : ℝ) + 2)) (by positivity)
      refine J.lower ?_ hmem
      intro n hn
      change ⌊1 / ε n - 1⌋₊ ≤ k at hn
      change |ε n| ≥ 1 / ((k : ℝ) + 2)
      rw [abs_of_pos (hpos n)]
      have hlt : 1 / ε n - 1 < (k : ℝ) + 1 := by
        have hfl := Nat.lt_floor_add_one (1 / ε n - 1)
        have hle : (⌊1 / ε n - 1⌋₊ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hn
        linarith
      have hlt' : 1 / ε n < (k : ℝ) + 2 := by linarith
      have hmul : 1 < ((k : ℝ) + 2) * ε n := by
        have := (div_lt_iff₀ (hpos n)).mp hlt'
        linarith
      exact le_of_lt ((div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 2)).mpr (by linarith))
    refine ⟨y, hyJ, fun x hxX ↦ ?_⟩
    rw [VojtasRel.restrict_rel, geIdealRel_rel]
    refine J.lower ?_ (hdom ⟨x, hxX⟩)
    intro n hn
    change x n < ⌊1 / ε n - 1⌋₊ at hn
    change |seqRestrict baireRecip X n ⟨x, hxX⟩| ≥ ε n
    rw [seqRestrict_apply, abs_baireRecip]
    have hnn : 0 ≤ 1 / ε n - 1 := by
      by_contra hneg
      have hfl : ⌊1 / ε n - 1⌋₊ = 0 := Nat.floor_of_nonpos (le_of_not_ge hneg)
      omega
    have hlt : (x n : ℝ) < 1 / ε n - 1 := by
      have h1 : (x n : ℝ) + 1 ≤ (⌊1 / ε n - 1⌋₊ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hn
      have h2 : (⌊1 / ε n - 1⌋₊ : ℝ) ≤ 1 / ε n - 1 := Nat.floor_le hnn
      linarith
    have hlt' : (x n : ℝ) + 1 < 1 / ε n := by linarith
    have hmul : ((x n : ℝ) + 1) * ε n < 1 := by
      have := (lt_div_iff₀ (hpos n)).mp hlt'
      linarith
    exact le_of_lt ((lt_div_iff₀ (by positivity : (0 : ℝ) < (x n : ℝ) + 1)).mpr (by linarith))
  · rintro ⟨_, y, hyJ, hyb⟩
    let ε : ℕ → ℝ := fun n ↦ 1 / ((y n : ℝ) + 1 / 2)
    refine ⟨ε, fun n ↦ by positivity, ?_, fun x ↦ ?_⟩
    · rw [idealTendstoZero_iff]
      intro δ hδ
      obtain ⟨k, hk⟩ := exists_nat_gt (1 / δ)
      refine J.lower ?_ (mem_dSet_iff_sublevel.mp hyJ k)
      intro n hn
      change |ε n| ≥ δ at hn
      rw [abs_of_pos (by positivity : 0 < ε n)] at hn
      change y n ≤ k
      have hmul : δ * ((y n : ℝ) + 1 / 2) ≤ 1 := by
        have := (le_div_iff₀ (by positivity : (0 : ℝ) < (y n : ℝ) + 1 / 2)).mp hn
        linarith
      have hle : (y n : ℝ) + 1 / 2 ≤ 1 / δ := (le_div_iff₀ hδ).mpr (by linarith)
      have hlt : (y n : ℝ) < (k : ℝ) := by linarith
      exact Nat.le_of_lt (by exact_mod_cast hlt)
    · have hx := hyb x.1 x.2
      rw [VojtasRel.restrict_rel, geIdealRel_rel] at hx
      refine J.lower ?_ hx
      intro n hn
      change |seqRestrict baireRecip X n x| ≥ ε n at hn
      rw [seqRestrict_apply, abs_baireRecip] at hn
      change x.1 n < y n
      have hle : (x.1 n : ℝ) + 1 ≤ (y n : ℝ) + 1 / 2 := by
        have hpos1 : (0 : ℝ) < (x.1 n : ℝ) + 1 := by positivity
        have hpos2 : (0 : ℝ) < (y n : ℝ) + 1 / 2 := by positivity
        have hmul := (div_le_div_iff₀ hpos2 hpos1).mp hn
        linarith
      have hlt : (x.1 n : ℝ) < (y n : ℝ) := by linarith
      exact_mod_cast hlt

end Lemma81

end Papers.arxiv_2308_09557
