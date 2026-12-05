module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Marrelec, A. Giron, "Inferring the
   finest pattern of mutual independence from data", arXiv:2306.12984 (v1),
   https://arxiv.org/abs/2306.12984v1, DOI: https://doi.org/10.1007/s00362-023-01455-8. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.BlockGaussian
public import Papers.arxiv_2306_12984.Defs
public import Papers.arxiv_2306_12984.MutualIndependence

import PaperLib.Combinatorics.Enumerative.AssociatedStirling

/-!
# Dichotomic Independence, Bipartition Characterization, and Gaussian Criteria

This module formalizes Sections 3.1–3.2, Appendix C, and the Gaussian block-diagonality
characterization of dichotomic independence (Section 3.3.1, lines 350–356)
of G. Marrelec and A. Giron, *Inferring the finest pattern of mutual independence from data*,
`arXiv:2306.12984v1` (DOI `10.1007/s00362-023-01455-8`, *Statistical Papers* 65, 1677–1702
(2024)), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Dichotomic independence as 2-block mutual independence (Definition 3, Equation
   `\label{eq:dicho}`, Section 3.1)**:
   - `isMutualIndep_coatom_iff_isSubsetDichotomicIndep`: for any nontrivial subset $a \subset N$
     ($a \neq \emptyset$ and $a^c \neq \emptyset$), mutual independence along the coatom
     $a \mid a^c$ in `Setoid.Partitions N` is equivalent to `IsSubsetDichotomicIndep X P a`
     ($X_a \perp X_{a^c}$), with finite-partition forms `isFinMutualIndep_splitPartition_iff` and
     `isFinMutualIndep_twoBlock_iff`.
   - `card_twoBlockPartitions_eq_stirling`: for `1 ≤ Fintype.card N`, the cardinality of
     $\Omega_2(N)$ equals $2^{|N|-1} - 1 = \genfrac{\{}{\}}{0pt}{}{|N|}{2}$.
2. **Characterization and enumeration of $\Delta(X)$ (Proposition 2 `\label{pr}`, Equation
   `\label{eq:def:Delta}`, Section 3.2)**:
   - `dichotomicIndepSet_eq_mutualIndepSet_inter`, `dichotomicIndepSet_eq_upper_coatoms`, and
     `finDichotomicIndepSet_eq_filter_le`: $\Delta(X) = \Pi(X) \cap \Omega_2(N)$ consists of all
     2-block partitions coarsening $\mu(X)$.
   - `finDichotomicIndepSetEquivTwoBlockParts` and `card_finDichotomicIndepSet`: $\Delta(X)$ is in
     explicit bijection with the bipartitions of the $k$ blocks of $\mu(X)$, giving
     $|\Delta(X)| = 2^{k-1} - 1 = \genfrac{\{}{\}}{0pt}{}{k}{2}$.
3. **Exact reconstruction of $\mu(X)$ from $\Delta(X)$ (Theorem 2 `\label{th:Delta}`, Appendix C
   `\label{an:th:Delta}`, lines 320–327 & 654–661)**:
   - `finestMutualIndep_eq_sInf_dichotomicIndepSet` and
     `finFinestMutualIndep_eq_inf_finDichotomicIndepSet`:
     $\mu(X) = \bigwedge_{\delta \in \Delta(X)} \delta$.
   - `finestMutualIndep_rel_iff_forall_dichotomic`: two indices lie in the same block of $\mu(X)$
     if and only if they lie in the same block of every $\delta \in \Delta(X)$.
4. **Gaussian characterization of dichotomic independence (Section 3.3.1, lines 350–356)**:
   - `gaussian_isSubsetDichotomicIndep_iff_offBlock_zero` and
     `gaussian_isSubsetDichotomicIndep_iff_klDiv_zero`: for $X \sim \mathcal{N}(m, S)$ with
     $S > 0$, $X_s \perp X_{s^c}$ holds iff the off-block covariance $S_{s, s^c} = 0$,
     equivalently $D_{\mathrm{KL}}(\mathcal{N}(m, S) \,\|\, \mathcal{N}(m, S_{s \mid s^c})) = 0$.

## Main declarations

- `Papers.arxiv_2306_12984.isCoatom_orderIso_ker_mem`,
  `Papers.arxiv_2306_12984.isMutualIndep_coatom_iff_isSubsetDichotomicIndep`,
  `Papers.arxiv_2306_12984.isFinMutualIndep_splitPartition_iff`,
  `Papers.arxiv_2306_12984.isFinMutualIndep_twoBlock_iff`,
  `Papers.arxiv_2306_12984.card_twoBlockPartitions_eq_stirling`: Definition 3 and 2-block
  enumeration.
- `Papers.arxiv_2306_12984.dichotomicIndepSet_eq_mutualIndepSet_inter`,
  `Papers.arxiv_2306_12984.dichotomicIndepSet_eq_upper_coatoms`,
  `Papers.arxiv_2306_12984.finDichotomicIndepSet_eq_filter_le`,
  `Papers.arxiv_2306_12984.finDichotomicIndepSetEquivTwoBlockParts`,
  `Papers.arxiv_2306_12984.card_finDichotomicIndepSet`: Proposition 2 and Equation
  `\label{eq:def:Delta}`.
- `Papers.arxiv_2306_12984.finestMutualIndep_eq_sInf_dichotomicIndepSet`,
  `Papers.arxiv_2306_12984.finFinestMutualIndep_eq_inf_finDichotomicIndepSet`,
  `Papers.arxiv_2306_12984.finestMutualIndep_rel_iff_forall_dichotomic`,
  `Papers.arxiv_2306_12984.finFinestMutualIndep_part_eq_iff_forall_finDichotomic`: Theorem 2 and
  block-membership equivalence.
- `Papers.arxiv_2306_12984.gaussian_isSubsetDichotomicIndep_iff_offBlock_zero`,
  `Papers.arxiv_2306_12984.gaussian_isSubsetDichotomicIndep_iff_klDiv_zero`: multivariate
  Gaussian equivalence between $X_s \perp X_{s^c}$, zero off-block covariance, and zero KL
  divergence.

## Source correspondence

- `manuscript.tex` (`arXiv:2306.12984v1`):
  - Section 3.1 (`\label{ss:dpi:def}`, Definition 3, Equation `\label{eq:dicho}`, lines 291–300):
    `isCoatom_orderIso_ker_mem`, `isMutualIndep_coatom_iff_isSubsetDichotomicIndep`,
    `partitionsOrderIso_splitPartition`, `isFinMutualIndep_splitPartition_iff`,
    `isFinMutualIndep_twoBlock_iff`, `card_twoBlockPartitions_eq_stirling`.
  - Section 3.2 (`\label{ss:dpi:rel}`, Proposition 2 `\label{pr}`, Equation `\label{eq:def:Delta}`,
    lines 305–316): `dichotomicIndepSet_eq_mutualIndepSet_inter`,
    `dichotomicIndepSet_eq_upper_coatoms`, `finDichotomicIndepSet_eq_filter_le`,
    `finDichotomicIndepSetEquivTwoBlockParts`, `card_finDichotomicIndepSet`.
  - Section 3.2 (`\label{ss:dpi:rel}`, Theorem 2 `\label{th:Delta}`, lines 320–327) and
    Appendix C (`\label{an:th:Delta}`, lines 654–661):
    `finestMutualIndep_eq_sInf_dichotomicIndepSet`,
    `finestMutualIndep_eq_inferredFinestMutualIndep`,
    `finFinestMutualIndep_eq_inf_finDichotomicIndepSet`,
    `finFinestMutualIndep_eq_finInferredFinestMutualIndep`,
    `finestMutualIndep_rel_iff_forall_dichotomic`,
    `finestMutualIndep_exists_block_iff_forall_dichotomic`,
    `finFinestMutualIndep_part_eq_iff_forall_finDichotomic`.
  - Section 3.3.1 (`\label{sss:test}`, lines 350–356):
    `gaussian_isSubsetDichotomicIndep_iff_offBlock_zero`,
    `gaussian_isSubsetDichotomicIndep_iff_klDiv_zero`,
    `gaussian_isFinMutualIndep_splitPartition_iff_offBlock_zero`.

## Formalization Notes

None in this module (see `README.md#formalization-notes` for manuscript-level notes).
-/

public section

namespace Papers.arxiv_2306_12984

open Finset MeasureTheory ProbabilityTheory Set

/-! ### 1. Private Helpers for `Bool`-Indexed Independence and Two-Block Partitions -/

section Helpers

private lemma iIndep_bool_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (m : Bool → MeasurableSpace Ω) :
    iIndep m P ↔ Indep (m true) (m false) P := by
  constructor
  · intro h
    exact h.indep (by decide : true ≠ false)
  · intro h
    rw [iIndep_iff]
    intro s f hf
    by_cases ht : true ∈ s <;> by_cases hfl : false ∈ s
    · have hs_eq : s = ({true, false} : Finset Bool) := by
        ext b
        cases b <;> simp [ht, hfl]
      subst hs_eq
      have hinter : (⋂ b ∈ ({true, false} : Finset Bool), f b) = f true ∩ f false := by
        ext ω
        simp [and_comm]
      have hprod : (∏ b ∈ ({true, false} : Finset Bool), P (f b)) = P (f true) * P (f false) := by
        simp
      rw [hinter, hprod]
      exact (Indep_iff (m true) (m false) P).mp h (f true) (f false) (hf true ht) (hf false hfl)
    · have hs_eq : s = ({true} : Finset Bool) := by
        ext b
        cases b <;> simp [ht, hfl]
      subst hs_eq
      simp
    · have hs_eq : s = ({false} : Finset Bool) := by
        ext b
        cases b <;> simp [ht, hfl]
      subst hs_eq
      simp
    · have hs_eq : s = (∅ : Finset Bool) := by
        ext b
        cases b <;> simp [ht, hfl]
      subst hs_eq
      simp

private lemma toSet_orderIso_ker_mem {N : Type*} {a : Set N} (ha : a.Nonempty) (hac : aᶜ.Nonempty) :
    ((Setoid.Partition.orderIso N) (Setoid.ker (fun i ↦ i ∈ a))).toSet = {a, aᶜ} := by
  ext c
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  change c ∈ (Setoid.ker (fun i ↦ i ∈ a)).classes ↔ c = a ∨ c = aᶜ
  constructor
  · rintro ⟨z, rfl⟩
    by_cases hza : z ∈ a
    · left
      ext x
      simp [Setoid.ker_def, hza]
    · right
      ext x
      simp [Setoid.ker_def, hza]
  · rintro (rfl | rfl)
    · obtain ⟨x₀, hx₀⟩ := ha
      refine ⟨x₀, ?_⟩
      ext x
      simp [Setoid.ker_def, hx₀]
    · obtain ⟨y₀, hy₀⟩ := hac
      have hy₀' : y₀ ∉ a := hy₀
      refine ⟨y₀, ?_⟩
      ext x
      simp [Setoid.ker_def, hy₀']

private noncomputable def twoBlockClassesEquivBool {N : Type*} {a : Set N}
    (ha : a.Nonempty) (hac : aᶜ.Nonempty) :
    Bool ≃ ((Setoid.Partition.orderIso N) (Setoid.ker (fun i ↦ i ∈ a))).toSet :=
  let π := (Setoid.Partition.orderIso N) (Setoid.ker (fun i ↦ i ∈ a))
  have htoSet : π.toSet = {a, aᶜ} := toSet_orderIso_ker_mem ha hac
  have hne : a ≠ aᶜ := by
    intro heq
    obtain ⟨x, hx⟩ := ha
    have hxc : x ∈ aᶜ := heq ▸ hx
    exact hxc hx
  { toFun := fun b ↦
      if b then ⟨a, htoSet ▸ Set.mem_insert a {aᶜ}⟩
      else ⟨aᶜ, htoSet ▸ Set.mem_insert_of_mem a (Set.mem_singleton aᶜ)⟩
    invFun := fun c ↦ decide (c.1 = a)
    left_inv := fun b ↦ by
      cases b
      · simp [hne.symm]
      · simp
    right_inv := fun c ↦ by
      have hc : c.1 ∈ ({a, aᶜ} : Set (Set N)) := htoSet ▸ c.2
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc
      rcases hc with hca | hcac
      · apply Subtype.ext
        simp [hca]
      · apply Subtype.ext
        simp [hcac, hne.symm] }

private lemma indepFun_subvariable_compl_iff {Ω N : Type*} [MeasurableSpace Ω]
    [Fintype N] [DecidableEq N] {E : N → Type*} [∀ i, MeasurableSpace (E i)]
    (X : ∀ i : N, Ω → E i) (P : Measure Ω) (s : Finset N) :
    IndepFun (subvariable X (s : Set N)) (subvariable X ((s : Set N)ᶜ)) P ↔
      IndepFun (finSubvariable X s) (finSubvariable X sᶜ) P := by
  let ac : Set N := (s : Set N)ᶜ
  let sc : Finset N := sᶜ
  let e : (∀ i : ac, E i.1) ≃ᵐ (∀ i : ↥sc, E i.1) :=
    { toFun := fun f i ↦ f ⟨i.1, Finset.mem_compl.mp i.2⟩
      invFun := fun g i ↦ g ⟨i.1, Finset.mem_compl.mpr i.2⟩
      left_inv := fun _ ↦ funext fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ funext fun ⟨_, _⟩ ↦ rfl
      measurable_toFun := Measurable.of_eval fun _ ↦ measurable_pi_apply _
      measurable_invFun := Measurable.of_eval fun _ ↦ measurable_pi_apply _ }
  have hcomp : finSubvariable X sc = e ∘ subvariable X ac := by
    ext ω i
    simp [e]
  rw [finSubvariable_def]
  change IndepFun (subvariable X (s : Set N)) (subvariable X ac) P ↔
    IndepFun (subvariable X (s : Set N)) (finSubvariable X sc) P
  rw [hcomp]
  refine ⟨fun h ↦ h.comp measurable_id e.measurable, fun h ↦ ?_⟩
  have hback : e.symm ∘ (e ∘ subvariable X ac) = subvariable X ac :=
    funext fun ω ↦ e.symm_apply_apply (subvariable X ac ω)
  rw [← hback]
  exact h.comp measurable_id e.symm.measurable

private def euclideanSpaceMeasurableEquivPi (ι : Type*) :
    EuclideanSpace ℝ ι ≃ᵐ (ι → ℝ) where
  toEquiv := WithLp.equiv 2 (ι → ℝ)
  measurable_toFun := by
    change Measurable (fun x : EuclideanSpace ℝ ι ↦ fun i : ι ↦ x.ofLp i)
    fun_prop
  measurable_invFun := by
    change Measurable (fun f : ι → ℝ ↦ WithLp.toLp 2 f)
    fun_prop

end Helpers

/-! ### 2. Dichotomic Independence and Two-Block Partitions (Definition 3) -/

section DefinitionThree

variable {Ω N : Type*} [MeasurableSpace Ω] {E : N → Type*} [∀ i, MeasurableSpace (E i)]

/-- For any nonempty subset `a : Set N` with nonempty complement `aᶜ`, the two-class partition
`a | aᶜ` induced by `Setoid.ker (fun i ↦ i ∈ a)` is a coatom in `Setoid.Partitions N`. -/
theorem isCoatom_orderIso_ker_mem {a : Set N} (ha : a.Nonempty) (hac : aᶜ.Nonempty) :
    IsCoatom ((Setoid.Partition.orderIso N) (Setoid.ker (fun i ↦ i ∈ a))) := by
  rw [(Setoid.Partition.orderIso N).isCoatom_iff]
  obtain ⟨x, hx⟩ := ha
  obtain ⟨y, hy⟩ := hac
  exact Setoid.isCoatom_ker_prop hx hy

/-- **Definition 3 & Equation `\label{eq:dicho}` (Section 3.1, lines 291–300)**: for a probability
measure `P` and any nontrivial subset `a : Set N` (`ha : a.Nonempty`, `hac : aᶜ.Nonempty`), mutual
independence along the 2-block partition `a | aᶜ` is equivalent to subset dichotomic independence
`IsSubsetDichotomicIndep X P a` ($X_a \perp X_{a^c}$). -/
theorem isMutualIndep_coatom_iff_isSubsetDichotomicIndep (X : ∀ i : N, Ω → E i) (P : Measure Ω)
    [IsProbabilityMeasure P] {a : Set N} (ha : a.Nonempty) (hac : aᶜ.Nonempty) :
    IsMutualIndep X P ((Setoid.Partition.orderIso N) (Setoid.ker (fun i ↦ i ∈ a))) ↔
      IsSubsetDichotomicIndep X P a := by
  rw [isMutualIndep_iff, isSubsetDichotomicIndep_iff]
  let e := twoBlockClassesEquivBool ha hac
  rw [← iIndepFun_precomp_of_bijective e.bijective, iIndepFun_iff_iIndep, iIndep_bool_iff,
    IndepFun_iff_Indep]
  have he_true : (e true).1 = a := by simp [e, twoBlockClassesEquivBool]
  have he_false : (e false).1 = aᶜ := by simp [e, twoBlockClassesEquivBool]
  rw [he_true, he_false]

/-- For a nontrivial finset `s : Finset N` (`hs : s.Nonempty`, `hsc : sᶜ.Nonempty`),
`Finpartition.partitionsOrderIso` sends `Finpartition.splitPartition Finset.univ s hs _` to the
two-class setoid partition
`(Setoid.Partition.orderIso N) (Setoid.ker (fun i ↦ i ∈ (s : Set N)))`. -/
theorem partitionsOrderIso_splitPartition [Fintype N] [DecidableEq N] {s : Finset N}
    (hs : s.Nonempty) (hsc : sᶜ.Nonempty) :
    Finpartition.partitionsOrderIso
        (Finpartition.splitPartition Finset.univ s hs (Finset.subset_univ s)) =
      (Setoid.Partition.orderIso N) (Setoid.ker (fun i ↦ i ∈ (s : Set N))) := by
  rw [Finpartition.partitionsOrderIso_apply]
  congr 1
  ext x y
  rw [Finpartition.univSetoid_rel_iff]
  have _ : (Finset.univ \ s).Nonempty := by
    rwa [Finset.compl_eq_univ_sdiff] at hsc
  by_cases hxs : x ∈ s <;> by_cases hys : y ∈ s
  · simp [Finpartition.part_splitPartition_of_mem hxs, Finpartition.part_splitPartition_of_mem hys,
      Setoid.ker_def, hxs, hys]
  · have hne : s ≠ Finset.univ \ s := fun heq ↦ by
      have hmem : x ∈ Finset.univ \ s := heq ▸ hxs
      exact (Finset.mem_sdiff.mp hmem).2 hxs
    simp [Finpartition.part_splitPartition_of_mem hxs,
      Finpartition.part_splitPartition_of_notMem (Finset.mem_univ y) hys,
      Setoid.ker_def, hxs, hys, hne]
  · have hne : Finset.univ \ s ≠ s := fun heq ↦ by
      have hmem : y ∈ Finset.univ \ s := heq.symm ▸ hys
      exact (Finset.mem_sdiff.mp hmem).2 hys
    simp [Finpartition.part_splitPartition_of_notMem (Finset.mem_univ x) hxs,
      Finpartition.part_splitPartition_of_mem hys,
      Setoid.ker_def, hxs, hys, hne]
  · simp [Finpartition.part_splitPartition_of_notMem (Finset.mem_univ x) hxs,
      Finpartition.part_splitPartition_of_notMem (Finset.mem_univ y) hys,
      Setoid.ker_def, hxs, hys]

/-- Finite-partition form of **Definition 3**: mutual independence along
`Finpartition.splitPartition Finset.univ s hs (Finset.subset_univ s)` holds iff
`IndepFun (finSubvariable X s) (finSubvariable X sᶜ) P`. -/
theorem isFinMutualIndep_splitPartition_iff [Fintype N] [DecidableEq N]
    (X : ∀ i : N, Ω → E i) (P : Measure Ω) [IsProbabilityMeasure P]
    {s : Finset N} (hs : s.Nonempty) (hsc : sᶜ.Nonempty) :
    IsFinMutualIndep X P
        (Finpartition.splitPartition Finset.univ s hs (Finset.subset_univ s)) ↔
      IndepFun (finSubvariable X s) (finSubvariable X sᶜ) P := by
  have hcoe_ne : (s : Set N).Nonempty := Finset.coe_nonempty.mpr hs
  have hcoec_ne : ((s : Set N)ᶜ).Nonempty := by
    rw [← Finset.coe_compl]
    exact Finset.coe_nonempty.mpr hsc
  rw [isFinMutualIndep_iff_isMutualIndep, partitionsOrderIso_splitPartition hs hsc,
    isMutualIndep_coatom_iff_isSubsetDichotomicIndep X P hcoe_ne hcoec_ne,
    isSubsetDichotomicIndep_iff, indepFun_subvariable_compl_iff]

/-- General 2-block `Finpartition` characterization of **Definition 3**: if `δ` is a partition of
`Finset.univ : Finset N` with parts `{s, sᶜ}` (`hs : s.Nonempty`, `hsc : sᶜ.Nonempty`), then
`IsFinMutualIndep X P δ ↔ IndepFun (finSubvariable X s) (finSubvariable X sᶜ) P`. -/
theorem isFinMutualIndep_twoBlock_iff [Fintype N] [DecidableEq N]
    (X : ∀ i : N, Ω → E i) (P : Measure Ω) [IsProbabilityMeasure P]
    {s : Finset N} (hs : s.Nonempty) (hsc : sᶜ.Nonempty)
    {δ : Finpartition (Finset.univ : Finset N)} (hδ : δ.parts = {s, sᶜ}) :
    IsFinMutualIndep X P δ ↔ IndepFun (finSubvariable X s) (finSubvariable X sᶜ) P := by
  have hsc_diff : (Finset.univ \ s).Nonempty := by
    rwa [Finset.compl_eq_univ_sdiff] at hsc
  have hδ_eq : δ = Finpartition.splitPartition Finset.univ s hs (Finset.subset_univ s) := by
    apply Finpartition.ext
    rw [hδ, Finpartition.parts_splitPartition hsc_diff, Finset.compl_eq_univ_sdiff]
  subst hδ_eq
  exact isFinMutualIndep_splitPartition_iff X P hs hsc

/-- **Bipartition enumeration (Section 3.1, line 299 & Section 3.2, line 316)**: for a nonempty
finite index type `N` (`1 ≤ Fintype.card N`), the number of 2-block partitions in
`Finpartition.twoBlockPartitions (Finset.univ : Finset N)` equals `2 ^ (Fintype.card N - 1) - 1`
and `Nat.stirlingSecond (Fintype.card N) 2`. -/
theorem card_twoBlockPartitions_eq_stirling [Fintype N] [DecidableEq N]
    (hN : 1 ≤ Fintype.card N) :
    #(Finpartition.twoBlockPartitions (Finset.univ : Finset N)) =
        2 ^ (Fintype.card N - 1) - 1 ∧
      #(Finpartition.twoBlockPartitions (Finset.univ : Finset N)) =
        Nat.stirlingSecond (Fintype.card N) 2 := by
  have huniv : (Finset.univ : Finset N).Nonempty := Finset.card_pos.mp hN
  have hcard : #(Finpartition.twoBlockPartitions (Finset.univ : Finset N)) =
      2 ^ (Fintype.card N - 1) - 1 := by
    rw [Finpartition.card_twoBlockPartitions huniv, Finset.card_univ]
  exact ⟨hcard, hcard.trans (Nat.stirlingSecond_two_right hN).symm⟩

end DefinitionThree

/-! ### 3. Characterization and Enumeration of $\Delta(X)$ (Proposition 2) -/

section PropositionTwo

variable {Ω N : Type*} [MeasurableSpace Ω] {E : N → Type*} [∀ i, MeasurableSpace (E i)]

/-- **Proposition 2 (`\label{pr}`, Equation `\label{eq:def:Delta}`, first equality)**:
$\Delta(X) = \Pi(X) \cap \Omega_2(N)$. -/
theorem dichotomicIndepSet_eq_mutualIndepSet_inter (X : ∀ i : N, Ω → E i) (P : Measure Ω) :
    dichotomicIndepSet X P = mutualIndepSet X P ∩ bipartitionSet N := by
  ext δ
  simp only [mem_dichotomicIndepSet_iff, Set.mem_inter_iff, mem_mutualIndepSet_iff,
    mem_bipartitionSet_iff, and_comm]

/-- **Proposition 2 (`\label{pr}`, Equation `\label{eq:def:Delta}`)**: for a finite index type `N`,
probability measure `P`, and measurable coordinates `X`, $\Delta(X)$ consists of all coatoms of
`Setoid.Partitions N` coarsening the finest pattern $\mu(X) = \mathrm{finestMutualIndep}\; X\; P$.
-/
theorem dichotomicIndepSet_eq_upper_coatoms [Finite N] {X : ∀ i : N, Ω → E i}
    (hX : ∀ i, Measurable (X i)) (P : Measure Ω) [IsProbabilityMeasure P] :
    dichotomicIndepSet X P =
      {δ : Setoid.Partitions N | IsCoatom δ ∧ finestMutualIndep X P ≤ δ} := by
  ext δ
  simp only [mem_dichotomicIndepSet_iff, Set.mem_ofPred_eq]
  refine ⟨fun ⟨hco, hmut⟩ ↦
      ⟨hco, finestMutualIndep_le_of_mem ((mem_mutualIndepSet_iff _ _ _).mpr hmut)⟩,
    fun ⟨hco, hle⟩ ↦ ⟨hco, ?_⟩⟩
  have hμ : IsMutualIndep X P (finestMutualIndep X P) :=
    (mem_mutualIndepSet_iff X P (finestMutualIndep X P)).mp
      (finestMutualIndep_mem_mutualIndepSet X hX P)
  exact hμ.mono hX hle

/-- Finite-partition membership characterization of **Proposition 2**:
`δ ∈ finDichotomicIndepSet X P` iff `δ` is a 2-block partition of `Finset.univ` coarsening
`finFinestMutualIndep X P`. -/
theorem finDichotomicIndepSet_eq_filter_le [Fintype N] [DecidableEq N] {X : ∀ i : N, Ω → E i}
    (hX : ∀ i, Measurable (X i)) (P : Measure Ω) [IsProbabilityMeasure P]
    (δ : Finpartition (Finset.univ : Finset N)) :
    δ ∈ finDichotomicIndepSet X P ↔
      δ ∈ Finpartition.twoBlockPartitions Finset.univ ∧ finFinestMutualIndep X P ≤ δ := by
  rw [mem_finDichotomicIndepSet_iff]
  refine ⟨fun ⟨htwo, hmut⟩ ↦ ⟨htwo, finFinestMutualIndep_le_of_mem
      ((mem_finMutualIndepSet_iff _ _ _).mpr hmut)⟩,
    fun ⟨htwo, hle⟩ ↦ ⟨htwo, ?_⟩⟩
  have hμ : IsFinMutualIndep X P (finFinestMutualIndep X P) :=
    (mem_finMutualIndepSet_iff X P (finFinestMutualIndep X P)).mp
      (finFinestMutualIndep_mem_finMutualIndepSet X hX P)
  exact hμ.mono hX hle

/-- Finset equality form of `finDichotomicIndepSet_eq_filter_le`. -/
theorem finDichotomicIndepSet_eq_filter_twoBlockPartitions [Fintype N] [DecidableEq N]
    {X : ∀ i : N, Ω → E i} (hX : ∀ i, Measurable (X i)) (P : Measure Ω)
    [IsProbabilityMeasure P] :
    finDichotomicIndepSet X P =
      (Finpartition.twoBlockPartitions Finset.univ).filter
        (fun δ ↦ finFinestMutualIndep X P ≤ δ) := by
  ext δ
  rw [finDichotomicIndepSet_eq_filter_le hX P δ, Finset.mem_filter]

/-- **Proposition 2 (`\label{pr}`, Equation `\label{eq:def:Delta}`, second equality)**: explicit
bijection between `finDichotomicIndepSet X P` ($\Delta(X)$) and the 2-block partitions
`Finpartition.twoBlockPartitions (finFinestMutualIndep X P).parts` of the blocks of $\mu(X)$. -/
noncomputable def finDichotomicIndepSetEquivTwoBlockParts [Fintype N] [DecidableEq N]
    {X : ∀ i : N, Ω → E i} (hX : ∀ i, Measurable (X i)) (P : Measure Ω)
    [IsProbabilityMeasure P] :
    {δ : Finpartition (Finset.univ : Finset N) // δ ∈ finDichotomicIndepSet X P} ≃
      Finpartition.twoBlockPartitions (finFinestMutualIndep X P).parts :=
  let μ := finFinestMutualIndep X P
  let e₁ : {δ : Finpartition (Finset.univ : Finset N) // δ ∈ finDichotomicIndepSet X P} ≃
      {δ : Finpartition (Finset.univ : Finset N) // IsCoatom δ ∧ μ ≤ δ} :=
    Equiv.subtypeEquivRight fun δ ↦ by
      rw [finDichotomicIndepSet_eq_filter_le hX P δ,
        Finpartition.isCoatom_iff_mem_twoBlockPartitions]
  let e₂ : {C : Finpartition μ.parts // IsCoatom C} ≃
      Finpartition.twoBlockPartitions μ.parts :=
    Equiv.subtypeEquivRight fun _ ↦ Finpartition.isCoatom_iff_mem_twoBlockPartitions
  (e₁.trans μ.twoBlockPartitionsIciEquiv).trans e₂

/-- Explicit block formula for the inverse map of `finDichotomicIndepSetEquivTwoBlockParts`
(Equation `\label{eq:def:Delta}`): a 2-block partition `C` of `(finFinestMutualIndep X P).parts`
maps to the bipartition of `Finset.univ` whose two blocks are the unions `B.biUnion id` for
`B ∈ C.1.parts`. -/
theorem parts_finDichotomicIndepSetEquivTwoBlockParts_symm [Fintype N] [DecidableEq N]
    {X : ∀ i : N, Ω → E i} (hX : ∀ i, Measurable (X i)) (P : Measure Ω)
    [IsProbabilityMeasure P]
    (C : Finpartition.twoBlockPartitions (finFinestMutualIndep X P).parts) :
    ((finDichotomicIndepSetEquivTwoBlockParts hX P).symm C).1.parts =
      C.1.parts.image (fun B ↦ B.biUnion id) := by
  simp [finDichotomicIndepSetEquivTwoBlockParts, Finpartition.parts_coarsenPartitionParts]

/-- **Proposition 2 enumeration (Section 3.2, line 316)**: if
$\mu(X) = \mathrm{finFinestMutualIndep}\; X\; P$ has $k = \#\mu(X).\mathrm{parts}$ blocks, then
the number of patterns of dichotomic independence equals
$2^{k - 1} - 1 = \genfrac{\{}{\}}{0pt}{}{k}{2}$. -/
theorem card_finDichotomicIndepSet [Fintype N] [DecidableEq N] {X : ∀ i : N, Ω → E i}
    (hX : ∀ i, Measurable (X i)) (P : Measure Ω) [IsProbabilityMeasure P] :
    #(finDichotomicIndepSet X P) = 2 ^ (#(finFinestMutualIndep X P).parts - 1) - 1 ∧
      #(finDichotomicIndepSet X P) =
        Nat.stirlingSecond #(finFinestMutualIndep X P).parts 2 := by
  let μ := finFinestMutualIndep X P
  have hcard_eq : #(finDichotomicIndepSet X P) = #(Finpartition.twoBlockPartitions μ.parts) := by
    rw [← Fintype.card_coe (finDichotomicIndepSet X P),
      ← Fintype.card_coe (Finpartition.twoBlockPartitions μ.parts)]
    exact Fintype.card_congr (finDichotomicIndepSetEquivTwoBlockParts hX P)
  rcases Nat.eq_zero_or_pos #μ.parts with hk0 | hkpos
  · have hemp : μ.parts = ∅ := Finset.card_eq_zero.mp hk0
    have htwo_emp : Finpartition.twoBlockPartitions μ.parts = ∅ := by
      rw [hemp]
      exact Finpartition.twoBlockPartitions_eq_empty_of_card_le_one (by simp)
    rw [hcard_eq, htwo_emp, Finset.card_empty, hk0]
    decide
  · have htwo : #(Finpartition.twoBlockPartitions μ.parts) = 2 ^ (#μ.parts - 1) - 1 :=
      Finpartition.card_twoBlockPartitions (Finset.card_pos.mp hkpos)
    rw [hcard_eq, htwo]
    exact ⟨rfl, (Nat.stirlingSecond_two_right hkpos).symm⟩

end PropositionTwo

/-! ### 4. Reconstruction of $\mu(X)$ from $\Delta(X)$ (Theorem 2) -/

section TheoremTwo

variable {Ω N : Type*} [MeasurableSpace Ω] {E : N → Type*} [∀ i, MeasurableSpace (E i)]

/-- **Theorem 2 (`\label{th:Delta}`, Appendix C `\label{an:th:Delta}`, lines 320–325 & 654–661)**:
for a finite index type `N`, probability measure `P`, and measurable coordinates `X`, the finest
pattern of mutual independence equals the lattice meet of all patterns of dichotomic independence:
$\mu(X) = \bigwedge_{\delta \in \Delta(X)} \delta$. -/
theorem finestMutualIndep_eq_sInf_dichotomicIndepSet [Finite N] {X : ∀ i : N, Ω → E i}
    (hX : ∀ i, Measurable (X i)) (P : Measure Ω) [IsProbabilityMeasure P] :
    finestMutualIndep X P = sInf (dichotomicIndepSet X P) := by
  rw [dichotomicIndepSet_eq_upper_coatoms hX P, Setoid.Partitions.sInf_coatoms_above_eq]

/-- Equivalence between `finestMutualIndep X P` and
`inferredFinestMutualIndep (dichotomicIndepSet X P)` at the population level. -/
theorem finestMutualIndep_eq_inferredFinestMutualIndep [Finite N] {X : ∀ i : N, Ω → E i}
    (hX : ∀ i, Measurable (X i)) (P : Measure Ω) [IsProbabilityMeasure P] :
    finestMutualIndep X P = inferredFinestMutualIndep (dichotomicIndepSet X P) := by
  rw [inferredFinestMutualIndep_def]
  exact finestMutualIndep_eq_sInf_dichotomicIndepSet hX P

/-- Finite-partition form of **Theorem 2**:
`finFinestMutualIndep X P = (finDichotomicIndepSet X P).inf id`. -/
theorem finFinestMutualIndep_eq_inf_finDichotomicIndepSet [Fintype N] [DecidableEq N]
    {X : ∀ i : N, Ω → E i} (hX : ∀ i, Measurable (X i)) (P : Measure Ω)
    [IsProbabilityMeasure P] :
    finFinestMutualIndep X P = (finDichotomicIndepSet X P).inf id := by
  rw [finDichotomicIndepSet_eq_filter_twoBlockPartitions hX P,
    Finpartition.inf_twoBlockPartitions_above_eq]

/-- Finite-partition equivalence between `finFinestMutualIndep X P` and
`finInferredFinestMutualIndep (finDichotomicIndepSet X P)` at the population level. -/
theorem finFinestMutualIndep_eq_finInferredFinestMutualIndep [Fintype N] [DecidableEq N]
    {X : ∀ i : N, Ω → E i} (hX : ∀ i, Measurable (X i)) (P : Measure Ω)
    [IsProbabilityMeasure P] :
    finFinestMutualIndep X P = finInferredFinestMutualIndep (finDichotomicIndepSet X P) := by
  rw [finInferredFinestMutualIndep_def]
  exact finFinestMutualIndep_eq_inf_finDichotomicIndepSet hX P

/-- **Block-membership characterization (Section 3.2, line 327)**: two indices `i, j : N` lie in
the same block of `finestMutualIndep X P` ($\mu(X)$) if and only if they lie in the same block of
every dichotomic partition $\delta \in \Delta(X)$. -/
theorem finestMutualIndep_rel_iff_forall_dichotomic [Finite N] {X : ∀ i : N, Ω → E i}
    (hX : ∀ i, Measurable (X i)) (P : Measure Ω) [IsProbabilityMeasure P] (i j : N) :
    (∀ c ∈ (finestMutualIndep X P).toSet, i ∈ c → j ∈ c) ↔
      ∀ δ ∈ dichotomicIndepSet X P, ∀ c ∈ δ.toSet, i ∈ c → j ∈ c := by
  let e := (Setoid.Partition.orderIso N).symm
  have hrel_iff : ∀ π : Setoid.Partitions N,
      (∀ c ∈ π.toSet, i ∈ c → j ∈ c) ↔ e π i j := fun _ ↦ Iff.rfl
  rw [hrel_iff (finestMutualIndep X P), finestMutualIndep_eq_sInf_dichotomicIndepSet hX P,
    OrderIso.map_sInf, ← sInf_image, Setoid.sInf_iff]
  simp only [Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, hrel_iff]

/-- Existential block-sharing variant of `finestMutualIndep_rel_iff_forall_dichotomic`
(line 327). -/
theorem finestMutualIndep_exists_block_iff_forall_dichotomic [Finite N] {X : ∀ i : N, Ω → E i}
    (hX : ∀ i, Measurable (X i)) (P : Measure Ω) [IsProbabilityMeasure P] (i j : N) :
    (∃ c ∈ (finestMutualIndep X P).toSet, i ∈ c ∧ j ∈ c) ↔
      ∀ δ ∈ dichotomicIndepSet X P, ∃ c ∈ δ.toSet, i ∈ c ∧ j ∈ c := by
  have hex_iff : ∀ π : Setoid.Partitions N,
      (∃ c ∈ π.toSet, i ∈ c ∧ j ∈ c) ↔ ∀ c ∈ π.toSet, i ∈ c → j ∈ c := by
    intro π
    refine ⟨fun ⟨c, hc, hci, hcj⟩ d hd hdi ↦ ?_, fun hall ↦ ?_⟩
    · rwa [Setoid.eq_of_mem_eqv_class π.isPartition.2 hd hdi hc hci]
    · obtain ⟨c, ⟨hc, hci⟩, -⟩ := π.isPartition.2 i
      exact ⟨c, hc, hci, hall c hc hci⟩
  rw [hex_iff (finestMutualIndep X P)]
  simp_rw [hex_iff]
  exact finestMutualIndep_rel_iff_forall_dichotomic hX P i j

/-- Finite-partition `.part` equality characterization of **Theorem 2** (Section 3.2, line 327):
`(finFinestMutualIndep X P).part i = (finFinestMutualIndep X P).part j` if and only if
`δ.part i = δ.part j` for every $\delta \in \mathrm{finDichotomicIndepSet}\; X\; P$. -/
theorem finFinestMutualIndep_part_eq_iff_forall_finDichotomic [Fintype N] [DecidableEq N]
    {X : ∀ i : N, Ω → E i} (hX : ∀ i, Measurable (X i)) (P : Measure Ω)
    [IsProbabilityMeasure P] (i j : N) :
    (finFinestMutualIndep X P).part i = (finFinestMutualIndep X P).part j ↔
      ∀ δ ∈ finDichotomicIndepSet X P, δ.part i = δ.part j := by
  have hpart_iff : ∀ π : Finpartition (Finset.univ : Finset N),
      π.part i = π.part j ↔
        ∀ c ∈ (Finpartition.partitionsOrderIso π).toSet, i ∈ c → j ∈ c := by
    intro π
    rw [← Finpartition.univSetoid_rel_iff]
    have hrel : π.univSetoid i j ↔
        ((Setoid.Partition.orderIso N).symm (Finpartition.partitionsOrderIso π)) i j := by
      rw [Finpartition.partitionsOrderIso_apply, OrderIso.symm_apply_apply]
    exact hrel
  rw [hpart_iff (finFinestMutualIndep X P), partitionsOrderIso_finFinestMutualIndep X P,
    finestMutualIndep_rel_iff_forall_dichotomic hX P i j]
  refine ⟨fun hall δ hδ ↦ (hpart_iff δ).mpr
      (hall _ ((mem_finDichotomicIndepSet_iff_partitionsOrderIso X P δ).mp hδ)),
    fun hall π hπ ↦ ?_⟩
  let δ := (Finpartition.partitionsOrderIso (α := N)).symm π
  have hδ : δ ∈ finDichotomicIndepSet X P := by
    rw [mem_finDichotomicIndepSet_iff_partitionsOrderIso, OrderIso.apply_symm_apply]
    exact hπ
  have h := (hpart_iff δ).mp (hall δ hδ)
  rwa [OrderIso.apply_symm_apply] at h

end TheoremTwo

/-! ### 5. Gaussian Characterization of Dichotomic Independence (Section 3.3.1, lines 350–356) -/

section GaussianDichotomic

/-- **Gaussian dichotomic independence vs. off-block covariance (Section 3.3.1, lines 350–356)**:
for a multivariate normal vector $X \sim \mathcal{N}(m, S)$ on `EuclideanSpace ℝ Finset.univ`
with positive-definite covariance matrix $S$, $X_s \perp X_{s^c}$ holds if and only if all
cross-block covariances $S_{ij}$ ($i \in s$, $j \notin s$) vanish. -/
theorem gaussian_isSubsetDichotomicIndep_iff_offBlock_zero {N : Type*} [Fintype N] [DecidableEq N]
    (m : EuclideanSpace ℝ (Finset.univ : Finset N))
    {S : Matrix (Finset.univ : Finset N) (Finset.univ : Finset N) ℝ} (hS : S.PosDef)
    (s : Finset N) :
    IsSubsetDichotomicIndep
        (fun (i : N) (x : EuclideanSpace ℝ (Finset.univ : Finset N)) ↦ x ⟨i, Finset.mem_univ i⟩)
        (ProbabilityTheory.multivariateGaussian m S) (s : Set N) ↔
      ∀ i ∈ s, ∀ j ∉ s, S ⟨i, Finset.mem_univ i⟩ ⟨j, Finset.mem_univ j⟩ = 0 := by
  let X : N → EuclideanSpace ℝ (Finset.univ : Finset N) → ℝ :=
    fun i x ↦ x ⟨i, Finset.mem_univ i⟩
  let ac : Set N := (s : Set N)ᶜ
  let f₁ : EuclideanSpace ℝ (Finset.univ : Finset N) → EuclideanSpace ℝ ↥s :=
    fun x ↦ EuclideanSpace.restrict₂ (Finset.subset_univ s) x
  let f₂ : EuclideanSpace ℝ (Finset.univ : Finset N) → EuclideanSpace ℝ ↥sᶜ :=
    fun x ↦ EuclideanSpace.restrict₂ (Finset.subset_univ sᶜ) x
  let σc : ↥sᶜ ≃ ↥ac :=
    Equiv.subtypeEquivRight fun i ↦ by simp [ac]
  let e₁ : EuclideanSpace ℝ ↥s ≃ᵐ (↥s → ℝ) :=
    euclideanSpaceMeasurableEquivPi ↥s
  let e₂ : EuclideanSpace ℝ ↥sᶜ ≃ᵐ (↥ac → ℝ) :=
    (euclideanSpaceMeasurableEquivPi ↥sᶜ).trans (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) σc)
  have hcomp₁ : subvariable X (s : Set N) = e₁ ∘ f₁ := by
    ext x i
    simp [subvariable_apply, e₁, euclideanSpaceMeasurableEquivPi, f₁, X]
  have hcomp₂ : subvariable X ac = e₂ ∘ f₂ := by
    ext x i
    simp [subvariable_apply, e₂, σc, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply,
      euclideanSpaceMeasurableEquivPi, f₂, X]
  have hind_iff :
      IsSubsetDichotomicIndep X (ProbabilityTheory.multivariateGaussian m S) (s : Set N) ↔
        IndepFun f₁ f₂ (ProbabilityTheory.multivariateGaussian m S) := by
    rw [isSubsetDichotomicIndep_iff]
    change IndepFun (subvariable X (s : Set N)) (subvariable X ac)
      (ProbabilityTheory.multivariateGaussian m S) ↔ _
    rw [hcomp₁, hcomp₂]
    refine ⟨fun h ↦ ?_, fun h ↦ h.comp e₁.measurable e₂.measurable⟩
    have h1 : e₁.symm ∘ (e₁ ∘ f₁) = f₁ := funext fun x ↦ e₁.symm_apply_apply (f₁ x)
    have h2 : e₂.symm ∘ (e₂ ∘ f₂) = f₂ := funext fun x ↦ e₂.symm_apply_apply (f₂ x)
    rw [← h1, ← h2]
    exact h.comp e₁.symm.measurable e₂.symm.measurable
  rw [hind_iff,
    InformationTheory.mutualInfoRV_block_multivariateGaussian_eq_zero_iff_indepFun m hS s]
  refine ⟨fun h i hi j hj ↦ h ⟨i, Finset.mem_univ i⟩ hi ⟨j, Finset.mem_univ j⟩ hj,
    fun h i hi j hj ↦ h i.1 hi j.1 hj⟩

/-- **Gaussian dichotomic independence vs. zero KL divergence (Section 3.3.1, lines 350–356)**:
for $X \sim \mathcal{N}(m, S)$ with $S > 0$, $X_s \perp X_{s^c}$ holds if and only if
the Kullback–Leibler divergence against the block-diagonalized Gaussian
$\mathcal{N}(m, S_{s \mid s^c})$ vanishes. -/
theorem gaussian_isSubsetDichotomicIndep_iff_klDiv_zero {N : Type*} [Fintype N] [DecidableEq N]
    (m : EuclideanSpace ℝ (Finset.univ : Finset N))
    {S : Matrix (Finset.univ : Finset N) (Finset.univ : Finset N) ℝ} (hS : S.PosDef)
    (s : Finset N) :
    IsSubsetDichotomicIndep
        (fun (i : N) (x : EuclideanSpace ℝ (Finset.univ : Finset N)) ↦ x ⟨i, Finset.mem_univ i⟩)
        (ProbabilityTheory.multivariateGaussian m S) (s : Set N) ↔
      InformationTheory.klDiv (ProbabilityTheory.multivariateGaussian m S)
        (ProbabilityTheory.multivariateGaussian m
          (@Matrix.blockDiagOfPartition _ _ _ _ (Classical.decEq Prop)
            (fun i : ↥(Finset.univ : Finset N) ↦ i.1 ∈ s) S)) = 0 := by
  rw [gaussian_isSubsetDichotomicIndep_iff_offBlock_zero m hS s,
    @InformationTheory.klDiv_multivariateGaussian_blockDiagOfPartition_eq_zero_iff _ _ _ _
      (Classical.decEq Prop) _ m S hS (fun i : ↥(Finset.univ : Finset N) ↦ i.1 ∈ s)]
  refine ⟨fun h i j hij ↦ ?_, fun h i hi j hj ↦
    h ⟨i, Finset.mem_univ i⟩ ⟨j, Finset.mem_univ j⟩ (by simp [hi, hj])⟩
  by_cases hi : i.1 ∈ s
  · have hj : j.1 ∉ s := fun hjs ↦ hij (by simp [hi, hjs])
    exact h i.1 hi j.1 hj
  · have hj : j.1 ∈ s := by
      by_contra hjs
      exact hij (by simp [hi, hjs])
    rw [← hS.isHermitian.apply i j, star_trivial]
    exact h j.1 hj i.1 hi

/-- Finite-partition Gaussian dichotomic independence criterion along
`Finpartition.splitPartition Finset.univ s hs (Finset.subset_univ s)`. -/
theorem gaussian_isFinMutualIndep_splitPartition_iff_offBlock_zero {N : Type*}
    [Fintype N] [DecidableEq N] (m : EuclideanSpace ℝ (Finset.univ : Finset N))
    {S : Matrix (Finset.univ : Finset N) (Finset.univ : Finset N) ℝ} (hS : S.PosDef)
    {s : Finset N} (hs : s.Nonempty) (hsc : sᶜ.Nonempty) :
    IsFinMutualIndep
        (fun (i : N) (x : EuclideanSpace ℝ (Finset.univ : Finset N)) ↦ x ⟨i, Finset.mem_univ i⟩)
        (ProbabilityTheory.multivariateGaussian m S)
        (Finpartition.splitPartition Finset.univ s hs (Finset.subset_univ s)) ↔
      ∀ i ∈ s, ∀ j ∉ s, S ⟨i, Finset.mem_univ i⟩ ⟨j, Finset.mem_univ j⟩ = 0 := by
  let X : N → EuclideanSpace ℝ (Finset.univ : Finset N) → ℝ :=
    fun i x ↦ x ⟨i, Finset.mem_univ i⟩
  rw [isFinMutualIndep_splitPartition_iff X (ProbabilityTheory.multivariateGaussian m S) hs hsc,
    ← indepFun_subvariable_compl_iff X (ProbabilityTheory.multivariateGaussian m S) s,
    ← isSubsetDichotomicIndep_iff X (ProbabilityTheory.multivariateGaussian m S) (s : Set N)]
  exact gaussian_isSubsetDichotomicIndep_iff_offBlock_zero m hS s

end GaussianDichotomic

end Papers.arxiv_2306_12984
