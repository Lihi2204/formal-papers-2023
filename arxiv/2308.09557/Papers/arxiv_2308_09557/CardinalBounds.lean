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

public import Papers.arxiv_2308_09557.CardinalIdentities
public import Papers.arxiv_2308_09557.SigmaUniform
public import Mathlib.SetTheory.Cardinal.Regular

import Mathlib.Order.Cofinal

/-!
# Cardinal Bounds, Regularity, Erratum 2, and $P$-Ideal Identities (`arXiv:2308.09557v1`)

Formalization of Section 5.1b (`paper.tex:1341-1552`) of Rafał Filipów and Adam Kwela,
*Spaces not distinguishing ideal pointwise and $\sigma$-uniform convergence* (`arXiv:2308.09557v1`),
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
Proposition 5.3(2--4), Corollary 5.4, Corollary 5.5 + Erratum 2, and Subsection 5.1.1 ($P$-ideals:
remark on `addStar`, Proposition 5.6, and Corollary 5.7).

## Main declarations

- `addOmega_eq_one_of_not_le`, `addStar_le_addOmega_of_le`, `aleph_one_le_addOmega_of_le`,
  `addOmegaOne_eq_top_iff_isCountablyGenerated`, `addOmegaOne_lt_top_iff_not_isCountablyGenerated`,
  `prop_bounds_for_addOmega`
- `bSigma_finite_eq_boundingNumber`, `bSigma_eq_one_of_not_le`, `aleph_one_le_bSigma_of_le`,
  `bSigma_le_boundingNumber`, `bSigma_cof_ge_aleph_one`, `prop_bounds_for_bSigma`
- `bSubS_finite_left_eq_min`, `bSubS_finite_left_le_bSigmaOne`, `prop_bounds_for_bSigma_bSubS`
- `cor_bounds_for_bSigmaOne`, `bSubSOne_isRegular`, `bSigmaOne_isRegular`,
  `bSigmaOne_isRegular_combinatorial`, `erratum_cor55_finite_addOmegaOne_eq_top`,
  `erratum_cor55_literal_false`, `addOmegaOne_isRegular_of_not_isCountablyGenerated`,
  `cor_cardinals_isRegular_repaired`
- `aleph_one_le_addStar_of_isPIdeal`, `addStar_eq_aleph0_of_not_isPIdeal`,
  `remark_nonPIdeal_bSubS_finite_lt_bSigmaOne`, `prop_addOmegaOne_eq_addStar_of_isPIdeal`,
  `cor_bSigmaOne_of_isPIdeal`

(All declarations live in `Papers.arxiv_2308_09557`.)

## Source correspondence

`paper.tex` (`arXiv:2308.09557v1`), Section 5.1b
(`paper.tex:1341-1552`): Prop. 5.3(2--4), Cor. 5.4, Cor. 5.5, Prop. 5.6, and Cor. 5.7.

Corollary 5.5 (`paper.tex:1453`) claims $\mathrm{add}_\omega(\mathcal{I})$ is regular for every
ideal $\mathcal{I}$, omitting `¬ I.IsCountablyGenerated`. For `Order.Ideal.finite ℕ`,
$\mathrm{add}_\omega(\mathrm{Fin}) = \top$ (`erratum_cor55_finite_addOmegaOne_eq_top`), refuting
the literal claim (`erratum_cor55_literal_false`); adding `¬ I.IsCountablyGenerated` repairs it
(`addOmegaOne_isRegular_of_not_isCountablyGenerated`).
-/

public section

namespace Papers.arxiv_2308_09557

open Filter Function Order PaperLib Set
open scoped Cardinal

/-! ### 1. Internal `WithTop Cardinal`, Cofinality, and Sequence Helpers -/

section Helpers

private lemma coe_sInf_eq_sInf_image {S₀ : Set Cardinal.{0}} (hne : S₀.Nonempty) :
    ((sInf S₀ : Cardinal.{0}) : WithTop Cardinal.{0}) =
      sInf ((fun c : Cardinal.{0} ↦ (c : WithTop Cardinal.{0})) '' S₀) :=
  le_antisymm
    (le_sInf fun _ ⟨_, hc, h⟩ ↦ h ▸ WithTop.coe_le_coe.mpr (csInf_le (OrderBot.bddBelow S₀) hc))
    (sInf_le ⟨sInf S₀, csInf_mem hne, rfl⟩)

private lemma coe_lt_sInf_card_iff {Y : Type} {Q : Set Y → Prop} {κ : Cardinal.{0}} :
    (κ : WithTop Cardinal.{0}) <
        sInf {(#𝒜 : WithTop Cardinal.{0}) | (𝒜 : Set Y) (_ : Q 𝒜)} ↔
      ∀ 𝒜 : Set Y, #𝒜 ≤ κ → ¬ Q 𝒜 := by
  let S₀ : Set Cardinal.{0} := {#𝒜 | (𝒜 : Set Y) (_ : Q 𝒜)}
  have himg : {(#𝒜 : WithTop Cardinal.{0}) | (𝒜 : Set Y) (_ : Q 𝒜)} =
      (fun c : Cardinal.{0} ↦ (c : WithTop Cardinal.{0})) '' S₀ := by ext x; simp [S₀]
  rw [himg]
  refine ⟨fun hlt 𝒜 hle hQ ↦ ?_, fun H ↦ ?_⟩
  · have hmem : (#𝒜 : WithTop Cardinal.{0}) ∈
        (fun c : Cardinal.{0} ↦ (c : WithTop Cardinal.{0})) '' S₀ := ⟨#𝒜, ⟨𝒜, hQ, rfl⟩, rfl⟩
    exact not_le_of_gt hlt ((sInf_le hmem).trans (WithTop.coe_le_coe.mpr hle))
  · rcases S₀.eq_empty_or_nonempty with hemp | hne
    · rw [hemp, Set.image_empty, sInf_empty]; exact WithTop.coe_lt_top κ
    · rw [← coe_sInf_eq_sInf_image hne, WithTop.coe_lt_coe]
      obtain ⟨𝒜, hQ, hcard⟩ := csInf_mem hne; by_contra! hle; exact H 𝒜 (hcard.trans_le hle) hQ

private lemma withTop_card_le_of_forall_coe_lt {x y : WithTop Cardinal.{0}}
    (h : ∀ κ : Cardinal.{0}, (κ : WithTop Cardinal.{0}) < x → (κ : WithTop Cardinal.{0}) < y) :
    x ≤ y := by
  cases y with
  | top => exact le_top
  | coe b => by_contra! hlt; exact lt_irrefl _ (h b hlt)

private lemma exists_witness_of_sInf_eq_coe {Y : Type} {Q : Set Y → Prop} {κ : Cardinal.{0}}
    (h : sInf {(#𝒜 : WithTop Cardinal.{0}) | (𝒜 : Set Y) (_ : Q 𝒜)} =
      (κ : WithTop Cardinal.{0})) :
    ∃ 𝒜 : Set Y, Q 𝒜 ∧ #𝒜 = κ := by
  let S₀ : Set Cardinal.{0} := {#𝒜 | (𝒜 : Set Y) (_ : Q 𝒜)}
  have himg : {(#𝒜 : WithTop Cardinal.{0}) | (𝒜 : Set Y) (_ : Q 𝒜)} =
      (fun c : Cardinal.{0} ↦ (c : WithTop Cardinal.{0})) '' S₀ := by ext x; simp [S₀]
  rw [himg] at h
  have hne : S₀.Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Set.image_empty, sInf_empty] at h; exact WithTop.top_ne_coe h
  rw [← coe_sInf_eq_sInf_image hne, WithTop.coe_eq_coe] at h
  obtain ⟨𝒜, hQ, hcard⟩ := csInf_mem hne; exact ⟨𝒜, hQ, hcard.trans h⟩

private lemma exists_iUnion_lt_card_of_eq_card {α : Type} {S : Set α} {c : Cardinal.{0}}
    (hc : Cardinal.aleph0 ≤ c) (hS : #S = c) :
    ∃ (ι : Type) (T : ι → Set α),
      #ι = c.ord.cof ∧ (∀ i, T i ⊆ S) ∧ (∀ i, #(T i) < c) ∧ (⋃ i, T i) = S := by
  obtain ⟨_, _, hord⟩ := Cardinal.exists_ord_eq_type_lt ↥S
  have : NoMaxOrder ↥S := by
    rw [← Ordinal.isSuccPrelimit_type_lt_iff, ← hord, hS]
    exact (Cardinal.isSuccLimit_ord hc).isSuccPrelimit
  obtain ⟨s, hs_cof, hs_card⟩ := Order.exists_cof_eq ↥S
  have hs_cof_eq : #s = c.ord.cof := by rw [hs_card, ← Ordinal.cof_type, ← hord, hS]
  refine ⟨s, fun i ↦ Subtype.val '' Set.Iio i.1, hs_cof_eq,
    fun _ ↦ by rintro _ ⟨x, -, rfl⟩; exact x.2,
    fun i ↦ Cardinal.mk_image_le.trans_lt ((Cardinal.mk_Iio_lt i.1 hord).trans_eq hS), ?_⟩
  have huniv : (⋃ i : s, Set.Iio i.1) = (Set.univ : Set ↥S) := by
    ext x; simp only [Set.mem_iUnion, Set.mem_Iio, Set.mem_univ, iff_true]
    obtain ⟨y, hxy⟩ := exists_gt x; obtain ⟨z, hzs, hyz⟩ := hs_cof y
    exact ⟨⟨z, hzs⟩, hxy.trans_le hyz⟩
  rw [← Set.image_iUnion, huniv, Subtype.coe_image_univ]

private lemma iUnion_le_zero (E : ℕ → Set ℕ) : (⋃ i ≤ 0, E i) = E 0 := by
  ext x; simp only [mem_iUnion, Nat.le_zero, exists_prop, exists_eq_left]

private lemma iUnion_le_succ (E : ℕ → Set ℕ) (k : ℕ) :
    (⋃ i ≤ k + 1, E i) = (⋃ i ≤ k, E i) ∪ E (k + 1) := by
  ext x; simp only [mem_iUnion, mem_union, exists_prop]
  refine ⟨?_, ?_⟩
  · rintro ⟨i, hi, hx⟩
    exact (Nat.lt_or_eq_of_le hi).elim (fun hlt ↦ Or.inl ⟨i, Nat.lt_succ_iff.mp hlt, hx⟩)
      (fun h ↦ Or.inr (h ▸ hx))
  · rintro (⟨i, hi, hx⟩ | hx)
    · exact ⟨i, Nat.le_succ_of_le hi, hx⟩
    · exact ⟨k + 1, le_rfl, hx⟩

private lemma ideal_iUnion_le_mem (I : Order.Ideal (Set ℕ)) {E : ℕ → Set ℕ}
    (hE : ∀ i : ℕ, E i ∈ I) (n : ℕ) : (⋃ i ≤ n, E i) ∈ I := by
  induction n with
  | zero => rw [iUnion_le_zero]; exact hE 0
  | succ k ih => rw [iUnion_le_succ]; exact I.sup_mem ih (hE (k + 1))

private def disjDiff (E : ℕ → Set ℕ) : ℕ → Set ℕ
  | 0 => E 0
  | n + 1 => E (n + 1) \ E n

private lemma disjDiff_mem_hatPI_of_mem_monoI {I : Order.Ideal (Set ℕ)}
    {E : ℕ → Set ℕ} (hE : E ∈ monoI I) : disjDiff E ∈ hatPI I := by
  rw [mem_monoI_iff_monotone] at hE; rw [mem_hatPI_iff]
  have hlt_disj : ∀ i j : ℕ, i < j → Disjoint (disjDiff E i) (disjDiff E j) := by
    intro i j hlt
    cases j with
    | zero => exact absurd hlt (Nat.not_lt_zero i)
    | succ m =>
      rw [Set.disjoint_left]; intro x hxi hxm
      have hxEi : x ∈ E i := by cases i with | zero => exact hxi | succ _ => exact hxi.1
      exact hxm.2 (hE.2 (Nat.lt_succ_iff.mp hlt) hxEi)
  refine ⟨fun n ↦ ?_, fun i j hij ↦ ?_⟩
  · cases n with | zero => exact hE.1 0 | succ k => exact I.lower Set.sdiff_subset (hE.1 (k + 1))
  · exact (lt_or_gt_of_ne hij).elim (hlt_disj i j) fun h ↦ (hlt_disj j i h).symm

private lemma iUnion_le_disjDiff_eq {E : ℕ → Set ℕ} (hmono : Monotone E) (n : ℕ) :
    (⋃ i ≤ n, disjDiff E i) = E n := by
  induction n with
  | zero => rw [iUnion_le_zero]; rfl
  | succ k ih =>
    rw [iUnion_le_succ, ih, disjDiff]; exact Set.union_sdiff_cancel (hmono (Nat.le_succ k))

private lemma partOfMonotone_mem_partI {J : Order.Ideal (Set ℕ)} {C : ℕ → Set ℕ}
    (hmem : ∀ k : ℕ, C k ∈ J) (hmono : Monotone C) (hcov : (⋃ k : ℕ, C k) = Set.univ) :
    disjDiff C ∈ partI J := by
  rw [mem_partI_iff]
  refine ⟨disjDiff_mem_hatPI_of_mem_monoI (mem_monoI_iff_monotone.mpr ⟨hmem, hmono⟩), ?_⟩
  ext x; simp only [mem_iUnion, mem_univ, iff_true]
  obtain ⟨k, hk⟩ := mem_iUnion.mp (hcov ▸ mem_univ x)
  obtain ⟨i, _, hxi⟩ := mem_iUnion₂.mp ((iUnion_le_disjDiff_eq hmono k).symm.subset hk)
  exact ⟨i, hxi⟩

private lemma bSigma_le_addOmega_aux (I J : Order.Ideal (Set ℕ)) :
    bSigma I J ≤ addOmega I J := by
  rw [bSigma_def, addOmega_def]
  refine le_sInf ?_
  rintro _ ⟨𝒜, ⟨h𝒜sub, h𝒜cov⟩, rfl⟩
  let ψ : Set ℕ → (ℕ → Set ℕ) := fun A _ ↦ A
  refine (sInf_le (a := (#(ψ '' 𝒜) : WithTop Cardinal.{0})) ?_).trans
    (WithTop.coe_le_coe.mpr Cardinal.mk_image_le)
  refine ⟨ψ '' 𝒜, ⟨?_, fun B hB ↦ ?_⟩, rfl⟩
  · rintro _ ⟨A, hA, rfl⟩
    exact mem_monoI_iff.mpr ⟨fun _ ↦ h𝒜sub hA, fun _ ↦ Subset.rfl⟩
  · obtain ⟨A, hA, hnot⟩ := h𝒜cov B (mem_monoI_iff.mp hB).1
    refine ⟨ψ A, ⟨A, hA, rfl⟩, ?_⟩
    have huniv : {n : ℕ | ¬ ψ A n ⊆ B n} = Set.univ := by ext n; simp [ψ, hnot n]
    exact huniv ▸ Set.infinite_univ

private lemma aleph_one_le_bSigma_aux {I J : Order.Ideal (Set ℕ)} (hIJ : I ≤ J) :
    (Cardinal.aleph 1 : WithTop Cardinal.{0}) ≤ bSigma I J := by
  rw [bSigma_def]
  refine le_sInf ?_
  rintro _ ⟨ℰ, ⟨hℰsub, hℰcov⟩, rfl⟩
  rw [WithTop.coe_le_coe]
  by_contra! hlt
  rw [Cardinal.lt_aleph_one_iff, Cardinal.le_aleph0_iff_set_countable] at hlt
  rcases ℰ.eq_empty_or_nonempty with rfl | hne
  · obtain ⟨E, hE, _⟩ := hℰcov (fun _ ↦ ∅)
      (mem_monoI_iff.mpr ⟨fun _ ↦ J.bot_mem, fun _ ↦ Subset.rfl⟩)
    exact hE
  · obtain ⟨e, he⟩ := hlt.exists_surjective hne
    let A : ℕ → Set ℕ := fun k ↦ ⋃ i ≤ k, (e i).1 k
    have hA : A ∈ monoI J := by
      rw [mem_monoI_iff]
      refine ⟨fun k ↦ ideal_iUnion_le_mem J (fun i ↦
          hIJ ((mem_monoI_iff.mp (hℰsub (e i).2)).1 k)) k,
        fun k x hx ↦ ?_⟩
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
      exact mem_iUnion₂.mpr ⟨i, Nat.le_succ_of_le hi,
        (mem_monoI_iff.mp (hℰsub (e i).2)).2 k hxi⟩
    obtain ⟨E, hE, hEinf⟩ := hℰcov A hA
    obtain ⟨i, hi⟩ := he ⟨E, hE⟩
    have hEi : E = (e i).1 := (congrArg Subtype.val hi).symm
    refine hEinf ((Set.finite_lt_nat i).subset fun k hk ↦ ?_)
    change k < i
    by_contra! hik
    exact hk fun x hx ↦ mem_iUnion₂.mpr ⟨i, hik, hEi ▸ hx⟩

private lemma bSigma_cof_ge_of_witness_bound {I J : Order.Ideal (Set ℕ)}
    {κ : Cardinal.{0}} (hc₀ : Cardinal.aleph0 ≤ κ)
    (hκ : bSigma I J = (κ : WithTop Cardinal.{0}))
    (hbound : (κ.ord.cof : WithTop Cardinal.{0}) < bSigma J J) : False := by
  have hκ_sInf := hκ
  rw [bSigma_def] at hκ_sInf
  obtain ⟨ℰ, ⟨hℰsub, hℰcov⟩, hℰcard⟩ := exists_witness_of_sInf_eq_coe hκ_sInf
  obtain ⟨ι, T, hι, hTsub, hTlt, hTunion⟩ := exists_iUnion_lt_card_of_eq_card hc₀ hℰcard
  have hTfail : ∀ i : ι, ∃ A ∈ monoI J, ∀ E ∈ T i, {n : ℕ | ¬ E n ⊆ A n}.Finite := by
    intro i
    by_contra! hwit
    have hle : bSigma I J ≤ (#(T i) : WithTop Cardinal.{0}) := by
      rw [bSigma_def]
      exact sInf_le ⟨T i, ⟨(hTsub i).trans hℰsub, fun A hA ↦
        let ⟨E, hE, hinf⟩ := hwit A hA; ⟨E, hE, Set.not_finite.mp hinf⟩⟩, rfl⟩
    exact not_lt_of_ge hle (hκ ▸ WithTop.coe_lt_coe.mpr (hTlt i))
  choose A hAJ hAfin using hTfail
  have hrange_lt : (#(Set.range A) : WithTop Cardinal.{0}) < bSigma J J :=
    lt_of_le_of_lt (WithTop.coe_le_coe.mpr (Cardinal.mk_range_le.trans_eq hι)) hbound
  have hnot : ¬ (Set.range A ⊆ monoI J ∧
      ∀ B ∈ monoI J, ∃ C ∈ Set.range A, {n : ℕ | ¬ C n ⊆ B n}.Infinite) :=
    (coe_lt_sInf_card_iff.mp (bSigma_def J J ▸ hrange_lt)) (Set.range A) le_rfl
  have hexB : ∃ B ∈ monoI J, ∀ i : ι, {n : ℕ | ¬ A i n ⊆ B n}.Finite := by
    by_contra hnone
    push Not at hnone
    exact hnot ⟨by rintro _ ⟨i, rfl⟩; exact hAJ i,
      fun B hB ↦ let ⟨i, hi⟩ := hnone B hB; ⟨A i, mem_range_self i, hi⟩⟩
  obtain ⟨B, hBJ, hBfin⟩ := hexB
  obtain ⟨E, hE, hEinf⟩ := hℰcov B hBJ
  obtain ⟨i, hEi⟩ := mem_iUnion.mp (hTunion.symm ▸ hE)
  refine hEinf (((hAfin i E hEi).union (hBfin i)).subset fun n hn ↦ ?_)
  by_cases hsub : E n ⊆ A i n
  · exact Or.inr fun hA ↦ hn (hsub.trans hA)
  · exact Or.inl hsub

end Helpers

/-! ### 2. Proposition 5.3(2)(a--c): Bounds for $\mathrm{add}_\omega$ (`paper.tex:1341-1351`) -/

section Proposition53AddOmega

/-- **Proposition 5.3(2)(a)** (`prop:bounds-for-add-omega`, `paper.tex:1343, 1377-1379`): if
$\mathcal{I} \not\subseteq \mathcal{J}$, then $\mathrm{add}_\omega(\mathcal{I}, \mathcal{J}) = 1$.
-/
theorem addOmega_eq_one_of_not_le {I J : Order.Ideal (Set ℕ)} (hIJ : ¬ I ≤ J) :
    addOmega I J = 1 := by
  refine le_antisymm ?_ ?_
  · have hex : ∃ E : Set ℕ, E ∈ I ∧ E ∉ J := by
      by_contra hnone; push Not at hnone; exact hIJ fun E hE ↦ hnone E hE
    obtain ⟨E, hEI, hEJ⟩ := hex
    rw [addOmega_def]
    have hle : sInf {(#𝒜 : WithTop Cardinal.{0}) | (𝒜 : Set (Set ℕ))
        (_ : 𝒜 ⊆ (I : Set (Set ℕ)) ∧
          ∀ B : ℕ → Set ℕ, (∀ n : ℕ, B n ∈ J) → ∃ A ∈ 𝒜, ∀ n : ℕ, ¬ A ⊆ B n)}
        ≤ (#({E} : Set (Set ℕ)) : WithTop Cardinal.{0}) :=
      sInf_le ⟨{E}, ⟨by rintro _ rfl; exact hEI,
        fun B hB ↦ ⟨E, mem_singleton E, fun n hsub ↦ hEJ (J.lower hsub (hB n))⟩⟩, rfl⟩
    simpa only [Cardinal.mk_singleton, WithTop.coe_one] using hle
  · rw [addOmega_def]; refine le_sInf ?_
    rintro _ ⟨𝒜, ⟨_, h𝒜cov⟩, rfl⟩
    rw [← WithTop.coe_one, WithTop.coe_le_coe]
    obtain ⟨A, hA, _⟩ := h𝒜cov (fun _ ↦ ∅) (fun _ ↦ J.bot_mem)
    exact (Cardinal.mk_singleton A).symm.trans_le
      (Cardinal.mk_le_mk_of_subset (Set.singleton_subset_iff.mpr hA))

/-- **Proposition 5.3(2)(b)** (`prop:bounds-for-add-omega`, `paper.tex:1344, 1381-1385`): for an
ideal $\mathcal{I}$ and free ideal $\mathcal{J}$ on $\mathbb{N}$ with $\mathcal{I} \subseteq
\mathcal{J}$, $\mathrm{add}^*(\mathcal{I}) \le \mathrm{add}_\omega(\mathcal{I}, \mathcal{J})$. -/
theorem addStar_le_addOmega_of_le {I J : Order.Ideal (Set ℕ)} (hIJ : I ≤ J) [hJ : J.IsFree] :
    Order.Ideal.addStar I ≤ addOmega I J := by
  obtain ⟨F₀, hF₀⟩ := exists_surjective_nat (Finset ℕ)
  let F : ℕ → Set ℕ := fun n ↦ (F₀ n : Set ℕ)
  rw [addOmega_def]; refine le_sInf ?_
  rintro _ ⟨𝒜, ⟨h𝒜sub, h𝒜cov⟩, rfl⟩
  refine Order.Ideal.addStar_le_of_forall_exists_diff_infinite h𝒜sub fun B hBI ↦ ?_
  obtain ⟨A, hA, hAnot⟩ := h𝒜cov (fun n ↦ B ∪ F n)
    fun n ↦ J.sup_mem (hIJ hBI) (hJ.finite_mem (F₀ n).finite_toSet)
  refine ⟨A, hA, fun hfin ↦ ?_⟩
  obtain ⟨n, hn⟩ := hF₀ hfin.toFinset
  refine hAnot n fun x hxA ↦ ?_
  by_cases hxB : x ∈ B
  · exact Or.inl hxB
  · refine Or.inr ?_; change x ∈ (F₀ n : Set ℕ)
    rw [hn, Finset.mem_coe, Set.Finite.mem_toFinset]; exact ⟨hxA, hxB⟩

/-- **Proposition 5.3(2)(b)** (`prop:bounds-for-add-omega`, `paper.tex:1344, 1381-1382`): for
ideals $\mathcal{I} \subseteq \mathcal{J}$ on $\mathbb{N}$,
$\aleph_1 \le \mathrm{add}_\omega(\mathcal{I}, \mathcal{J})$. -/
theorem aleph_one_le_addOmega_of_le {I J : Order.Ideal (Set ℕ)} (hIJ : I ≤ J) :
    (Cardinal.aleph 1 : WithTop Cardinal.{0}) ≤ addOmega I J :=
  (aleph_one_le_bSigma_aux hIJ).trans (bSigma_le_addOmega_aux I J)

/-- **Proposition 5.3(2)(c)** (`prop:bounds-for-add-omega`, `paper.tex:1349, 1387-1388`):
$\mathrm{add}_\omega(\mathcal{I}) = \infty$ if and only if $\mathcal{I}$ is countably generated.
-/
theorem addOmegaOne_eq_top_iff_isCountablyGenerated (I : Order.Ideal (Set ℕ)) :
    addOmegaOne I = ⊤ ↔ I.IsCountablyGenerated := by
  rw [addOmegaOne_def, addOmega_def, Order.Ideal.isCountablyGenerated_iff_exists_seq]
  constructor
  · intro htop; by_contra hncg
    have hmem : (#(I : Set (Set ℕ)) : WithTop Cardinal.{0}) ∈
        {(#𝒜 : WithTop Cardinal.{0}) | (𝒜 : Set (Set ℕ))
          (_ : 𝒜 ⊆ (I : Set (Set ℕ)) ∧
            ∀ B : ℕ → Set ℕ, (∀ n : ℕ, B n ∈ I) → ∃ A ∈ 𝒜, ∀ n : ℕ, ¬ A ⊆ B n)} := by
      refine ⟨(I : Set (Set ℕ)), ⟨Subset.rfl, fun B hB ↦ ?_⟩, rfl⟩
      by_contra hnone; push Not at hnone; exact hncg ⟨B, hB, hnone⟩
    exact not_lt_of_ge (htop ▸ sInf_le hmem) (WithTop.coe_lt_top _)
  · rintro ⟨B, hBI, hcof⟩
    have hemp : {(#𝒜 : WithTop Cardinal.{0}) | (𝒜 : Set (Set ℕ))
        (_ : 𝒜 ⊆ (I : Set (Set ℕ)) ∧
          ∀ B : ℕ → Set ℕ, (∀ n : ℕ, B n ∈ I) → ∃ A ∈ 𝒜, ∀ n : ℕ, ¬ A ⊆ B n)} = ∅ := by
      ext x; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro ⟨𝒜, ⟨h𝒜sub, h𝒜cov⟩, _⟩
      obtain ⟨A, hA, hnot⟩ := h𝒜cov B hBI; obtain ⟨n, hn⟩ := hcof A (h𝒜sub hA); exact hnot n hn
    rw [hemp, sInf_empty]

/-- **Proposition 5.3(2)(c)** (`prop:bounds-for-add-omega`, `paper.tex:1349, 1387-1388`):
$\mathrm{add}_\omega(\mathcal{I}) < \infty$ if and only if $\mathcal{I}$ is not countably
generated. -/
theorem addOmegaOne_lt_top_iff_not_isCountablyGenerated (I : Order.Ideal (Set ℕ)) :
    addOmegaOne I < ⊤ ↔ ¬ I.IsCountablyGenerated := by
  rw [lt_top_iff_ne_top, ne_eq, addOmegaOne_eq_top_iff_isCountablyGenerated]

/-- **Proposition 5.3(2)** (`prop:bounds-for-add-omega`, `paper.tex:1341-1351`): combined bounds
for $\mathrm{add}_\omega$. -/
theorem prop_bounds_for_addOmega (I J : Order.Ideal (Set ℕ)) [J.IsFree] :
    (¬ I ≤ J → addOmega I J = 1) ∧
    (I ≤ J → max (Cardinal.aleph 1 : WithTop Cardinal.{0}) (Order.Ideal.addStar I) ≤
      addOmega I J) ∧
    (addOmegaOne I < ⊤ ↔ ¬ I.IsCountablyGenerated) :=
  ⟨addOmega_eq_one_of_not_le,
    fun hIJ ↦ max_le (aleph_one_le_addOmega_of_le hIJ) (addStar_le_addOmega_of_le hIJ),
    addOmegaOne_lt_top_iff_not_isCountablyGenerated I⟩

end Proposition53AddOmega

/-! ### 3. Proposition 5.3(3)(a--d): Bounds for $\mathfrak{b}_\sigma$ (`paper.tex:1353-1363`) -/

section Proposition53BSigma

/-- **Proposition 5.3(3)(a)** (`prop:bounds-for-bsigma`, `paper.tex:1355, 1390-1395`): for every
free ideal $\mathcal{J}$ on $\mathbb{N}$, $\mathfrak{b}_\sigma(\mathrm{Fin}, \mathcal{J}) =
\mathfrak{b}$. -/
theorem bSigma_finite_eq_boundingNumber (J : Order.Ideal (Set ℕ)) [hJ : J.IsFree] :
    bSigma (Order.Ideal.finite ℕ) J = (Cardinal.boundingNumber : WithTop Cardinal.{0}) := by
  classical
  refine le_antisymm ?_ ?_
  · have hmin : bSigma (Order.Ideal.finite ℕ) J ≤
        bSubS (Order.Ideal.finite ℕ ⊓ J) J (Order.Ideal.finite ℕ) :=
      (thm_bSigma_eq_min (Order.Ideal.finite ℕ) J).symm ▸ min_le_left _ _
    rw [inf_eq_left.mpr hJ.finite_le, bSubS_finite_eq_boundingNumber J] at hmin
    exact hmin
  · refine le_trans ?_ (bSigma_mono_right (Order.Ideal.finite ℕ) hJ.finite_le)
    rw [bSigma_def]
    refine le_sInf ?_
    rintro _ ⟨ℰ, ⟨hℰsub, hℰcov⟩, rfl⟩
    rw [WithTop.coe_le_coe]
    by_contra! hlt
    let fE : ℰ → ℕ → ℕ := fun E k ↦
      (Order.Ideal.mem_finite.mp ((mem_monoI_iff.mp (hℰsub E.2)).1 k)).toFinset.sup id
    have hℱcard : #(Set.range fE) < Cardinal.boundingNumber := Cardinal.mk_range_le.trans_lt hlt
    obtain ⟨g, hg⟩ := Topology.isEventuallyBoundedSeq_iff.mp
      (Cardinal.isEventuallyBoundedSeq_of_card_lt_boundingNumber hℱcard)
    let G : ℕ → ℕ := fun k ↦ (Finset.range (k + 1)).sup g
    have hGmono : Monotone G := fun _ _ hmn ↦
      Finset.sup_mono (Finset.range_mono (Nat.add_le_add_right hmn 1))
    let A : ℕ → Set ℕ := fun k ↦ Set.Iic (G k)
    have hA : A ∈ monoI (Order.Ideal.finite ℕ) :=
      mem_monoI_iff.mpr ⟨fun k ↦ Order.Ideal.mem_finite.mpr (Set.finite_le_nat (G k)),
        fun k _ hx ↦ le_trans hx (hGmono (Nat.le_succ k))⟩
    obtain ⟨E, hE, hEinf⟩ := hℰcov A hA
    obtain ⟨k₀, hk₀⟩ := Filter.eventually_atTop.mp (hg (fE ⟨E, hE⟩) ⟨⟨E, hE⟩, rfl⟩)
    refine hEinf ((Set.finite_lt_nat k₀).subset fun k hk ↦ ?_)
    change k < k₀
    by_contra! hk_ge
    refine hk fun x hx ↦ ?_
    have hx_fin : x ∈
        (Order.Ideal.mem_finite.mp ((mem_monoI_iff.mp (hℰsub hE)).1 k)).toFinset :=
      (Set.Finite.mem_toFinset _).mpr hx
    exact (Finset.le_sup (f := id) hx_fin).trans ((hk₀ k hk_ge).trans
      (Finset.le_sup (f := g) (Finset.mem_range.mpr (Nat.lt_succ_self k))))

/-- **Proposition 5.3(3)(b)** (`prop:bounds-for-bsigma`, `paper.tex:1356, 1396-1397`): if
$\mathcal{I} \not\subseteq \mathcal{J}$, then $\mathfrak{b}_\sigma(\mathcal{I}, \mathcal{J}) =
1$. -/
theorem bSigma_eq_one_of_not_le {I J : Order.Ideal (Set ℕ)} (hIJ : ¬ I ≤ J) :
    bSigma I J = 1 := by
  refine le_antisymm ((bSigma_le_addOmega_aux I J).trans_eq (addOmega_eq_one_of_not_le hIJ)) ?_
  rw [bSigma_def]
  refine le_sInf ?_
  rintro _ ⟨ℰ, ⟨_, hℰcov⟩, rfl⟩
  rw [← WithTop.coe_one, WithTop.coe_le_coe]
  obtain ⟨E, hE, _⟩ := hℰcov (fun _ ↦ ∅)
    (mem_monoI_iff.mpr ⟨fun _ ↦ J.bot_mem, fun _ ↦ Subset.rfl⟩)
  exact (Cardinal.mk_singleton E).symm.trans_le
    (Cardinal.mk_le_mk_of_subset (Set.singleton_subset_iff.mpr hE))

/-- **Proposition 5.3(3)(c)** (lower bound, `prop:bounds-for-bsigma`, `paper.tex:1359, 1400-1406`):
if $\mathcal{I} \subseteq \mathcal{J}$, then $\aleph_1 \le \mathfrak{b}_\sigma(\mathcal{I},
\mathcal{J})$. -/
theorem aleph_one_le_bSigma_of_le {I J : Order.Ideal (Set ℕ)} (hIJ : I ≤ J) :
    (Cardinal.aleph 1 : WithTop Cardinal.{0}) ≤ bSigma I J :=
  aleph_one_le_bSigma_aux hIJ

/-- **Proposition 5.3(3)(c)** (upper bound, `prop:bounds-for-bsigma`, `paper.tex:1359, 1400-1401`):
for free ideals $\mathcal{I}, \mathcal{J}$ on $\mathbb{N}$, $\mathfrak{b}_\sigma(\mathcal{I},
\mathcal{J}) \le \mathfrak{b}$. -/
theorem bSigma_le_boundingNumber (I J : Order.Ideal (Set ℕ)) [hI : I.IsFree] [J.IsFree] :
    bSigma I J ≤ (Cardinal.boundingNumber : WithTop Cardinal.{0}) :=
  (bSigma_antitone_left hI.finite_le J).trans_eq (bSigma_finite_eq_boundingNumber J)

/-- **Proposition 5.3(3)(d)** (`prop:bounds-for-bsigma`, `paper.tex:1360, 1407-1413`): for free
ideals $\mathcal{I} \subseteq \mathcal{J}$ on $\mathbb{N}$, $\mathfrak{b}_\sigma(\mathcal{I},
\mathcal{J})$ is a cardinal with cofinality at least $\aleph_1$. -/
theorem bSigma_cof_ge_aleph_one (I J : Order.Ideal (Set ℕ)) [I.IsFree] [J.IsFree] (hIJ : I ≤ J) :
    ∃ κ : Cardinal.{0}, bSigma I J = (κ : WithTop Cardinal.{0}) ∧ Cardinal.aleph 1 ≤ κ.ord.cof := by
  have hlt_top : bSigma I J < ⊤ := (bSigma_le_boundingNumber I J).trans_lt (WithTop.coe_lt_top _)
  obtain ⟨κ, hκ⟩ := WithTop.ne_top_iff_exists.mp hlt_top.ne
  refine ⟨κ, hκ.symm, ?_⟩
  have hc₀ : Cardinal.aleph0 ≤ κ := (Cardinal.aleph0_le_aleph 1).trans
    (WithTop.coe_le_coe.mp ((aleph_one_le_bSigma_of_le hIJ).trans_eq hκ.symm))
  by_contra! hcof
  exact bSigma_cof_ge_of_witness_bound hc₀ hκ.symm
    (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr hcof) (aleph_one_le_bSigma_of_le (le_refl J)))

/-- **Proposition 5.3(3)** (`prop:bounds-for-bsigma`, `paper.tex:1353-1363`): combined bounds for
$\mathfrak{b}_\sigma$ on free ideals $\mathcal{I}, \mathcal{J}$ on $\mathbb{N}$. -/
theorem prop_bounds_for_bSigma (I J : Order.Ideal (Set ℕ)) [I.IsFree] [J.IsFree] :
    bSigma (Order.Ideal.finite ℕ) J = (Cardinal.boundingNumber : WithTop Cardinal.{0}) ∧
    (¬ I ≤ J → bSigma I J = 1) ∧
    (I ≤ J → (Cardinal.aleph 1 : WithTop Cardinal.{0}) ≤ bSigma I J ∧
      bSigma I J ≤ (Cardinal.boundingNumber : WithTop Cardinal.{0})) ∧
    (I ≤ J → ∃ κ : Cardinal.{0},
      bSigma I J = (κ : WithTop Cardinal.{0}) ∧ Cardinal.aleph 1 ≤ κ.ord.cof) :=
  ⟨bSigma_finite_eq_boundingNumber J, bSigma_eq_one_of_not_le,
    fun hIJ ↦ ⟨aleph_one_le_bSigma_of_le hIJ, bSigma_le_boundingNumber I J⟩,
    bSigma_cof_ge_aleph_one I J⟩

end Proposition53BSigma

/-! ### 4. Proposition 5.3(4): $\mathfrak{b}_\sigma(\mathcal{I}) \ge
$\mathfrak{b}_s(\mathrm{Fin}, \mathcal{I}, \mathcal{I}) =
\min\{\mathfrak{b}, \mathrm{add}^*(\mathcal{I})\}$ (`paper.tex:1365, 1417-1435`) -/

section Proposition53BSigmaBSubS

/-- **Proposition 5.3(4)** (`prop:bounds-for-bsigma-bs`, `paper.tex:1365, 1418`): direct proof
under standard Lean axioms of $\mathfrak{b}_s(\mathrm{Fin}, \mathcal{I}, \mathcal{I}) =
\min\{\mathfrak{b}, \mathrm{add}^*(\mathcal{I})\}$ for every free ideal $\mathcal{I}$ on
$\mathbb{N}$. -/
theorem bSubS_finite_left_eq_min (I : Order.Ideal (Set ℕ)) [hI : I.IsFree] :
    bSubS (Order.Ideal.finite ℕ) I I =
      min (Cardinal.boundingNumber : WithTop Cardinal.{0}) (Order.Ideal.addStar I) := by
  classical
  refine le_antisymm (le_min ?_ ?_) (withTop_card_le_of_forall_coe_lt fun κ hκ ↦ ?_)
  · exact (bSubS_antitone_right (Order.Ideal.finite ℕ) I hI.finite_le).trans_eq
      (bSubS_finite_eq_boundingNumber I)
  · rw [Order.Ideal.addStar_def, bSubS_def]
    refine le_sInf ?_
    rintro _ ⟨𝒜, ⟨h𝒜sub, h𝒜cov⟩, rfl⟩
    let φ : Set ℕ → (ℕ → Set ℕ) := fun A k ↦ if k = 0 then A else ∅
    refine (sInf_le (a := (#(φ '' 𝒜) : WithTop Cardinal.{0})) ?_).trans
      (WithTop.coe_le_coe.mpr Cardinal.mk_image_le)
    refine ⟨φ '' 𝒜, ⟨?_, fun P hP ↦ ?_⟩, rfl⟩
    · rintro _ ⟨A, hA, rfl⟩
      rw [mem_hatPI_iff]
      refine ⟨fun k ↦ ?_, fun i j hij ↦ ?_⟩
      · cases k with | zero => exact h𝒜sub hA | succ _ => exact I.bot_mem
      · cases i <;> cases j <;> simp [φ, Function.onFun] at hij ⊢
    · obtain ⟨A, hA, hinf⟩ := h𝒜cov (P 0) ((mem_hatPI_iff.mp (mem_partI_iff.mp hP).1).1 0)
      refine ⟨φ A, ⟨A, hA, rfl⟩, fun hfin ↦ hinf ?_⟩
      rw [Order.Ideal.mem_finite] at hfin
      refine hfin.subset fun x ⟨hxA, hxP0⟩ ↦ ?_
      obtain ⟨k, hxk⟩ := mem_iUnion.mp ((mem_partI_iff.mp hP).2 ▸ mem_univ x)
      obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = n + 1 :=
        Nat.exists_eq_succ_of_ne_zero fun hk0 ↦ hxP0 (hk0 ▸ hxk)
      exact mem_iUnion.mpr ⟨n, hxk, mem_iUnion₂.mpr ⟨0, Nat.zero_le n, hxA⟩⟩
  · rw [lt_min_iff] at hκ
    obtain ⟨hκb, hκa⟩ := hκ
    rw [bSubS_def, coe_lt_sInf_card_iff]
    rintro ℰ hℰle ⟨hℰsub, hℰcov⟩
    by_cases hκ_inf : Cardinal.aleph0 ≤ κ
    · let 𝒞 : Set (Set ℕ) := Set.range fun p : ℰ × ℕ ↦ p.1.1 p.2
      have h𝒞sub : 𝒞 ⊆ (I : Set (Set ℕ)) := by
        rintro _ ⟨⟨⟨E, hE⟩, i⟩, rfl⟩
        exact (mem_hatPI_iff.mp (hℰsub hE)).1 i
      have h𝒞card : #𝒞 ≤ κ := by
        refine Cardinal.mk_range_le.trans ?_
        rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_denumerable ℕ]
        exact (by gcongr : #ℰ * ℵ₀ ≤ κ * ℵ₀).trans_eq (Cardinal.mul_aleph0_eq hκ_inf)
      have hκa' : (κ : WithTop Cardinal.{0}) < Order.Ideal.addStar I := hκa
      obtain ⟨B, hBI, hBfin⟩ := Order.Ideal.lt_addStar_iff.mp hκa' 𝒞 h𝒞sub h𝒞card
      have hdiff_fin : ∀ (E : ℰ) (k : ℕ), ((⋃ i ≤ k, E.1 i) \ B).Finite := by
        intro E k
        refine ((Set.finite_le_nat k).biUnion fun i _ ↦ hBfin (E.1 i) ⟨⟨E, i⟩, rfl⟩).subset ?_
        rintro x ⟨hxE, hxB⟩
        obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hxE
        exact mem_iUnion₂.mpr ⟨i, hi, hxi, hxB⟩
      let fE : ℰ → ℕ → ℕ := fun E k ↦ (hdiff_fin E k).toFinset.sup id + 1
      have hℱcard : #(Set.range fE) < Cardinal.boundingNumber :=
        Cardinal.mk_range_le.trans_lt (hℰle.trans_lt (WithTop.coe_lt_coe.mp hκb))
      obtain ⟨g, hg⟩ := Topology.isEventuallyBoundedSeq_iff.mp
        (Cardinal.isEventuallyBoundedSeq_of_card_lt_boundingNumber hℱcard)
      let G : ℕ → ℕ := Nat.rec (g 0 + 1) fun n prev ↦ max (prev + 1) (g (n + 1))
      have hGmono : StrictMono G := strictMono_nat_of_lt_succ fun n ↦
        Nat.lt_of_lt_of_le (Nat.lt_succ_self (G n)) (le_max_left _ _)
      have hg_le : ∀ n : ℕ, g n ≤ G n := fun n ↦ by
        cases n with | zero => exact Nat.le_succ (g 0) | succ _ => exact le_max_right _ _
      let C : ℕ → Set ℕ := fun k ↦ B ∪ Set.Iio (G k)
      have hCmem : ∀ k : ℕ, C k ∈ I := fun k ↦
        I.sup_mem hBI (hI.finite_mem (Set.finite_lt_nat (G k)))
      have hCmono : Monotone C := fun _ _ hmn _ hx ↦
        hx.elim Or.inl fun hlt ↦ Or.inr (lt_of_lt_of_le hlt (hGmono.monotone hmn))
      have hCcov : (⋃ k : ℕ, C k) = Set.univ := by
        ext x
        simp only [mem_iUnion, mem_union, mem_Iio, mem_univ, iff_true, C]
        exact ⟨x + 1, Or.inr (Nat.lt_of_le_of_lt (hGmono.id_le x)
          (hGmono (Nat.lt_succ_self x)))⟩
      obtain ⟨E, hE, hnot⟩ :=
        hℰcov (disjDiff C) (partOfMonotone_mem_partI hCmem hCmono hCcov)
      obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.mp (hg (fE ⟨E, hE⟩) ⟨⟨E, hE⟩, rfl⟩)
      have hsub : (⋃ k : ℕ, disjDiff C (k + 1) ∩ ⋃ i ≤ k, E i) ⊆ Set.Iio (G n₀) := by
        intro x hx
        obtain ⟨k, hxC, hxE⟩ := mem_iUnion.mp hx
        have hxB : x ∉ B := fun hxB ↦ hxC.2 (Or.inl hxB)
        have hxGk1 : x < G (k + 1) := hxC.1.resolve_left hxB
        by_cases hkn : k < n₀
        · exact lt_of_lt_of_le hxGk1 (hGmono.monotone hkn)
        · exfalso
          have hx_fin : x ∈ (hdiff_fin ⟨E, hE⟩ k).toFinset :=
            (Set.Finite.mem_toFinset _).mpr ⟨hxE, hxB⟩
          have hx_lt : x < fE ⟨E, hE⟩ k := Nat.lt_succ_of_le (Finset.le_sup (f := id) hx_fin)
          exact hxC.2 (Or.inr (lt_of_lt_of_le hx_lt
            ((hn₀ k (Nat.le_of_not_lt hkn)).trans (hg_le k))))
      exact hnot (Order.Ideal.mem_finite.mpr ((Set.finite_lt_nat (G n₀)).subset hsub))
    · have hℰfin : ℰ.Finite :=
        Cardinal.lt_aleph0_iff_set_finite.mp (hℰle.trans_lt (not_le.mp hκ_inf))
      let C : ℕ → Set ℕ := fun n ↦ hℰfin.toFinset.sup (fun E ↦ ⋃ i ≤ n, E i) ∪ Set.Iic n
      have hCmem : ∀ n : ℕ, C n ∈ I := fun n ↦ I.sup_mem (I.finsetSup_mem_iff.mpr fun E hE ↦
        ideal_iUnion_le_mem I (mem_hatPI_iff.mp (hℰsub (hℰfin.mem_toFinset.mp hE))).1 n)
        (hI.finite_mem (Set.finite_le_nat n))
      have hCmono : Monotone C := fun m n hmn ↦ Set.union_subset_union
        (Finset.sup_mono_fun fun E _ x hx ↦ let ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
          mem_iUnion₂.mpr ⟨i, hi.trans hmn, hxi⟩)
        (fun _ hx ↦ le_trans hx hmn)
      have hCcov : (⋃ n : ℕ, C n) = Set.univ := by
        ext x; simp only [mem_iUnion, mem_union, mem_Iic, mem_univ, iff_true, C]
        exact ⟨x, Or.inr le_rfl⟩
      obtain ⟨E, hE, hnot⟩ := hℰcov (disjDiff C) (partOfMonotone_mem_partI hCmem hCmono hCcov)
      have hemp : (⋃ n : ℕ, disjDiff C (n + 1) ∩ ⋃ i ≤ n, E i) = ∅ := by
        ext x; simp only [mem_iUnion, mem_inter_iff, mem_empty_iff_false, iff_false]
        rintro ⟨n, hxC, hxE⟩
        exact hxC.2 (Or.inl (Finset.le_sup (f := fun F ↦ ⋃ i ≤ n, F i)
          (hℰfin.mem_toFinset.mpr hE) (mem_iUnion₂.mpr hxE)))
      exact hnot (hemp ▸ (Order.Ideal.finite ℕ).bot_mem)

/-- **Proposition 5.3(4)** (`prop:bounds-for-bsigma-bs`, `paper.tex:1365, 1420-1435`):
$\mathfrak{b}_s(\mathrm{Fin}, \mathcal{I}, \mathcal{I}) \le \mathfrak{b}_\sigma(\mathcal{I})$
for every ideal $\mathcal{I}$ on $\mathbb{N}$. -/
theorem bSubS_finite_left_le_bSigmaOne (I : Order.Ideal (Set ℕ)) :
    bSubS (Order.Ideal.finite ℕ) I I ≤ bSigmaOne I := by
  classical
  rw [bSigmaOne_def, bSigma_def, bSubS_def]
  refine le_sInf ?_
  rintro _ ⟨ℰ, ⟨hℰsub, hℰcov⟩, rfl⟩
  refine (sInf_le (a := (#(disjDiff '' ℰ) : WithTop Cardinal.{0})) ?_).trans
    (WithTop.coe_le_coe.mpr Cardinal.mk_image_le)
  refine ⟨disjDiff '' ℰ, ⟨?_, fun A hA ↦ ?_⟩, rfl⟩
  · rintro _ ⟨E, hE, rfl⟩
    exact disjDiff_mem_hatPI_of_mem_monoI (hℰsub hE)
  · let B : ℕ → Set ℕ := fun n ↦ ⋃ i ≤ n, A i
    have hB : B ∈ monoI I := by
      rw [mem_monoI_iff]
      refine ⟨ideal_iUnion_le_mem I (mem_hatPI_iff.mp (mem_partI_iff.mp hA).1).1,
        fun k x hx ↦ ?_⟩
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
      exact mem_iUnion₂.mpr ⟨i, Nat.le_succ_of_le hi, hxi⟩
    obtain ⟨E, hE, hEinf⟩ := hℰcov B hB
    refine ⟨disjDiff E, ⟨E, hE, rfl⟩, fun hfin ↦ ?_⟩
    rw [Order.Ideal.mem_finite] at hfin
    have hEmono : Monotone E := (mem_monoI_iff_monotone.mp (hℰsub hE)).2
    have hexA : ∀ a : ℕ, ∃ l : ℕ, a ∈ A l :=
      fun a ↦ mem_iUnion.mp ((mem_partI_iff.mp hA).2 ▸ mem_univ a)
    let l : ℕ → ℕ := fun a ↦ Classical.choose (hexA a)
    have hl_mem : ∀ a : ℕ, a ∈ A (l a) := fun a ↦ Classical.choose_spec (hexA a)
    let L : ℕ := hfin.toFinset.sup l
    obtain ⟨k, hknot, hkL⟩ := hEinf.exists_gt L
    have hknot' : ¬ E k ⊆ B k := hknot
    rw [Set.not_subset] at hknot'
    obtain ⟨a, haE, haB⟩ := hknot'
    have hkl : k < l a := by
      by_contra! hlk
      exact haB (mem_iUnion₂.mpr ⟨l a, hlk, hl_mem a⟩)
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l a ≠ 0)
    have ha_in : a ∈ ⋃ n : ℕ, A (n + 1) ∩ ⋃ i ≤ n, disjDiff E i := by
      refine mem_iUnion.mpr ⟨m, by simpa [hm] using hl_mem a, ?_⟩
      rw [iUnion_le_disjDiff_eq hEmono m]
      exact hEmono (by omega : k ≤ m) haE
    have hleL : l a ≤ L := Finset.le_sup (f := l) (hfin.mem_toFinset.mpr ha_in)
    omega

/-- **Proposition 5.3(4)** (`prop:bounds-for-bsigma-bs`, `paper.tex:1365, 1417-1435`): bundled
statement $\mathfrak{b}_\sigma(\mathcal{I}) \ge \mathfrak{b}_s(\mathrm{Fin}, \mathcal{I},
\mathcal{I}) = \min\{\mathfrak{b}, \mathrm{add}^*(\mathcal{I})\}$. -/
theorem prop_bounds_for_bSigma_bSubS (I : Order.Ideal (Set ℕ)) [I.IsFree] :
    bSubS (Order.Ideal.finite ℕ) I I ≤ bSigmaOne I ∧
    bSubS (Order.Ideal.finite ℕ) I I =
      min (Cardinal.boundingNumber : WithTop Cardinal.{0}) (Order.Ideal.addStar I) :=
  ⟨bSubS_finite_left_le_bSigmaOne I, bSubS_finite_left_eq_min I⟩

end Proposition53BSigmaBSubS

/-! ### 5. Corollaries 5.4 and 5.5 + Erratum 2 (`paper.tex:1438-1493`) -/

section Corollaries54And55

/-- **Corollary 5.4** (`cor:bounds-for-bsigma`, `paper.tex:1438-1446`): for every free ideal
$\mathcal{I}$ on $\mathbb{N}$, $\aleph_1 \le \mathfrak{b}_\sigma(\mathcal{I}) =
\min\{\mathfrak{b}_s(\mathcal{I}), \mathrm{add}_\omega(\mathcal{I})\} \le \mathfrak{b}$. -/
theorem cor_bounds_for_bSigmaOne (I : Order.Ideal (Set ℕ)) [I.IsFree] :
    (Cardinal.aleph 1 : WithTop Cardinal.{0}) ≤ bSigmaOne I ∧
    bSigmaOne I = min (bSubSOne I) (addOmegaOne I) ∧
    bSigmaOne I ≤ (Cardinal.boundingNumber : WithTop Cardinal.{0}) :=
  ⟨by simpa [bSigmaOne_def] using aleph_one_le_bSigma_of_le (le_refl I),
    thm_bSigmaOne_eq_min I,
    by simpa [bSigmaOne_def] using bSigma_le_boundingNumber I I⟩

private lemma exists_space_of_nonConv_eq_coe
    {α β : ∀ {X : Type}, (ℕ → X → ℝ) → Prop} {κ : Cardinal.{0}}
    (h : nonConv α β = (κ : WithTop Cardinal.{0})) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : T4Space X),
      ¬ InConvClass X α β ∧ #X = κ := by
  let S₀ : Set Cardinal.{0} :=
    {#X | (X : Type) (_ : TopologicalSpace X) (_ : T4Space X) (_ : ¬ InConvClass X α β)}
  have himg : {(#X : WithTop Cardinal.{0}) |
      (X : Type) (_ : TopologicalSpace X) (_ : T4Space X) (_ : ¬ InConvClass X α β)} =
      (fun c : Cardinal.{0} ↦ (c : WithTop Cardinal.{0})) '' S₀ := by
    ext x; constructor
    · rintro ⟨X, htop, ht4, hnot, rfl⟩; exact ⟨#X, ⟨X, htop, ht4, hnot, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨X, htop, ht4, hnot, rfl⟩, rfl⟩; exact ⟨X, htop, ht4, hnot, rfl⟩
  rw [nonConv_def, himg] at h
  have hne : S₀.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Set.image_empty, sInf_empty] at h
    exact WithTop.top_ne_coe h
  rw [← coe_sInf_eq_sInf_image hne, WithTop.coe_eq_coe] at h
  obtain ⟨X, htop, ht4, hnot, hcard⟩ := csInf_mem hne
  exact ⟨X, htop, ht4, hnot, hcard.trans h⟩

private lemma isRegular_of_nonConv_pointwise
    {I : Order.Ideal (Set ℕ)} {β : ∀ {X : Type}, (ℕ → X → ℝ) → Prop} {c : WithTop Cardinal.{0}}
    (hale : (Cardinal.aleph 1 : WithTop Cardinal.{0}) ≤ c) (hlt_top : c < ⊤)
    (hnon : nonConv (TendstoIdealPointwise I) β = c)
    (hrev : ∀ (X : Type) {f : ℕ → X → ℝ}, β f → TendstoIdealPointwise I f)
    (himp : ∀ (X : Type), (#X : WithTop Cardinal.{0}) < c →
      ∀ {f : ℕ → X → ℝ}, TendstoIdealPointwise I f → β f)
    (hcov : ∀ (X : Type) (ι : Type) (f : ℕ → X → ℝ) (X_ : ι → Set X),
      (⋃ i, X_ i) = Set.univ → (#ι : WithTop Cardinal.{0}) < c →
      (∀ i, β (seqRestrict f (X_ i))) → β f) :
    ∃ κ : Cardinal.{0}, c = (κ : WithTop Cardinal.{0}) ∧ κ.IsRegular := by
  obtain ⟨κ, hκ⟩ := WithTop.ne_top_iff_exists.mp hlt_top.ne
  have hc₀ : Cardinal.aleph0 ≤ κ :=
    (Cardinal.aleph0_le_aleph 1).trans (WithTop.coe_le_coe.mp (hale.trans_eq hκ.symm))
  refine ⟨κ, hκ.symm, hc₀, ?_⟩
  by_contra! hcof
  obtain ⟨X, htop, ht4, hnot, hXcard⟩ := exists_space_of_nonConv_eq_coe (hnon.trans hκ.symm)
  let _ := htop
  rw [inConvClass_iff] at hnot
  push Not at hnot
  obtain ⟨f, _, hnotiff⟩ := hnot ht4
  rcases hnotiff with ⟨hf_pt, hf_nbeta⟩ | ⟨hf_npt, hf_beta⟩
  · obtain ⟨ι, X_, hι, _, hX_lt, hX_cov⟩ :=
      exists_iUnion_lt_card_of_eq_card hc₀ (Cardinal.mk_univ.trans hXcard)
    refine hf_nbeta (hcov X ι f X_ hX_cov (hκ.symm ▸ WithTop.coe_lt_coe.mpr (hι ▸ hcof))
      fun i ↦ himp (X_ i) (hκ.symm ▸ WithTop.coe_lt_coe.mpr (hX_lt i)) (hf_pt.restrict (X_ i)))
  · exact hf_npt (hrev X hf_beta)

/-- **Corollary 5.5(1)** (`cor:bs-is-regular`, `paper.tex:1453, 1457-1458`): for every free ideal
$\mathcal{I}$ on $\mathbb{N}$, $\mathfrak{b}_s(\mathcal{I})$ is a regular cardinal (proved
topologically via Theorem 4.3, Proposition 4.5, and Corollary 4.7). -/
theorem bSubSOne_isRegular (I : Order.Ideal (Set ℕ)) [I.IsFree] :
    ∃ κ : Cardinal.{0}, bSubSOne I = (κ : WithTop Cardinal.{0}) ∧ κ.IsRegular :=
  isRegular_of_nonConv_pointwise (aleph_one_le_bSubSOne I)
    ((bSubSOne_le_continuum I).trans_lt (WithTop.coe_lt_top _))
    (cor_nonConv_pointwise_quasiNormal_eq_bSubSOne I)
    (fun _ _ hf ↦ hf.tendstoIdealPointwise)
    (fun _ hlt _ hf ↦
      thm_pointwise_implies_quasiNormal_of_card_lt' (by simpa [bSubSOne_def] using hlt) hf)
    (fun _ _ _ _ hcov hlt hqn ↦ prop_quasiNormal_iUnion_of_card_lt_bSubSOne' hcov hlt hqn)

/-- **Corollary 5.5(2)** (`cor:bs-is-regular`, `paper.tex:1453, 1459-1473`, topological proof): for
every free ideal $\mathcal{I}$ on $\mathbb{N}$, $\mathfrak{b}_\sigma(\mathcal{I})$ is a regular
cardinal. -/
theorem bSigmaOne_isRegular (I : Order.Ideal (Set ℕ)) [I.IsFree] :
    ∃ κ : Cardinal.{0}, bSigmaOne I = (κ : WithTop Cardinal.{0}) ∧ κ.IsRegular :=
  isRegular_of_nonConv_pointwise (cor_bounds_for_bSigmaOne I).1
    ((cor_bounds_for_bSigmaOne I).2.2.trans_lt (WithTop.coe_lt_top _))
    (cor_nonConv_pointwise_sigmaUniform_eq_bSigmaOne I)
    (fun _ _ hf ↦ hf.tendstoIdealQuasiNormal.tendstoIdealPointwise)
    (fun _ hlt _ hf ↦
      thm_pointwise_implies_sigmaUniform_of_card_lt' (by simpa [bSigmaOne_def] using hlt) hf)
    (fun _ _ _ _ hcov hlt hsu ↦ prop_sigmaUniform_iUnion_of_card_lt_bSigmaOne' hcov hlt hsu)

/-- **Corollary 5.5(2)** (`cor:bs-is-regular`, `paper.tex:1453, 1475-1481`, combinatorial proof):
direct witness-decomposition proof that $\mathfrak{b}_\sigma(\mathcal{I})$ is regular. -/
theorem bSigmaOne_isRegular_combinatorial (I : Order.Ideal (Set ℕ)) [I.IsFree] :
    ∃ κ : Cardinal.{0}, bSigmaOne I = (κ : WithTop Cardinal.{0}) ∧ κ.IsRegular := by
  have hlt_top : bSigmaOne I < ⊤ :=
    (cor_bounds_for_bSigmaOne I).2.2.trans_lt (WithTop.coe_lt_top _)
  obtain ⟨κ, hκ⟩ := WithTop.ne_top_iff_exists.mp hlt_top.ne
  have hc₀ : Cardinal.aleph0 ≤ κ := (Cardinal.aleph0_le_aleph 1).trans
    (WithTop.coe_le_coe.mp ((cor_bounds_for_bSigmaOne I).1.trans_eq hκ.symm))
  refine ⟨κ, hκ.symm, hc₀, ?_⟩
  by_contra! hcof
  have hκ_eq : bSigma I I = (κ : WithTop Cardinal.{0}) := (bSigmaOne_def I).symm.trans hκ.symm
  exact bSigma_cof_ge_of_witness_bound hc₀ hκ_eq (hκ_eq ▸ WithTop.coe_lt_coe.mpr hcof)

/-- **Erratum 2 (counterexample)** (`paper.tex:1453`): $\mathrm{add}_\omega(\mathrm{Fin}) = \top$,
because $\mathrm{Fin}$ is countably generated. -/
theorem erratum_cor55_finite_addOmegaOne_eq_top : addOmegaOne (Order.Ideal.finite ℕ) = ⊤ :=
  (addOmegaOne_eq_top_iff_isCountablyGenerated _).mpr (Order.Ideal.isCountablyGenerated_finite ℕ)

/-- **Erratum 2 (refutation)** (`paper.tex:1453`): the literal claim in Corollary 5.5 that
$\mathrm{add}_\omega(\mathcal{I})$ is a regular cardinal for every ideal (even restricted to free
ideals) is false, as witnessed by `Order.Ideal.finite ℕ`. -/
theorem erratum_cor55_literal_false :
    ¬ (∀ I : Order.Ideal (Set ℕ), I.IsFree →
      ∃ κ : Cardinal.{0}, addOmegaOne I = (κ : WithTop Cardinal.{0}) ∧ κ.IsRegular) := by
  intro h
  obtain ⟨κ, hκ, _⟩ := h (Order.Ideal.finite ℕ) (Order.Ideal.isFree_finite ℕ)
  rw [erratum_cor55_finite_addOmegaOne_eq_top] at hκ
  exact WithTop.top_ne_coe hκ

/-- **Erratum 2 (sharp repair)** (`cor:bs-is-regular`, `paper.tex:1453, 1483-1492`): for any ideal
$\mathcal{I}$ on $\mathbb{N}$ that is not countably generated, $\mathrm{add}_\omega(\mathcal{I})$
is a regular cardinal. -/
theorem addOmegaOne_isRegular_of_not_isCountablyGenerated {I : Order.Ideal (Set ℕ)}
    (hncg : ¬ I.IsCountablyGenerated) :
    ∃ κ : Cardinal.{0}, addOmegaOne I = (κ : WithTop Cardinal.{0}) ∧ κ.IsRegular := by
  have hlt_top : addOmegaOne I < ⊤ := (addOmegaOne_lt_top_iff_not_isCountablyGenerated I).mpr hncg
  obtain ⟨κ, hκ⟩ := WithTop.ne_top_iff_exists.mp hlt_top.ne
  have hc₁ : Cardinal.aleph 1 ≤ κ := WithTop.coe_le_coe.mp
    ((aleph_one_le_addOmega_of_le (le_refl I)).trans_eq ((addOmegaOne_def I).symm.trans hκ.symm))
  have hc₀ : Cardinal.aleph0 ≤ κ := (Cardinal.aleph0_le_aleph 1).trans hc₁
  refine ⟨κ, hκ.symm, hc₀, ?_⟩
  by_contra! hcof
  have hκ_eq : addOmega I I = (κ : WithTop Cardinal.{0}) := (addOmegaOne_def I).symm.trans hκ.symm
  have hκ_sInf := hκ_eq
  rw [addOmega_def] at hκ_sInf
  obtain ⟨ℬ, ⟨hℬsub, hℬcov⟩, hℬcard⟩ := exists_witness_of_sInf_eq_coe hκ_sInf
  obtain ⟨ι, T, hι, hTsub, hTlt, hTunion⟩ := exists_iUnion_lt_card_of_eq_card hc₀ hℬcard
  have hTfail : ∀ i : ι, ∃ C : ℕ → Set ℕ, (∀ n : ℕ, C n ∈ I) ∧ ∀ B ∈ T i, ∃ n : ℕ, B ⊆ C n := by
    intro i
    by_contra! hnone
    have hle : addOmega I I ≤ (#(T i) : WithTop Cardinal.{0}) := by
      rw [addOmega_def]
      exact sInf_le ⟨T i, ⟨(hTsub i).trans hℬsub, hnone⟩, rfl⟩
    exact not_lt_of_ge hle (hκ_eq ▸ WithTop.coe_lt_coe.mpr (hTlt i))
  choose C hCI hCcov using hTfail
  let 𝒞 : Set (Set ℕ) := Set.range fun p : ι × ℕ ↦ C p.1 p.2
  have h𝒞lt : #𝒞 < κ := by
    refine Cardinal.mk_range_le.trans_lt ?_
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_denumerable ℕ]
    exact Cardinal.mul_lt_of_lt hc₀ (hι ▸ hcof) (Cardinal.aleph0_lt_aleph_one.trans_le hc₁)
  have hnot : ¬ (𝒞 ⊆ (I : Set (Set ℕ)) ∧
      ∀ D : ℕ → Set ℕ, (∀ k : ℕ, D k ∈ I) → ∃ S ∈ 𝒞, ∀ k : ℕ, ¬ S ⊆ D k) :=
    (coe_lt_sInf_card_iff.mp (addOmega_def I I ▸ hκ_eq ▸ WithTop.coe_lt_coe.mpr h𝒞lt)) 𝒞 le_rfl
  have hexD : ∃ D : ℕ → Set ℕ, (∀ k : ℕ, D k ∈ I) ∧ ∀ S ∈ 𝒞, ∃ k : ℕ, S ⊆ D k := by
    by_contra hnone
    push Not at hnone
    exact hnot ⟨by rintro _ ⟨⟨i, n⟩, rfl⟩; exact hCI i n, hnone⟩
  obtain ⟨D, hDI, hDcov⟩ := hexD
  obtain ⟨B, hB, hBnot⟩ := hℬcov D hDI
  obtain ⟨i, hBi⟩ := mem_iUnion.mp (hTunion.symm ▸ hB)
  obtain ⟨n, hn⟩ := hCcov i B hBi
  obtain ⟨k, hk⟩ := hDcov (C i n) ⟨(i, n), rfl⟩
  exact hBnot k (hn.trans hk)

/-- **Corollary 5.5 (repaired)** (`cor:bs-is-regular`, `paper.tex:1451-1493`): for every free
ideal $\mathcal{I}$ on $\mathbb{N}$, $\mathfrak{b}_s(\mathcal{I})$ and
$\mathfrak{b}_\sigma(\mathcal{I})$ are regular cardinals, and $\mathrm{add}_\omega(\mathcal{I})$
is a regular cardinal whenever $\mathcal{I}$ is not countably generated. -/
theorem cor_cardinals_isRegular_repaired (I : Order.Ideal (Set ℕ)) [I.IsFree] :
    (∃ κ : Cardinal.{0}, bSubSOne I = (κ : WithTop Cardinal.{0}) ∧ κ.IsRegular) ∧
    (∃ κ : Cardinal.{0}, bSigmaOne I = (κ : WithTop Cardinal.{0}) ∧ κ.IsRegular) ∧
    (¬ I.IsCountablyGenerated →
      ∃ κ : Cardinal.{0}, addOmegaOne I = (κ : WithTop Cardinal.{0}) ∧ κ.IsRegular) :=
  ⟨bSubSOne_isRegular I, bSigmaOne_isRegular I, addOmegaOne_isRegular_of_not_isCountablyGenerated⟩

end Corollaries54And55

/-! ### 6. Subsection 5.1.1: $P$-Ideals (`paper.tex:1500-1552`) -/

section PIdeals

/-- **Remark** (`paper.tex:1503`): for every $P$-ideal $\mathcal{I}$ on $\mathbb{N}$,
$\aleph_1 \le \mathrm{add}^*(\mathcal{I})$. -/
theorem aleph_one_le_addStar_of_isPIdeal {I : Order.Ideal (Set ℕ)} (hP : I.IsPIdeal) :
    (Cardinal.aleph 1 : WithTop Cardinal.{0}) ≤ Order.Ideal.addStar I :=
  Order.Ideal.aleph_one_le_addStar_of_isPIdeal hP

/-- **Remark** (`paper.tex:1503`): for every non-$P$-ideal $\mathcal{I}$ on $\mathbb{N}$,
$\mathrm{add}^*(\mathcal{I}) = \aleph_0$. -/
theorem addStar_eq_aleph0_of_not_isPIdeal {I : Order.Ideal (Set ℕ)} (hnP : ¬ I.IsPIdeal) :
    Order.Ideal.addStar I = Cardinal.aleph0 :=
  Order.Ideal.addStar_eq_aleph0_of_not_isPIdeal hnP

/-- **Remark** (`paper.tex:1506-1513`): for any free non-$P$-ideal $\mathcal{I}$ on $\mathbb{N}$,
$\mathfrak{b}_s(\mathrm{Fin}, \mathcal{I}, \mathcal{I}) = \mathrm{add}^*(\mathcal{I}) = \aleph_0 <
\aleph_1 \le \mathfrak{b}_\sigma(\mathcal{I})$. -/
theorem remark_nonPIdeal_bSubS_finite_lt_bSigmaOne {I : Order.Ideal (Set ℕ)}
    (hnP : ¬ I.IsPIdeal) [I.IsFree] :
    bSubS (Order.Ideal.finite ℕ) I I = Cardinal.aleph0 ∧
    (Cardinal.aleph0 : WithTop Cardinal.{0}) < (Cardinal.aleph 1 : WithTop Cardinal.{0}) ∧
    (Cardinal.aleph 1 : WithTop Cardinal.{0}) ≤ bSigmaOne I := by
  have hmin : min (Cardinal.boundingNumber : WithTop Cardinal.{0}) (Order.Ideal.addStar I) =
      Cardinal.aleph0 := by
    rw [addStar_eq_aleph0_of_not_isPIdeal hnP]
    exact min_eq_right (WithTop.coe_le_coe.mpr
      ((Cardinal.aleph0_le_aleph 1).trans Cardinal.aleph_one_le_boundingNumber))
  exact ⟨(bSubS_finite_left_eq_min I).trans hmin,
    WithTop.coe_lt_coe.mpr Cardinal.aleph0_lt_aleph_one, (cor_bounds_for_bSigmaOne I).1⟩

/-- **Proposition 5.6** (`prop:for-Pideals-add-omega-equals-adds`, `paper.tex:1516-1530`): if
$\mathcal{I}$ is a free $P$-ideal on $\mathbb{N}$, then $\mathrm{add}_\omega(\mathcal{I}) =
\mathrm{add}^*(\mathcal{I})$. -/
theorem prop_addOmegaOne_eq_addStar_of_isPIdeal {I : Order.Ideal (Set ℕ)}
    (hP : I.IsPIdeal) [I.IsFree] : addOmegaOne I = Order.Ideal.addStar I := by
  rw [addOmegaOne_def]
  refine le_antisymm ?_ (addStar_le_addOmega_of_le (le_refl I))
  rw [addOmega_def, Order.Ideal.addStar_def]
  refine le_sInf ?_
  rintro _ ⟨𝒜, ⟨h𝒜sub, h𝒜cov⟩, rfl⟩
  refine sInf_le ⟨𝒜, ⟨h𝒜sub, fun B hB ↦ ?_⟩, rfl⟩
  obtain ⟨B₀, hB₀I, hB₀fin⟩ := Order.Ideal.isPIdeal_iff.mp hP B hB
  obtain ⟨A, hA, hAinf⟩ := h𝒜cov B₀ hB₀I
  exact ⟨A, hA, fun n hsub ↦ hAinf ((hB₀fin n).subset (Set.sdiff_subset_sdiff_left hsub))⟩

/-- **Corollary 5.7** (`cor:bsigma-for-P-ideals`, `paper.tex:1537-1552`): if $\mathcal{I}$ is a
free $P$-ideal on $\mathbb{N}$, then $\mathfrak{b}_\sigma(\mathcal{I}) =
\mathfrak{b}_s(\mathrm{Fin}, \mathcal{I}, \mathcal{I}) = \min\{\mathfrak{b},
\mathrm{add}^*(\mathcal{I})\} \le \mathrm{add}_\omega(\mathcal{I})$. -/
theorem cor_bSigmaOne_of_isPIdeal {I : Order.Ideal (Set ℕ)} (hP : I.IsPIdeal) [I.IsFree] :
    bSigmaOne I = bSubS (Order.Ideal.finite ℕ) I I ∧
    bSubS (Order.Ideal.finite ℕ) I I =
      min (Cardinal.boundingNumber : WithTop Cardinal.{0}) (Order.Ideal.addStar I) ∧
    min (Cardinal.boundingNumber : WithTop Cardinal.{0}) (Order.Ideal.addStar I) ≤
      addOmegaOne I := by
  have heq_min := bSubS_finite_left_eq_min I
  have hb_le : bSigmaOne I ≤ bSubS (Order.Ideal.finite ℕ) I I := by
    rw [heq_min]
    refine le_min (cor_bounds_for_bSigmaOne I).2.2 ?_
    rw [← prop_addOmegaOne_eq_addStar_of_isPIdeal hP]
    exact (cor_bounds_for_bSigmaOne I).2.1 ▸ min_le_right _ _
  exact ⟨le_antisymm hb_le (bSubS_finite_left_le_bSigmaOne I), heq_min,
    (min_le_right _ _).trans_eq (prop_addOmegaOne_eq_addStar_of_isPIdeal hP).symm⟩

end PIdeals

end Papers.arxiv_2308_09557
