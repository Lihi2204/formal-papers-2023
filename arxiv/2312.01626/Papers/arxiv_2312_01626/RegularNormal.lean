module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuan Sun, "Some remarks on selectively
   star-ccc spaces", arXiv:2312.01626 (v1), https://arxiv.org/abs/2312.01626. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_01626.Implications
public import Mathlib.Topology.Separation.GDelta

import Mathlib.Topology.Separation.CompletelyRegular

/-!
# Star-Covering Equivalences on Regular, Normal, and Perfectly Normal Spaces

Formalization of the second half of Section 3 of Yuan Sun, "Some remarks on selectively star-ccc
spaces" (`arXiv:2312.01626v1`): Theorem 15 (regular weakly star-Lindelöf spaces are DCCC),
multi-step regular shrinking (regular weakly $\omega$-star-Lindelöf spaces are DCCC), Corollary 16
(11-fold equivalence on regular spaces), van Douwen's normality theorem and Corollary 17 (11-fold
equivalence on normal regular and $T_4$ spaces, answering Question 4.10 of Xuan and Song
negatively), and Corollary 18 (12-fold equivalence with the countable chain condition on perfectly
normal spaces), all proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2312_01626.isDcccSpace_of_regularSpace_isWeaklyOmegaStarLindelofSpace`,
  `Papers.arxiv_2312_01626.isDcccSpace_of_regularSpace_isWeaklyStarLindelofSpace`: Theorem 15 and
  its multi-step iterated-star generalization via $(n+2)$-fold regular shrinking across
  $\Omega_0 \times \mathbb{N}$.
- `Papers.arxiv_2312_01626.regularSpace_starCovering_tfae`,
  `Papers.arxiv_2312_01626.regularSpace_starCovering_indexed_iff`: Corollary 16 and all
  intermediate $k$-star-covering equivalences on regular spaces.
- `Papers.arxiv_2312_01626.isWeaklyStronglyStarLindelofSpace_of_normalRegular_isDcccSpace`,
  `Papers.arxiv_2312_01626.normalSpace_regularSpace_starCovering_tfae`,
  `Papers.arxiv_2312_01626.normalSpace_regularSpace_starCovering_indexed_iff`,
  `Papers.arxiv_2312_01626.t4Space_starCovering_tfae`,
  `Papers.arxiv_2312_01626.not_exists_normalRegular_selThreeStarCcc_not_weaklyStarLindelof`:
  van Douwen's normality theorem, Corollary 17, its $T_4$ specialization, and the negative answer
  to Question 4.10 of Xuan and Song.
- `Papers.arxiv_2312_01626.hasSuslinProperty_of_perfectlyNormalSpace_isDcccSpace`,
  `Papers.arxiv_2312_01626.perfectlyNormalSpace_starCovering_tfae`,
  `Papers.arxiv_2312_01626.perfectlyNormalSpace_starCovering_indexed_iff`: Corollary 18 on
  perfectly normal spaces.

## Source correspondence

- `main.tex` lines 203–233 (`Section 3. general implications`:
  Theorem 15, Corollary 16, Corollary 17, Corollary 18, and Question 4.10 answer,
  `arXiv:2312.01626v1`).

## Formalization Notes

- In Theorem 15 (`main.tex` lines 205–213), the printed cover
  $\mathcal{V} = \{U_\alpha : \alpha \in S\} \cup \{X - \overline{V_\alpha}\}$ uses single
  shrinking and omits taking the union inside the complement; double shrinking
  $x_\alpha \in W_\alpha \subseteq \overline{W_\alpha} \subseteq V_\alpha \subseteq
  \overline{V_\alpha} \subseteq U_\alpha$ with shells $\{V_\alpha\}$,
  $\{U_\alpha \setminus \overline{W_\alpha}\}$, and
  $\{X \setminus \bigcup_\alpha \overline{V_\alpha}\}$ repairs the proof cleanly (and
  $(n+2)$-fold shrinking across $\Omega_0 \times \mathbb{N}$ generalizes it to weakly
  $\omega$-star-Lindelöf spaces).
- Corollaries 16, 17, and 18 (`main.tex` lines 219–229) require `[Nonempty X]` because
  `IsSelectivelyNStarCccSpace k Empty` and `IsSelectivelyOmegaStarCccSpace Empty` are false
  (`not_isSelectivelyNStarCccSpace_empty`, `not_isSelectivelyOmegaStarCccSpace_empty`), whereas
  Question 4.10's negative existential
  `not_exists_normalRegular_selThreeStarCcc_not_weaklyStarLindelof` holds without `Nonempty X`.
  Corollary 17 also pairs `[NormalSpace X]` with `[RegularSpace X]` (equivalently `[T4Space X]`)
  because Mathlib's `NormalSpace` does not assume $T_1$ or regularity.
-/

public section

namespace Papers.arxiv_2312_01626

open Set Topology Cardinal

section RegularShrinking

private lemma exists_open_nhds_closure_subset {X : Type*} [TopologicalSpace X] [RegularSpace X]
    {x : X} {U : Set X} (hUo : IsOpen U) (hxU : x ∈ U) :
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ closure V ⊆ U := by
  have hd := RegularSpace.regular hUo.isClosed_compl (notMem_compl_iff.mpr hxU)
  rw [Filter.disjoint_iff] at hd
  obtain ⟨s', hs', t', ht', hst⟩ := hd
  obtain ⟨O, hUO, hOo, hOs'⟩ := mem_nhdsSet_iff_exists.mp hs'
  obtain ⟨V, hVt', hVo, hxV⟩ := mem_nhds_iff.mp ht'
  refine ⟨V, hVo, hxV, (closure_minimal (fun y hyV ↦ ?_) hUO.isClosed_compl).trans ?_⟩
  · intro hyO
    exact disjoint_left.mp hst (hOs' hyO) (hVt' hyV)
  · exact fun y hyO ↦ by_contra fun hyU ↦ hyO (hOo hyU)

private lemma exists_regular_shrinking_chain :
    ∀ (k : ℕ) {X : Type*} [TopologicalSpace X] [RegularSpace X] {x : X} {U : Set X},
      IsOpen U → x ∈ U →
        ∃ W : Fin (k + 1) → Set X,
          (∀ i, IsOpen (W i)) ∧ x ∈ W 0 ∧ closure (W ⟨k, Nat.lt_succ_self k⟩) ⊆ U ∧
            ∀ i : Fin k, closure (W i.castSucc) ⊆ W i.succ
  | 0, _, _, _, _, _, hUo, hxU => by
    obtain ⟨V, hVo, hxV, hVU⟩ := exists_open_nhds_closure_subset hUo hxU
    exact ⟨fun _ ↦ V, fun _ ↦ hVo, hxV, hVU, fun i ↦ Fin.elim0 i⟩
  | k + 1, _, _, _, _, _, hUo, hxU => by
    obtain ⟨W₀, hW₀o, hxW₀, hW₀U, hW₀step⟩ := exists_regular_shrinking_chain k hUo hxU
    obtain ⟨V₀, hV₀o, hxV₀, hV₀W₀⟩ := exists_open_nhds_closure_subset (hW₀o 0) hxW₀
    refine ⟨Fin.cases V₀ W₀, ?_, ?_, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ ?_ i
      · exact hV₀o
      · intro j
        exact hW₀o j
    · simpa using hxV₀
    · simpa using hW₀U
    · intro i
      refine Fin.cases ?_ ?_ i
      · exact hV₀W₀
      · intro j
        exact hW₀step j

private lemma exists_omegaOne_prod_nat_embedding.{u} {α : Type u} (hα : ¬ Countable α) :
    Nonempty (TopologicalSpace.FirstUncountableOrdinal × ℕ ↪ α) := by
  have hlt : Cardinal.aleph0 < Cardinal.mk α := by
    by_contra! hle
    exact hα (Cardinal.mk_le_aleph0_iff.mp hle)
  have h1 : Cardinal.aleph 1 ≤ Cardinal.mk α := by
    rw [← Cardinal.succ_aleph0]
    exact Order.succ_le_of_lt hlt
  have hmk_ord : Cardinal.mk TopologicalSpace.FirstUncountableOrdinal =
      Cardinal.lift.{1, 0} (Cardinal.aleph 1) := by
    rw [Ordinal.cardinalMk_Iio, Cardinal.card_ord]
  have hmul : Cardinal.aleph 1 * Cardinal.aleph0 = Cardinal.aleph 1 :=
    Cardinal.mul_eq_left (Cardinal.aleph0_le_aleph 1) (Cardinal.aleph0_le_aleph 1) (by simp)
  have hmk_prod : Cardinal.mk (TopologicalSpace.FirstUncountableOrdinal × ℕ) =
      Cardinal.lift.{1, 0} (Cardinal.aleph 1) := by
    rw [Cardinal.mk_prod, hmk_ord, Cardinal.mk_nat, Cardinal.lift_lift, ← Cardinal.lift_mul, hmul]
  have h1_lift : Cardinal.lift.{max 1 u, 0} (Cardinal.aleph.{0} 1) ≤
      Cardinal.lift.{max 1 u, u} (Cardinal.mk α) := by
    rw [Cardinal.lift_aleph, Ordinal.lift_one]
    have h1' : Cardinal.lift.{max 1 u, u} (Cardinal.aleph.{u} 1) ≤
        Cardinal.lift.{max 1 u, u} (Cardinal.mk α) := Cardinal.lift_le.mpr h1
    rwa [Cardinal.lift_aleph, Ordinal.lift_one] at h1'
  have hle_lift :
      Cardinal.lift.{u, 1} (Cardinal.mk (TopologicalSpace.FirstUncountableOrdinal × ℕ)) ≤
        Cardinal.lift.{max 1 u, u} (Cardinal.mk α) := by
    rw [hmk_prod, Cardinal.lift_lift]
    exact h1_lift
  exact Cardinal.lift_mk_le.{u, 1}.mp hle_lift

private lemma not_countable_firstUncountableOrdinal :
    ¬ (Set.univ : Set TopologicalSpace.FirstUncountableOrdinal).Countable := by
  intro hcnt
  have hmk : Cardinal.mk TopologicalSpace.FirstUncountableOrdinal ≤ Cardinal.aleph0 :=
    Cardinal.mk_le_aleph0_iff.mpr (countable_univ_iff.mp hcnt)
  rw [Ordinal.cardinalMk_Iio, Cardinal.card_ord, ← Cardinal.lift_aleph0.{1, 0},
    Cardinal.lift_le] at hmk
  have hlt : Cardinal.aleph0 < Cardinal.aleph 1 := by
    rw [← Cardinal.aleph_zero]
    exact Cardinal.aleph_lt_aleph.mpr zero_lt_one
  exact not_lt_of_ge hmk hlt

/-- Every regular weakly $\omega$-star-Lindelöf space has the discrete countable chain condition
(generalizing Theorem 15 of `arXiv:2312.01626v1` via $(n+2)$-fold regular shrinking across
$\Omega_0 \times \mathbb{N}$). -/
theorem isDcccSpace_of_regularSpace_isWeaklyOmegaStarLindelofSpace {X : Type*} [TopologicalSpace X]
    [RegularSpace X] (h : IsWeaklyOmegaStarLindelofSpace X) : IsDcccSpace X := by
  classical
  rw [isDcccSpace_iff_nonempty]
  intro ℬ hℬ hdisc
  by_contra hℬ_uncount
  have hℬ_not_cnt : ¬ Countable ℬ := fun hcnt ↦ hℬ_uncount (countable_coe_iff.mp hcnt)
  obtain ⟨emb⟩ := exists_omegaOne_prod_nat_embedding hℬ_not_cnt
  let Idx := TopologicalSpace.FirstUncountableOrdinal × ℕ
  let B : Idx → Set X := fun p ↦ (emb p).1
  have hBmem : ∀ p : Idx, B p ∈ ℬ := fun p ↦ (emb p).2
  have hBinj : Function.Injective B := fun p q hpq ↦ emb.injective (Subtype.ext hpq)
  choose x hxB using fun p : Idx ↦ (hℬ (B p) (hBmem p)).2
  choose W hWo hxW hWcl_top hWstep using fun p : Idx ↦
    exists_regular_shrinking_chain (p.2 + 1) (hℬ (B p) (hBmem p)).1 (hxB p)
  let Wext : Idx → ℕ → Set X := fun p m ↦
    if hm : m < p.2 + 2 then W p ⟨m, hm⟩ else B p
  have hWext_open : ∀ (p : Idx) (m : ℕ), IsOpen (Wext p m) := by
    intro p m
    dsimp only [Wext]
    split_ifs
    · exact hWo p _
    · exact (hℬ (B p) (hBmem p)).1
  have hWext_step : ∀ (p : Idx) {m : ℕ}, m ≤ p.2 + 1 → closure (Wext p m) ⊆ Wext p (m + 1) := by
    intro p m hm
    dsimp only [Wext]
    split_ifs with hm1 hm2 hm2
    · exact hWstep p ⟨m, by omega⟩
    · have hmeq : m = p.2 + 1 := by omega
      subst hmeq
      exact hWcl_top p
    · omega
    · omega
  have hWext_mono : ∀ (p : Idx) {m n : ℕ}, m ≤ n → Wext p m ⊆ Wext p n := by
    intro p m n hmn
    induction hmn with
    | refl => exact Subset.rfl
    | @step r hmr ih =>
      by_cases hr : r ≤ p.2 + 1
      · exact ih.trans (subset_closure.trans (hWext_step p hr))
      · refine ih.trans ?_
        dsimp only [Wext]
        split_ifs <;> first | exact Subset.rfl | omega
  have hWext_sub_B : ∀ (p : Idx) (m : ℕ), Wext p m ⊆ B p := by
    intro p m
    rcases Nat.le_total m (p.2 + 2) with hm | hm
    · refine (hWext_mono p hm).trans ?_
      dsimp only [Wext]
      split_ifs <;> first | exact Subset.rfl | omega
    · dsimp only [Wext]
      split_ifs <;> first | exact Subset.rfl | omega
  let g_sel : Set X → Set X := fun S ↦
    if hS : ∃ p : Idx, B p = S then Wext hS.choose (hS.choose.2 + 1) else ∅
  have hg_sub : ∀ S ∈ ℬ, g_sel S ⊆ S := by
    intro S hS
    dsimp only [g_sel]
    split_ifs with hex
    · have hsub := hWext_sub_B hex.choose (hex.choose.2 + 1)
      rwa [hex.choose_spec] at hsub
    · exact empty_subset S
  have hdisc' : TopologicalSpace.IsDiscreteCollection (g_sel '' ℬ) := hdisc.image_of_subset hg_sub
  let C : Set X := ⋃ p : Idx, closure (Wext p (p.2 + 1))
  have hC_eq : C = ⋃ S ∈ g_sel '' ℬ, closure S := by
    ext y
    simp only [C, mem_iUnion, mem_image, exists_prop]
    constructor
    · rintro ⟨p, hyp⟩
      refine ⟨Wext p (p.2 + 1), ⟨B p, hBmem p, ?_⟩, hyp⟩
      dsimp only [g_sel]
      split_ifs with hex'
      · rw [hBinj hex'.choose_spec]
      · exact False.elim (hex' ⟨p, rfl⟩)
    · rintro ⟨_, ⟨S, _, rfl⟩, hy⟩
      dsimp only [g_sel] at hy
      split_ifs at hy with hex
      · exact ⟨hex.choose, hy⟩
      · simp at hy
  have hC_closed : IsClosed C := hC_eq ▸ hdisc'.isClosed_biUnion_closure
  let shell : ∀ p : Idx, Fin (p.2 + 2) → Set X := fun p j ↦
    Fin.cases (Wext p 1) (fun i : Fin (p.2 + 1) ↦ Wext p (i.1 + 2) \ closure (Wext p i.1)) j
  have hshell_open : ∀ (p : Idx) (j : Fin (p.2 + 2)), IsOpen (shell p j) := by
    intro p j
    refine Fin.cases ?_ ?_ j
    · exact hWext_open p 1
    · intro i
      exact (hWext_open p (i.1 + 2)).sdiff isClosed_closure
  have hshell_sub_B : ∀ (p : Idx) (j : Fin (p.2 + 2)), shell p j ⊆ B p := by
    intro p j
    refine Fin.cases ?_ ?_ j
    · exact hWext_sub_B p 1
    · intro i
      exact sdiff_subset.trans (hWext_sub_B p (i.1 + 2))
  let 𝒰 : Set (Set X) := insert Cᶜ (range fun q : Σ p : Idx, Fin (p.2 + 2) ↦ shell q.1 q.2)
  have h𝒰_cov : 𝒰.IsOpenCover := by
    refine ⟨?_, eq_univ_iff_forall.mpr fun y ↦ ?_⟩
    · rintro U (rfl | ⟨⟨p, j⟩, rfl⟩)
      · exact hC_closed.isOpen_compl
      · exact hshell_open p j
    · by_cases hyC : y ∈ C
      · obtain ⟨p, hyp⟩ := mem_iUnion.mp hyC
        have hy_top : y ∈ Wext p (p.2 + 2) := hWext_step p (le_refl (p.2 + 1)) hyp
        by_cases hy1 : y ∈ Wext p 1
        · exact mem_sUnion.mpr ⟨shell p 0, Or.inr ⟨⟨p, 0⟩, rfl⟩, hy1⟩
        · have hex_m : ∃ m : ℕ, y ∈ Wext p (m + 2) := ⟨p.2, hy_top⟩
          let m₀ := Nat.find hex_m
          have hm₀_mem : y ∈ Wext p (m₀ + 2) := Nat.find_spec hex_m
          have hm₀_le : m₀ ≤ p.2 := Nat.find_min' hex_m hy_top
          have hnot_cl : y ∉ closure (Wext p m₀) := by
            intro hcl
            have hy_next : y ∈ Wext p (m₀ + 1) := hWext_step p (by omega) hcl
            rcases Nat.eq_zero_or_pos m₀ with hm₀_zero | hm₀_pos
            · rw [hm₀_zero] at hy_next
              exact hy1 hy_next
            · rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm₀_pos) with ⟨m', hm₀_eq⟩
              have hy_next' : y ∈ Wext p (m' + 2) := by
                rwa [hm₀_eq] at hy_next
              have hm'_lt : m' < m₀ := by omega
              exact Nat.find_min hex_m hm'_lt hy_next'
          let j₀ : Fin (p.2 + 2) := ⟨m₀ + 1, by omega⟩
          have hy_shell : y ∈ shell p j₀ := by
            have hj₀_eq : j₀ = (⟨m₀, by omega⟩ : Fin (p.2 + 1)).succ := rfl
            rw [hj₀_eq]
            exact ⟨hm₀_mem, hnot_cl⟩
          exact mem_sUnion.mpr ⟨shell p j₀, Or.inr ⟨⟨p, j₀⟩, rfl⟩, hy_shell⟩
      · exact mem_sUnion.mpr ⟨Cᶜ, Or.inl rfl, hyC⟩
  obtain ⟨k, hk, 𝒱, h𝒱sub, h𝒱cnt, h𝒱cov⟩ := (isWeaklyOmegaStarLindelofSpace_iff.mp h) 𝒰 h𝒰_cov
  let bad : Set TopologicalSpace.FirstUncountableOrdinal :=
    {α | ∃ j : Fin (k + 2), shell (α, k) j ∈ 𝒱 ∧ (shell (α, k) j).Nonempty}
  have hbad_cnt : bad.Countable := by
    have hunion : bad = ⋃ j : Fin (k + 2),
        {α | shell (α, k) j ∈ 𝒱 ∧ (shell (α, k) j).Nonempty} := by
      ext α
      simp [bad]
    rw [hunion]
    refine countable_iUnion fun j ↦ ?_
    have : Countable 𝒱 := h𝒱cnt.to_subtype
    let S_j := {α : TopologicalSpace.FirstUncountableOrdinal |
      shell (α, k) j ∈ 𝒱 ∧ (shell (α, k) j).Nonempty}
    have hinj : Function.Injective (fun a : S_j ↦ (⟨shell (a.1, k) j, a.2.1⟩ : 𝒱)) := by
      intro a₁ a₂ ha
      have heq : shell (a₁.1, k) j = shell (a₂.1, k) j := congrArg Subtype.val ha
      obtain ⟨z, hz₁⟩ := a₁.2.2
      have hz₂ : z ∈ shell (a₂.1, k) j := heq ▸ hz₁
      have hB₁ : z ∈ B (a₁.1, k) := hshell_sub_B (a₁.1, k) j hz₁
      have hB₂ : z ∈ B (a₂.1, k) := hshell_sub_B (a₂.1, k) j hz₂
      have hBeq : B (a₁.1, k) = B (a₂.1, k) := by
        by_contra hne
        exact disjoint_left.mp
          (hdisc.pairwiseDisjoint (hBmem (a₁.1, k)) (hBmem (a₂.1, k)) hne) hB₁ hB₂
      exact Subtype.ext (Prod.mk.inj (hBinj hBeq)).1
    exact Function.Injective.countable hinj
  have hex_good : ∃ α₀ : TopologicalSpace.FirstUncountableOrdinal, α₀ ∉ bad := by
    by_contra! hall
    exact not_countable_firstUncountableOrdinal (hbad_cnt.mono fun α _ ↦ hall α)
  obtain ⟨α₀, hα₀_good⟩ := hex_good
  let p₀ : Idx := (α₀, k)
  have hCl₀_sub_B : closure (Wext p₀ (p₀.2 + 1)) ⊆ B p₀ := by
    refine (hWext_step p₀ le_rfl).trans ?_
    exact hWext_sub_B p₀ (p₀.2 + 2)
  have hCl₀_disj_sUnion : Disjoint (closure (Wext p₀ (p₀.2 + 1))) (⋃₀ 𝒱) := by
    rw [disjoint_sUnion_right]
    intro V hV
    rcases h𝒱sub hV with rfl | ⟨⟨p, j⟩, rfl⟩
    · refine disjoint_left.mpr fun z hzCl hzC ↦ hzC ?_
      exact mem_iUnion.mpr ⟨p₀, hzCl⟩
    · by_cases hp : p = p₀
      · subst hp
        refine disjoint_left.mpr fun z _ hzs ↦ hα₀_good ⟨j, hV, z, hzs⟩
      · refine Disjoint.mono hCl₀_sub_B (hshell_sub_B p j) ?_
        exact hdisc.pairwiseDisjoint (hBmem p₀) (hBmem p) (fun heq ↦ hp (hBinj heq).symm)
  have hstep_disj : ∀ r : ℕ, r ≤ k →
      Disjoint (Wext p₀ (k + 1 - r)) (iteratedCoverStar r (⋃₀ 𝒱) 𝒰) := by
    intro r
    induction r with
    | zero =>
      intro _
      rw [iteratedCoverStar_zero, Nat.sub_zero]
      exact hCl₀_disj_sUnion.mono_left subset_closure
    | succ r ih =>
      intro hr
      have hr_le : r ≤ k := Nat.le_of_succ_le hr
      have hih := ih hr_le
      rw [iteratedCoverStar_succ, disjoint_left]
      intro z hzW hzStar
      obtain ⟨U, hU𝒰, hzU, w, hwU, hwStar⟩ := mem_coverStar_iff.mp hzStar
      rcases hU𝒰 with rfl | ⟨⟨p, j⟩, rfl⟩
      · have hp₀2 : p₀.2 = k := rfl
        have hle_top : k + 1 - (r + 1) ≤ p₀.2 + 1 := by omega
        have hzCl : z ∈ closure (Wext p₀ (p₀.2 + 1)) :=
          subset_closure (hWext_mono p₀ (m := k + 1 - (r + 1)) (n := p₀.2 + 1) hle_top hzW)
        exact hzU (mem_iUnion.mpr ⟨p₀, hzCl⟩)
      · have hp : p = p₀ := by
          by_contra hne
          exact disjoint_left.mp
            (hdisc.pairwiseDisjoint (hBmem p₀) (hBmem p) (fun heq ↦ hne (hBinj heq).symm))
            (hWext_sub_B p₀ _ hzW) (hshell_sub_B p j hzU)
        subst hp
        have hshell_sub : shell p₀ j ⊆ Wext p₀ (k + 1 - r) := by
          cases j using Fin.cases with
          | zero =>
            change Wext p₀ 1 ⊆ Wext p₀ (k + 1 - r)
            exact hWext_mono p₀ (by omega)
          | succ i =>
            change z ∈ Wext p₀ (i.1 + 2) ∧ z ∉ closure (Wext p₀ i.1) at hzU
            have hi_lt : i.1 < k + 1 - (r + 1) := by
              by_contra! hle
              have hz_in : z ∈ closure (Wext p₀ i.1) :=
                subset_closure (hWext_mono p₀ hle hzW)
              exact hzU.2 hz_in
            have hle2 : i.1 + 2 ≤ k + 1 - r := by omega
            exact sdiff_subset.trans (hWext_mono p₀ hle2)
        exact disjoint_left.mp hih (hshell_sub hwU) hwStar
  have hfinal_disj : Disjoint (Wext p₀ 1) (iteratedCoverStar k (⋃₀ 𝒱) 𝒰) := by
    have h1 : k + 1 - k = 1 := by omega
    rw [← h1]
    exact hstep_disj k le_rfl
  have hW₀_open : IsOpen (Wext p₀ 1) := hWext_open p₀ 1
  have hxW_p₀ : x p₀ ∈ Wext p₀ 1 := hWext_mono p₀ (Nat.zero_le 1) (by
    dsimp only [Wext]
    split_ifs <;> first | exact hxW p₀ | omega)
  have hx_cl : x p₀ ∈ closure (iteratedCoverStar k (⋃₀ 𝒱) 𝒰) :=
    h𝒱cov.symm ▸ mem_univ (x p₀)
  obtain ⟨z, hzW, hzStar⟩ := mem_closure_iff.mp hx_cl (Wext p₀ 1) hW₀_open hxW_p₀
  exact disjoint_left.mp hfinal_disj hzW hzStar

/-- **Theorem 15** (`arXiv:2312.01626v1`, Section 3): every regular weakly star-Lindelöf space has
the discrete countable chain condition. -/
theorem isDcccSpace_of_regularSpace_isWeaklyStarLindelofSpace {X : Type*} [TopologicalSpace X]
    [RegularSpace X] (h : IsWeaklyStarLindelofSpace X) : IsDcccSpace X :=
  isDcccSpace_of_regularSpace_isWeaklyOmegaStarLindelofSpace
    (h.isWeaklyOmegaStarLindelofSpace (le_refl 1))

end RegularShrinking

section RegularEquivalences

/-- **Corollary 16** (`arXiv:2312.01626v1`, Section 3): on any nonempty regular topological
space $X$, the discrete countable chain condition, selectively $3$-star-ccc, selectively
$\omega$-star-ccc, weakly star-Lindelöf, weakly $\omega$-star-Lindelöf, weakly strongly
$2$-star-Lindelöf, weakly strongly $\omega$-star-Lindelöf, $2$-star-Lindelöf,
$\omega$-star-Lindelöf, strongly $3$-star-Lindelöf, and strongly $\omega$-star-Lindelöf are all
equivalent. -/
theorem regularSpace_starCovering_tfae (X : Type*) [TopologicalSpace X] [RegularSpace X]
    [Nonempty X] :
    List.TFAE
      [IsDcccSpace X,
       IsSelectivelyNStarCccSpace 3 X,
       IsSelectivelyOmegaStarCccSpace X,
       IsWeaklyStarLindelofSpace X,
       IsWeaklyOmegaStarLindelofSpace X,
       IsWeaklyStronglyNStarLindelofSpace 2 X,
       IsWeaklyStronglyOmegaStarLindelofSpace X,
       IsNStarLindelofSpace 2 X,
       IsOmegaStarLindelofSpace X,
       IsStronglyNStarLindelofSpace 3 X,
       IsStronglyOmegaStarLindelofSpace X] := by
  tfae_have 1 → 2 := isSelectivelyNStarCccSpace_three_of_isDcccSpace
  tfae_have 2 → 3 := fun h ↦ h.isSelectivelyOmegaStarCccSpace (by omega)
  tfae_have 3 → 9 := isOmegaStarLindelofSpace_of_isSelectivelyOmegaStarCccSpace
  tfae_have 9 → 5 := IsOmegaStarLindelofSpace.isWeaklyOmegaStarLindelofSpace
  tfae_have 5 → 1 := isDcccSpace_of_regularSpace_isWeaklyOmegaStarLindelofSpace
  tfae_have 1 → 4 := isWeaklyStarLindelofSpace_of_isDcccSpace
  tfae_have 4 → 6 := IsWeaklyNStarLindelofSpace.isWeaklyStronglyNStarLindelofSpace_succ
  tfae_have 6 → 10 := IsWeaklyStronglyNStarLindelofSpace.isStronglyNStarLindelofSpace_succ
  tfae_have 10 → 11 := fun h ↦
    isOmegaStarLindelofSpace_iff_isStronglyOmegaStarLindelofSpace.mp
      (isOmegaStarLindelofSpace_of_isNStarLindelofSpace (by omega) h.isNStarLindelofSpace)
  tfae_have 11 → 9 := isOmegaStarLindelofSpace_iff_isStronglyOmegaStarLindelofSpace.mpr
  tfae_have 4 → 8 := IsWeaklyStarLindelofSpace.isTwoStarLindelofSpace
  tfae_have 8 → 9 := isOmegaStarLindelofSpace_of_isNStarLindelofSpace (by omega)
  tfae_have 6 → 7 := fun h ↦
    isWeaklyOmegaStarLindelofSpace_iff_isWeaklyStronglyOmegaStarLindelofSpace.mp
      (h.isWeaklyNStarLindelofSpace.isWeaklyOmegaStarLindelofSpace (by omega))
  tfae_have 7 → 5 := isWeaklyOmegaStarLindelofSpace_iff_isWeaklyStronglyOmegaStarLindelofSpace.mpr
  tfae_finish

/-- All intermediate finite-iteration star-covering properties between DCCC and $\omega$-star
covering coincide on any nonempty regular space $X$. -/
theorem regularSpace_starCovering_indexed_iff (X : Type*) [TopologicalSpace X] [RegularSpace X]
    [Nonempty X] :
    (∀ {k : ℕ}, 1 ≤ k → (IsDcccSpace X ↔ IsWeaklyNStarLindelofSpace k X)) ∧
    (∀ {k : ℕ}, 2 ≤ k → (IsDcccSpace X ↔ IsWeaklyStronglyNStarLindelofSpace k X)) ∧
    (∀ {k : ℕ}, 2 ≤ k → (IsDcccSpace X ↔ IsNStarLindelofSpace k X)) ∧
    (∀ {k : ℕ}, 3 ≤ k → (IsDcccSpace X ↔ IsStronglyNStarLindelofSpace k X)) ∧
    (∀ {k : ℕ}, 3 ≤ k → (IsDcccSpace X ↔ IsSelectivelyNStarCccSpace k X)) := by
  refine ⟨fun hk ↦ ?_, fun hk ↦ ?_, fun hk ↦ ?_, fun hk ↦ ?_, fun hk ↦ ?_⟩
  · exact ⟨fun h ↦ (isWeaklyStarLindelofSpace_of_isDcccSpace h).mono hk,
      fun h ↦ isDcccSpace_of_regularSpace_isWeaklyOmegaStarLindelofSpace
        (h.isWeaklyOmegaStarLindelofSpace hk)⟩
  · exact ⟨fun h ↦ (isWeaklyStronglyTwoStarLindelofSpace_of_isDcccSpace h).mono hk,
      fun h ↦ isDcccSpace_of_regularSpace_isWeaklyOmegaStarLindelofSpace
        (h.isWeaklyNStarLindelofSpace.isWeaklyOmegaStarLindelofSpace (by omega))⟩
  · exact ⟨fun h ↦ ((isWeaklyStarLindelofSpace_of_isDcccSpace h).isTwoStarLindelofSpace).mono hk,
      fun h ↦ isDcccSpace_of_regularSpace_isWeaklyOmegaStarLindelofSpace
        (isOmegaStarLindelofSpace_of_isNStarLindelofSpace (by omega)
          h).isWeaklyOmegaStarLindelofSpace⟩
  · exact ⟨fun h ↦ ((isWeaklyStronglyTwoStarLindelofSpace_of_isDcccSpace
        h).isStronglyNStarLindelofSpace_succ).mono hk,
      fun h ↦ isDcccSpace_of_regularSpace_isWeaklyOmegaStarLindelofSpace
        (isOmegaStarLindelofSpace_of_isNStarLindelofSpace (by omega)
          h.isNStarLindelofSpace).isWeaklyOmegaStarLindelofSpace⟩
  · exact ⟨fun h ↦ (isSelectivelyNStarCccSpace_three_of_isDcccSpace h).mono hk,
      fun h ↦ isDcccSpace_of_regularSpace_isWeaklyOmegaStarLindelofSpace
        (isOmegaStarLindelofSpace_of_isSelectivelyOmegaStarCccSpace
          (h.isSelectivelyOmegaStarCccSpace (by omega))).isWeaklyOmegaStarLindelofSpace⟩

end RegularEquivalences

section NormalEquivalences

private lemma countable_Iio_lt_omegaOne {β : Ordinal.{0}}
    (hβ : β < (Cardinal.aleph 1 : Cardinal.{0}).ord) : (Set.Iio β).Countable := by
  refine Cardinal.mk_le_aleph0_iff.mp ?_
  have hlt : β.card < Cardinal.aleph 1 := Cardinal.lt_ord.mp hβ
  have hle : β.card ≤ Cardinal.aleph0 := Cardinal.lt_aleph_one_iff.mp hlt
  rw [Ordinal.cardinalMk_Iio, ← Cardinal.lift_aleph0.{1, 0}]
  exact Cardinal.lift_le.mpr hle

/-- **van Douwen's normality theorem** (`arXiv:2312.01626v1`, Section 3): every normal regular
space with the discrete countable chain condition is weakly strongly star-Lindelöf. -/
theorem isWeaklyStronglyStarLindelofSpace_of_normalRegular_isDcccSpace {X : Type*}
    [TopologicalSpace X] [NormalSpace X] [RegularSpace X] (h : IsDcccSpace X) :
    IsWeaklyStronglyStarLindelofSpace X := by
  classical
  by_contra hnot
  change ¬ IsWeaklyStronglyNStarLindelofSpace 1 X at hnot
  rw [isWeaklyStronglyNStarLindelofSpace_iff] at hnot
  simp only [iteratedCoverStar_one, not_forall, not_exists, not_and] at hnot
  obtain ⟨𝒰, h𝒰, hno⟩ := hnot
  let ω₁ : Ordinal.{0} := (Cardinal.aleph 1 : Cardinal.{0}).ord
  let step : ∀ β : Ordinal.{0}, (∀ α < β, X) → X := fun β f ↦
    if hs : ∃ (hβ : β < ω₁), ∃ z : X,
        z ∉ closure (coverStar (range fun p : Set.Iio β ↦ f p.1 p.2) 𝒰) then
      hs.choose_spec.choose
    else
      Classical.choice (by
        by_contra hemp
        rw [not_nonempty_iff] at hemp
        exact hno ∅ countable_empty (Subsingleton.elim _ _))
  let x : Ordinal.{0} → X := WellFounded.fix Ordinal.lt_wf step
  have hx_not_cl : ∀ β : Ordinal.{0}, β < ω₁ →
      x β ∉ closure (coverStar (range fun p : Set.Iio β ↦ x p.1) 𝒰) := by
    intro β hβ
    let B_β : Set X := range fun p : Set.Iio β ↦ x p.1
    have : Countable (Set.Iio β) := (countable_Iio_lt_omegaOne hβ).to_subtype
    have hneq : closure (coverStar B_β 𝒰) ≠ Set.univ := hno B_β (countable_range _)
    have hex : ∃ z : X, z ∉ closure (coverStar B_β 𝒰) := by
      by_contra! hall
      exact hneq (eq_univ_iff_forall.mpr hall)
    obtain ⟨z, hz⟩ := hex
    have hcond : ∃ (hβ' : β < ω₁), ∃ z' : X,
        z' ∉ closure (coverStar (range fun p : Set.Iio β ↦ x p.1) 𝒰) := ⟨hβ, z, hz⟩
    have hxeq : x β = hcond.choose_spec.choose := by
      dsimp only [x]
      rw [WellFounded.fix_eq]
      dsimp only [step]
      split_ifs with h'
      · rfl
      · exact False.elim (h' hcond)
    rw [hxeq]
    exact hcond.choose_spec.choose_spec
  have hU_at_most_one : ∀ {U : Set X}, U ∈ 𝒰 → ∀ {α β : Ordinal.{0}},
      α < ω₁ → β < ω₁ → x α ∈ U → x β ∈ U → α = β := by
    intro U hU𝒰 α β hα hβ hxα hxβ
    rcases lt_trichotomy α β with hlt | rfl | hgt
    · have hmem : x β ∈ coverStar (range fun p : Set.Iio β ↦ x p.1) 𝒰 :=
        mem_coverStar_iff.mpr ⟨U, hU𝒰, hxβ, x α, hxα, ⟨⟨α, hlt⟩, rfl⟩⟩
      exact False.elim (hx_not_cl β hβ (subset_closure hmem))
    · rfl
    · have hmem : x α ∈ coverStar (range fun p : Set.Iio α ↦ x p.1) 𝒰 :=
        mem_coverStar_iff.mpr ⟨U, hU𝒰, hxα, x β, hxβ, ⟨⟨β, hgt⟩, rfl⟩⟩
      exact False.elim (hx_not_cl α hα (subset_closure hmem))
  have hx_inj : Set.InjOn x (Set.Iio ω₁) := by
    intro α hα β hβ heq
    obtain ⟨U, hU𝒰, hxα⟩ := h𝒰.exists_mem (x α)
    exact hU_at_most_one hU𝒰 hα hβ hxα (heq ▸ hxα)
  let D : Set X := x '' Set.Iio ω₁
  let O : Ordinal.{0} → Set X := fun β ↦ coverStar (range fun p : Set.Iio β ↦ x p.1) 𝒰
  have hO_open : ∀ β : Ordinal.{0}, IsOpen (O β) := fun _ ↦
    isOpen_coverStar fun U hU ↦ h𝒰.isOpen hU
  have hO_mono : ∀ {α β : Ordinal.{0}}, α ≤ β → O α ⊆ O β := by
    intro α β hαβ
    refine coverStar_mono_left ?_
    rintro _ ⟨⟨γ, hγα⟩, rfl⟩
    exact ⟨⟨γ, lt_of_lt_of_le hγα hαβ⟩, rfl⟩
  let W' : Ordinal.{0} → Set X := fun α ↦ O (Order.succ α) \ closure (O α)
  have hW'_open : ∀ α : Ordinal.{0}, IsOpen (W' α) := fun α ↦
    (hO_open (Order.succ α)).sdiff isClosed_closure
  have hx_mem_W' : ∀ {α : Ordinal.{0}}, α < ω₁ → x α ∈ W' α := by
    intro α hα
    refine ⟨?_, hx_not_cl α hα⟩
    obtain ⟨U, hU𝒰, hxα⟩ := h𝒰.exists_mem (x α)
    exact mem_coverStar_iff.mpr
      ⟨U, hU𝒰, hxα, x α, hxα, ⟨⟨α, Order.lt_succ α⟩, rfl⟩⟩
  have hW'_disj : ∀ {α β : Ordinal.{0}}, α ≠ β → Disjoint (W' α) (W' β) := by
    intro α β hne
    rcases lt_trichotomy α β with hlt | rfl | hgt
    · refine disjoint_left.mpr fun z hzα hzβ ↦ hzβ.2 ?_
      exact subset_closure (hO_mono (Order.succ_le_of_lt hlt) hzα.1)
    · exact False.elim (hne rfl)
    · refine disjoint_right.mpr fun z hzβ hzα ↦ hzα.2 ?_
      exact subset_closure (hO_mono (Order.succ_le_of_lt hgt) hzβ.1)
  let W : Set X := ⋃ p : Set.Iio ω₁, W' p.1
  have hW_open : IsOpen W := isOpen_iUnion fun p ↦ hW'_open p.1
  have hclD_sub_W : closure D ⊆ W := by
    intro z hz
    obtain ⟨U, hU𝒰, hzU⟩ := h𝒰.exists_mem z
    obtain ⟨_, hzU', ⟨α, hα, rfl⟩⟩ := mem_closure_iff.mp hz U (h𝒰.isOpen hU𝒰) hzU
    have hz_cl_pt : z ∈ closure ({x α} : Set X) := by
      rw [mem_closure_iff]
      intro N hNo hzN
      obtain ⟨w, ⟨hwN, hwU⟩, ⟨β, hβ, rfl⟩⟩ :=
        mem_closure_iff.mp hz (N ∩ U) (hNo.inter (h𝒰.isOpen hU𝒰)) ⟨hzN, hzU⟩
      have hβα : β = α := hU_at_most_one hU𝒰 hβ hα hwU hzU'
      exact ⟨x β, hwN, mem_singleton_iff.mpr (congrArg x hβα)⟩
    obtain ⟨V₀, hV₀o, hxV₀, hV₀sub⟩ := exists_open_nhds_closure_subset (hW'_open α) (hx_mem_W' hα)
    have hzW' : z ∈ W' α := hV₀sub (closure_mono (singleton_subset_iff.mpr hxV₀) hz_cl_pt)
    exact mem_iUnion.mpr ⟨⟨α, hα⟩, hzW'⟩
  obtain ⟨G, hGo, hDG, hGcl⟩ := normal_exists_closure_subset isClosed_closure hW_open hclD_sub_W
  let V : Ordinal.{0} → Set X := fun α ↦ G ∩ W' α
  let ℬ : Set (Set X) := V '' Set.Iio ω₁
  have hℬ_open : ∀ B ∈ ℬ, IsOpen B := by
    intro B hB
    obtain ⟨α, _, rfl⟩ := hB
    exact hGo.inter (hW'_open α)
  have hV_ne : ∀ (α : Ordinal.{0}), α < ω₁ → (V α).Nonempty := fun α hα ↦
    ⟨x α, hDG (subset_closure (mem_image_of_mem x hα)), hx_mem_W' hα⟩
  have hℬ_disc : TopologicalSpace.IsDiscreteCollection ℬ := by
    intro z
    by_cases hzG : z ∈ closure G
    · obtain ⟨⟨α₀, hα₀⟩, hzW'⟩ := mem_iUnion.mp (hGcl hzG)
      refine ⟨W' α₀, (hW'_open α₀).mem_nhds hzW', ?_⟩
      rintro _ ⟨⟨α, _, rfl⟩, w₁, hw₁W'₀, _, hw₁W'α⟩
        _ ⟨⟨β, _, rfl⟩, w₂, hw₂W'₀, _, hw₂W'β⟩
      have hαeq : α = α₀ := by
        by_contra hne
        exact disjoint_left.mp (hW'_disj hne) hw₁W'α hw₁W'₀
      have hβeq : β = α₀ := by
        by_contra hne
        exact disjoint_left.mp (hW'_disj hne) hw₂W'β hw₂W'₀
      rw [hαeq, hβeq]
    · refine ⟨(closure G)ᶜ, isClosed_closure.isOpen_compl.mem_nhds hzG, ?_⟩
      rintro _ ⟨⟨_, _, rfl⟩, w, hw_compl, hwG, _⟩
      exact False.elim (hw_compl (subset_closure hwG))
  have hV_inj : Set.InjOn V (Set.Iio ω₁) := by
    intro α hα β hβ heq
    obtain ⟨z, hzG, hzW'α⟩ := hV_ne α hα
    have hzVβ : z ∈ V β := heq ▸ ⟨hzG, hzW'α⟩
    by_contra hne
    exact disjoint_left.mp (hW'_disj hne) hzW'α hzVβ.2
  have hℬ_cnt : ℬ.Countable := (isDcccSpace_iff.mp h) ℬ hℬ_open hℬ_disc
  have : Countable ℬ := hℬ_cnt.to_subtype
  have hIio_cnt : (Set.Iio ω₁).Countable :=
    Function.Injective.countable
      (f := fun p : Set.Iio ω₁ ↦ (⟨V p.1, mem_image_of_mem V p.2⟩ : ℬ))
      fun p q hpq ↦ Subtype.ext (hV_inj p.2 q.2 (congrArg Subtype.val hpq))
  have hle : Cardinal.aleph 1 ≤ Cardinal.aleph0 := by
    have hmk := Cardinal.mk_le_aleph0_iff.mpr hIio_cnt
    rw [Ordinal.cardinalMk_Iio, ← Cardinal.lift_aleph0.{1, 0}] at hmk
    have hcard : ω₁.card = Cardinal.aleph 1 := Cardinal.card_ord (Cardinal.aleph 1)
    rw [hcard] at hmk
    exact Cardinal.lift_le.mp hmk
  have hlt : Cardinal.aleph0 < Cardinal.aleph 1 := by
    rw [← Cardinal.aleph_zero]
    exact Cardinal.aleph_lt_aleph.mpr zero_lt_one
  exact not_lt_of_ge hle hlt

/-- **Corollary 17** (`arXiv:2312.01626v1`, Section 3): on any nonempty normal regular topological
space $X$, DCCC, selectively $3$-star-ccc, selectively $\omega$-star-ccc, weakly star-Lindelöf,
weakly $\omega$-star-Lindelöf, weakly strongly star-Lindelöf, weakly strongly
$\omega$-star-Lindelöf, $2$-star-Lindelöf, $\omega$-star-Lindelöf, strongly $2$-star-Lindelöf,
and strongly $\omega$-star-Lindelöf are all equivalent. -/
theorem normalSpace_regularSpace_starCovering_tfae (X : Type*) [TopologicalSpace X]
    [NormalSpace X] [RegularSpace X] [Nonempty X] :
    List.TFAE
      [IsDcccSpace X,
       IsSelectivelyNStarCccSpace 3 X,
       IsSelectivelyOmegaStarCccSpace X,
       IsWeaklyStarLindelofSpace X,
       IsWeaklyOmegaStarLindelofSpace X,
       IsWeaklyStronglyStarLindelofSpace X,
       IsWeaklyStronglyOmegaStarLindelofSpace X,
       IsNStarLindelofSpace 2 X,
       IsOmegaStarLindelofSpace X,
       IsStronglyNStarLindelofSpace 2 X,
       IsStronglyOmegaStarLindelofSpace X] := by
  tfae_have 1 → 2 := isSelectivelyNStarCccSpace_three_of_isDcccSpace
  tfae_have 2 → 3 := fun h ↦ h.isSelectivelyOmegaStarCccSpace (by omega)
  tfae_have 3 → 9 := isOmegaStarLindelofSpace_of_isSelectivelyOmegaStarCccSpace
  tfae_have 9 → 5 := IsOmegaStarLindelofSpace.isWeaklyOmegaStarLindelofSpace
  tfae_have 5 → 1 := isDcccSpace_of_regularSpace_isWeaklyOmegaStarLindelofSpace
  tfae_have 1 → 4 := isWeaklyStarLindelofSpace_of_isDcccSpace
  tfae_have 4 → 8 := IsWeaklyStarLindelofSpace.isTwoStarLindelofSpace
  tfae_have 8 → 9 := isOmegaStarLindelofSpace_of_isNStarLindelofSpace (by omega)
  tfae_have 1 → 6 := isWeaklyStronglyStarLindelofSpace_of_normalRegular_isDcccSpace
  tfae_have 6 → 10 := IsWeaklyStronglyStarLindelofSpace.isStronglyTwoStarLindelofSpace
  tfae_have 10 → 11 := fun h ↦
    isOmegaStarLindelofSpace_iff_isStronglyOmegaStarLindelofSpace.mp
      (isOmegaStarLindelofSpace_of_isNStarLindelofSpace (by omega) h.isNStarLindelofSpace)
  tfae_have 11 → 9 := isOmegaStarLindelofSpace_iff_isStronglyOmegaStarLindelofSpace.mpr
  tfae_have 6 → 7 := fun h ↦
    isWeaklyOmegaStarLindelofSpace_iff_isWeaklyStronglyOmegaStarLindelofSpace.mp
      (h.isWeaklyNStarLindelofSpace.isWeaklyOmegaStarLindelofSpace (le_refl 1))
  tfae_have 7 → 5 := isWeaklyOmegaStarLindelofSpace_iff_isWeaklyStronglyOmegaStarLindelofSpace.mpr
  tfae_finish

/-- All intermediate finite-iteration star-covering properties between DCCC and $\omega$-star
covering coincide on any nonempty normal regular space $X$. -/
theorem normalSpace_regularSpace_starCovering_indexed_iff (X : Type*) [TopologicalSpace X]
    [NormalSpace X] [RegularSpace X] [Nonempty X] :
    (∀ {k : ℕ}, 1 ≤ k → (IsDcccSpace X ↔ IsWeaklyNStarLindelofSpace k X)) ∧
    (∀ {k : ℕ}, 1 ≤ k → (IsDcccSpace X ↔ IsWeaklyStronglyNStarLindelofSpace k X)) ∧
    (∀ {k : ℕ}, 2 ≤ k → (IsDcccSpace X ↔ IsNStarLindelofSpace k X)) ∧
    (∀ {k : ℕ}, 2 ≤ k → (IsDcccSpace X ↔ IsStronglyNStarLindelofSpace k X)) ∧
    (∀ {k : ℕ}, 3 ≤ k → (IsDcccSpace X ↔ IsSelectivelyNStarCccSpace k X)) := by
  have hreg := regularSpace_starCovering_indexed_iff X
  refine ⟨hreg.1, fun hk ↦ ?_, hreg.2.2.1, fun hk ↦ ?_, hreg.2.2.2.2⟩
  · exact ⟨fun h ↦ (isWeaklyStronglyStarLindelofSpace_of_normalRegular_isDcccSpace h).mono hk,
      fun h ↦ (hreg.1 hk).mpr h.isWeaklyNStarLindelofSpace⟩
  · exact ⟨fun h ↦ ((isWeaklyStronglyStarLindelofSpace_of_normalRegular_isDcccSpace
        h).isStronglyTwoStarLindelofSpace).mono hk,
      fun h ↦ (hreg.2.2.1 hk).mpr h.isNStarLindelofSpace⟩

/-- Specialization of **Corollary 17** (`arXiv:2312.01626v1`, Section 3) to any nonempty $T_4$
space (`T4Space X` extends `T1Space` and `NormalSpace`, hence implies `RegularSpace`). -/
theorem t4Space_starCovering_tfae (X : Type*) [TopologicalSpace X] [T4Space X] [Nonempty X] :
    List.TFAE
      [IsDcccSpace X,
       IsSelectivelyNStarCccSpace 3 X,
       IsSelectivelyOmegaStarCccSpace X,
       IsWeaklyStarLindelofSpace X,
       IsWeaklyOmegaStarLindelofSpace X,
       IsWeaklyStronglyStarLindelofSpace X,
       IsWeaklyStronglyOmegaStarLindelofSpace X,
       IsNStarLindelofSpace 2 X,
       IsOmegaStarLindelofSpace X,
       IsStronglyNStarLindelofSpace 2 X,
       IsStronglyOmegaStarLindelofSpace X] :=
  normalSpace_regularSpace_starCovering_tfae X

/-- **Negative answer to Question 4.10 of Xuan and Song** (`arXiv:2312.01626v1`, Section 3):
there is no normal regular space that is selectively $3$-star-ccc without being weakly
star-Lindelöf. -/
theorem not_exists_normalRegular_selThreeStarCcc_not_weaklyStarLindelof.{u} :
    ¬ ∃ (X : Type u) (_ : TopologicalSpace X),
      NormalSpace X ∧ RegularSpace X ∧
        IsSelectivelyNStarCccSpace 3 X ∧ ¬ IsWeaklyStarLindelofSpace X := by
  rintro ⟨X, τ, hnorm, hreg, h3, hnot⟩
  let _ : TopologicalSpace X := τ
  have hdccc : IsDcccSpace X :=
    isDcccSpace_of_regularSpace_isWeaklyOmegaStarLindelofSpace
      (isOmegaStarLindelofSpace_of_isSelectivelyOmegaStarCccSpace
        (h3.isSelectivelyOmegaStarCccSpace (by omega))).isWeaklyOmegaStarLindelofSpace
  exact hnot (isWeaklyStarLindelofSpace_of_isDcccSpace hdccc)

end NormalEquivalences

section PerfectlyNormalEquivalences

/-- Every perfectly normal space with the discrete countable chain condition satisfies the
countable chain condition (`TopologicalSpace.HasSuslinProperty`). -/
theorem hasSuslinProperty_of_perfectlyNormalSpace_isDcccSpace {X : Type*} [TopologicalSpace X]
    [PerfectlyNormalSpace X] (h : IsDcccSpace X) : TopologicalSpace.HasSuslinProperty X := by
  classical
  rw [hasSuslinProperty_iff_forall_pairwiseDisjoint_countable]
  intro 𝒞 h𝒞o h𝒞disj
  let 𝒞' : Set (Set X) := {C ∈ 𝒞 | C.Nonempty}
  have h𝒞'o : ∀ C ∈ 𝒞', IsOpen C := fun C hC ↦ h𝒞o C hC.1
  have h𝒞'ne : ∀ C ∈ 𝒞', C.Nonempty := fun _ hC ↦ hC.2
  have h𝒞'disj : 𝒞'.Pairwise Disjoint := h𝒞disj.mono (sep_subset _ _)
  let U : Set X := ⋃₀ 𝒞'
  have hUo : IsOpen U := isOpen_sUnion h𝒞'o
  obtain ⟨T, hTo, hTcnt, hTsInter⟩ := PerfectlyNormalSpace.closed_gdelta hUo.isClosed_compl
  have hU_eq_sUnion : U = ⋃₀ (compl '' T) := by
    rw [← compl_compl U, hTsInter, compl_sInter]
  have hsub_cnt : ∀ G ∈ T, {C ∈ 𝒞' | (C ∩ Gᶜ).Nonempty}.Countable := by
    intro G hGT
    have hF_closed : IsClosed Gᶜ := (hTo G hGT).isClosed_compl
    have hF_sub_U : Gᶜ ⊆ U := by
      rw [hU_eq_sUnion]
      exact subset_sUnion_of_mem ⟨G, hGT, rfl⟩
    obtain ⟨O, hOo, hFO, hOcl⟩ := normal_exists_closure_subset hF_closed hUo hF_sub_U
    let 𝒮 := {C ∈ 𝒞' | (C ∩ Gᶜ).Nonempty}
    let ℬ : Set (Set X) := (fun C : 𝒮 ↦ C.1 ∩ O) '' Set.univ
    have hℬ_open : ∀ B ∈ ℬ, IsOpen B := by
      rintro _ ⟨C, _, rfl⟩
      exact (h𝒞'o C.1 C.2.1).inter hOo
    have hℬ_disc : TopologicalSpace.IsDiscreteCollection ℬ := by
      intro y
      by_cases hyU : y ∈ U
      · obtain ⟨C₀, hC₀, hyC₀⟩ := mem_sUnion.mp hyU
        refine ⟨C₀, (h𝒞'o C₀ hC₀).mem_nhds hyC₀, ?_⟩
        rintro _ ⟨⟨C₁, _, rfl⟩, z₁, hz₁C₀, hz₁C₁, _⟩ _ ⟨⟨C₂, _, rfl⟩, z₂, hz₂C₀, hz₂C₂, _⟩
        have h10 : C₁.1 = C₀ := by
          by_contra hne
          exact disjoint_left.mp (h𝒞'disj C₁.2.1 hC₀ hne) hz₁C₁ hz₁C₀
        have h20 : C₂.1 = C₀ := by
          by_contra hne
          exact disjoint_left.mp (h𝒞'disj C₂.2.1 hC₀ hne) hz₂C₂ hz₂C₀
        dsimp only
        rw [h10, h20]
      · have hy_not_cl : y ∉ closure O := fun hycl ↦ hyU (hOcl hycl)
        refine ⟨(closure O)ᶜ, isClosed_closure.isOpen_compl.mem_nhds hy_not_cl, ?_⟩
        rintro _ ⟨⟨C, _, rfl⟩, z, hz_compl, _, hzO⟩
        exact False.elim (hz_compl (subset_closure hzO))
    have hℬ_cnt : ℬ.Countable := (isDcccSpace_iff.mp h) ℬ hℬ_open hℬ_disc
    have : Countable ℬ := hℬ_cnt.to_subtype
    have hinj : Function.Injective
        (fun C : 𝒮 ↦ (⟨C.1 ∩ O, mem_image_of_mem _ (mem_univ C)⟩ : ℬ)) := by
      intro C₁ C₂ hC
      have heq : C₁.1 ∩ O = C₂.1 ∩ O := congrArg Subtype.val hC
      obtain ⟨z, hzC₁, hzG⟩ := C₁.2.2
      have hz_in : z ∈ C₁.1 ∩ O := ⟨hzC₁, hFO hzG⟩
      rw [heq] at hz_in
      refine Subtype.ext ?_
      by_contra hne
      exact disjoint_left.mp (h𝒞'disj C₁.2.1 C₂.2.1 hne) hzC₁ hz_in.1
    exact Function.Injective.countable hinj
  have h𝒞'_cnt : 𝒞'.Countable := by
    have hunion : 𝒞' = ⋃ G : T, {C ∈ 𝒞' | (C ∩ G.1ᶜ).Nonempty} := by
      ext C
      simp only [mem_iUnion, mem_sep_iff]
      constructor
      · intro hC
        obtain ⟨z, hzC⟩ := h𝒞'ne C hC
        have hzU : z ∈ U := mem_sUnion.mpr ⟨C, hC, hzC⟩
        rw [hU_eq_sUnion] at hzU
        obtain ⟨_, ⟨G, hGT, rfl⟩, hzG⟩ := mem_sUnion.mp hzU
        exact ⟨⟨G, hGT⟩, hC, z, hzC, hzG⟩
      · rintro ⟨_, hC, _⟩
        exact hC
    rw [hunion]
    have : Countable T := hTcnt.to_subtype
    exact countable_iUnion fun G ↦ hsub_cnt G.1 G.2
  refine (h𝒞'_cnt.insert (∅ : Set X)).mono fun C hC ↦ ?_
  rcases eq_empty_or_nonempty C with rfl | hne
  · exact mem_insert _ _
  · exact mem_insert_of_mem _ ⟨hC, hne⟩

/-- **Corollary 18** (`arXiv:2312.01626v1`, Section 3): on any nonempty perfectly normal topological
space $X$, the countable chain condition, selectively $2$-star-ccc, selectively $\omega$-star-ccc,
weakly Lindelöf, weakly star-Lindelöf, weakly $\omega$-star-Lindelöf, weakly strongly
star-Lindelöf, weakly strongly $\omega$-star-Lindelöf, star-Lindelöf, $\omega$-star-Lindelöf,
strongly $2$-star-Lindelöf, and strongly $\omega$-star-Lindelöf are all equivalent. -/
theorem perfectlyNormalSpace_starCovering_tfae (X : Type*) [TopologicalSpace X]
    [PerfectlyNormalSpace X] [Nonempty X] :
    List.TFAE
      [TopologicalSpace.HasSuslinProperty X,
       IsSelectivelyNStarCccSpace 2 X,
       IsSelectivelyOmegaStarCccSpace X,
       IsWeaklyLindelofSpace X,
       IsWeaklyStarLindelofSpace X,
       IsWeaklyOmegaStarLindelofSpace X,
       IsWeaklyStronglyStarLindelofSpace X,
       IsWeaklyStronglyOmegaStarLindelofSpace X,
       IsStarLindelofSpace X,
       IsOmegaStarLindelofSpace X,
       IsStronglyNStarLindelofSpace 2 X,
       IsStronglyOmegaStarLindelofSpace X] := by
  tfae_have 1 → 2 := isSelectivelyNStarCccSpace_two_of_hasSuslinProperty
  tfae_have 2 → 3 := fun h ↦ h.isSelectivelyOmegaStarCccSpace (by omega)
  tfae_have 3 → 10 := isOmegaStarLindelofSpace_of_isSelectivelyOmegaStarCccSpace
  tfae_have 10 → 6 := IsOmegaStarLindelofSpace.isWeaklyOmegaStarLindelofSpace
  tfae_have 6 → 1 := fun h ↦
    hasSuslinProperty_of_perfectlyNormalSpace_isDcccSpace
      (isDcccSpace_of_regularSpace_isWeaklyOmegaStarLindelofSpace h)
  tfae_have 1 → 4 := isWeaklyLindelofSpace_of_hasSuslinProperty
  tfae_have 4 → 9 := IsWeaklyLindelofSpace.isStarLindelofSpace
  tfae_have 9 → 10 := fun h ↦
    isOmegaStarLindelofSpace_of_isNStarLindelofSpace (le_refl 1)
      (isNStarLindelofSpace_one_iff.mpr h)
  tfae_have 4 → 5 := fun h ↦ (isWeaklyNStarLindelofSpace_zero_iff.mpr h).mono (Nat.zero_le 1)
  tfae_have 5 → 6 := fun h ↦ h.isWeaklyOmegaStarLindelofSpace (le_refl 1)
  tfae_have 4 → 7 := fun h ↦
    (isWeaklyNStarLindelofSpace_zero_iff.mpr h).isWeaklyStronglyNStarLindelofSpace_succ
  tfae_have 7 → 11 := IsWeaklyStronglyStarLindelofSpace.isStronglyTwoStarLindelofSpace
  tfae_have 11 → 12 := fun h ↦
    isOmegaStarLindelofSpace_iff_isStronglyOmegaStarLindelofSpace.mp
      (isOmegaStarLindelofSpace_of_isNStarLindelofSpace (by omega) h.isNStarLindelofSpace)
  tfae_have 12 → 10 := isOmegaStarLindelofSpace_iff_isStronglyOmegaStarLindelofSpace.mpr
  tfae_have 7 → 8 := fun h ↦
    isWeaklyOmegaStarLindelofSpace_iff_isWeaklyStronglyOmegaStarLindelofSpace.mp
      (h.isWeaklyNStarLindelofSpace.isWeaklyOmegaStarLindelofSpace (le_refl 1))
  tfae_have 8 → 6 := isWeaklyOmegaStarLindelofSpace_iff_isWeaklyStronglyOmegaStarLindelofSpace.mpr
  tfae_finish

/-- All intermediate finite-iteration star-covering properties between the countable chain
condition and $\omega$-star covering coincide on any nonempty perfectly normal space $X$. -/
theorem perfectlyNormalSpace_starCovering_indexed_iff (X : Type*) [TopologicalSpace X]
    [PerfectlyNormalSpace X] [Nonempty X] :
    (∀ {k : ℕ}, TopologicalSpace.HasSuslinProperty X ↔ IsWeaklyNStarLindelofSpace k X) ∧
    (∀ {k : ℕ}, 1 ≤ k →
      (TopologicalSpace.HasSuslinProperty X ↔ IsWeaklyStronglyNStarLindelofSpace k X)) ∧
    (∀ {k : ℕ}, 1 ≤ k → (TopologicalSpace.HasSuslinProperty X ↔ IsNStarLindelofSpace k X)) ∧
    (∀ {k : ℕ}, 2 ≤ k →
      (TopologicalSpace.HasSuslinProperty X ↔ IsStronglyNStarLindelofSpace k X)) ∧
    (∀ {k : ℕ}, 2 ≤ k →
      (TopologicalSpace.HasSuslinProperty X ↔ IsSelectivelyNStarCccSpace k X)) := by
  refine ⟨fun {k} ↦ ?_, fun hk ↦ ?_, fun hk ↦ ?_, fun hk ↦ ?_, fun hk ↦ ?_⟩
  · exact ⟨fun h ↦ (isWeaklyNStarLindelofSpace_zero_iff.mpr
        (isWeaklyLindelofSpace_of_hasSuslinProperty h)).mono (Nat.zero_le k),
      fun h ↦ by
        rcases Nat.eq_zero_or_pos k with rfl | hkpos
        · exact hasSuslinProperty_of_perfectlyNormalSpace_isDcccSpace
            (isDcccSpace_of_regularSpace_isWeaklyOmegaStarLindelofSpace
              ((h.mono (Nat.zero_le 1)).isWeaklyOmegaStarLindelofSpace (le_refl 1)))
        · exact hasSuslinProperty_of_perfectlyNormalSpace_isDcccSpace
            (isDcccSpace_of_regularSpace_isWeaklyOmegaStarLindelofSpace
              (h.isWeaklyOmegaStarLindelofSpace hkpos))⟩
  · exact ⟨fun h ↦ (isWeaklyNStarLindelofSpace_zero_iff.mpr
        (isWeaklyLindelofSpace_of_hasSuslinProperty h)).isWeaklyStronglyNStarLindelofSpace_succ.mono
        hk,
      fun h ↦ hasSuslinProperty_of_perfectlyNormalSpace_isDcccSpace
        (isDcccSpace_of_regularSpace_isWeaklyOmegaStarLindelofSpace
          (h.isWeaklyNStarLindelofSpace.isWeaklyOmegaStarLindelofSpace hk))⟩
  · exact ⟨fun h ↦ (isNStarLindelofSpace_one_iff.mpr
        (isWeaklyLindelofSpace_of_hasSuslinProperty h).isStarLindelofSpace).mono hk,
      fun h ↦ hasSuslinProperty_of_perfectlyNormalSpace_isDcccSpace
        (isDcccSpace_of_regularSpace_isWeaklyOmegaStarLindelofSpace
          (isOmegaStarLindelofSpace_of_isNStarLindelofSpace hk h).isWeaklyOmegaStarLindelofSpace)⟩
  · exact ⟨fun h ↦ ((isWeaklyNStarLindelofSpace_zero_iff.mpr
        (isWeaklyLindelofSpace_of_hasSuslinProperty
          h)).isWeaklyStronglyNStarLindelofSpace_succ.isStronglyNStarLindelofSpace_succ).mono hk,
      fun h ↦ hasSuslinProperty_of_perfectlyNormalSpace_isDcccSpace
        (isDcccSpace_of_regularSpace_isWeaklyOmegaStarLindelofSpace
          (isOmegaStarLindelofSpace_of_isNStarLindelofSpace (by omega)
            h.isNStarLindelofSpace).isWeaklyOmegaStarLindelofSpace)⟩
  · exact ⟨fun h ↦ (isSelectivelyNStarCccSpace_two_of_hasSuslinProperty h).mono hk,
      fun h ↦ hasSuslinProperty_of_perfectlyNormalSpace_isDcccSpace
        (isDcccSpace_of_regularSpace_isWeaklyOmegaStarLindelofSpace
          (isOmegaStarLindelofSpace_of_isSelectivelyOmegaStarCccSpace
            (h.isSelectivelyOmegaStarCccSpace (by omega))).isWeaklyOmegaStarLindelofSpace)⟩

end PerfectlyNormalEquivalences

section NonVacuityWitnesses

/-- Non-vacuity witness on $\mathbb{R}$: $\mathbb{R}$ is selectively star-ccc and satisfies
the hypotheses of Corollaries 16–18 simultaneously. -/
theorem isSelectivelyStarCccSpace_real : IsSelectivelyStarCccSpace ℝ :=
  isSelectivelyStarCccSpace_of_lindelofSpace

/-- Non-vacuity witness for DCCC on $\mathbb{R}$. -/
theorem isDcccSpace_real : IsDcccSpace ℝ :=
  hasSuslinProperty_isDcccSpace (TopologicalSpace.hasSuslinProperty_real)

end NonVacuityWitnesses

end Papers.arxiv_2312_01626
