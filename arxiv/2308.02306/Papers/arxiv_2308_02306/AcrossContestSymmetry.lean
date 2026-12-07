module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Braden L. Crimmins, J. Alex Halderman,
   Bradley Sturt, "Improving the Security of United States Elections with Robust Optimization",
   arXiv:2308.02306 (v2), https://arxiv.org/abs/2308.02306v2. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_02306.WithinContestSymmetry
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Robust Logic and Accuracy Testing: Across-Contest Symmetry Breaking

Formalizes Section 5.3 (Improvement 3: equivalence and reverse-index lexicographic ordering of
contests, symmetry breaking across equivalent contests, and sequential mixed-integer linear
constraints) and its proofs from Appendix F.4 of Crimmins, Halderman, and Sturt
(`arXiv:2308.02306v2`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2308_02306.BallotStyle.ContestEquiv` and `BallotStyle.ContestLexLT`: contest
  equivalence `c ≡ c'` (`defn:equivalence`) and reverse-index lexicographic ordering `c ≺_β c'`
  (`defn:lexicographic`), together with equivalence and strict partial order properties.
- `Papers.arxiv_2308_02306.BallotStyle.contestLexLT_or_symm_of_isFeasibleROSwap`:
  lexicographic distinctness of equivalent contests in every `(RO-Σ)`-feasible deck
  (`lem:symmetry_acrosscontests`).
- `Papers.arxiv_2308_02306.BallotStyle.exists_isOptimalROSwap_contestLexLT` and
  `BallotStyle.exists_isOptimalROSwap_symmetryBreaking`: existence of an optimal `(RO-Σ)` test
  deck satisfying across-contest lexicographic ordering (`prop:symmetry_acrosscontests`), jointly
  with within-contest strict vote-count monotonicity.
- `Papers.arxiv_2308_02306.BallotStyle.sequentialEquivPairs`,
  `BallotStyle.SatisfiesAcrossContestsMIP`, and `BallotStyle.SatisfiesAcrossContestsMIPRepaired`:
  sequential equivalent contest pairs `ℐ`, unconditional soundness of `(12a)–(12c)`, completeness
  under positive candidate votes (`exists_satisfiesAcrossContestsMIP_iff_of_one_le_voteCount`) or
  within-contest strict monotonicity (`exists_satisfiesAcrossContestsMIP_of_voteCount_lt`), the
  `(RO-Σ)`-feasible big-`M = B` counterexample (`acrossContestsCEDeck`), and unconditional
  equivalence with big-`M = B + 1` (`exists_satisfiesAcrossContestsMIPRepaired_iff`).

## Source correspondence

- `main.tex` (`arXiv:2308.02306v2`), lines 815–875
  (`appx:improvements:n_choose_k`, `defn:equivalence`, `defn:lexicographic`,
  `lem:symmetry_acrosscontests`, `prop:symmetry_acrosscontests`,
  `line:lexicographic:sequential_last`, `line:lexicographic:sequential`,
  `line:lexicographic:sequential_first`) and lines 1585–1656.

## Formalization Notes

- Section 5.3 (`main.tex` lines 865–874, equations `(12a)–(12c)` of `arXiv:2308.02306v2`) states
  that `(12a)–(12b)` admit `λ^k_{c, c'} = 1` if and only if there exists `k' ≥ k` witnessing
  reverse-index lexicographic order `c ≺_β c'`. Soundness (`"only if"`) holds unconditionally
  (`contestLexLT_deckOfBinary_of_satisfiesAcrossContestsMIP`), but because `(12b)` uses big-`M`
  coefficient `B` rather than `B + 1`, `"if"` fails whenever `∑_b β_{b, 𝒩^k_c} = B` and
  `∑_b β_{b, 𝒩^k_{c'}} = 0` at some `k < k'`, even on `(RO-Σ)`-feasible decks
  (`acrossContestsCEStyle`, `acrossContestsCEDeck`,
  `not_exists_satisfiesAcrossContestsMIP_acrossContestsCEDeck`). Completeness of `(12a)–(12c)` with
  coefficient `B` holds under positive candidate votes `1 ≤ voteCount` (as imposed in Appendix C,
  `main.tex:1350`; `exists_satisfiesAcrossContestsMIP_iff_of_one_le_voteCount`) and under
  Improvement 2 (`exists_satisfiesAcrossContestsMIP_of_voteCount_lt`), and replacing `B` with
  `B + 1` in `(12b)` yields unconditional two-sided equivalence on all binary decks
  (`exists_satisfiesAcrossContestsMIPRepaired_iff`). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2308_02306

section AcrossContestSymmetry

variable {Cand Contest : Type*} [Fintype Cand] [Fintype Contest]

namespace BallotStyle

/-! ### Contest equivalence and lexicographic order (`defn:equivalence`, `defn:lexicographic`) -/

/-- Equivalence `c ≡ c'` of contests having equal candidate counts `|𝒩_c| = |𝒩_{c'}|` and equal
selection limits `v_c = v_{c'}` (`defn:equivalence`). -/
def ContestEquiv (S : BallotStyle Cand Contest) (c c' : Contest) : Prop :=
  (S.candidates c).card = (S.candidates c').card ∧ S.maxVotes c = S.maxVotes c'

theorem contestEquiv_def (S : BallotStyle Cand Contest) (c c' : Contest) :
    S.ContestEquiv c c' =
      ((S.candidates c).card = (S.candidates c').card ∧ S.maxVotes c = S.maxVotes c') := by rfl

@[simp]
theorem contestEquiv_iff (S : BallotStyle Cand Contest) (c c' : Contest) :
    S.ContestEquiv c c' ↔
      (S.candidates c).card = (S.candidates c').card ∧ S.maxVotes c = S.maxVotes c' := by rfl

@[refl]
theorem ContestEquiv.refl (S : BallotStyle Cand Contest) (c : Contest) : S.ContestEquiv c c :=
  ⟨rfl, rfl⟩

@[symm]
theorem ContestEquiv.symm {S : BallotStyle Cand Contest} {c c' : Contest}
    (h : S.ContestEquiv c c') : S.ContestEquiv c' c := by
  rw [contestEquiv_iff] at h ⊢; exact ⟨h.1.symm, h.2.symm⟩

@[trans]
theorem ContestEquiv.trans {S : BallotStyle Cand Contest} {c₁ c₂ c₃ : Contest}
    (h₁₂ : S.ContestEquiv c₁ c₂) (h₂₃ : S.ContestEquiv c₂ c₃) : S.ContestEquiv c₁ c₃ := by
  rw [contestEquiv_iff] at h₁₂ h₂₃ ⊢; exact ⟨h₁₂.1.trans h₂₃.1, h₁₂.2.trans h₂₃.2⟩

/-- `ContestEquiv` is an equivalence relation on `Contest`. -/
theorem equivalence_contestEquiv (S : BallotStyle Cand Contest) :
    Equivalence S.ContestEquiv :=
  ⟨ContestEquiv.refl S, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Reverse-index lexicographic ordering `c ≺_β c'` of equivalent contests with respect to a
test deck `β`, comparing candidate vote totals from highest rank down to lowest
(`defn:lexicographic`). -/
def ContestLexLT [LinearOrder Cand] (S : BallotStyle Cand Contest) {B : ℕ}
    (β : Fin B → Finset Cand) (c c' : Contest) : Prop :=
  ∃ hcard : (S.candidates c).card = (S.candidates c').card,
    S.maxVotes c = S.maxVotes c' ∧
      ∃ k : Fin (S.candidates c).card,
        (∀ k' : Fin (S.candidates c).card, k < k' →
          voteCount β (S.contestCandidate c k') =
            voteCount β (S.contestCandidate c' (k'.cast hcard))) ∧
        voteCount β (S.contestCandidate c k) <
          voteCount β (S.contestCandidate c' (k.cast hcard))

@[simp]
theorem contestLexLT_iff [LinearOrder Cand] (S : BallotStyle Cand Contest) {B : ℕ}
    (β : Fin B → Finset Cand) (c c' : Contest) :
    S.ContestLexLT β c c' ↔
      ∃ hcard : (S.candidates c).card = (S.candidates c').card,
        S.maxVotes c = S.maxVotes c' ∧
          ∃ k : Fin (S.candidates c).card,
            (∀ k' : Fin (S.candidates c).card, k < k' →
              voteCount β (S.contestCandidate c k') =
                voteCount β (S.contestCandidate c' (k'.cast hcard))) ∧
            voteCount β (S.contestCandidate c k) <
              voteCount β (S.contestCandidate c' (k.cast hcard)) := by
  rfl

/-- Lexicographic contest ordering implies contest equivalence `c ≡ c'`. -/
theorem ContestLexLT.contestEquiv [LinearOrder Cand] {S : BallotStyle Cand Contest} {B : ℕ}
    {β : Fin B → Finset Cand} {c c' : Contest} (h : S.ContestLexLT β c c') :
    S.ContestEquiv c c' := by
  rcases (S.contestLexLT_iff β c c').mp h with ⟨hcard, hv, _⟩
  exact (S.contestEquiv_iff c c').mpr ⟨hcard, hv⟩

/-- `ContestLexLT` is irreflexive. -/
theorem contestLexLT_irrefl [LinearOrder Cand] (S : BallotStyle Cand Contest) {B : ℕ}
    (β : Fin B → Finset Cand) (c : Contest) :
    ¬ S.ContestLexLT β c c := by
  rintro ⟨_, _, _, _, hlt⟩; simp at hlt

/-- `ContestLexLT` is transitive. -/
theorem ContestLexLT.trans [LinearOrder Cand] {S : BallotStyle Cand Contest} {B : ℕ}
    {β : Fin B → Finset Cand} {c₁ c₂ c₃ : Contest}
    (h₁₂ : S.ContestLexLT β c₁ c₂) (h₂₃ : S.ContestLexLT β c₂ c₃) :
    S.ContestLexLT β c₁ c₃ := by
  rw [contestLexLT_iff] at h₁₂ h₂₃ ⊢
  rcases h₁₂ with ⟨hcard₁₂, hv₁₂, k₁, heq₁₂, hlt₁₂⟩
  rcases h₂₃ with ⟨hcard₂₃, hv₂₃, k₂, heq₂₃, hlt₂₃⟩
  refine ⟨hcard₁₂.trans hcard₂₃, hv₁₂.trans hv₂₃, max k₁ (k₂.cast hcard₁₂.symm), ?_, ?_⟩
  · intro k' hk'
    have h := lt_of_le_of_lt (le_max_right _ _) hk'
    exact (heq₁₂ k' (lt_of_le_of_lt (le_max_left _ _) hk')).trans
      (heq₂₃ (k'.cast hcard₁₂) (Fin.lt_def.mpr (Fin.lt_def.mp h)))
  · have hcast : (k₂.cast hcard₁₂.symm).cast hcard₁₂ = k₂ := Fin.ext rfl
    have hcast₃ :
        (k₂.cast hcard₁₂.symm).cast (hcard₁₂.trans hcard₂₃) = k₂.cast hcard₂₃ := Fin.ext rfl
    rcases lt_trichotomy k₁ (k₂.cast hcard₁₂.symm) with hlt | heq | hgt
    · rw [max_eq_right hlt.le]
      have heq₁ := heq₁₂ (k₂.cast hcard₁₂.symm) hlt
      rw [hcast] at heq₁; rw [heq₁, hcast₃]; exact hlt₂₃
    · subst heq
      rw [max_self, hcast₃]; rw [hcast] at hlt₁₂; exact hlt₁₂.trans hlt₂₃
    · rw [max_eq_left hgt.le]
      exact lt_of_lt_of_eq hlt₁₂ (heq₂₃ (k₁.cast hcard₁₂) (Fin.lt_def.mpr (Fin.lt_def.mp hgt)))

/-- `ContestLexLT` is asymmetric. -/
theorem ContestLexLT.asymm [LinearOrder Cand] {S : BallotStyle Cand Contest} {B : ℕ}
    {β : Fin B → Finset Cand} {c c' : Contest} (h : S.ContestLexLT β c c') :
    ¬ S.ContestLexLT β c' c :=
  fun h' ↦ S.contestLexLT_irrefl β c (h.trans h')

/-! ### Lexicographic distinctness on feasible decks (`lem:symmetry_acrosscontests`) -/

/-- In any feasible solution of `(RO-Σ)`, distinct equivalent contests `c ≠ c'` are
lexicographically ordered in one direction (`lem:symmetry_acrosscontests`). -/
theorem contestLexLT_or_symm_of_ne [LinearOrder Cand]
    (S : BallotStyle Cand Contest) {B : ℕ} {β : Fin B → Finset Cand}
    (hfeas : S.IsFeasibleROSwap B β) {c c' : Contest} (hne : c ≠ c')
    (heq : S.ContestEquiv c c') :
    S.ContestLexLT β c c' ∨ S.ContestLexLT β c' c := by
  classical
  rcases (S.contestEquiv_iff c c').mp heq with ⟨hcard, hv⟩
  let diffSet : Finset (Fin (S.candidates c).card) := Finset.univ.filter fun k ↦
    voteCount β (S.contestCandidate c k) ≠ voteCount β (S.contestCandidate c' (k.cast hcard))
  by_cases hdiff : diffSet.Nonempty
  · let k₀ := diffSet.max' hdiff
    have hk₀_ne :
        voteCount β (S.contestCandidate c k₀) ≠
          voteCount β (S.contestCandidate c' (k₀.cast hcard)) :=
      (Finset.mem_filter.mp (Finset.max'_mem diffSet hdiff)).2
    have hgt_eq : ∀ k' : Fin (S.candidates c).card, k₀ < k' →
        voteCount β (S.contestCandidate c k') =
          voteCount β (S.contestCandidate c' (k'.cast hcard)) := fun k' hk' ↦ by
      by_contra hneq
      exact (not_le_of_gt hk')
        (Finset.le_max' diffSet k' (Finset.mem_filter.mpr ⟨Finset.mem_univ k', hneq⟩))
    rcases lt_or_gt_of_ne hk₀_ne with hlt_v | hgt_v
    · exact Or.inl ((S.contestLexLT_iff β c c').mpr ⟨hcard, hv, k₀, hgt_eq, hlt_v⟩)
    · refine Or.inr ((S.contestLexLT_iff β c' c).mpr
        ⟨hcard.symm, hv.symm, k₀.cast hcard, fun k'' hk'' ↦ ?_, by simpa using hgt_v⟩)
      simpa using (hgt_eq (k''.cast hcard.symm) (Fin.lt_def.mpr (Fin.lt_def.mp hk''))).symm
  · exfalso
    rw [Finset.not_nonempty_iff_eq_empty] at hdiff
    have hall : ∀ k : Fin (S.candidates c).card,
        voteCount β (S.contestCandidate c k) =
          voteCount β (S.contestCandidate c' (k.cast hcard)) := fun k ↦ by
      by_contra hneq
      have hmem : k ∈ diffSet := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hneq⟩
      rw [hdiff] at hmem; exact Finset.notMem_empty k hmem
    let τ : Equiv.Perm Contest := Equiv.swap c c'
    have hcard_τ : ∀ d : Contest, (S.candidates d).card = (S.candidates (τ d)).card := fun d ↦ by
      rcases eq_or_ne d c with rfl | hdc
      · simpa [τ] using hcard
      · rcases eq_or_ne d c' with rfl | hdc'
        · simpa [τ] using hcard.symm
        · simp [τ, Equiv.swap_apply_of_ne_of_ne hdc hdc']
    let σ : Equiv.Perm Cand := S.rankPreservingPerm τ hcard_τ
    have hcontest : ∀ i : Cand, S.contestOf (σ i) = τ (S.contestOf i) :=
      S.contestOf_rankPreservingPerm τ hcard_τ
    have hσ_mem : σ ∈ swapSet Cand := by
      rw [mem_swapSet_iff_exists_ne]
      let k₀ : Fin (S.candidates c).card := ⟨0, S.card_candidates_pos c⟩
      refine ⟨S.contestCandidate c k₀, fun heq_cand ↦ hne ?_⟩
      have hc₁ := hcontest (S.contestCandidate c k₀)
      rw [heq_cand, S.contestOf_eq_iff.mpr (S.contestCandidate_mem c k₀)] at hc₁
      simpa [τ] using hc₁
    rcases (S.isFeasibleROSwap_iff B β).mp hfeas with ⟨_, hval, hdet⟩
    rcases hdet σ hσ_mem with ⟨i, hi_ne⟩ | ⟨d, b, hover⟩
    · apply hi_ne
      obtain ⟨d, hi_mem⟩ : ∃ d : Contest, i ∈ S.candidates d :=
        ⟨S.contestOf i, S.mem_candidates_contestOf i⟩
      obtain ⟨k, rfl⟩ := S.exists_contestCandidate_eq hi_mem
      rw [S.rankPreservingPerm_contestCandidate τ hcard_τ d k]
      rcases eq_or_ne d c with hdc | hdc
      · subst hdc
        rw [S.contestCandidate_congr (Equiv.swap_apply_left d c') (k₂ := k.cast hcard) rfl]
        exact hall k
      · rcases eq_or_ne d c' with hdc' | hdc'
        · subst hdc'
          rw [S.contestCandidate_congr (Equiv.swap_apply_right c d)
            (k₂ := k.cast hcard.symm) rfl]
          simpa using (hall (k.cast hcard.symm)).symm
        · rw [S.contestCandidate_congr (Equiv.swap_apply_of_ne_of_ne hdc hdc') (k₂ := k) rfl]
    · rw [S.swapContestCount_eq_contestCount_of_contestOf_perm hcontest d (β b)] at hover
      have hmax_τ : S.maxVotes (τ d) = S.maxVotes d := by
        rcases eq_or_ne d c with rfl | hdc
        · simp [τ, hv.symm]
        · rcases eq_or_ne d c' with rfl | hdc'
          · simp [τ, hv]
          · simp [τ, Equiv.swap_apply_of_ne_of_ne hdc hdc']
      rw [← hmax_τ] at hover
      exact (not_le_of_gt hover) ((S.mem_validBallots_iff.mp (hval b)) (τ d))

/-- In any feasible solution of `(RO-Σ)`, equivalent contests `c < c'` satisfy
`c ≺_β c'` or `c' ≺_β c` (`lem:symmetry_acrosscontests`). -/
theorem contestLexLT_or_symm_of_isFeasibleROSwap [LinearOrder Cand] [LinearOrder Contest]
    (S : BallotStyle Cand Contest) {B : ℕ} {β : Fin B → Finset Cand}
    (hfeas : S.IsFeasibleROSwap B β) {c c' : Contest} (hlt : c < c')
    (heq : S.ContestEquiv c c') :
    S.ContestLexLT β c c' ∨ S.ContestLexLT β c' c :=
  S.contestLexLT_or_symm_of_ne hfeas hlt.ne heq

/-! ### Optimal decks ordered across equivalent contests (`prop:symmetry_acrosscontests`) -/

private def strictRankInFinset {α : Type*} (A : Finset α) (L : α → α → Prop)
    [∀ a b, Decidable (L a b)] (x : α) : ℕ :=
  (A.filter fun z ↦ L z x).card

private lemma strictRankInFinset_lt_of_rel {α : Type*}
    {A : Finset α} {L : α → α → Prop} [∀ a b, Decidable (L a b)]
    (hirr : ∀ x ∈ A, ¬ L x x) (htrans : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, L x y → L y z → L x z)
    {x y : α} (hx : x ∈ A) (hy : y ∈ A) (hxy : L x y) :
    strictRankInFinset A L x < strictRankInFinset A L y := by
  classical
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun z hz ↦ ?_, fun heq ↦ ?_⟩)
  · rcases Finset.mem_filter.mp hz with ⟨hzA, hzx⟩
    exact Finset.mem_filter.mpr ⟨hzA, htrans z hzA x hx y hy hzx hxy⟩
  · have hx_mem : x ∈ A.filter (fun z ↦ L z y) := Finset.mem_filter.mpr ⟨hx, hxy⟩
    rw [← heq, Finset.mem_filter] at hx_mem; exact hirr x hx hx_mem.2

private lemma strictRankInFinset_lt_card {α : Type*}
    {A : Finset α} {L : α → α → Prop} [∀ a b, Decidable (L a b)]
    (hirr : ∀ x ∈ A, ¬ L x x) {x : α} (hx : x ∈ A) :
    strictRankInFinset A L x < A.card := by
  classical
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨Finset.filter_subset _ A, fun heq ↦ ?_⟩)
  have hx_mem : x ∈ A.filter (fun z ↦ L z x) := by rw [heq]; exact hx
  exact hirr x hx (Finset.mem_filter.mp hx_mem).2

private lemma strictRankInFinset_injOn {α : Type*}
    {A : Finset α} {L : α → α → Prop} [∀ a b, Decidable (L a b)]
    (hirr : ∀ x ∈ A, ¬ L x x) (htrans : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, L x y → L y z → L x z)
    (htotal : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → L x y ∨ L y x)
    {x y : α} (hx : x ∈ A) (hy : y ∈ A)
    (heq : strictRankInFinset A L x = strictRankInFinset A L y) : x = y := by
  by_contra hne
  rcases htotal x hx y hy hne with hxy | hyx
  · exact (strictRankInFinset_lt_of_rel hirr htrans hx hy hxy).ne heq
  · exact (strictRankInFinset_lt_of_rel hirr htrans hy hx hyx).ne heq.symm

private noncomputable def strictRankEquiv {α : Type*}
    (A : Finset α) (L : α → α → Prop) [∀ a b, Decidable (L a b)]
    (hirr : ∀ x ∈ A, ¬ L x x) (htrans : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, L x y → L y z → L x z)
    (htotal : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → L x y ∨ L y x) : {x : α // x ∈ A} ≃ Fin A.card := by
  classical
  exact Equiv.ofBijective
    (fun x ↦ ⟨strictRankInFinset A L x.1, strictRankInFinset_lt_card hirr x.2⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun x y hxy ↦ Subtype.ext
      (strictRankInFinset_injOn hirr htrans htotal x.2 y.2 (congr_arg Fin.val hxy)), by simp⟩)

private lemma exists_acrossContest_sorted_perm [LinearOrder Cand] [LinearOrder Contest]
    (S : BallotStyle Cand Contest) {B : ℕ} {β : Fin B → Finset Cand}
    (hfeas : S.IsFeasibleROSwap B β) :
    ∃ (τ : Equiv.Perm Contest), (∀ c : Contest, S.ContestEquiv c (τ c)) ∧
      ∀ c c' : Contest, c < c' → S.ContestEquiv c c' → S.ContestLexLT β (τ c) (τ c') := by
  classical
  let E : Contest → Finset Contest := fun c ↦ Finset.univ.filter (S.ContestEquiv c)
  have hmem_self : ∀ c : Contest, c ∈ E c :=
    fun c ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ c, ContestEquiv.refl S c⟩
  have hE_eq : ∀ {c₁ c₂ : Contest}, S.ContestEquiv c₁ c₂ → E c₁ = E c₂ := fun h₁₂ ↦ by
    ext d; simp only [E, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ h₁₂.symm.trans h, fun h ↦ h₁₂.trans h⟩
  have hirr_lex : ∀ (c : Contest), ∀ x ∈ E c, ¬ S.ContestLexLT β x x :=
    fun _ x _ ↦ S.contestLexLT_irrefl β x
  have htrans_lex : ∀ (c : Contest), ∀ x ∈ E c, ∀ y ∈ E c, ∀ z ∈ E c,
      S.ContestLexLT β x y → S.ContestLexLT β y z → S.ContestLexLT β x z :=
    fun _ _ _ _ _ _ _ h₁ h₂ ↦ h₁.trans h₂
  have htotal_lex : ∀ (c : Contest), ∀ x ∈ E c, ∀ y ∈ E c, x ≠ y →
      S.ContestLexLT β x y ∨ S.ContestLexLT β y x := fun _ _ hx _ hy hne ↦
    S.contestLexLT_or_symm_of_ne hfeas hne
      (((Finset.mem_filter.mp hx).2).symm.trans (Finset.mem_filter.mp hy).2)
  let lexEq : ∀ c : Contest, {x : Contest // x ∈ E c} ≃ Fin (E c).card :=
    fun c ↦ strictRankEquiv (E c) (S.ContestLexLT β) (hirr_lex c) (htrans_lex c) (htotal_lex c)
  have hirr_lt : ∀ (c : Contest), ∀ x ∈ E c, ¬ x < x := fun _ _ _ ↦ lt_irrefl _
  let idxFin : ∀ c : Contest, Fin (E c).card := fun c ↦
    ⟨strictRankInFinset (E c) (· < ·) c, strictRankInFinset_lt_card (hirr_lt c) (hmem_self c)⟩
  let τFun : Contest → Contest := fun c ↦ ((lexEq c).symm (idxFin c)).1
  have hτ_mem : ∀ c : Contest, τFun c ∈ E c := fun c ↦ ((lexEq c).symm (idxFin c)).2
  have hτ_equiv : ∀ c : Contest, S.ContestEquiv c (τFun c) :=
    fun c ↦ (Finset.mem_filter.mp (hτ_mem c)).2
  have hτ_rank : ∀ c : Contest,
      strictRankInFinset (E c) (S.ContestLexLT β) (τFun c) =
        strictRankInFinset (E c) (· < ·) c :=
    fun c ↦ congr_arg Fin.val ((lexEq c).apply_symm_apply (idxFin c))
  have hτ_inj : Function.Injective τFun := fun c₁ c₂ heq ↦ by
    have hE₁₂ : E c₁ = E c₂ := hE_eq ((hτ_equiv c₁).trans (heq ▸ (hτ_equiv c₂).symm))
    have hr₁ := hτ_rank c₁; rw [heq, hE₁₂] at hr₁
    exact strictRankInFinset_injOn (hirr_lt c₂) (fun _ _ _ _ _ _ h₁ h₂ ↦ h₁.trans h₂)
      (fun x _ y _ hne ↦ lt_or_gt_of_ne hne) (hE₁₂ ▸ hmem_self c₁) (hmem_self c₂)
      (hr₁.symm.trans (hτ_rank c₂))
  let τ : Equiv.Perm Contest :=
    Equiv.ofBijective τFun ((Fintype.bijective_iff_injective_and_card τFun).mpr ⟨hτ_inj, rfl⟩)
  refine ⟨τ, hτ_equiv, fun c c' hlt hcc' ↦ ?_⟩
  have hE_cc' : E c = E c' := hE_eq hcc'
  have hlex_lt : strictRankInFinset (E c) (S.ContestLexLT β) (τ c) <
      strictRankInFinset (E c) (S.ContestLexLT β) (τ c') := by
    change strictRankInFinset (E c) (S.ContestLexLT β) (τFun c) <
      strictRankInFinset (E c) (S.ContestLexLT β) (τFun c')
    rw [hτ_rank c, hE_cc', hτ_rank c', ← hE_cc']
    exact strictRankInFinset_lt_of_rel (hirr_lt c) (fun _ _ _ _ _ _ h₁ h₂ ↦ h₁.trans h₂)
      (hmem_self c) (hE_cc'.symm ▸ hmem_self c') hlt
  have hτc_mem : τ c ∈ E c := hτ_mem c
  have hτc'_mem : τ c' ∈ E c := hE_cc'.symm ▸ hτ_mem c'
  rcases htotal_lex c (τ c) hτc_mem (τ c') hτc'_mem (fun h ↦ hlex_lt.ne (by rw [h])) with h | h
  · exact h
  · exact absurd hlex_lt (not_lt_of_gt
      (strictRankInFinset_lt_of_rel (hirr_lex c) (htrans_lex c) hτc'_mem hτc_mem h))

/-- Joint symmetry-breaking theorem: there exists an optimal `(RO-Σ)` test deck in which
candidates within each contest receive strictly increasing vote totals AND equivalent contests
are lexicographically ordered according to contest index (`prop:symmetry_withincontest`,
`prop:symmetry_acrosscontests`). -/
theorem exists_isOptimalROSwap_symmetryBreaking [LinearOrder Cand] [LinearOrder Contest]
    (S : BallotStyle Cand Contest) :
    ∃ (B : ℕ) (β : Fin B → Finset Cand), S.IsOptimalROSwap B β ∧
      (∀ (c : Contest), ∀ i ∈ S.candidates c, ∀ j ∈ S.candidates c,
        i < j → voteCount β i < voteCount β j) ∧
      (∀ c c' : Contest, c < c' → S.ContestEquiv c c' → S.ContestLexLT β c c') := by
  obtain ⟨B, β, hopt, hwithin⟩ := S.exists_isOptimalROSwap_voteCount_strictMono_withinContest
  obtain ⟨τ, hτ_equiv, hτ_lex⟩ :=
    S.exists_acrossContest_sorted_perm ((S.isOptimalROSwap_iff B β).mp hopt).1
  have hcard : ∀ d : Contest, (S.candidates d).card = (S.candidates (τ d)).card :=
    fun d ↦ ((S.contestEquiv_iff d (τ d)).mp (hτ_equiv d)).1
  have hmax : ∀ d : Contest, S.maxVotes (τ d) = S.maxVotes d :=
    fun d ↦ ((S.contestEquiv_iff d (τ d)).mp (hτ_equiv d)).2.symm
  refine ⟨B, relabelDeck (S.rankPreservingPerm τ hcard) β,
    hopt.relabelDeck S (S.contestOf_rankPreservingPerm τ hcard) hmax, ?_, ?_⟩
  · intro c i hi j hj hlt
    obtain ⟨k₁, rfl⟩ := S.exists_contestCandidate_eq hi
    obtain ⟨k₂, rfl⟩ := S.exists_contestCandidate_eq hj
    have hklt : k₁ < k₂ := (S.contestCandidate_lt_iff c).mp hlt
    simp only [voteCount_relabelDeck, S.rankPreservingPerm_contestCandidate]
    exact hwithin (τ c) _ (S.contestCandidate_mem _ _) _ (S.contestCandidate_mem _ _)
      ((S.contestCandidate_lt_iff (τ c)).mpr (Fin.lt_def.mpr (Fin.lt_def.mp hklt)))
  · intro c c' hlt hcc'
    rcases (S.contestLexLT_iff β (τ c) (τ c')).mp (hτ_lex c c' hlt hcc') with
      ⟨hcard_τ, _, k₀, heq₀, hlt₀⟩
    rcases (S.contestEquiv_iff c c').mp hcc' with ⟨hcard_cc', hv_cc'⟩
    refine (S.contestLexLT_iff _ c c').mpr ⟨hcard_cc', hv_cc', k₀.cast (hcard c).symm, ?_, ?_⟩
    · intro k' hk'
      simp only [voteCount_relabelDeck, S.rankPreservingPerm_contestCandidate]
      exact (heq₀ (k'.cast (hcard c)) (Fin.lt_def.mpr (Fin.lt_def.mp hk'))).trans
        (congr_arg (voteCount β) (S.contestCandidate_congr rfl rfl))
    · simp only [voteCount_relabelDeck, S.rankPreservingPerm_contestCandidate]
      have h₁ : S.contestCandidate (τ c) ((k₀.cast (hcard c).symm).cast (hcard c)) =
          S.contestCandidate (τ c) k₀ := S.contestCandidate_congr rfl rfl
      have h₂ : S.contestCandidate (τ c')
          (((k₀.cast (hcard c).symm).cast hcard_cc').cast (hcard c')) =
          S.contestCandidate (τ c') (k₀.cast hcard_τ) := S.contestCandidate_congr rfl rfl
      rw [h₁, h₂]; exact hlt₀

/-- There always exists an optimal solution for `(RO-Σ)` in which equivalent contests `c < c'`
are lexicographically ordered (`prop:symmetry_acrosscontests`). -/
theorem exists_isOptimalROSwap_contestLexLT [LinearOrder Cand] [LinearOrder Contest]
    (S : BallotStyle Cand Contest) :
    ∃ (B : ℕ) (β : Fin B → Finset Cand), S.IsOptimalROSwap B β ∧
      ∀ c c' : Contest, c < c' → S.ContestEquiv c c' → S.ContestLexLT β c c' := by
  obtain ⟨B, β, hopt, _, hlex⟩ := S.exists_isOptimalROSwap_symmetryBreaking
  exact ⟨B, β, hopt, hlex⟩

/-! ### Sequential equivalent contest pairs and MIP constraints (`line:lexicographic:sequential`) -/

/-- The set `ℐ` of sequential equivalent contest pairs `(c, c')` having `c < c'`, `c ≡ c'`, and
no intermediate contest `c < c̄ < c'` equivalent to `c` (`appx:improvements:n_choose_k`). -/
noncomputable def sequentialEquivPairs [LinearOrder Contest]
    (S : BallotStyle Cand Contest) : Finset (Contest × Contest) := by
  classical
  exact Finset.univ.filter fun p ↦ p.1 < p.2 ∧ S.ContestEquiv p.1 p.2 ∧
    ¬ ∃ c_bar : Contest, p.1 < c_bar ∧ c_bar < p.2 ∧ S.ContestEquiv p.1 c_bar

@[simp]
theorem mem_sequentialEquivPairs_iff [LinearOrder Contest]
    (S : BallotStyle Cand Contest) {p : Contest × Contest} :
    p ∈ S.sequentialEquivPairs ↔ p.1 < p.2 ∧ S.ContestEquiv p.1 p.2 ∧
      ¬ ∃ c_bar : Contest, p.1 < c_bar ∧ c_bar < p.2 ∧ S.ContestEquiv p.1 c_bar := by
  classical
  simp [sequentialEquivPairs]

/-- Contests in any sequential equivalent pair `(c, c') ∈ ℐ` have equal candidate counts. -/
theorem card_candidates_eq_of_mem_sequentialEquivPairs [LinearOrder Contest]
    (S : BallotStyle Cand Contest) {p : Contest × Contest} (hp : p ∈ S.sequentialEquivPairs) :
    (S.candidates p.1).card = (S.candidates p.2).card :=
  ((S.contestEquiv_iff p.1 p.2).mp ((S.mem_sequentialEquivPairs_iff.mp hp).2.1)).1

/-- Enforcing `ContestLexLT β` on sequential equivalent pairs `ℐ` is equivalent to enforcing
`ContestLexLT β c c'` on all equivalent pairs `c < c'`. -/
theorem forall_sequentialEquivPairs_contestLexLT_iff [LinearOrder Cand] [LinearOrder Contest]
    (S : BallotStyle Cand Contest) {B : ℕ} (β : Fin B → Finset Cand) :
    (∀ p ∈ S.sequentialEquivPairs, S.ContestLexLT β p.1 p.2) ↔
      (∀ c c' : Contest, c < c' → S.ContestEquiv c c' → S.ContestLexLT β c c') := by
  classical
  refine ⟨fun hseq c c' hlt heq ↦ ?_, fun hall p hp ↦ ?_⟩
  · let between : Contest → Contest → Finset Contest := fun a b ↦
      Finset.univ.filter fun x ↦ a < x ∧ x < b ∧ S.ContestEquiv a x
    suffices hrec : ∀ (n : ℕ) (a b : Contest),
        (between a b).card = n → a < b → S.ContestEquiv a b → S.ContestLexLT β a b from
      hrec (between c c').card c c' rfl hlt heq
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro a b hcard_n hab heq_ab
      by_cases hne : (between a b).Nonempty
      · let m := (between a b).min' hne
        have hm : m ∈ between a b := Finset.min'_mem (between a b) hne
        rcases (Finset.mem_filter.mp hm).2 with ⟨ham, hmb, heq_am⟩
        have hseq_am : (a, m) ∈ S.sequentialEquivPairs :=
          S.mem_sequentialEquivPairs_iff.mpr ⟨ham, heq_am, fun ⟨c_bar, hac, hcm, heq_ac⟩ ↦
            (not_le_of_gt hcm) (Finset.min'_le (between a b) c_bar
              (Finset.mem_filter.mpr ⟨Finset.mem_univ c_bar, hac, hcm.trans hmb, heq_ac⟩))⟩
        have hssub : between m b ⊂ between a b := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨fun x hx ↦ ?_, fun heq_set ↦ ?_⟩
          · rcases (Finset.mem_filter.mp hx).2 with ⟨hmx, hxb, heq_mx⟩
            exact Finset.mem_filter.mpr
              ⟨Finset.mem_univ x, ham.trans hmx, hxb, heq_am.trans heq_mx⟩
          · rw [← heq_set] at hm; exact lt_irrefl m (Finset.mem_filter.mp hm).2.1
        exact (hseq (a, m) hseq_am).trans (ih (between m b).card
          (hcard_n ▸ Finset.card_lt_card hssub) m b rfl hmb (heq_am.symm.trans heq_ab))
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        refine hseq (a, b)
          (S.mem_sequentialEquivPairs_iff.mpr ⟨hab, heq_ab, fun ⟨x, h₁, h₂, h₃⟩ ↦ ?_⟩)
        have hmem : x ∈ between a b := Finset.mem_filter.mpr ⟨Finset.mem_univ x, h₁, h₂, h₃⟩
        rw [hne] at hmem; exact Finset.notMem_empty x hmem
  · rcases S.mem_sequentialEquivPairs_iff.mp hp with ⟨hlt, heq, _⟩
    exact hall p.1 p.2 hlt heq

/-- Sequential mixed-integer linear across-contest symmetry-breaking constraints
(`line:lexicographic:sequential_last`, `line:lexicographic:sequential`,
`line:lexicographic:sequential_first`) on binary ballot variables `β_bin` and auxiliary binary
variables `lam` indexed by `(c, c') ∈ ℐ` and `k ∈ Fin |𝒩_c|`. -/
def SatisfiesAcrossContestsMIP [LinearOrder Cand] [LinearOrder Contest]
    (S : BallotStyle Cand Contest) {B : ℕ} (β_bin : Fin B → Cand → ℝ)
    (lam : ∀ p ∈ S.sequentialEquivPairs, Fin (S.candidates p.1).card → ℝ) : Prop :=
  (∀ (p : Contest × Contest) (hp : p ∈ S.sequentialEquivPairs)
      (k : Fin (S.candidates p.1).card), lam p hp k = 0 ∨ lam p hp k = 1) ∧
    (∀ (p : Contest × Contest) (hp : p ∈ S.sequentialEquivPairs),
      let kLast : Fin (S.candidates p.1).card :=
        ⟨(S.candidates p.1).card - 1, Nat.sub_lt (S.card_candidates_pos p.1) Nat.one_pos⟩
      let hcard := S.card_candidates_eq_of_mem_sequentialEquivPairs hp
      lam p hp kLast ≤ ∑ b : Fin B, β_bin b (S.contestCandidate p.2 (kLast.cast hcard)) -
        ∑ b : Fin B, β_bin b (S.contestCandidate p.1 kLast)) ∧
    (∀ (p : Contest × Contest) (hp : p ∈ S.sequentialEquivPairs)
        (k : ℕ) (hk : k + 1 < (S.candidates p.1).card),
      let kCur : Fin (S.candidates p.1).card := ⟨k, Nat.lt_of_succ_lt hk⟩
      let hcard := S.card_candidates_eq_of_mem_sequentialEquivPairs hp
      lam p hp kCur ≤ (B : ℝ) * lam p hp ⟨k + 1, hk⟩ +
        ∑ b : Fin B, β_bin b (S.contestCandidate p.2 (kCur.cast hcard)) -
          ∑ b : Fin B, β_bin b (S.contestCandidate p.1 kCur)) ∧
    (∀ (p : Contest × Contest) (hp : p ∈ S.sequentialEquivPairs),
      lam p hp ⟨0, S.card_candidates_pos p.1⟩ = 1)

@[simp]
theorem satisfiesAcrossContestsMIP_iff [LinearOrder Cand] [LinearOrder Contest]
    (S : BallotStyle Cand Contest) {B : ℕ} (β_bin : Fin B → Cand → ℝ)
    (lam : ∀ p ∈ S.sequentialEquivPairs, Fin (S.candidates p.1).card → ℝ) :
    S.SatisfiesAcrossContestsMIP β_bin lam ↔
      (∀ (p : Contest × Contest) (hp : p ∈ S.sequentialEquivPairs)
          (k : Fin (S.candidates p.1).card), lam p hp k = 0 ∨ lam p hp k = 1) ∧
        (∀ (p : Contest × Contest) (hp : p ∈ S.sequentialEquivPairs),
          let kLast : Fin (S.candidates p.1).card :=
            ⟨(S.candidates p.1).card - 1, Nat.sub_lt (S.card_candidates_pos p.1) Nat.one_pos⟩
          let hcard := S.card_candidates_eq_of_mem_sequentialEquivPairs hp
          lam p hp kLast ≤ ∑ b : Fin B, β_bin b (S.contestCandidate p.2 (kLast.cast hcard)) -
            ∑ b : Fin B, β_bin b (S.contestCandidate p.1 kLast)) ∧
        (∀ (p : Contest × Contest) (hp : p ∈ S.sequentialEquivPairs)
            (k : ℕ) (hk : k + 1 < (S.candidates p.1).card),
          let kCur : Fin (S.candidates p.1).card := ⟨k, Nat.lt_of_succ_lt hk⟩
          let hcard := S.card_candidates_eq_of_mem_sequentialEquivPairs hp
          lam p hp kCur ≤ (B : ℝ) * lam p hp ⟨k + 1, hk⟩ +
            ∑ b : Fin B, β_bin b (S.contestCandidate p.2 (kCur.cast hcard)) -
              ∑ b : Fin B, β_bin b (S.contestCandidate p.1 kCur)) ∧
        (∀ (p : Contest × Contest) (hp : p ∈ S.sequentialEquivPairs),
          lam p hp ⟨0, S.card_candidates_pos p.1⟩ = 1) := by
  rfl

/-- Repaired sequential mixed-integer linear across-contest symmetry-breaking constraints
replacing the big-`M` coefficient `B` in `(12b)` (`line:lexicographic:sequential`) with `B + 1` so
that `(12a)–(12c)` characterize `c ≺_β c'` unconditionally on all `{0, 1}`-valued ballot matrices.
-/
def SatisfiesAcrossContestsMIPRepaired [LinearOrder Cand] [LinearOrder Contest]
    (S : BallotStyle Cand Contest) {B : ℕ} (β_bin : Fin B → Cand → ℝ)
    (lam : ∀ p ∈ S.sequentialEquivPairs, Fin (S.candidates p.1).card → ℝ) : Prop :=
  (∀ (p : Contest × Contest) (hp : p ∈ S.sequentialEquivPairs)
      (k : Fin (S.candidates p.1).card), lam p hp k = 0 ∨ lam p hp k = 1) ∧
    (∀ (p : Contest × Contest) (hp : p ∈ S.sequentialEquivPairs),
      let kLast : Fin (S.candidates p.1).card :=
        ⟨(S.candidates p.1).card - 1, Nat.sub_lt (S.card_candidates_pos p.1) Nat.one_pos⟩
      let hcard := S.card_candidates_eq_of_mem_sequentialEquivPairs hp
      lam p hp kLast ≤ ∑ b : Fin B, β_bin b (S.contestCandidate p.2 (kLast.cast hcard)) -
        ∑ b : Fin B, β_bin b (S.contestCandidate p.1 kLast)) ∧
    (∀ (p : Contest × Contest) (hp : p ∈ S.sequentialEquivPairs)
        (k : ℕ) (hk : k + 1 < (S.candidates p.1).card),
      let kCur : Fin (S.candidates p.1).card := ⟨k, Nat.lt_of_succ_lt hk⟩
      let hcard := S.card_candidates_eq_of_mem_sequentialEquivPairs hp
      lam p hp kCur ≤ ((B : ℝ) + 1) * lam p hp ⟨k + 1, hk⟩ +
        ∑ b : Fin B, β_bin b (S.contestCandidate p.2 (kCur.cast hcard)) -
          ∑ b : Fin B, β_bin b (S.contestCandidate p.1 kCur)) ∧
    (∀ (p : Contest × Contest) (hp : p ∈ S.sequentialEquivPairs),
      lam p hp ⟨0, S.card_candidates_pos p.1⟩ = 1)

@[simp]
theorem satisfiesAcrossContestsMIPRepaired_iff [LinearOrder Cand] [LinearOrder Contest]
    (S : BallotStyle Cand Contest) {B : ℕ} (β_bin : Fin B → Cand → ℝ)
    (lam : ∀ p ∈ S.sequentialEquivPairs, Fin (S.candidates p.1).card → ℝ) :
    S.SatisfiesAcrossContestsMIPRepaired β_bin lam ↔
      (∀ (p : Contest × Contest) (hp : p ∈ S.sequentialEquivPairs)
          (k : Fin (S.candidates p.1).card), lam p hp k = 0 ∨ lam p hp k = 1) ∧
        (∀ (p : Contest × Contest) (hp : p ∈ S.sequentialEquivPairs),
          let kLast : Fin (S.candidates p.1).card :=
            ⟨(S.candidates p.1).card - 1, Nat.sub_lt (S.card_candidates_pos p.1) Nat.one_pos⟩
          let hcard := S.card_candidates_eq_of_mem_sequentialEquivPairs hp
          lam p hp kLast ≤ ∑ b : Fin B, β_bin b (S.contestCandidate p.2 (kLast.cast hcard)) -
            ∑ b : Fin B, β_bin b (S.contestCandidate p.1 kLast)) ∧
        (∀ (p : Contest × Contest) (hp : p ∈ S.sequentialEquivPairs)
            (k : ℕ) (hk : k + 1 < (S.candidates p.1).card),
          let kCur : Fin (S.candidates p.1).card := ⟨k, Nat.lt_of_succ_lt hk⟩
          let hcard := S.card_candidates_eq_of_mem_sequentialEquivPairs hp
          lam p hp kCur ≤ ((B : ℝ) + 1) * lam p hp ⟨k + 1, hk⟩ +
            ∑ b : Fin B, β_bin b (S.contestCandidate p.2 (kCur.cast hcard)) -
              ∑ b : Fin B, β_bin b (S.contestCandidate p.1 kCur)) ∧
        (∀ (p : Contest × Contest) (hp : p ∈ S.sequentialEquivPairs),
          lam p hp ⟨0, S.card_candidates_pos p.1⟩ = 1) := by
  rfl

private def satisfiesAcrossContestsMIPWithM [LinearOrder Cand] [LinearOrder Contest]
    (S : BallotStyle Cand Contest) (M : ℝ) {B : ℕ} (β_bin : Fin B → Cand → ℝ)
    (lam : ∀ p ∈ S.sequentialEquivPairs, Fin (S.candidates p.1).card → ℝ) : Prop :=
  (∀ (p : Contest × Contest) (hp : p ∈ S.sequentialEquivPairs)
      (k : Fin (S.candidates p.1).card), lam p hp k = 0 ∨ lam p hp k = 1) ∧
    (∀ (p : Contest × Contest) (hp : p ∈ S.sequentialEquivPairs),
      let kLast : Fin (S.candidates p.1).card :=
        ⟨(S.candidates p.1).card - 1, Nat.sub_lt (S.card_candidates_pos p.1) Nat.one_pos⟩
      let hcard := S.card_candidates_eq_of_mem_sequentialEquivPairs hp
      lam p hp kLast ≤ ∑ b : Fin B, β_bin b (S.contestCandidate p.2 (kLast.cast hcard)) -
        ∑ b : Fin B, β_bin b (S.contestCandidate p.1 kLast)) ∧
    (∀ (p : Contest × Contest) (hp : p ∈ S.sequentialEquivPairs)
        (k : ℕ) (hk : k + 1 < (S.candidates p.1).card),
      let kCur : Fin (S.candidates p.1).card := ⟨k, Nat.lt_of_succ_lt hk⟩
      let hcard := S.card_candidates_eq_of_mem_sequentialEquivPairs hp
      lam p hp kCur ≤ M * lam p hp ⟨k + 1, hk⟩ +
        ∑ b : Fin B, β_bin b (S.contestCandidate p.2 (kCur.cast hcard)) -
          ∑ b : Fin B, β_bin b (S.contestCandidate p.1 kCur)) ∧
    (∀ (p : Contest × Contest) (hp : p ∈ S.sequentialEquivPairs),
      lam p hp ⟨0, S.card_candidates_pos p.1⟩ = 1)

private theorem contestLexLT_deckOfBinary_of_satisfiesAcrossContestsMIPWithM
    [LinearOrder Cand] [LinearOrder Contest] (S : BallotStyle Cand Contest) {M : ℝ} {B : ℕ}
    {β_bin : Fin B → Cand → ℝ}
    (hbin : ∀ (b : Fin B) (i : Cand), β_bin b i = 0 ∨ β_bin b i = 1)
    {lam : ∀ p ∈ S.sequentialEquivPairs, Fin (S.candidates p.1).card → ℝ}
    (hmip : S.satisfiesAcrossContestsMIPWithM M β_bin lam) :
    ∀ c c' : Contest, c < c' → S.ContestEquiv c c' →
      S.ContestLexLT (deckOfBinary β_bin) c c' := by
  classical
  rw [← S.forall_sequentialEquivPairs_contestLexLT_iff]
  rcases hmip with ⟨h01, hlast, hstep, hfirst⟩
  intro p hp
  have hcard := S.card_candidates_eq_of_mem_sequentialEquivPairs hp
  have hv : S.maxVotes p.1 = S.maxVotes p.2 :=
    ((S.contestEquiv_iff p.1 p.2).mp ((S.mem_sequentialEquivPairs_iff.mp hp).2.1)).2
  let vc : Fin (S.candidates p.1).card → ℕ :=
    fun k ↦ voteCount (deckOfBinary β_bin) (S.contestCandidate p.1 k)
  let vc' : Fin (S.candidates p.1).card → ℕ :=
    fun k ↦ voteCount (deckOfBinary β_bin) (S.contestCandidate p.2 (k.cast hcard))
  let ones : Finset (Fin (S.candidates p.1).card) := Finset.univ.filter fun k ↦ lam p hp k = 1
  have hones_ne : ones.Nonempty := ⟨⟨0, S.card_candidates_pos p.1⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfirst p hp⟩⟩
  let k₁ := ones.max' hones_ne
  have hk₁_one : lam p hp k₁ = 1 := (Finset.mem_filter.mp (Finset.max'_mem ones hones_ne)).2
  have hzero_gt : ∀ k : Fin (S.candidates p.1).card, k₁ < k → lam p hp k = 0 := fun k hk ↦
    (h01 p hp k).resolve_right fun h1 ↦ (not_le_of_gt hk)
      (Finset.le_max' ones k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h1⟩))
  have hlam_bound : ∀ k : Fin (S.candidates p.1).card, k₁ ≤ k →
      lam p hp k ≤ (vc' k : ℝ) - (vc k : ℝ) := fun k hk ↦ by
    by_cases htop : k.val + 1 < (S.candidates p.1).card
    · have hs := hstep p hp k.val htop
      have hcur : (⟨k.val, Nat.lt_of_succ_lt htop⟩ : Fin (S.candidates p.1).card) = k :=
        Fin.ext rfl
      have hnext_zero : lam p hp ⟨k.val + 1, htop⟩ = 0 :=
        hzero_gt _ (lt_of_le_of_lt hk (Fin.lt_def.mpr (Nat.lt_succ_self k.val)))
      dsimp only at hs
      rw [hcur, hnext_zero, mul_zero, sum_binary_ballots_eq_voteCount hbin,
        sum_binary_ballots_eq_voteCount hbin] at hs
      linarith
    · have hl := hlast p hp
      have hk_eq : (⟨(S.candidates p.1).card - 1,
          Nat.sub_lt (S.card_candidates_pos p.1) Nat.one_pos⟩ :
          Fin (S.candidates p.1).card) = k :=
        Fin.ext (by dsimp only; have := k.isLt; omega)
      dsimp only at hl
      rw [hk_eq, sum_binary_ballots_eq_voteCount hbin,
        sum_binary_ballots_eq_voteCount hbin] at hl
      exact hl
  have hk₁_lt : vc k₁ < vc' k₁ := by
    have hb := hlam_bound k₁ le_rfl; rw [hk₁_one] at hb
    have hcast : (vc k₁ : ℝ) + 1 ≤ (vc' k₁ : ℝ) := by linarith
    exact_mod_cast hcast
  let diff : Finset (Fin (S.candidates p.1).card) := Finset.univ.filter fun k ↦ vc k ≠ vc' k
  have hdiff_ne : diff.Nonempty := ⟨k₁, Finset.mem_filter.mpr ⟨Finset.mem_univ k₁, hk₁_lt.ne⟩⟩
  let kMax := diff.max' hdiff_ne
  have hkMax_ne : vc kMax ≠ vc' kMax := (Finset.mem_filter.mp (Finset.max'_mem diff hdiff_ne)).2
  have hk₁_le_max : k₁ ≤ kMax :=
    Finset.le_max' diff k₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ k₁, hk₁_lt.ne⟩)
  refine (S.contestLexLT_iff (deckOfBinary β_bin) p.1 p.2).mpr ⟨hcard, hv, kMax, ?_, ?_⟩
  · intro k' hk'; by_contra hneq
    exact (not_le_of_gt hk')
      (Finset.le_max' diff k' (Finset.mem_filter.mpr ⟨Finset.mem_univ k', hneq⟩))
  · rcases eq_or_lt_of_le hk₁_le_max with heq_k | hlt_k
    · rw [← heq_k]; exact hk₁_lt
    · have hb := hlam_bound kMax hk₁_le_max; rw [hzero_gt kMax hlt_k] at hb
      have hcast : (vc kMax : ℝ) ≤ (vc' kMax : ℝ) := by linarith
      exact lt_of_le_of_ne (by exact_mod_cast hcast) hkMax_ne

/-- Unconditional soundness of the sequential MIP constraints: any `{0, 1}`-valued matrix
`β_bin` admitting auxiliary binary variables `lam` satisfying `SatisfiesAcrossContestsMIP`
decodes to a test deck ordered lexicographically across all equivalent contests `c < c'`. -/
theorem contestLexLT_deckOfBinary_of_satisfiesAcrossContestsMIP
    [LinearOrder Cand] [LinearOrder Contest] (S : BallotStyle Cand Contest) {B : ℕ}
    {β_bin : Fin B → Cand → ℝ}
    (hbin : ∀ (b : Fin B) (i : Cand), β_bin b i = 0 ∨ β_bin b i = 1)
    {lam : ∀ p ∈ S.sequentialEquivPairs, Fin (S.candidates p.1).card → ℝ}
    (hmip : S.SatisfiesAcrossContestsMIP β_bin lam) :
    ∀ c c' : Contest, c < c' → S.ContestEquiv c c' →
      S.ContestLexLT (deckOfBinary β_bin) c c' :=
  S.contestLexLT_deckOfBinary_of_satisfiesAcrossContestsMIPWithM hbin hmip

private theorem exists_satisfiesAcrossContestsMIPWithM_of_step_bound
    [LinearOrder Cand] [LinearOrder Contest] (S : BallotStyle Cand Contest) {M : ℝ} {B : ℕ}
    {β_bin : Fin B → Cand → ℝ}
    (hbin : ∀ (b : Fin B) (i : Cand), β_bin b i = 0 ∨ β_bin b i = 1)
    (hstep_bound : ∀ (p : Contest × Contest) (hp : p ∈ S.sequentialEquivPairs)
        (k₁ k₂ : Fin (S.candidates p.1).card), k₁ < k₂ →
          (1 : ℝ) ≤ M +
            (voteCount (deckOfBinary β_bin)
              (S.contestCandidate p.2
                (k₁.cast (S.card_candidates_eq_of_mem_sequentialEquivPairs hp))) : ℝ) -
            (voteCount (deckOfBinary β_bin) (S.contestCandidate p.1 k₁) : ℝ))
    (hlex : ∀ c c' : Contest, c < c' → S.ContestEquiv c c' →
      S.ContestLexLT (deckOfBinary β_bin) c c') :
    ∃ lam : ∀ p ∈ S.sequentialEquivPairs, Fin (S.candidates p.1).card → ℝ,
      S.satisfiesAcrossContestsMIPWithM M β_bin lam := by
  classical
  let vc : ∀ (p : Contest × Contest), Fin (S.candidates p.1).card → ℕ :=
    fun p k ↦ voteCount (deckOfBinary β_bin) (S.contestCandidate p.1 k)
  let vc' : ∀ (p : Contest × Contest) (hp : p ∈ S.sequentialEquivPairs),
      Fin (S.candidates p.1).card → ℕ := fun p hp k ↦
    voteCount (deckOfBinary β_bin)
      (S.contestCandidate p.2 (k.cast (S.card_candidates_eq_of_mem_sequentialEquivPairs hp)))
  have hseq : ∀ (p : Contest × Contest) (hp : p ∈ S.sequentialEquivPairs),
      ∃ k : Fin (S.candidates p.1).card,
        (∀ k' : Fin (S.candidates p.1).card, k < k' → vc p k' = vc' p hp k') ∧
          vc p k < vc' p hp k := fun p hp ↦ by
    rcases S.mem_sequentialEquivPairs_iff.mp hp with ⟨hlt, heq, _⟩
    rcases (S.contestLexLT_iff (deckOfBinary β_bin) p.1 p.2).mp (hlex p.1 p.2 hlt heq) with
      ⟨_, _, k₀, heq₀, hlt₀⟩
    exact ⟨k₀, heq₀, hlt₀⟩
  let kW : ∀ p ∈ S.sequentialEquivPairs, Fin (S.candidates p.1).card :=
    fun p hp ↦ (hseq p hp).choose
  let lam : ∀ p ∈ S.sequentialEquivPairs, Fin (S.candidates p.1).card → ℝ :=
    fun p hp k ↦ if k ≤ kW p hp then 1 else 0
  refine ⟨lam, ?_, ?_, ?_, ?_⟩
  · intro p hp k; dsimp only [lam]; split_ifs <;> simp
  · intro p hp
    rcases (hseq p hp).choose_spec with ⟨heq₀, hlt₀⟩
    let kLast : Fin (S.candidates p.1).card :=
      ⟨(S.candidates p.1).card - 1, Nat.sub_lt (S.card_candidates_pos p.1) Nat.one_pos⟩
    let hcard := S.card_candidates_eq_of_mem_sequentialEquivPairs hp
    change lam p hp kLast ≤
      ∑ b : Fin B, β_bin b (S.contestCandidate p.2 (kLast.cast hcard)) -
        ∑ b : Fin B, β_bin b (S.contestCandidate p.1 kLast)
    rw [sum_binary_ballots_eq_voteCount hbin, sum_binary_ballots_eq_voteCount hbin]
    change lam p hp kLast ≤ (vc' p hp kLast : ℝ) - (vc p kLast : ℝ)
    have hle_last : kW p hp ≤ kLast := by
      rw [Fin.le_def]; dsimp only [kLast]; have := (kW p hp).isLt; omega
    rcases eq_or_lt_of_le hle_last with heq_last | hlt_last
    · have hlam : lam p hp kLast = 1 := by simp [lam, ← heq_last]
      rw [hlam, ← heq_last]
      have hcast : (vc p (kW p hp) : ℝ) + 1 ≤ (vc' p hp (kW p hp) : ℝ) := by exact_mod_cast hlt₀
      linarith
    · have hlam : lam p hp kLast = 0 := by simp [lam, not_le_of_gt hlt_last]
      rw [hlam, heq₀ kLast hlt_last]; linarith
  · intro p hp k hk
    rcases (hseq p hp).choose_spec with ⟨heq₀, hlt₀⟩
    let kCur : Fin (S.candidates p.1).card := ⟨k, Nat.lt_of_succ_lt hk⟩
    let kNext : Fin (S.candidates p.1).card := ⟨k + 1, hk⟩
    let hcard := S.card_candidates_eq_of_mem_sequentialEquivPairs hp
    change lam p hp kCur ≤ M * lam p hp kNext +
      ∑ b : Fin B, β_bin b (S.contestCandidate p.2 (kCur.cast hcard)) -
        ∑ b : Fin B, β_bin b (S.contestCandidate p.1 kCur)
    rw [sum_binary_ballots_eq_voteCount hbin, sum_binary_ballots_eq_voteCount hbin]
    change lam p hp kCur ≤ M * lam p hp kNext + (vc' p hp kCur : ℝ) - (vc p kCur : ℝ)
    rcases lt_trichotomy kCur (kW p hp) with hlt_w | heq_w | hgt_w
    · have hle_next : kNext ≤ kW p hp := Fin.le_def.mpr (Fin.lt_def.mp hlt_w)
      have hlam_cur : lam p hp kCur = 1 := by simp [lam, hlt_w.le]
      have hlam_next : lam p hp kNext = 1 := by simp [lam, hle_next]
      have hb := hstep_bound p hp kCur (kW p hp) hlt_w
      rw [hlam_cur, hlam_next]; linarith
    · have hnot_next : ¬ kNext ≤ kW p hp := by
        rw [← heq_w, Fin.le_def]; dsimp only [kCur, kNext]; omega
      have hlam_cur : lam p hp kCur = 1 := by simp [lam, heq_w.le]
      have hlam_next : lam p hp kNext = 0 := by simp [lam, hnot_next]
      rw [hlam_cur, hlam_next, mul_zero, heq_w]
      have hcast : (vc p (kW p hp) : ℝ) + 1 ≤ (vc' p hp (kW p hp) : ℝ) := by exact_mod_cast hlt₀
      linarith
    · have hlt_next : kW p hp < kNext := hgt_w.trans (Fin.lt_def.mpr (Nat.lt_succ_self k))
      have hlam_cur : lam p hp kCur = 0 := by simp [lam, not_le_of_gt hgt_w]
      have hlam_next : lam p hp kNext = 0 := by simp [lam, not_le_of_gt hlt_next]
      rw [hlam_cur, hlam_next, mul_zero, heq₀ kCur hgt_w]; linarith
  · intro p hp
    have hzero_le : (⟨0, S.card_candidates_pos p.1⟩ : Fin (S.candidates p.1).card) ≤ kW p hp :=
      Fin.le_def.mpr (Nat.zero_le _)
    simp [lam, hzero_le]

/-- Unconditional two-sided equivalence of `SatisfiesAcrossContestsMIPRepaired` (with big-`M =
B + 1` in `(12b)`) on all `{0, 1}`-valued matrices `β_bin`, requiring no within-contest or
positive-vote side conditions. -/
theorem exists_satisfiesAcrossContestsMIPRepaired_iff
    [LinearOrder Cand] [LinearOrder Contest] (S : BallotStyle Cand Contest) {B : ℕ}
    {β_bin : Fin B → Cand → ℝ}
    (hbin : ∀ (b : Fin B) (i : Cand), β_bin b i = 0 ∨ β_bin b i = 1) :
    (∃ lam, S.SatisfiesAcrossContestsMIPRepaired β_bin lam) ↔
      ∀ c c' : Contest, c < c' → S.ContestEquiv c c' →
        S.ContestLexLT (deckOfBinary β_bin) c c' := by
  refine ⟨fun ⟨lam, hmip⟩ ↦
      S.contestLexLT_deckOfBinary_of_satisfiesAcrossContestsMIPWithM hbin hmip,
    fun hlex ↦ S.exists_satisfiesAcrossContestsMIPWithM_of_step_bound hbin (fun p hp k₁ _ _ ↦ ?_)
      hlex⟩
  have hle : (voteCount (deckOfBinary β_bin) (S.contestCandidate p.1 k₁) : ℝ) ≤ (B : ℝ) := by
    exact_mod_cast voteCount_le_length (deckOfBinary β_bin) _
  have hnonneg : (0 : ℝ) ≤ (voteCount (deckOfBinary β_bin)
      (S.contestCandidate p.2
        (k₁.cast (S.card_candidates_eq_of_mem_sequentialEquivPairs hp))) : ℝ) :=
    Nat.cast_nonneg _
  linarith

/-- Completeness of the original sequential MIP constraints `SatisfiesAcrossContestsMIP` (with
big-`M = B`) under the positive-vote requirement `1 ≤ voteCount` (imposed in Appendix C's
*No Improvement 2* experiments, `main.tex:1350`). -/
theorem exists_satisfiesAcrossContestsMIP_of_one_le_voteCount
    [LinearOrder Cand] [LinearOrder Contest] (S : BallotStyle Cand Contest) {B : ℕ}
    {β_bin : Fin B → Cand → ℝ}
    (hbin : ∀ (b : Fin B) (i : Cand), β_bin b i = 0 ∨ β_bin b i = 1)
    (hpos : ∀ i : Cand, 1 ≤ voteCount (deckOfBinary β_bin) i)
    (hlex : ∀ c c' : Contest, c < c' → S.ContestEquiv c c' →
      S.ContestLexLT (deckOfBinary β_bin) c c') :
    ∃ lam : ∀ p ∈ S.sequentialEquivPairs, Fin (S.candidates p.1).card → ℝ,
      S.SatisfiesAcrossContestsMIP β_bin lam := by
  refine S.exists_satisfiesAcrossContestsMIPWithM_of_step_bound hbin (fun p hp k₁ _ _ ↦ ?_) hlex
  have hle : (voteCount (deckOfBinary β_bin) (S.contestCandidate p.1 k₁) : ℝ) ≤ (B : ℝ) := by
    exact_mod_cast voteCount_le_length (deckOfBinary β_bin) _
  have hge : (1 : ℝ) ≤ (voteCount (deckOfBinary β_bin)
      (S.contestCandidate p.2
        (k₁.cast (S.card_candidates_eq_of_mem_sequentialEquivPairs hp))) : ℝ) := by
    exact_mod_cast hpos _
  linarith

/-- Two-sided equivalence of `SatisfiesAcrossContestsMIP` (with big-`M = B`) on `{0, 1}`-valued
matrices satisfying `1 ≤ voteCount` for every candidate (`main.tex:1350`). -/
theorem exists_satisfiesAcrossContestsMIP_iff_of_one_le_voteCount
    [LinearOrder Cand] [LinearOrder Contest] (S : BallotStyle Cand Contest) {B : ℕ}
    {β_bin : Fin B → Cand → ℝ}
    (hbin : ∀ (b : Fin B) (i : Cand), β_bin b i = 0 ∨ β_bin b i = 1)
    (hpos : ∀ i : Cand, 1 ≤ voteCount (deckOfBinary β_bin) i) :
    (∃ lam, S.SatisfiesAcrossContestsMIP β_bin lam) ↔
      ∀ c c' : Contest, c < c' → S.ContestEquiv c c' →
        S.ContestLexLT (deckOfBinary β_bin) c c' :=
  ⟨fun ⟨_, hmip⟩ ↦ S.contestLexLT_deckOfBinary_of_satisfiesAcrossContestsMIP hbin hmip,
    S.exists_satisfiesAcrossContestsMIP_of_one_le_voteCount hbin hpos⟩

/-- Completeness of the sequential MIP constraints under Improvement 2: any `{0, 1}`-valued matrix
`β_bin` whose decoded deck has strictly increasing within-contest vote counts and
lexicographically ordered equivalent contests admits auxiliary binary variables `lam` satisfying
`SatisfiesAcrossContestsMIP`. -/
theorem exists_satisfiesAcrossContestsMIP_of_voteCount_lt
    [LinearOrder Cand] [LinearOrder Contest] (S : BallotStyle Cand Contest) {B : ℕ}
    {β_bin : Fin B → Cand → ℝ}
    (hbin : ∀ (b : Fin B) (i : Cand), β_bin b i = 0 ∨ β_bin b i = 1)
    (hwithin : ∀ (c : Contest), ∀ i ∈ S.candidates c, ∀ j ∈ S.candidates c,
      i < j → voteCount (deckOfBinary β_bin) i < voteCount (deckOfBinary β_bin) j)
    (hlex : ∀ c c' : Contest, c < c' → S.ContestEquiv c c' →
      S.ContestLexLT (deckOfBinary β_bin) c c') :
    ∃ lam : ∀ p ∈ S.sequentialEquivPairs, Fin (S.candidates p.1).card → ℝ,
      S.SatisfiesAcrossContestsMIP β_bin lam := by
  refine S.exists_satisfiesAcrossContestsMIPWithM_of_step_bound hbin (fun p hp k₁ k₂ hlt ↦ ?_) hlex
  have hvc_lt : voteCount (deckOfBinary β_bin) (S.contestCandidate p.1 k₁) <
      voteCount (deckOfBinary β_bin) (S.contestCandidate p.1 k₂) :=
    hwithin p.1 _ (S.contestCandidate_mem _ _) _ (S.contestCandidate_mem _ _)
      ((S.contestCandidate_lt_iff p.1).mpr hlt)
  have hvc_real : (voteCount (deckOfBinary β_bin) (S.contestCandidate p.1 k₁) : ℝ) + 1 ≤
      (B : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (lt_of_lt_of_le hvc_lt (voteCount_le_length _ _))
  have hvc'_nonneg : (0 : ℝ) ≤ (voteCount (deckOfBinary β_bin)
      (S.contestCandidate p.2
        (k₁.cast (S.card_candidates_eq_of_mem_sequentialEquivPairs hp))) : ℝ) :=
    Nat.cast_nonneg _
  linarith

/-- Completeness of `SatisfiesAcrossContestsMIP` for `{0, 1}`-valued matrices satisfying
`SatisfiesWithinContestMIP`. -/
theorem exists_satisfiesAcrossContestsMIP_of_withinContestMIP
    [LinearOrder Cand] [LinearOrder Contest] (S : BallotStyle Cand Contest) {B : ℕ}
    {β_bin : Fin B → Cand → ℝ}
    (hbin : ∀ (b : Fin B) (i : Cand), β_bin b i = 0 ∨ β_bin b i = 1)
    (hwithin : S.SatisfiesWithinContestMIP β_bin)
    (hlex : ∀ c c' : Contest, c < c' → S.ContestEquiv c c' →
      S.ContestLexLT (deckOfBinary β_bin) c c') :
    ∃ lam : ∀ p ∈ S.sequentialEquivPairs, Fin (S.candidates p.1).card → ℝ,
      S.SatisfiesAcrossContestsMIP β_bin lam :=
  S.exists_satisfiesAcrossContestsMIP_of_voteCount_lt hbin
    ((S.satisfiesWithinContestMIP_deckOfBinary_iff hbin).mp hwithin) hlex

/-- Exact equivalence of the combined within-contest and across-contest MIP symmetry-breaking
constraints on binary indicator variables `β_bin`
(`prob:complete_transposition:extra_withincontest`, `line:lexicographic:sequential_last`,
`line:lexicographic:sequential`, `line:lexicographic:sequential_first`). -/
theorem satisfiesSymmetryBreakingMIP_iff [LinearOrder Cand] [LinearOrder Contest]
    (S : BallotStyle Cand Contest) {B : ℕ} {β_bin : Fin B → Cand → ℝ}
    (hbin : ∀ (b : Fin B) (i : Cand), β_bin b i = 0 ∨ β_bin b i = 1) :
    (S.SatisfiesWithinContestMIP β_bin ∧
        ∃ lam, S.SatisfiesAcrossContestsMIP β_bin lam) ↔
      (∀ (c : Contest), ∀ i ∈ S.candidates c, ∀ j ∈ S.candidates c,
        i < j → voteCount (deckOfBinary β_bin) i < voteCount (deckOfBinary β_bin) j) ∧
        (∀ c c' : Contest, c < c' → S.ContestEquiv c c' →
          S.ContestLexLT (deckOfBinary β_bin) c c') :=
  ⟨fun ⟨hw, _, ha⟩ ↦ ⟨(S.satisfiesWithinContestMIP_deckOfBinary_iff hbin).mp hw,
      S.contestLexLT_deckOfBinary_of_satisfiesAcrossContestsMIP hbin ha⟩,
    fun ⟨hw, ha⟩ ↦ ⟨(S.satisfiesWithinContestMIP_deckOfBinary_iff hbin).mpr hw,
      S.exists_satisfiesAcrossContestsMIP_of_voteCount_lt hbin hw ha⟩⟩

/-- Every ballot style admits an optimal `(RO-Σ)` test deck whose binary encoding satisfies
both the within-contest MIP constraints and the sequential across-contest MIP constraints. -/
theorem exists_isOptimalROSwap_satisfiesSymmetryBreakingMIP
    [LinearOrder Cand] [LinearOrder Contest] (S : BallotStyle Cand Contest) :
    ∃ (B : ℕ) (β : Fin B → Finset Cand),
      S.IsOptimalROSwap B β ∧ S.SatisfiesWithinContestMIP (binaryOfDeck β) ∧
        ∃ lam, S.SatisfiesAcrossContestsMIP (binaryOfDeck β) lam := by
  obtain ⟨B, β, hopt, hwithin, hlex⟩ := S.exists_isOptimalROSwap_symmetryBreaking
  refine ⟨B, β, hopt, (S.satisfiesSymmetryBreakingMIP_iff (binaryOfDeck_eq_zero_or_one β)).mpr ?_⟩
  rw [deckOfBinary_binaryOfDeck]; exact ⟨hwithin, hlex⟩

end BallotStyle

end AcrossContestSymmetry

section AcrossContestsMIPCounterexample

/-! ### `(RO-Σ)`-Feasible Counterexample to Unconditional Big-`M = B` Completeness in `(12b)` -/

/-- Candidate partition `{0, 1, 2}` and `{3, 4, 5}` for the two-contest counterexample ballot
style (`v_0 = v_1 = 2`). -/
def acrossContestsCECandidates : Fin 2 → Finset (Fin 6)
  | 0 => {0, 1, 2}
  | 1 => {3, 4, 5}

/-- Two-contest, six-candidate ballot style with two equivalent competitive contests (`|𝒩_0| =
|𝒩_1| = 3`, `v_0 = v_1 = 2`). -/
def acrossContestsCEStyle : BallotStyle (Fin 6) (Fin 2) where
  candidates := acrossContestsCECandidates
  maxVotes := fun _ ↦ 2
  contest_nonempty := ⟨0⟩
  exists_contest := by decide
  pairwiseDisjoint := fun c₁ c₂ hne ↦ by
    fin_cases c₁ <;> fin_cases c₂ <;> (try exact absurd rfl hne) <;> decide
  one_le_maxVotes := by decide
  maxVotes_le_card := by decide

/-- Five-ballot overvote-free test deck on `acrossContestsCEStyle` giving candidate vote totals
`(5, 1, 2, 0, 3, 4)`. -/
def acrossContestsCEDeck : Fin 5 → Finset (Fin 6)
  | 0 => {0, 1, 4, 5}
  | 1 => {0, 2, 4, 5}
  | 2 => {0, 2, 4}
  | 3 => {0, 5}
  | 4 => {0, 5}

/-- `acrossContestsCEDeck` is a valid `(RO-Σ)`-feasible test deck of length `B = 5` on
`acrossContestsCEStyle`. -/
theorem isFeasibleROSwap_acrossContestsCEDeck :
    acrossContestsCEStyle.IsFeasibleROSwap 5 acrossContestsCEDeck := by
  refine acrossContestsCEStyle.isFeasibleROSwap_of_injective_voteCount (by omega) ?_ ?_
  · intro b
    rw [BallotStyle.mem_validBallots_iff]
    intro c; rw [BallotStyle.contestCount_eq_card_filter]
    fin_cases b <;> fin_cases c <;> decide
  · intro i j heq
    rw [voteCount_eq_card_filter, voteCount_eq_card_filter] at heq
    revert heq; fin_cases i <;> fin_cases j <;> decide

/-- Contests `0` and `1` of `acrossContestsCEStyle` are equivalent (`0 ≡ 1`). -/
theorem contestEquiv_acrossContestsCEStyle : acrossContestsCEStyle.ContestEquiv 0 1 := by
  rw [BallotStyle.contestEquiv_iff]; decide

private theorem contestCandidate_zero_acrossContestsCEStyle :
    acrossContestsCEStyle.contestCandidate 0 ⟨0, by decide⟩ = 0 ∧
      acrossContestsCEStyle.contestCandidate 0 ⟨2, by decide⟩ = 2 := by
  have hm0 := acrossContestsCEStyle.contestCandidate_mem 0 ⟨0, by decide⟩
  have hm1 := acrossContestsCEStyle.contestCandidate_mem 0 ⟨1, by decide⟩
  have hm2 := acrossContestsCEStyle.contestCandidate_mem 0 ⟨2, by decide⟩
  have hlt01 : acrossContestsCEStyle.contestCandidate 0 ⟨0, by decide⟩ <
      acrossContestsCEStyle.contestCandidate 0 ⟨1, by decide⟩ :=
    (acrossContestsCEStyle.contestCandidate_lt_iff 0).mpr (by decide)
  have hlt12 : acrossContestsCEStyle.contestCandidate 0 ⟨1, by decide⟩ <
      acrossContestsCEStyle.contestCandidate 0 ⟨2, by decide⟩ :=
    (acrossContestsCEStyle.contestCandidate_lt_iff 0).mpr (by decide)
  change acrossContestsCEStyle.contestCandidate 0 ⟨0, by decide⟩ ∈ ({0, 1, 2} : Finset (Fin 6))
    at hm0
  change acrossContestsCEStyle.contestCandidate 0 ⟨1, by decide⟩ ∈ ({0, 1, 2} : Finset (Fin 6))
    at hm1
  change acrossContestsCEStyle.contestCandidate 0 ⟨2, by decide⟩ ∈ ({0, 1, 2} : Finset (Fin 6))
    at hm2
  generalize acrossContestsCEStyle.contestCandidate 0 ⟨0, by decide⟩ = x at hm0 hlt01 ⊢
  generalize acrossContestsCEStyle.contestCandidate 0 ⟨1, by decide⟩ = y at hm1 hlt01 hlt12
  generalize acrossContestsCEStyle.contestCandidate 0 ⟨2, by decide⟩ = z at hm2 hlt12 ⊢
  revert x y z hm0 hm1 hm2 hlt01 hlt12; decide

private theorem contestCandidate_one_acrossContestsCEStyle :
    acrossContestsCEStyle.contestCandidate 1 ⟨0, by decide⟩ = 3 ∧
      acrossContestsCEStyle.contestCandidate 1 ⟨2, by decide⟩ = 5 := by
  have hm0 := acrossContestsCEStyle.contestCandidate_mem 1 ⟨0, by decide⟩
  have hm1 := acrossContestsCEStyle.contestCandidate_mem 1 ⟨1, by decide⟩
  have hm2 := acrossContestsCEStyle.contestCandidate_mem 1 ⟨2, by decide⟩
  have hlt01 : acrossContestsCEStyle.contestCandidate 1 ⟨0, by decide⟩ <
      acrossContestsCEStyle.contestCandidate 1 ⟨1, by decide⟩ :=
    (acrossContestsCEStyle.contestCandidate_lt_iff 1).mpr (by decide)
  have hlt12 : acrossContestsCEStyle.contestCandidate 1 ⟨1, by decide⟩ <
      acrossContestsCEStyle.contestCandidate 1 ⟨2, by decide⟩ :=
    (acrossContestsCEStyle.contestCandidate_lt_iff 1).mpr (by decide)
  change acrossContestsCEStyle.contestCandidate 1 ⟨0, by decide⟩ ∈ ({3, 4, 5} : Finset (Fin 6))
    at hm0
  change acrossContestsCEStyle.contestCandidate 1 ⟨1, by decide⟩ ∈ ({3, 4, 5} : Finset (Fin 6))
    at hm1
  change acrossContestsCEStyle.contestCandidate 1 ⟨2, by decide⟩ ∈ ({3, 4, 5} : Finset (Fin 6))
    at hm2
  generalize acrossContestsCEStyle.contestCandidate 1 ⟨0, by decide⟩ = x at hm0 hlt01 ⊢
  generalize acrossContestsCEStyle.contestCandidate 1 ⟨1, by decide⟩ = y at hm1 hlt01 hlt12
  generalize acrossContestsCEStyle.contestCandidate 1 ⟨2, by decide⟩ = z at hm2 hlt12 ⊢
  revert x y z hm0 hm1 hm2 hlt01 hlt12; decide

/-- `acrossContestsCEDeck` satisfies reverse-index lexicographic order `0 ≺_β 1` (`2 < 4` at
highest rank `k' = 2`). -/
theorem contestLexLT_acrossContestsCEDeck :
    acrossContestsCEStyle.ContestLexLT acrossContestsCEDeck 0 1 := by
  rw [BallotStyle.contestLexLT_iff]
  refine ⟨by decide, rfl, ⟨2, by decide⟩, ?_, ?_⟩
  · intro k' hk'
    have hk'lt : k'.val < 3 := k'.isLt
    rw [Fin.lt_def] at hk'; dsimp only at hk'; omega
  · change voteCount acrossContestsCEDeck
        (acrossContestsCEStyle.contestCandidate 0 ⟨2, by decide⟩) <
      voteCount acrossContestsCEDeck (acrossContestsCEStyle.contestCandidate 1 ⟨2, by decide⟩)
    rw [contestCandidate_zero_acrossContestsCEStyle.2,
      contestCandidate_one_acrossContestsCEStyle.2, voteCount_eq_card_filter,
      voteCount_eq_card_filter]
    decide

/-- Despite `acrossContestsCEDeck` being `(RO-Σ)`-feasible and satisfying `0 ≺_β 1`, no binary
variables `lam` satisfy `SatisfiesAcrossContestsMIP` with big-`M = B = 5` in `(12b)` because rank
`k = 0` has `voteCount 0 = 5 = B` and `voteCount 3 = 0`. -/
theorem not_exists_satisfiesAcrossContestsMIP_acrossContestsCEDeck :
    ¬ ∃ lam, acrossContestsCEStyle.SatisfiesAcrossContestsMIP
      (binaryOfDeck acrossContestsCEDeck) lam := by
  rintro ⟨lam, hmip⟩
  have hp : ((0 : Fin 2), (1 : Fin 2)) ∈ acrossContestsCEStyle.sequentialEquivPairs := by
    rw [BallotStyle.mem_sequentialEquivPairs_iff]
    refine ⟨by decide, contestEquiv_acrossContestsCEStyle, ?_⟩
    rintro ⟨c_bar, hlt1, hlt2, _⟩
    fin_cases c_bar <;> simp at hlt1 hlt2
  rcases (acrossContestsCEStyle.satisfiesAcrossContestsMIP_iff _ lam).mp hmip with
    ⟨h01, _, hstep, hfirst⟩
  have hk : 0 + 1 < (acrossContestsCEStyle.candidates (0, 1).1).card := by decide
  have h1 : lam (0, 1) hp ⟨0, Nat.lt_of_succ_lt hk⟩ = 1 := hfirst (0, 1) hp
  have hk01 := h01 (0, 1) hp ⟨0 + 1, hk⟩
  have hs := hstep (0, 1) hp 0 hk
  dsimp only at hs
  rw [sum_binary_ballots_eq_voteCount (binaryOfDeck_eq_zero_or_one _),
    sum_binary_ballots_eq_voteCount (binaryOfDeck_eq_zero_or_one _),
    deckOfBinary_binaryOfDeck] at hs
  have hc0 : acrossContestsCEStyle.contestCandidate 0 ⟨0, Nat.lt_of_succ_lt hk⟩ = 0 :=
    contestCandidate_zero_acrossContestsCEStyle.1
  have hc1 : acrossContestsCEStyle.contestCandidate 1
      ((⟨0, Nat.lt_of_succ_lt hk⟩ : Fin (acrossContestsCEStyle.candidates 0).card).cast
        (acrossContestsCEStyle.card_candidates_eq_of_mem_sequentialEquivPairs hp)) = 3 :=
    contestCandidate_one_acrossContestsCEStyle.1
  rw [h1, hc0, hc1] at hs
  have hv0 : voteCount acrossContestsCEDeck 0 = 5 := by
    rw [voteCount_eq_card_filter]; decide
  have hv3 : voteCount acrossContestsCEDeck 3 = 0 := by
    rw [voteCount_eq_card_filter]; decide
  rw [hv0, hv3] at hs
  push_cast at hs
  rcases hk01 with hzero | hone
  · rw [hzero] at hs; linarith
  · rw [hone] at hs; linarith

/-- Replacing big-`M = B` with `B + 1` (`SatisfiesAcrossContestsMIPRepaired`) restores feasibility
on `acrossContestsCEDeck`. -/
theorem exists_satisfiesAcrossContestsMIPRepaired_acrossContestsCEDeck :
    ∃ lam, acrossContestsCEStyle.SatisfiesAcrossContestsMIPRepaired
      (binaryOfDeck acrossContestsCEDeck) lam := by
  rw [acrossContestsCEStyle.exists_satisfiesAcrossContestsMIPRepaired_iff
    (binaryOfDeck_eq_zero_or_one _), deckOfBinary_binaryOfDeck]
  intro c c' hlt _
  fin_cases c <;> fin_cases c'
  · exact absurd hlt (lt_irrefl _)
  · exact contestLexLT_acrossContestsCEDeck
  · exact absurd hlt (by decide)
  · exact absurd hlt (lt_irrefl _)

end AcrossContestsMIPCounterexample

end Papers.arxiv_2308_02306
