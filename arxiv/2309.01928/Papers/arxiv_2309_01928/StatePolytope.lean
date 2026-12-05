module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laszlo E. Szabo, Marton Gomori, Zalan
   Gyenis, "Questionable and Unquestionable in Quantum Mechanics", arXiv:2309.01928 (v1),
   https://arxiv.org/abs/2309.01928v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_01928.HPolytope
public import Papers.arxiv_2309_01928.OperationalSchema
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.Linarith

/-!
# Binary Vertices and Extreme-Point Characterization of $\nu^*(M, S)$ (`arXiv:2309.01928v1`)

This module formalizes properties (a)–(e) of $\{0, 1\}$-valued vertices of $\varphi(M, S)$ and the
bidirectional extreme-point characterization from Section 3.1 of László E. Szabó, Márton Gömöri, and
Zalán Gyenis, *Questionable and Unquestionable in Quantum Mechanics* (`arXiv:2309.01928v1`):

1. **Properties (a)–(e) of binary vertices**: `binaryVertex_single_existsUnique`,
   `binaryVertex_conj_existsUnique`, `binaryVertex_inr_eq_one_iff`, `binaryVertex_inr_eq_prod`,
   `binaryVertex_inr_le_prod_subconj`.
2. **Bijection with deterministic choice functions**: `binaryVertexOfChoice_mem_binaryVertices`,
   `binaryVertexOfChoice_injective`, `binaryVertices_eq_range_binaryVertexOfChoice`,
   `binaryVertices_nonempty`, `phiPolytope_nonempty`.
3. **Sharp bidirectional extreme-point characterizations**:
   `extremePoints_vertexHullPolytope_eq_binaryVertices` (for $\nu^*(M, S)$ in general) and
   `phiPolytope_eq_vertexHullPolytope_of_possibleMeas_empty`,
   `extremePoints_phiPolytope_eq_binaryVertices_of_possibleMeas_empty` (for $\varphi(M, S)$ when
   $\mathfrak{P} = \emptyset$).
4. **Possible-state inclusions**: `mem_isPossibleState_of_mem_vertexHullPolytope`,
   `vertexHullPolytope_subset_isPossibleState`, `isPossibleState_subset_phiPolytope`, and
   `isPossibleState_eq_phiPolytope_of_possibleMeas_empty`.

## Formalization Notes

See `CoinModels.lean` and `README.md#formalization-notes` for the explicit counterexample showing
that when
$\mathfrak{P} \ne \emptyset$, $\varphi(M, S)$ admits non-binary extreme points beyond $\nu^*(M, S)$.
-/

@[expose] public section

namespace Papers.arxiv_2309_01928

namespace OperationalSetup

private lemma existsUnique_mem_of_binary_sum_eq_one {α : Type*} {s : Finset α}
    {g : α → ℝ} (hbin : ∀ a ∈ s, g a = 0 ∨ g a = 1) (hsum : ∑ a ∈ s, g a = 1) :
    ∃ a ∈ s, g a = 1 ∧ ∀ b ∈ s, g b = 1 → b = a := by
  classical
  have hex : ∃ a ∈ s, g a = 1 := by
    by_contra hnone
    push Not at hnone
    have hzero : ∑ a ∈ s, g a = 0 :=
      Finset.sum_eq_zero (fun a ha ↦ (hbin a ha).resolve_right (hnone a ha))
    linarith
  rcases hex with ⟨a, ha_s, ha1⟩
  refine ⟨a, ha_s, ha1, fun b hb_s hb1 ↦ ?_⟩
  by_contra hba
  have hnonneg : ∀ x ∈ s, 0 ≤ g x := fun x hx ↦ by rcases hbin x hx with h0 | h1 <;> linarith
  have hsub : ({a, b} : Finset α) ⊆ s := fun x hx ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x hx _ ↦ hnonneg x hx)
  rw [Finset.sum_pair (Ne.symm hba), ha1, hb1, hsum] at hle
  linarith

/-- **Property (d)** of binary vertices in $\varphi(M, S)$ (Section 3.1, line 1085): for every
$w \in \mathrm{binaryVertices}(S)$ and every measurement $r$, there exists a unique outcome
$i_*^r$ such that $w_{i_*^r}^r = 1$. -/
theorem binaryVertex_single_existsUnique {S : OperationalSetup} {w : S.StateVec}
    (hw : w ∈ S.binaryVertices) (r : Fin S.numMeas) :
    ∃! i : Fin (S.numOutcomes r), w (Sum.inl ⟨r, i⟩) = 1 := by
  obtain ⟨hw_phi, hbin⟩ := mem_binaryVertices_iff.1 hw
  rw [mem_phiPolytope_iff] at hw_phi
  rw [IsBinaryVec_def] at hbin
  obtain ⟨i, _, hi1, huniq⟩ := existsUnique_mem_of_binary_sum_eq_one (s := Finset.univ)
    (g := fun i : Fin (S.numOutcomes r) ↦ w (Sum.inl ⟨r, i⟩))
    (fun i _ ↦ hbin (Sum.inl ⟨r, i⟩)) (hw_phi.2.1 r)
  exact ⟨i, hi1, fun j hj ↦ huniq j (Finset.mem_univ j) hj⟩

/-- **Property (e)** of binary vertices in $\varphi(M, S)$ (Section 3.1, line 1087): for every
$w \in \mathrm{binaryVertices}(S)$ and every possible measurement conjunction $P \in \mathfrak{P}$,
there exists a unique outcome conjunction $s$ in the fiber over $P$ such that $w_s = 1$. -/
theorem binaryVertex_conj_existsUnique {S : OperationalSetup} {w : S.StateVec}
    (hw : w ∈ S.binaryVertices) {P : Finset (Fin S.numMeas)} (hP : P ∈ S.possibleMeas) :
    ∃! s : {s : S.possibleOutcomeConj // s.1 ∈ S.fiberOutcomeConj P}, w (Sum.inr s.1) = 1 := by
  obtain ⟨hw_phi, hbin⟩ := mem_binaryVertices_iff.1 hw
  rw [mem_phiPolytope_iff] at hw_phi
  rw [IsBinaryVec_def] at hbin
  let fib : Finset S.possibleOutcomeConj :=
    Finset.univ.filter (fun s : S.possibleOutcomeConj ↦ s.1 ∈ S.fiberOutcomeConj P)
  obtain ⟨s, hs_fib, hs1, huniq⟩ := existsUnique_mem_of_binary_sum_eq_one (s := fib)
    (g := fun s : S.possibleOutcomeConj ↦ w (Sum.inr s))
    (fun s _ ↦ hbin (Sum.inr s)) (hw_phi.2.2.1 P hP)
  refine ⟨⟨s, (Finset.mem_filter.1 hs_fib).2⟩, hs1, ?_⟩
  rintro ⟨t, ht_mem⟩ ht1
  exact Subtype.ext (huniq t (Finset.mem_filter.2 ⟨Finset.mem_univ t, ht_mem⟩) ht1)

/-- For every binary vertex $w \in \mathrm{binaryVertices}(S)$ and every $s \in S$, $w_s = 1$ if
and only if $w_x = 1$ for all constituent outcomes $x \in s$. -/
theorem binaryVertex_inr_eq_one_iff {S : OperationalSetup} {w : S.StateVec}
    (hw : w ∈ S.binaryVertices) (s : S.possibleOutcomeConj) :
    w (Sum.inr s) = 1 ↔ ∀ x ∈ s.1, w (Sum.inl x) = 1 := by
  obtain ⟨hw_phi, _⟩ := mem_binaryVertices_iff.1 hw
  have hw_l := mem_lPolytope_iff.1 (mem_phiPolytope_iff.1 hw_phi).1
  constructor
  · intro hs1 x hx
    linarith [hw_l.2.2.le_single s hx, (hw_l.1 x).2]
  · intro hall
    have hnot_conf : s.1 ∉ S.conflictConj := by
      intro hconf
      rcases (mem_conflictConj.1 hconf).2 with ⟨⟨r₁, i₁⟩, hx, ⟨r₂, i₂⟩, hy, hne, hr⟩
      dsimp only at hr
      subst hr
      have hi_ne : i₁ ≠ i₂ := fun h ↦ hne (by rw [h])
      obtain ⟨_, _, huniq⟩ := S.binaryVertex_single_existsUnique hw r₁
      exact hi_ne ((huniq i₁ (hall ⟨r₁, i₁⟩ hx)).trans (huniq i₂ (hall ⟨r₁, i₂⟩ hy)).symm)
    have hinj : Set.InjOn Sigma.fst (s.1 : Set S.OutcomeIdx) := fun x hx y hy hxy ↦
      by_contra fun hne ↦ hnot_conf (mem_conflictConj.2 ⟨s.2, x, hx, y, hy, hne, hxy⟩)
    let P := S.conjMeasOf s.1
    have hP_card : P.card = s.1.card := by
      dsimp only [P]; rw [conjMeasOf_def]; exact Finset.card_image_of_injOn hinj
    have hs_mem := mem_possibleOutcomeConj.1 s.2
    have hP : P ∈ S.possibleMeas := mem_possibleMeas.2 ⟨by omega, hs_mem.2⟩
    obtain ⟨⟨t, ht_fib⟩, ht1, _⟩ := S.binaryVertex_conj_existsUnique hw hP
    have ht_all : ∀ y ∈ t.1, w (Sum.inl y) = 1 := fun y hy ↦ by
      linarith [hw_l.2.2.le_single t hy, (hw_l.1 y).2]
    have ht_meas : S.conjMeasOf t.1 = P := (mem_fiberOutcomeConj.1 ht_fib).2.2
    have hsub_st : s.1 ⊆ t.1 := by
      intro ⟨r, i⟩ hx
      have hr : r ∈ S.conjMeasOf t.1 := by
        rw [ht_meas]; exact mem_conjMeasOf.2 ⟨⟨r, i⟩, hx, rfl⟩
      rcases mem_conjMeasOf.1 hr with ⟨⟨r', j⟩, hy, hr'⟩
      dsimp only at hr'
      subst hr'
      obtain ⟨_, _, huniq⟩ := S.binaryVertex_single_existsUnique hw r'
      have hij : i = j := (huniq i (hall ⟨r', i⟩ hx)).trans (huniq j (ht_all ⟨r', j⟩ hy)).symm
      simpa [hij] using hy
    have ht_not_conf : t.1 ∉ S.conflictConj := (mem_fiberOutcomeConj.1 ht_fib).2.1
    have ht_inj : Set.InjOn Sigma.fst (t.1 : Set S.OutcomeIdx) := fun x hx y hy hxy ↦
      by_contra fun hne ↦ ht_not_conf (mem_conflictConj.2 ⟨t.2, x, hx, y, hy, hne, hxy⟩)
    have ht_card : t.1.card = s.1.card := by
      have h1 : (S.conjMeasOf t.1).card = t.1.card := by
        rw [conjMeasOf_def]; exact Finset.card_image_of_injOn ht_inj
      rw [ht_meas, hP_card] at h1
      exact h1.symm
    have hst : s = t := Subtype.ext (Finset.eq_of_subset_of_card_le hsub_st (by omega))
    simpa [hst] using ht1

/-- Factorization of conjunction coordinates on `binaryVertices`: for every
$w \in \mathrm{binaryVertices}(S)$ and every $s \in S$, $w_s = \prod_{x \in s} w_x$. -/
theorem binaryVertex_inr_eq_prod {S : OperationalSetup} {w : S.StateVec}
    (hw : w ∈ S.binaryVertices) (s : S.possibleOutcomeConj) :
    w (Sum.inr s) = ∏ x ∈ s.1, w (Sum.inl x) := by
  have hbin := (IsBinaryVec_def w).1 (mem_binaryVertices_iff.1 hw).2
  rcases hbin (Sum.inr s) with hs0 | hs1
  · rw [hs0]
    have hnot : ¬ ∀ x ∈ s.1, w (Sum.inl x) = 1 := by
      rw [← S.binaryVertex_inr_eq_one_iff hw s, hs0]; norm_num
    push Not at hnot
    rcases hnot with ⟨x, hx, hx_ne⟩
    exact (Finset.prod_eq_zero hx ((hbin (Sum.inl x)).resolve_right hx_ne)).symm
  · rw [hs1]
    exact (Finset.prod_eq_one (fun x hx ↦ (S.binaryVertex_inr_eq_one_iff hw s).1 hs1 x hx)).symm

/-- **Property (b)** of binary vertices in $\varphi(M, S)$ (Section 3.1, line 1082): for every
$w \in \mathrm{binaryVertices}(S)$ and every $s \in S$, $w_s$ is bounded above by the product of
$w_{s'}$ over any family of sub-conjunctions $s' \subseteq s$. -/
theorem binaryVertex_inr_le_prod_subconj {S : OperationalSetup} {w : S.StateVec}
    (hw : w ∈ S.binaryVertices) (s : S.possibleOutcomeConj)
    (F : Finset S.possibleOutcomeConj) (hF : ∀ s' ∈ F, s'.1 ⊆ s.1) :
    w (Sum.inr s) ≤ ∏ s' ∈ F, w (Sum.inr s') := by
  obtain ⟨hw_phi, hbin⟩ := mem_binaryVertices_iff.1 hw
  have hw_l := mem_lPolytope_iff.1 (mem_phiPolytope_iff.1 hw_phi).1
  rw [IsBinaryVec_def] at hbin
  rcases hbin (Sum.inr s) with hs0 | hs1
  · rw [hs0]
    exact Finset.prod_nonneg (fun s' _ ↦ hw_l.2.1 s')
  · rw [hs1]
    have hall := (S.binaryVertex_inr_eq_one_iff hw s).1 hs1
    have hprod1 : ∏ s' ∈ F, w (Sum.inr s') = 1 := Finset.prod_eq_one (fun s' hs' ↦
      (S.binaryVertex_inr_eq_one_iff hw s').2 (fun x hx ↦ hall x (hF s' hs' hx)))
    linarith

/-- Every `binaryVertexOfChoice` is a $\{0, 1\}$-valued vector. -/
theorem isBinaryVec_binaryVertexOfChoice (S : OperationalSetup) (choice : S.ChoiceIdx) :
    S.IsBinaryVec (S.binaryVertexOfChoice choice) := by
  rw [IsBinaryVec_def]
  rintro (⟨r, i⟩ | s)
  · rw [binaryVertexOfChoice_inl]; split_ifs <;> simp
  · rw [binaryVertexOfChoice_inr]; split_ifs <;> simp

/-- Every `binaryVertexOfChoice` belongs to `S.binaryVertices`. -/
theorem binaryVertexOfChoice_mem_binaryVertices (S : OperationalSetup) (choice : S.ChoiceIdx) :
    S.binaryVertexOfChoice choice ∈ S.binaryVertices := by
  rw [mem_binaryVertices_iff, mem_phiPolytope_iff, mem_lPolytope_iff, SubconjMono_def]
  refine ⟨⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩, S.isBinaryVec_binaryVertexOfChoice choice⟩
  · rintro ⟨r, i⟩; rw [binaryVertexOfChoice_inl]; split_ifs <;> constructor <;> norm_num
  · intro s; rw [binaryVertexOfChoice_inr]; split_ifs <;> norm_num
  · intro s ⟨r, i⟩ hx _
    rw [binaryVertexOfChoice_inr, binaryVertexOfChoice_inl]
    split_ifs with h1 h2
    · exact le_rfl
    · exact False.elim (h2 (h1 ⟨r, i⟩ hx))
    · norm_num
    · norm_num
  · intro s s' hsub _
    rw [binaryVertexOfChoice_inr, binaryVertexOfChoice_inr]
    split_ifs with h1 h2
    · exact le_rfl
    · exact False.elim (h2 (fun x hx ↦ h1 x (hsub hx)))
    · norm_num
    · norm_num
  · intro r; simp
  · intro P hP
    let f : Fin S.numMeas → S.OutcomeIdx := fun r ↦ ⟨r, choice r⟩
    have hf_inj : Function.Injective f := fun _ _ h ↦ congr_arg Sigma.fst h
    let s₀ : Finset S.OutcomeIdx := P.image f
    have hs₀_card : s₀.card = P.card := Finset.card_image_of_injective P hf_inj
    have hs₀_meas : S.conjMeasOf s₀ = P := by ext r; simp [s₀, f]
    have hs₀_poss : s₀ ∈ S.possibleOutcomeConj := by
      rw [mem_possibleOutcomeConj, hs₀_card, hs₀_meas]; exact mem_possibleMeas.1 hP
    have hs₀_not_conf : s₀ ∉ S.conflictConj := by
      rw [mem_conflictConj]
      rintro ⟨_, x, hx, y, hy, hne, hfst⟩
      rcases Finset.mem_image.1 hx with ⟨r₁, _, rfl⟩
      rcases Finset.mem_image.1 hy with ⟨r₂, _, rfl⟩
      dsimp only [f] at hfst
      exact hne (by rw [hfst])
    have hs₀_fib : s₀ ∈ S.fiberOutcomeConj P :=
      mem_fiberOutcomeConj.2 ⟨hs₀_poss, hs₀_not_conf, hs₀_meas⟩
    let sChoice : S.possibleOutcomeConj := ⟨s₀, hs₀_poss⟩
    have hiff : ∀ s : S.possibleOutcomeConj, s.1 ∈ S.fiberOutcomeConj P →
        ((∀ x ∈ s.1, x.2 = choice x.1) ↔ s = sChoice) := by
      intro s hs
      have hs_meas : S.conjMeasOf s.1 = P := (mem_fiberOutcomeConj.1 hs).2.2
      constructor
      · intro hall
        apply Subtype.ext
        apply Finset.Subset.antisymm
        · intro ⟨r, i⟩ hx
          have hr : r ∈ P := by rw [← hs_meas]; exact mem_conjMeasOf.2 ⟨⟨r, i⟩, hx, rfl⟩
          have hi : i = choice r := hall ⟨r, i⟩ hx
          subst hi
          exact Finset.mem_image_of_mem f hr
        · intro x hx
          rcases Finset.mem_image.1 hx with ⟨r, hr, rfl⟩
          rw [← hs_meas, mem_conjMeasOf] at hr
          rcases hr with ⟨⟨r', i⟩, hx_s, hr'⟩
          dsimp only at hr'
          subst hr'
          have hi : i = choice r' := hall ⟨r', i⟩ hx_s
          subst hi
          exact hx_s
      · rintro rfl x hx
        rcases Finset.mem_image.1 hx with ⟨r, _, rfl⟩
        rfl
    have hsum_eq : (∑ s : S.possibleOutcomeConj with s.1 ∈ S.fiberOutcomeConj P,
          S.binaryVertexOfChoice choice (Sum.inr s)) =
        ∑ s : S.possibleOutcomeConj with s.1 ∈ S.fiberOutcomeConj P,
          if s = sChoice then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl (fun s hs ↦ ?_)
      have hs_fib : s.1 ∈ S.fiberOutcomeConj P := (Finset.mem_filter.1 hs).2
      rw [binaryVertexOfChoice_inr]
      rw [if_congr (hiff s hs_fib) rfl rfl]
    rw [hsum_eq, Finset.sum_ite_eq']
    simp [sChoice, hs₀_fib]
  · intro s hs
    rw [binaryVertexOfChoice_inr]
    have hnot : ¬ ∀ x ∈ s.1, x.2 = choice x.1 := by
      intro hall
      rcases (mem_conflictConj.1 hs).2 with ⟨⟨r₁, i₁⟩, hx, ⟨r₂, i₂⟩, hy, hne, hr⟩
      dsimp only at hr
      subst hr
      have h1 : i₁ = choice r₁ := hall ⟨r₁, i₁⟩ hx
      have h2 : i₂ = choice r₁ := hall ⟨r₁, i₂⟩ hy
      exact hne (by rw [h1, h2])
    simp [hnot]

/-- The map `binaryVertexOfChoice` is injective. -/
theorem binaryVertexOfChoice_injective (S : OperationalSetup) :
    Function.Injective S.binaryVertexOfChoice := by
  intro c₁ c₂ h
  funext r
  have hr := congr_fun h (Sum.inl ⟨r, c₁ r⟩)
  simp only [binaryVertexOfChoice_inl, ↓reduceIte] at hr
  by_contra hne
  simp [hne] at hr

/-- The set `S.binaryVertices` of $\{0, 1\}$-valued vectors in $\varphi(M, S)$ coincides with the
range of `S.binaryVertexOfChoice`. -/
theorem binaryVertices_eq_range_binaryVertexOfChoice (S : OperationalSetup) :
    S.binaryVertices = Set.range S.binaryVertexOfChoice := by
  ext w
  constructor
  · intro hw
    have hbin := (IsBinaryVec_def w).1 (mem_binaryVertices_iff.1 hw).2
    let choice : S.ChoiceIdx := fun r ↦ Classical.choose (S.binaryVertex_single_existsUnique hw r)
    have hchoice : ∀ r : Fin S.numMeas,
        w (Sum.inl ⟨r, choice r⟩) = 1 ∧
        ∀ i : Fin (S.numOutcomes r), w (Sum.inl ⟨r, i⟩) = 1 → i = choice r :=
      fun r ↦ Classical.choose_spec (S.binaryVertex_single_existsUnique hw r)
    have hinl : ∀ (r : Fin S.numMeas) (i : Fin (S.numOutcomes r)),
        w (Sum.inl ⟨r, i⟩) = 1 ↔ i = choice r :=
      fun r i ↦ ⟨(hchoice r).2 i, fun h ↦ h ▸ (hchoice r).1⟩
    refine ⟨choice, ?_⟩
    ext (⟨r, i⟩ | s)
    · rw [binaryVertexOfChoice_inl]
      split_ifs with hi
      · exact ((hinl r i).2 hi).symm
      · exact ((hbin (Sum.inl ⟨r, i⟩)).resolve_right fun h1 ↦ hi ((hinl r i).1 h1)).symm
    · rw [binaryVertexOfChoice_inr]
      split_ifs with hall
      · exact ((S.binaryVertex_inr_eq_one_iff hw s).2
          (fun ⟨r, i⟩ hx ↦ (hinl r i).2 (hall ⟨r, i⟩ hx))).symm
      · have hne : w (Sum.inr s) ≠ 1 := fun hs1 ↦ hall (fun ⟨r, i⟩ hx ↦
          (hinl r i).1 ((S.binaryVertex_inr_eq_one_iff hw s).1 hs1 ⟨r, i⟩ hx))
        exact ((hbin (Sum.inr s)).resolve_right hne).symm
  · rintro ⟨choice, rfl⟩
    exact S.binaryVertexOfChoice_mem_binaryVertices choice

/-- Every operational setup admits at least one binary vertex in $\varphi(M, S)$. -/
theorem binaryVertices_nonempty (S : OperationalSetup) : S.binaryVertices.Nonempty :=
  ⟨S.binaryVertexOfChoice (fun r ↦ ⟨0, S.numOutcomes_pos r⟩),
    S.binaryVertexOfChoice_mem_binaryVertices _⟩

/-- The state polytope $\varphi(M, S)$ is nonempty for every operational setup $S$. -/
theorem phiPolytope_nonempty (S : OperationalSetup) : S.phiPolytope.Nonempty := by
  obtain ⟨w, hw⟩ := S.binaryVertices_nonempty
  exact ⟨w, (mem_binaryVertices_iff.1 hw).1⟩

/-- The convex hull $\nu^*(M, S)$ (`vertexHullPolytope`) is contained in $\varphi(M, S)$. -/
theorem vertexHullPolytope_subset_phiPolytope (S : OperationalSetup) :
    S.vertexHullPolytope ⊆ S.phiPolytope := by
  rw [vertexHullPolytope_def]
  exact convexHull_min (fun _ hw ↦ (mem_binaryVertices_iff.1 hw).1) S.convex_phiPolytope

/-- Bidirectional vertex characterization for
$\nu^*(M, S) = \mathrm{conv}(\mathrm{binaryVertices})$: the extreme points of
`S.vertexHullPolytope` are precisely `S.binaryVertices`. -/
theorem extremePoints_vertexHullPolytope_eq_binaryVertices (S : OperationalSetup) :
    S.vertexHullPolytope.extremePoints ℝ = S.binaryVertices := by
  apply Set.Subset.antisymm
  · intro w hw
    rw [vertexHullPolytope_def] at hw
    exact extremePoints_convexHull_subset hw
  · intro w hw
    have hw_hull : w ∈ S.vertexHullPolytope := by
      rw [vertexHullPolytope_def]; exact subset_convexHull ℝ S.binaryVertices hw
    exact mem_extremePoints_of_subset S.vertexHullPolytope_subset_phiPolytope hw_hull
      (S.mem_extremePoints_phiPolytope_of_mem_binaryVertices hw)

/-- When $\mathfrak{P} = \emptyset$, every possible outcome conjunction $s \in S$ belongs to the
conflicting conjunction set $S_0$ (`conflictConj`). -/
lemma mem_conflictConj_of_possibleMeas_empty {S : OperationalSetup} (hP : S.possibleMeas = ∅)
    (s : S.possibleOutcomeConj) : s.1 ∈ S.conflictConj := by
  by_contra hnot_conf
  have hinj : Set.InjOn Sigma.fst (s.1 : Set S.OutcomeIdx) := fun x hx y hy hxy ↦
    by_contra fun hne ↦ hnot_conf (mem_conflictConj.2 ⟨s.2, x, hx, y, hy, hne, hxy⟩)
  have hcard : (S.conjMeasOf s.1).card = s.1.card := by
    rw [conjMeasOf_def]; exact Finset.card_image_of_injOn hinj
  have hs := mem_possibleOutcomeConj.1 s.2
  have hmem : S.conjMeasOf s.1 ∈ S.possibleMeas := mem_possibleMeas.2 ⟨by omega, hs.2⟩
  rw [hP] at hmem
  exact Finset.notMem_empty _ hmem

/-- When $\mathfrak{P} = \emptyset$, the state polytope $\varphi(M, S)$ coincides with the convex
hull $\nu^*(M, S)$ of `S.binaryVertices`. -/
theorem phiPolytope_eq_vertexHullPolytope_of_possibleMeas_empty (S : OperationalSetup)
    (hP : S.possibleMeas = ∅) :
    S.phiPolytope = S.vertexHullPolytope := by
  apply Set.Subset.antisymm _ S.vertexHullPolytope_subset_phiPolytope
  intro f hf
  have hf_phi := mem_phiPolytope_iff.1 hf
  have hf_l := mem_lPolytope_iff.1 hf_phi.1
  rw [vertexHullPolytope_def]
  let weight : S.ChoiceIdx → ℝ := fun c ↦ ∏ r : Fin S.numMeas, f (Sum.inl ⟨r, c r⟩)
  refine mem_convexHull_of_exists_fintype weight S.binaryVertexOfChoice
    (fun c ↦ Finset.prod_nonneg (fun r _ ↦ (hf_l.1 ⟨r, c r⟩).1)) ?_
    (fun c ↦ S.binaryVertexOfChoice_mem_binaryVertices c) ?_
  · rw [← Fintype.prod_sum (fun r i ↦ f (Sum.inl ⟨r, i⟩))]
    exact Finset.prod_eq_one (fun r _ ↦ hf_phi.2.1 r)
  · ext (⟨r₀, i₀⟩ | s)
    · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, binaryVertexOfChoice_inl]
      let g : (r : Fin S.numMeas) → Fin (S.numOutcomes r) → ℝ :=
        fun r i ↦ f (Sum.inl ⟨r, i⟩) * (if h : r = r₀ then (if i = h ▸ i₀ then 1 else 0) else 1)
      have hterm : ∀ c : S.ChoiceIdx,
          weight c * (if i₀ = c r₀ then (1 : ℝ) else 0) = ∏ r : Fin S.numMeas, g r (c r) := by
        intro c
        dsimp only [weight, g]
        rw [Finset.prod_mul_distrib]
        congr 1
        symm
        rw [Finset.prod_eq_single r₀]
        · simp [eq_comm]
        · intro r _ hr
          split_ifs with h
          · exact False.elim (hr h)
          · exact False.elim (hr h)
          · rfl
        · intro hr₀; exact False.elim (hr₀ (Finset.mem_univ r₀))
      simp_rw [hterm]
      rw [← Fintype.prod_sum g, Finset.prod_eq_single r₀]
      · simp [g]
      · intro r _ hr
        have hsum_r : (∑ i : Fin (S.numOutcomes r), g r i) =
            ∑ i : Fin (S.numOutcomes r), f (Sum.inl ⟨r, i⟩) :=
          Finset.sum_congr rfl (fun i _ ↦ by
            dsimp only [g]
            split_ifs with h
            · exact False.elim (hr h)
            · exact False.elim (hr h)
            · exact mul_one _)
        rw [hsum_r, hf_phi.2.1 r]
      · intro hr₀; exact False.elim (hr₀ (Finset.mem_univ r₀))
    · have hs_conf : s.1 ∈ S.conflictConj := S.mem_conflictConj_of_possibleMeas_empty hP s
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hf_phi.2.2.2 s hs_conf]
      refine Finset.sum_eq_zero (fun c _ ↦ ?_)
      have hc_vert := mem_binaryVertices_iff.1 (S.binaryVertexOfChoice_mem_binaryVertices c)
      have hc_phi := mem_phiPolytope_iff.1 hc_vert.1
      rw [hc_phi.2.2.2 s hs_conf, mul_zero]

/-- Bidirectional **Lemma 4** when $\mathfrak{P} = \emptyset$: the extreme points of
$\varphi(M, S)$ are precisely `S.binaryVertices`. -/
theorem extremePoints_phiPolytope_eq_binaryVertices_of_possibleMeas_empty (S : OperationalSetup)
    (hP : S.possibleMeas = ∅) :
    S.phiPolytope.extremePoints ℝ = S.binaryVertices := by
  rw [S.phiPolytope_eq_vertexHullPolytope_of_possibleMeas_empty hP,
    S.extremePoints_vertexHullPolytope_eq_binaryVertices]

/-- Every vector in $\nu^*(M, S) = \mathrm{conv}(\mathrm{binaryVertices}(S))$ is a theoretically
possible state of $S$. -/
theorem mem_isPossibleState_of_mem_vertexHullPolytope {S : OperationalSetup}
    {Z : S.StateVec} (hZ : Z ∈ S.vertexHullPolytope) :
    S.IsPossibleState Z := by
  rw [vertexHullPolytope_def, binaryVertices_eq_range_binaryVertexOfChoice] at hZ
  refine convexHull_min ?_ S.convex_isPossibleState hZ
  rintro _ ⟨choice, rfl⟩
  exact S.binaryVertexOfChoice_mem_isPossibleState choice

/-- The binary-vertex hull $\nu^*(M, S)$ is contained in the set of theoretically possible states
of $S$. -/
theorem vertexHullPolytope_subset_isPossibleState (S : OperationalSetup) :
    S.vertexHullPolytope ⊆ { Z : S.StateVec | S.IsPossibleState Z } :=
  fun _ hZ ↦ S.mem_isPossibleState_of_mem_vertexHullPolytope hZ

/-- Every theoretically possible state of $S$ lies in $\varphi(M, S)$. -/
theorem isPossibleState_subset_phiPolytope (S : OperationalSetup) :
    { Z : S.StateVec | S.IsPossibleState Z } ⊆ S.phiPolytope :=
  fun _ hZ ↦ S.mem_phiPolytope_of_isPossibleState hZ

/-- When $\mathfrak{P} = \emptyset$, the set of theoretically possible states of $S$ coincides
with $\varphi(M, S)$. -/
theorem isPossibleState_eq_phiPolytope_of_possibleMeas_empty (S : OperationalSetup)
    (hP : S.possibleMeas = ∅) :
    { Z : S.StateVec | S.IsPossibleState Z } = S.phiPolytope := by
  apply Set.Subset.antisymm S.isPossibleState_subset_phiPolytope
  rw [S.phiPolytope_eq_vertexHullPolytope_of_possibleMeas_empty hP]
  exact S.vertexHullPolytope_subset_isPossibleState

end OperationalSetup

end Papers.arxiv_2309_01928
