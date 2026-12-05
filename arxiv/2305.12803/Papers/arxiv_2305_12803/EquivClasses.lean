module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Attila Joó, "Finite matchability under the
   matroidal Hall's condition", arXiv:2305.12803, https://arxiv.org/abs/2305.12803, DOI:
   https://doi.org/10.1016/j.jctb.2024.02.006. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_12803.Prelims

/-!
# Equivalence Classes of Finite Common Independent Sets

This module formalizes Section 3.2 of Attila Joó, "Finite matchability under the matroidal Hall's
condition" (`arXiv:2305.12803`), developing the span preorder `⊴` and span equivalence `~` on
finite common independent sets, the induced quotient poset, switching cycles, reachability
invariance in Edmonds' auxiliary exchange digraph `D(I)`, equivalence-class augmentations `𝒜([I])`,
and the equivalence between `⊴` and iterated class augmentation reachability.

## Main declarations

- `Papers.arxiv_2305_12803.SpanLe`, `Papers.arxiv_2305_12803.SpanEquiv`,
  `Papers.arxiv_2305_12803.FinCommonIndep`, `Papers.arxiv_2305_12803.SpanClass`: the span
  preorder, span equivalence, bundled finite common independent sets, and the quotient partial
  order.
- `Papers.arxiv_2305_12803.IsSwitchingCycle`,
  `Papers.arxiv_2305_12803.IsSwitchingCycle.symmDiff_indep_equiv`,
  `Papers.arxiv_2305_12803.SwitchCycleReachable`,
  `Papers.arxiv_2305_12803.spanEquiv_iff_switchCycleReachable`: switching cycles in `D(I)` and
  their characterization of span equivalence.
- `Papers.arxiv_2305_12803.no_exchangeArc_leaving_symmDiff_of_isSwitchingCycle`,
  `Papers.arxiv_2305_12803.reachability_of_spanEquiv`: invariance of digraph reachability under
  span equivalence.
- `Papers.arxiv_2305_12803.exists_augPath_endpoints_iff_of_spanEquiv`,
  `Papers.arxiv_2305_12803.ClassAugXYStep`, `Papers.arxiv_2305_12803.ClassAugXStep`,
  `Papers.arxiv_2305_12803.ClassIterAugReachable`,
  `Papers.arxiv_2305_12803.exists_iterAugReachable_spanEquiv_of_spanLe`,
  `Papers.arxiv_2305_12803.spanLe_iff_classIterAugReachable`: well-definedness of `xy`- and
  `x`-augmentation on equivalence classes and the iterated augmentation characterization of the
  quotient order.

## Source correspondence

In `Finite_matchability.tex` (`arXiv:2305.12803`, Section 3.2):
- Section 3.2 preorder `⊴`, equivalence `~`, and quotient poset: `SpanLe`, `SpanEquiv`,
  `FinCommonIndep`, `spanSetoid`, `SpanClass`, `instPartialOrderSpanClass`.
- `\label{l: switch cycle}`: `IsSwitchingCycle`, `IsSwitchingCycle.symmDiff_indep_equiv`.
- `\label{l: char equi}`: `SwitchCycleReachable`, `spanEquiv_iff_switchCycleReachable`.
- `\label{lem: reachability in D(I)}`: `no_exchangeArc_leaving_symmDiff_of_isSwitchingCycle`,
  `reachability_of_spanEquiv`, `exchangeReachable_eq_of_spanEquiv`.
- `\label{cor: aug [I]}`: `exists_augPath_endpoints_iff_of_spanEquiv`,
  `spanEquiv_symmDiff_augPath_of_spanEquiv`, `ClassAugXYStep`, `ClassAugXStep`,
  `ClassIterAugReachable`.
- `\label{lem: reach some J'}`: `exists_iterAugReachable_spanEquiv_of_spanLe`.
- `\label{cor: reach by aug}`: `spanLe_iff_classIterAugReachable`.

## Formalization Notes

None.
-/

@[expose] public section

open Set Matroid Function

namespace Papers.arxiv_2305_12803

/-! ### 1. Span Preorder, Equivalence, and Quotient Poset -/

section SpanOrder

variable {α : Type*} {M N : Matroid α} {I J K : Set α}

/-- The span preorder `I ⊴ J` on sets with respect to `(M, N)`: `I ⊆ M.closure J ∩ N.closure J`.
-/
def SpanLe (M N : Matroid α) (I J : Set α) : Prop :=
  I ⊆ M.closure J ∩ N.closure J

/-- Definitional expansion of `SpanLe`. -/
lemma spanLe_def (M N : Matroid α) (I J : Set α) :
    SpanLe M N I J ↔ I ⊆ M.closure J ∩ N.closure J := Iff.rfl

/-- Symmetry of `SpanLe` in the ordered pair `(M, N)`. -/
lemma spanLe_comm (M N : Matroid α) (I J : Set α) : SpanLe M N I J ↔ SpanLe N M I J := by
  simp only [spanLe_def, inter_comm]

/-- Any subset of `M.E ∩ N.E` satisfies `SpanLe M N I I`. -/
lemma spanLe_refl_of_subset (hI : I ⊆ M.E ∩ N.E) : SpanLe M N I I :=
  subset_inter (M.subset_closure I (hI.trans inter_subset_left))
    (N.subset_closure I (hI.trans inter_subset_right))

/-- `SpanLe M N I J` implies `I ⊆ M.E`. -/
lemma SpanLe.subset_ground_left (h : SpanLe M N I J) : I ⊆ M.E :=
  h.trans (inter_subset_left.trans (M.closure_subset_ground J))

/-- `SpanLe M N I J` implies `I ⊆ N.E`. -/
lemma SpanLe.subset_ground_right (h : SpanLe M N I J) : I ⊆ N.E :=
  h.trans (inter_subset_right.trans (N.closure_subset_ground J))

/-- `SpanLe M N I J` implies `M.closure I ⊆ M.closure J`. -/
lemma SpanLe.closure_left_subset (h : SpanLe M N I J) : M.closure I ⊆ M.closure J :=
  closure_subset_closure_of_subset_closure (Subset.trans h inter_subset_left)

/-- `SpanLe M N I J` implies `N.closure I ⊆ N.closure J`. -/
lemma SpanLe.closure_right_subset (h : SpanLe M N I J) : N.closure I ⊆ N.closure J :=
  closure_subset_closure_of_subset_closure (Subset.trans h inter_subset_right)

/-- Transitivity of `SpanLe`. -/
lemma SpanLe.trans (hIJ : SpanLe M N I J) (hJK : SpanLe M N J K) : SpanLe M N I K :=
  subset_inter ((Subset.trans hIJ inter_subset_left).trans hJK.closure_left_subset)
    ((Subset.trans hIJ inter_subset_right).trans hJK.closure_right_subset)

/-- Span equivalence `I ~ J` with respect to `(M, N)`: `SpanLe M N I J ∧ SpanLe M N J I`. -/
def SpanEquiv (M N : Matroid α) (I J : Set α) : Prop := SpanLe M N I J ∧ SpanLe M N J I

/-- Definitional expansion of `SpanEquiv`. -/
lemma spanEquiv_def (M N : Matroid α) (I J : Set α) :
    SpanEquiv M N I J ↔ SpanLe M N I J ∧ SpanLe M N J I := Iff.rfl

/-- Symmetry of `SpanEquiv` in the ordered pair `(M, N)`. -/
lemma spanEquiv_comm (M N : Matroid α) (I J : Set α) : SpanEquiv M N I J ↔ SpanEquiv N M I J := by
  simp only [spanEquiv_def, spanLe_comm]

/-- Any subset of `M.E ∩ N.E` satisfies `SpanEquiv M N I I`. -/
lemma spanEquiv_refl_of_subset (hI : I ⊆ M.E ∩ N.E) : SpanEquiv M N I I :=
  ⟨spanLe_refl_of_subset hI, spanLe_refl_of_subset hI⟩

/-- Symmetry of `SpanEquiv`. -/
lemma SpanEquiv.symm (h : SpanEquiv M N I J) : SpanEquiv M N J I := ⟨h.2, h.1⟩

/-- Transitivity of `SpanEquiv`. -/
lemma SpanEquiv.trans (hIJ : SpanEquiv M N I J) (hJK : SpanEquiv M N J K) : SpanEquiv M N I K :=
  ⟨hIJ.1.trans hJK.1, hJK.2.trans hIJ.2⟩

/-- `SpanEquiv M N I J` implies `M.closure I = M.closure J`. -/
lemma SpanEquiv.closure_left_eq (h : SpanEquiv M N I J) : M.closure I = M.closure J :=
  Subset.antisymm h.1.closure_left_subset h.2.closure_left_subset

/-- `SpanEquiv M N I J` implies `N.closure I = N.closure J`. -/
lemma SpanEquiv.closure_right_eq (h : SpanEquiv M N I J) : N.closure I = N.closure J :=
  Subset.antisymm h.1.closure_right_subset h.2.closure_right_subset

/-- Two `M`-independent sets with `SpanEquiv M N I J` have equal `encard`. -/
lemma SpanEquiv.encard_eq (h : SpanEquiv M N I J) (hIM : M.Indep I) (hJM : M.Indep J) :
    I.encard = J.encard :=
  hIM.isBasis_closure.encard_eq_encard (h.closure_left_eq ▸ hJM.isBasis_closure)

/-- Two finite `M`-independent sets with `SpanEquiv M N I J` have equal `ncard`. -/
lemma SpanEquiv.ncard_eq (h : SpanEquiv M N I J) (hIM : M.Indep I) (hJM : M.Indep J)
    (hIfin : I.Finite) (hJfin : J.Finite) : I.ncard = J.ncard := by
  have henc := h.encard_eq hIM hJM
  rw [← hIfin.cast_ncard_eq, ← hJfin.cast_ncard_eq] at henc; exact Nat.cast_injective henc

/-- The subtype of finite common independent sets of `M` and `N`. -/
@[ext]
structure FinCommonIndep (M N : Matroid α) where
  /-- The underlying set. -/
  val : Set α
  /-- Independence in `M`. -/
  indep_left : M.Indep val
  /-- Independence in `N`. -/
  indep_right : N.Indep val
  /-- Finiteness of the set. -/
  finite : val.Finite

/-- The empty finite common independent set. -/
def FinCommonIndep.empty (M N : Matroid α) : FinCommonIndep M N where
  val := ∅; indep_left := M.empty_indep; indep_right := N.empty_indep; finite := finite_empty

/-- Preorder on `FinCommonIndep M N` induced by `SpanLe`. -/
instance instPreorderFinCommonIndep (M N : Matroid α) : Preorder (FinCommonIndep M N) where
  le I J := SpanLe M N I.val J.val
  le_refl I := spanLe_refl_of_subset
    (subset_inter I.indep_left.subset_ground I.indep_right.subset_ground)
  le_trans _ _ _ h₁ h₂ := h₁.trans h₂

lemma finCommonIndep_le_iff {I J : FinCommonIndep M N} : I ≤ J ↔ SpanLe M N I.val J.val := Iff.rfl

/-- Equivalence relation `SpanEquiv` as a `Setoid` on `FinCommonIndep M N`. -/
instance spanSetoid (M N : Matroid α) : Setoid (FinCommonIndep M N) where
  r I J := SpanEquiv M N I.val J.val
  iseqv :=
    ⟨fun I ↦ spanEquiv_refl_of_subset
        (subset_inter I.indep_left.subset_ground I.indep_right.subset_ground),
      fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

lemma spanSetoid_r_iff {I J : FinCommonIndep M N} :
    (spanSetoid M N).r I J ↔ SpanEquiv M N I.val J.val := Iff.rfl

/-- The quotient of finite common independent sets by span equivalence `~`. -/
abbrev SpanClass (M N : Matroid α) := Quotient (spanSetoid M N)

/-- Constructor `⟦I⟧` for `SpanClass M N`. -/
def SpanClass.mk (I : FinCommonIndep M N) : SpanClass M N := Quotient.mk (spanSetoid M N) I

/-- Equivalence class `[∅]` of the empty set in `SpanClass M N`. -/
def SpanClass.empty (M N : Matroid α) : SpanClass M N := ⟦FinCommonIndep.empty M N⟧

/-- Partial order on `SpanClass M N` induced by `SpanLe`. -/
instance instPartialOrderSpanClass (M N : Matroid α) : PartialOrder (SpanClass M N) where
  le := Quotient.lift₂ (fun I J : FinCommonIndep M N ↦ SpanLe M N I.val J.val)
    (fun _ _ _ _ h₁ h₂ ↦ propext
      ⟨fun h ↦ h₁.2.trans (h.trans h₂.1), fun h ↦ h₁.1.trans (h.trans h₂.2)⟩)
  le_refl c := Quotient.inductionOn c fun I ↦ le_refl I
  le_trans c₁ c₂ c₃ := Quotient.inductionOn₃ c₁ c₂ c₃ fun _ _ _ h₁ h₂ ↦ h₁.trans h₂
  le_antisymm c₁ c₂ := Quotient.inductionOn₂ c₁ c₂ fun _ _ h₁ h₂ ↦ Quotient.sound ⟨h₁, h₂⟩

lemma SpanClass.mk_le_mk_iff {I J : FinCommonIndep M N} :
    (⟦I⟧ : SpanClass M N) ≤ ⟦J⟧ ↔ SpanLe M N I.val J.val := Iff.rfl

lemma SpanClass.mk_eq_mk_iff {I J : FinCommonIndep M N} :
    (⟦I⟧ : SpanClass M N) = ⟦J⟧ ↔ SpanEquiv M N I.val J.val := Quotient.eq (r := spanSetoid M N)

lemma SpanClass.empty_le (c : SpanClass M N) : SpanClass.empty M N ≤ c :=
  Quotient.inductionOn c fun _ ↦ empty_subset _

end SpanOrder

/-! ### 2. Switching Cycles -/

section SwitchingCycles

variable {α : Type*} {M N : Matroid α} {I J K O : Set α}

/-- A set `O` is a *switching cycle* with respect to `(M, N)` and `I` if it is the range of an
injective even-length sequence `x : Fin (2 * n + 2) → α` starting outside `I` whose directed
exchange arcs in `D(I)` are precisely the cyclic successor pairs `(x i, x ((i + 1) mod (2n + 2)))`.
-/
def IsSwitchingCycle (M N : Matroid α) (I O : Set α) : Prop :=
  ∃ (n : ℕ) (x : Fin (2 * n + 2) → α),
    Function.Injective x ∧ range x = O ∧ x 0 ∉ I ∧
      ∀ i j : Fin (2 * n + 2),
        M.exchangeArc N I (x i) (x j) ↔ (j : ℕ) = ((i : ℕ) + 1) % (2 * n + 2)

/-- Definitional expansion of `IsSwitchingCycle`. -/
lemma isSwitchingCycle_def (M N : Matroid α) (I O : Set α) :
    IsSwitchingCycle M N I O ↔
      ∃ (n : ℕ) (x : Fin (2 * n + 2) → α),
        Function.Injective x ∧ range x = O ∧ x 0 ∉ I ∧
          ∀ i j : Fin (2 * n + 2),
            M.exchangeArc N I (x i) (x j) ↔ (j : ℕ) = ((i : ℕ) + 1) % (2 * n + 2) :=
  Iff.rfl

/-- Every switching cycle is nonempty. -/
lemma IsSwitchingCycle.nonempty (hO : IsSwitchingCycle M N I O) : O.Nonempty := by
  obtain ⟨_, x, _, rfl, _⟩ := hO; exact range_nonempty x

/-- Every switching cycle is finite. -/
lemma IsSwitchingCycle.finite (hO : IsSwitchingCycle M N I O) : O.Finite := by
  obtain ⟨_, x, _, rfl, _⟩ := hO; exact finite_range x

private lemma isSwitchingCycle_mem_iff_odd {n : ℕ} {x : Fin (2 * n + 2) → α} (hx0 : x 0 ∉ I)
    (harc : ∀ i j : Fin (2 * n + 2),
      M.exchangeArc N I (x i) (x j) ↔ (j : ℕ) = ((i : ℕ) + 1) % (2 * n + 2))
    (i : Fin (2 * n + 2)) : x i ∈ I ↔ Odd (i : ℕ) := by
  suffices ∀ t : ℕ, (ht : t < 2 * n + 2) → (x ⟨t, ht⟩ ∈ I ↔ Odd t) from this i.1 i.2
  intro t; induction t with
  | zero => intro _; exact iff_of_false hx0 Nat.not_odd_zero
  | succ t ih =>
    intro ht
    have hiff := ((harc ⟨t, by omega⟩ ⟨t + 1, ht⟩).mpr (by
      simp only; exact (Nat.mod_eq_of_lt ht).symm)).mem_iff_notMem
    rw [ih (by omega)] at hiff
    have hodd : Odd (t + 1) ↔ ¬ Odd t := by
      rcases Nat.even_or_odd t with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact iff_of_true ⟨k, by omega⟩ (Nat.not_odd_iff_even.mpr ⟨k, rfl⟩)
      · exact iff_of_false (Nat.not_odd_iff_even.mpr ⟨k + 1, by omega⟩) (not_not.mpr ⟨k, rfl⟩)
    tauto

/-- Membership characterization for an indexing sequence of a switching cycle. -/
lemma IsSwitchingCycle.mem_iff_odd {n : ℕ} {x : Fin (2 * n + 2) → α} (hx0 : x 0 ∉ I)
    (harc : ∀ i j : Fin (2 * n + 2),
      M.exchangeArc N I (x i) (x j) ↔ (j : ℕ) = ((i : ℕ) + 1) % (2 * n + 2))
    (i : Fin (2 * n + 2)) : x i ∈ I ↔ Odd (i : ℕ) :=
  isSwitchingCycle_mem_iff_odd hx0 harc i

private def cycleFlip {m : ℕ} (hm : 1 < m) (i : Fin m) : Fin m :=
  if h0 : (i : ℕ) = 0 then ⟨0, by omega⟩ else ⟨m - (i : ℕ), by omega⟩

private lemma cycleFlip_involutive {m : ℕ} (hm : 1 < m) :
    Function.Involutive (cycleFlip hm) := fun i ↦ by
  by_cases h1 : (i : ℕ) = 0
  · rw [show cycleFlip hm i = ⟨0, by omega⟩ by simp [cycleFlip, h1]]
    simp only [cycleFlip, ↓reduceDIte]; exact Fin.ext h1.symm
  · have hne : m - (i : ℕ) ≠ 0 := by have hi := i.2; omega
    rw [show cycleFlip hm i = ⟨m - (i : ℕ), by omega⟩ by simp [cycleFlip, h1]]
    simp only [cycleFlip, hne, ↓reduceDIte]; exact Fin.ext (by dsimp only; have hi := i.2; omega)

private lemma cycleFlip_zero {m : ℕ} (hm : 1 < m) : cycleFlip hm ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
  simp [cycleFlip]

private lemma cycleFlip_step_iff {m : ℕ} (hm : 1 < m) (i j : Fin m) :
    ((cycleFlip hm i : ℕ) = ((cycleFlip hm j : ℕ) + 1) % m) ↔ ((j : ℕ) = ((i : ℕ) + 1) % m) := by
  have hi_lt := i.2; have hj_lt := j.2; dsimp only [cycleFlip]
  split_ifs with hi hj hj <;> dsimp only
  · rw [Nat.mod_eq_of_lt hm, hi, hj, Nat.mod_eq_of_lt hm]
  · rw [hi, Nat.mod_eq_of_lt hm]
    by_cases hj1 : (j : ℕ) = 1
    · rw [hj1, show m - 1 + 1 = m by omega, Nat.mod_self]; omega
    · rw [Nat.mod_eq_of_lt (by omega : m - (j : ℕ) + 1 < m)]; omega
  · rw [Nat.mod_eq_of_lt hm]
    by_cases hi1 : (i : ℕ) + 1 = m
    · rw [hi1, Nat.mod_self]; omega
    · rw [Nat.mod_eq_of_lt (by omega : (i : ℕ) + 1 < m)]; omega
  · rw [show (m - (j : ℕ) + 1) % m = if (j : ℕ) = 1 then 0 else m - (j : ℕ) + 1 by
        split_ifs with hj1 <;> [rw [hj1, show m - 1 + 1 = m by omega, Nat.mod_self];
          exact Nat.mod_eq_of_lt (by omega)],
      show ((i : ℕ) + 1) % m = if (i : ℕ) + 1 = m then 0 else (i : ℕ) + 1 by
        split_ifs with hi1 <;> [rw [hi1, Nat.mod_self]; exact Nat.mod_eq_of_lt (by omega)]]
    split_ifs <;> omega

/-- Reversing the orientation of a switching cycle for `(M, N)` yields a switching cycle for
`(N, M)`. -/
theorem IsSwitchingCycle.symm (hO : IsSwitchingCycle M N I O) : IsSwitchingCycle N M I O := by
  obtain ⟨n, x, hxinj, rfl, hx0, harc⟩ := hO
  have hm : 1 < 2 * n + 2 := by omega
  let f := cycleFlip hm
  have hfinv : Function.Involutive f := cycleFlip_involutive hm
  refine ⟨n, x ∘ f, hxinj.comp hfinv.injective, hfinv.surjective.range_comp x, ?_, fun i j ↦ ?_⟩
  · dsimp only [Function.comp_apply]; have hf0 : f 0 = 0 := cycleFlip_zero hm; rwa [hf0]
  · dsimp only [Function.comp_apply]; rw [exchangeArc_swap, harc (f j) (f i)]
    exact cycleFlip_step_iff hm i j

/-- Switching-cycle symmetry equivalence between `(M, N)` and `(N, M)`. -/
theorem isSwitchingCycle_comm (M N : Matroid α) (I O : Set α) :
    IsSwitchingCycle M N I O ↔ IsSwitchingCycle N M I O :=
  ⟨IsSwitchingCycle.symm, IsSwitchingCycle.symm⟩

private lemma IsSwitchingCycle.subset_ground_left (hIE : I ⊆ M.E)
    (hO : IsSwitchingCycle M N I O) : O ⊆ M.E := by
  obtain ⟨n, x, _, rfl, hx0, harc⟩ := hO; rintro _ ⟨i, rfl⟩
  by_cases hodd : Odd (i : ℕ)
  · exact hIE ((isSwitchingCycle_mem_iff_odd hx0 harc i).mpr hodd)
  · have hev : ¬ x i ∈ I := fun h ↦ hodd ((isSwitchingCycle_mem_iff_odd hx0 harc i).mp h)
    exact ((harc i ⟨((i : ℕ) + 1) % (2 * n + 2), Nat.mod_lt _ (by omega)⟩).mpr rfl).left_mem_ground
      hIE

private lemma mem_closure_and_fundCircuit_eq_of_sdiff_sub {e : α} (hIM : M.Indep I)
    (hJM : M.Indep J) (hecl : e ∈ M.closure I) (heI : e ∉ I)
    (hsub : M.fundCircuit e I \ {e} ⊆ J) :
    e ∈ M.closure J ∧ M.fundCircuit e J = M.fundCircuit e I := by
  have hC := hIM.fundCircuit_isCircuit hecl heI
  exact ⟨M.closure_subset_closure hsub
      (hC.mem_closure_sdiff_singleton_of_mem (M.mem_fundCircuit e I)),
    (hC.eq_fundCircuit_of_subset hJM fun z hz ↦
      (eq_or_ne z e).elim Or.inl fun hne ↦ Or.inr (hsub ⟨hz, hne⟩)).symm⟩

private def suffixSwitchSet (I : Set α) {n : ℕ} (x : Fin (2 * n + 2) → α) (t : ℕ) : Set α :=
  symmDiff I (x '' {i : Fin (2 * n + 2) | 2 * n + 2 - 2 * t ≤ (i : ℕ)})

private lemma suffixSwitchSet_zero (I : Set α) {n : ℕ} (x : Fin (2 * n + 2) → α) :
    suffixSwitchSet I x 0 = I := by
  rw [suffixSwitchSet, show {i : Fin (2 * n + 2) | 2 * n + 2 - 2 * 0 ≤ (i : ℕ)} = ∅ by
    ext i; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]; omega, image_empty]; simp

private lemma suffixSwitchSet_last (I : Set α) {n : ℕ} (x : Fin (2 * n + 2) → α) :
    suffixSwitchSet I x (n + 1) = symmDiff I (range x) := by
  rw [suffixSwitchSet, show {i : Fin (2 * n + 2) | 2 * n + 2 - 2 * (n + 1) ≤ (i : ℕ)} = univ by
    ext i; simp only [mem_ofPred_eq, mem_univ, iff_true]; omega, image_univ]

private lemma suffixSwitchSet_succ {n : ℕ} {x : Fin (2 * n + 2) → α} (hx0 : x 0 ∉ I)
    (harc : ∀ i j : Fin (2 * n + 2),
      M.exchangeArc N I (x i) (x j) ↔ (j : ℕ) = ((i : ℕ) + 1) % (2 * n + 2))
    {t : ℕ} (ht : t ≤ n) :
    let u := x ⟨2 * (n - t), by omega⟩; let v := x ⟨2 * (n - t) + 1, by omega⟩
    suffixSwitchSet I x (t + 1) = insert u (suffixSwitchSet I x t) \ {v} := by
  intro u v
  have huI : u ∉ I := by
    rw [isSwitchingCycle_mem_iff_odd hx0 harc]; rintro ⟨k, hk⟩; dsimp only at hk; omega
  have hvI : v ∈ I := (isSwitchingCycle_mem_iff_odd hx0 harc _).mpr ⟨n - t, rfl⟩
  have himg : x '' {i : Fin (2 * n + 2) | 2 * n + 2 - 2 * (t + 1) ≤ (i : ℕ)} =
      insert u (insert v (x '' {i : Fin (2 * n + 2) | 2 * n + 2 - 2 * t ≤ (i : ℕ)})) := by
    ext z; simp only [mem_image, mem_ofPred_eq, mem_insert_iff, u, v]; constructor
    · rintro ⟨i, hi, rfl⟩
      by_cases h1 : (i : ℕ) = 2 * (n - t)
      · exact Or.inl (congrArg x (Fin.ext h1))
      · by_cases h2 : (i : ℕ) = 2 * (n - t) + 1
        · exact Or.inr (Or.inl (congrArg x (Fin.ext h2)))
        · exact Or.inr (Or.inr ⟨i, by omega, rfl⟩)
    · rintro (rfl | rfl | ⟨i, hi, rfl⟩)
      · exact ⟨⟨2 * (n - t), by omega⟩, by dsimp only; omega, rfl⟩
      · exact ⟨⟨2 * (n - t) + 1, by omega⟩, by dsimp only; omega, rfl⟩
      · exact ⟨i, by omega, rfl⟩
  change suffixSwitchSet I x (t + 1) = insert u (suffixSwitchSet I x t) \ {v}
  rw [suffixSwitchSet, himg, suffixSwitchSet]
  ext z; simp only [Set.mem_symmDiff, mem_insert_iff, mem_sdiff, mem_singleton_iff]
  by_cases hzu : z = u
  · subst hzu; exact iff_of_true (Or.inr ⟨Or.inl rfl, huI⟩) ⟨Or.inl rfl, fun h ↦ huI (h ▸ hvI)⟩
  · by_cases hzv : z = v
    · subst hzv; exact iff_of_false (by tauto) fun h ↦ h.2 rfl
    · simp [hzu, hzv]

private lemma IsSwitchingCycle.indep_and_closure_left (hIM : M.Indep I)
    (hO : IsSwitchingCycle M N I O) :
    M.Indep (symmDiff I O) ∧ M.closure (symmDiff I O) = M.closure I := by
  obtain ⟨n, x, hxinj, rfl, hx0, harc⟩ := hO
  have hstep : ∀ t ≤ n + 1,
      M.Indep (suffixSwitchSet I x t) ∧ M.closure (suffixSwitchSet I x t) = M.closure I := by
    intro t
    induction t with
    | zero =>
      intro _; rw [suffixSwitchSet_zero]; exact ⟨hIM, rfl⟩
    | succ t ih =>
      intro ht
      obtain ⟨hIt, hcl_t⟩ := ih (by omega)
      let u := x ⟨2 * (n - t), by omega⟩
      let v := x ⟨2 * (n - t) + 1, by omega⟩
      have huI : u ∉ I := by
        rw [isSwitchingCycle_mem_iff_odd hx0 harc]
        rintro ⟨k, hk⟩; dsimp only at hk; omega
      have hvI : v ∈ I := (isSwitchingCycle_mem_iff_odd hx0 harc _).mpr ⟨n - t, rfl⟩
      have harc_uv : M.exchangeArc N I u v := (harc ⟨2 * (n - t), by omega⟩
        ⟨2 * (n - t) + 1, by omega⟩).mpr (by dsimp only; exact (Nat.mod_eq_of_lt (by omega)).symm)
      obtain ⟨huM, -, hucl, hvC⟩ := (exchangeArc_iff_of_notMem huI).mp harc_uv
      have huIt : u ∉ suffixSwitchSet I x t := by
        rintro (⟨h1, -⟩ | ⟨⟨i, hi, hiu⟩, -⟩)
        · exact huI h1
        · change 2 * n + 2 - 2 * t ≤ (i : ℕ) at hi
          have heq := congrArg Fin.val (hxinj hiu); dsimp only at heq; omega
      have hsub : M.fundCircuit u I \ {u} ⊆ suffixSwitchSet I x t := by
        intro z ⟨hzC, hzu⟩
        have hzI : z ∈ I := (M.fundCircuit_subset_insert u I hzC).resolve_left hzu
        refine Or.inl ⟨hzI, fun ⟨i, hi, hiz⟩ ↦ ?_⟩
        change 2 * n + 2 - 2 * t ≤ (i : ℕ) at hi
        have hz_arc : M.exchangeArc N I u (x i) :=
          (exchangeArc_iff_of_notMem huI).mpr ⟨huM, hiz.symm ▸ hzI, hucl, hiz.symm ▸ hzC⟩
        have hidx := (harc ⟨2 * (n - t), by omega⟩ i).mp hz_arc
        dsimp only at hidx
        rw [Nat.mod_eq_of_lt (by omega)] at hidx
        omega
      obtain ⟨hucl_t, hCeq⟩ := mem_closure_and_fundCircuit_eq_of_sdiff_sub hIM hIt hucl huI hsub
      have hvC_t : v ∈ M.fundCircuit u (suffixSwitchSet I x t) := hCeq.symm ▸ hvC
      have hIt1 : M.Indep (suffixSwitchSet I x (t + 1)) := by
        rw [suffixSwitchSet_succ hx0 harc (by omega)]
        exact (hIt.mem_fundCircuit_iff hucl_t huIt).mp hvC_t
      refine ⟨hIt1, hcl_t ▸ Subset.antisymm ?_ ?_⟩
      · rw [suffixSwitchSet_succ hx0 harc (by omega)]
        exact (M.closure_subset_closure sdiff_subset).trans_eq
          (closure_insert_eq_of_mem_closure hucl_t)
      · have hC : M.IsCircuit (M.fundCircuit u (suffixSwitchSet I x t)) :=
          hIt.fundCircuit_isCircuit hucl_t huIt
        have hC_sub :
            M.fundCircuit u (suffixSwitchSet I x t) \ {v} ⊆ suffixSwitchSet I x (t + 1) := by
          rw [suffixSwitchSet_succ hx0 harc (by omega)]
          exact sdiff_subset_sdiff_left (M.fundCircuit_subset_insert u _)
        have hv_cl : v ∈ M.closure (suffixSwitchSet I x (t + 1)) :=
          M.closure_subset_closure hC_sub (hC.mem_closure_sdiff_singleton_of_mem hvC_t)
        refine closure_subset_closure_of_subset_closure fun z hz ↦ (eq_or_ne z v).elim
          (fun h ↦ h ▸ hv_cl) fun hne ↦ M.mem_closure_of_mem ?_ hIt1.subset_ground
        rw [suffixSwitchSet_succ hx0 harc (by omega)]; exact ⟨mem_insert_of_mem _ hz, hne⟩
  rw [← suffixSwitchSet_last I x]
  exact hstep (n + 1) le_rfl

/-- Switching along a switching cycle `O` for `(M, N, I)` preserves common independence in `M`
and `N` and yields a span-equivalent set `symmDiff I O ~ I`. -/
theorem IsSwitchingCycle.symmDiff_indep_equiv (hIM : M.Indep I) (hIN : N.Indep I)
    (hO : IsSwitchingCycle M N I O) :
    M.Indep (symmDiff I O) ∧ N.Indep (symmDiff I O) ∧ SpanEquiv M N I (symmDiff I O) := by
  obtain ⟨hJM, hclM⟩ := hO.indep_and_closure_left hIM
  obtain ⟨hJN, hclN⟩ := hO.symm.indep_and_closure_left hIN
  exact ⟨hJM, hJN,
    subset_inter (hclM ▸ M.subset_closure I hIM.subset_ground)
      (hclN ▸ N.subset_closure I hIN.subset_ground),
    subset_inter (hclM.symm ▸ M.subset_closure _ hJM.subset_ground)
      (hclN.symm ▸ N.subset_closure _ hJN.subset_ground)⟩

end SwitchingCycles

/-! ### 3. Characterization of Span Equivalence via Switching Cycles -/

section SwitchCycleReachable

variable {α : Type*} {M N : Matroid α} {I J K O : Set α}

/-- `SwitchCycleReachable M N I J` holds when `J` is obtained from `I` by switching along a
finite sequence of switching cycles. -/
inductive SwitchCycleReachable (M N : Matroid α) : Set α → Set α → Prop
  | refl {I : Set α} : SwitchCycleReachable M N I I
  | step {I K J O : Set α} (hIK : SwitchCycleReachable M N I K)
      (hO : IsSwitchingCycle M N K O) (hKJ : J = symmDiff K O) :
      SwitchCycleReachable M N I J

/-- Reflexivity of `SwitchCycleReachable`. -/
lemma switchCycleReachable_refl (M N : Matroid α) (I : Set α) :
    SwitchCycleReachable M N I I := .refl

/-- Single switching-cycle step in `SwitchCycleReachable`. -/
lemma switchCycleReachable_single (hO : IsSwitchingCycle M N I O) :
    SwitchCycleReachable M N I (symmDiff I O) :=
  SwitchCycleReachable.refl.step hO rfl

/-- Right-extension step for `SwitchCycleReachable`. -/
lemma SwitchCycleReachable.step' (hIK : SwitchCycleReachable M N I K) (O : Set α)
    (hO : IsSwitchingCycle M N K O) : SwitchCycleReachable M N I (symmDiff K O) :=
  hIK.step hO rfl

/-- Transitivity of `SwitchCycleReachable`. -/
lemma SwitchCycleReachable.trans (hIJ : SwitchCycleReachable M N I J)
    (hJK : SwitchCycleReachable M N J K) : SwitchCycleReachable M N I K := by
  induction hJK with
  | refl => exact hIJ
  | step _ hO h => exact ‹SwitchCycleReachable M N I _›.step hO h

/-- Left-extension step for `SwitchCycleReachable`. -/
lemma SwitchCycleReachable.head (hO : IsSwitchingCycle M N I O)
    (hOJ : SwitchCycleReachable M N (symmDiff I O) J) : SwitchCycleReachable M N I J :=
  (switchCycleReachable_single hO).trans hOJ

/-- `SwitchCycleReachable` preserves `M`-independence, `N`-independence, finiteness, and
`SpanEquiv`. -/
lemma SwitchCycleReachable.indep_equiv (hIM : M.Indep I) (hIN : N.Indep I)
    (h : SwitchCycleReachable M N I J) :
    M.Indep J ∧ N.Indep J ∧ SpanEquiv M N I J := by
  induction h with
  | refl =>
    exact ⟨hIM, hIN, spanEquiv_refl_of_subset (subset_inter hIM.subset_ground hIN.subset_ground)⟩
  | step _ hO hKJ ih =>
    subst hKJ; obtain ⟨hKM, hKN, hIK⟩ := ih
    obtain ⟨hJM, hJN, hKJ⟩ := hO.symmDiff_indep_equiv hKM hKN
    exact ⟨hJM, hJN, hIK.trans hKJ⟩

/-- `SwitchCycleReachable` preserves finiteness. -/
lemma SwitchCycleReachable.finite (hIfin : I.Finite) (h : SwitchCycleReachable M N I J) :
    J.Finite := by
  induction h with
  | refl => exact hIfin
  | step _ hO hKJ ih => subst hKJ; exact (ih.union hO.finite).subset symmDiff_subset_union

private lemma walk_parity_iff {m : ℕ} {I : Set α} {M N : Matroid α} {w : Fin (m + 1) → α}
    (hwalk : ∀ k : Fin m, M.exchangeArc N I (w k.castSucc) (w k.succ))
    (t : ℕ) (ht : t < m + 1) : w ⟨t, ht⟩ ∈ I ↔ (Even t ↔ w 0 ∈ I) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hstep := (hwalk ⟨t, by omega⟩).mem_iff_notMem
    dsimp only [Fin.castSucc_mk, Fin.succ_mk] at hstep; rw [ih (by omega)] at hstep
    have hev : Even (t + 1) ↔ ¬ Even t := Nat.even_add_one; tauto

private lemma cyclic_parity_iff {m : ℕ} (hm : 0 < m) {I : Set α} {M N : Matroid α} {y : Fin m → α}
    (hcyc : ∀ i : Fin m, M.exchangeArc N I (y i) (y ⟨((i : ℕ) + 1) % m, Nat.mod_lt _ hm⟩))
    (t : ℕ) (ht : t < m) : y ⟨t, ht⟩ ∈ I ↔ (Even t ↔ y ⟨0, hm⟩ ∈ I) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hstep := (hcyc ⟨t, by omega⟩).mem_iff_notMem; dsimp only at hstep
    rw [show (⟨((t : ℕ) + 1) % m, Nat.mod_lt _ hm⟩ : Fin m) = ⟨t + 1, ht⟩ from
      Fin.ext (Nat.mod_eq_of_lt ht), ih (by omega)] at hstep
    have hev : Even (t + 1) ↔ ¬ Even t := Nat.even_add_one; tauto

private lemma add_mod_succ_mod {m a b : ℕ} : ((a + b) % m + 1) % m = (a + (b + 1) % m) % m := by
  conv_lhs => rw [Nat.add_mod ((a + b) % m) 1 m, Nat.mod_mod, ← Nat.add_mod]
  conv_rhs => rw [Nat.add_mod a ((b + 1) % m) m, Nat.mod_mod, ← Nat.add_mod]
  rw [add_assoc]

private lemma mod_succ_eq_mod_succ_iff {m x y : ℕ} (hx : x < m) (hy : y < m) :
    (x + 1) % m = (y + 1) % m ↔ x = y := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  by_cases hx1 : x + 1 = m <;> by_cases hy1 : y + 1 = m
  · omega
  · rw [hx1, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at h; exfalso; omega
  · rw [hy1, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at h; exfalso; omega
  · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h; omega

private lemma add_sub_mod_cancel {m a b : ℕ} (ha : a < m) (hb : b < m) :
    (a + (b + m - a) % m) % m = b := by
  rw [Nat.add_mod_mod, show a + (b + m - a) = b + m by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt hb]

private lemma exists_isSwitchingCycle_of_bases (hE : M.E = N.E) (hEne : M.E.Nonempty)
    (hEfin : M.E.Finite) (hIB_M : M.IsBase I) (hIB_N : N.IsBase I)
    (hCB_M : M.IsBase (M.E \ I)) (hCB_N : N.IsBase (M.E \ I)) :
    ∃ O, IsSwitchingCycle M N I O := by
  classical
  have hout : ∀ u ∈ M.E, ∃ v ∈ M.E, M.exchangeArc N I u v := by
    intro u huE; by_cases huI : u ∈ I
    · by_contra! hno
      have hsub : M.E \ I ⊆ N.closure (I \ {u}) := fun v hv ↦ by
        have hvcl : v ∈ N.closure I := by rw [hIB_N.closure_eq, ← hE]; exact hv.1
        have hu_nC : u ∉ N.fundCircuit v I := fun huC ↦
          hno v hv.1 ((exchangeArc_iff_of_mem huI).mpr ⟨⟨hE ▸ hv.1, hv.2⟩, hvcl, huC⟩)
        refine N.closure_subset_closure ?_
          ((hIB_N.indep.fundCircuit_isCircuit hvcl hv.2).mem_closure_sdiff_singleton_of_mem
            (N.mem_fundCircuit v I))
        rintro z ⟨hzC, hzv⟩
        exact ⟨(N.fundCircuit_subset_insert v I hzC).resolve_left hzv, fun hzu ↦ hu_nC (hzu ▸ hzC)⟩
      have hu_cl :=
        closure_subset_closure_of_subset_closure hsub (hCB_N.closure_eq.symm ▸ (hE ▸ huE))
      have hind : N.Indep (insert u (I \ {u})) := by
        rw [insert_sdiff_singleton, insert_eq_of_mem huI]; exact hIB_N.indep
      exact ((hIB_N.indep.sdiff {u}).notMem_closure_iff_of_notMem (by simp) (hE ▸ huE)).mpr
        hind hu_cl
    · have hucl : u ∈ M.closure I := hIB_M.closure_eq.symm ▸ huE
      have hC := hIB_M.indep.fundCircuit_isCircuit hucl huI
      have hC_ne : M.fundCircuit u I ≠ {u} := fun heq ↦
        hC.not_indep (heq ▸ hCB_M.indep.subset (singleton_subset_iff.mpr ⟨huE, huI⟩))
      obtain ⟨v, hvC, hvu⟩ : (M.fundCircuit u I \ {u}).Nonempty := nonempty_iff_ne_empty.mpr fun h ↦
        hC_ne (Subset.antisymm (fun z hz ↦ by_contra fun hzu ↦ eq_empty_iff_forall_notMem.mp h z
          ⟨hz, hzu⟩) (singleton_subset_iff.mpr (M.mem_fundCircuit u I)))
      have hvI : v ∈ I := (M.fundCircuit_subset_insert u I hvC).resolve_left hvu
      exact ⟨v, hIB_M.subset_ground hvI,
        (exchangeArc_iff_of_notMem huI).mpr ⟨⟨huE, huI⟩, hvI, hucl, hvC⟩⟩
  obtain ⟨u₀, hu₀⟩ := hEne
  let walk : ℕ → {u : α // u ∈ M.E} :=
    Nat.rec ⟨u₀, hu₀⟩ fun _ x ↦ ⟨(hout x.1 x.2).choose, (hout x.1 x.2).choose_spec.1⟩
  obtain ⟨a, -, b, -, hab_ne, hab_val⟩ := Infinite.exists_ne_map_eq_of_mapsTo (s := univ)
    infinite_univ (fun k _ ↦ (walk k).2) hEfin
  have hwalk_arc : ∀ t, M.exchangeArc N I (walk t).1 (walk (t + 1)).1 := fun t ↦
    (hout (walk t).1 (walk t).2).choose_spec.2
  have hwalk_par : ∀ a t : ℕ, (walk (a + t)).1 ∈ I ↔ (Even t ↔ (walk a).1 ∈ I) := fun a t ↦ by
    induction t with
    | zero => simp
    | succ t ih =>
      have hstep := (hwalk_arc (a + t)).mem_iff_notMem; rw [ih] at hstep; rw [← add_assoc]
      have hev : Even (t + 1) ↔ ¬ Even t := Nat.even_add_one; tauto
  have hex_even_cycle : ∃ n : ℕ, ∃ y : Fin (2 * n + 2) → α, ∀ i : Fin (2 * n + 2),
      M.exchangeArc N I (y i) (y ⟨((i : ℕ) + 1) % (2 * n + 2), Nat.mod_lt _ (by omega)⟩) := by
    suffices hdir : ∀ a b : ℕ, a < b → (walk a).1 = (walk b).1 → ∃ n : ℕ, ∃ y : Fin (2 * n + 2) → α,
        ∀ i : Fin (2 * n + 2), M.exchangeArc N I (y i)
          (y ⟨((i : ℕ) + 1) % (2 * n + 2), Nat.mod_lt _ (by omega)⟩) from
      (lt_or_gt_of_ne hab_ne).elim (fun h ↦ hdir a b h hab_val) fun h ↦ hdir b a h hab_val.symm
    intro a b hlt hab_ab; have hpar := hwalk_par a (b - a)
    rw [show a + (b - a) = b by omega, hab_ab] at hpar
    have hlen_even : Even (b - a) := by by_contra hnot; simp [hnot] at hpar
    obtain ⟨k, hk⟩ := hlen_even; let n := k - 1; have hlen_eq : b - a = 2 * n + 2 := by omega
    refine ⟨n, fun i ↦ (walk (a + i.1)).1, fun i ↦ ?_⟩
    change M.exchangeArc N I (walk (a + (i : ℕ))).1 (walk (a + ((i : ℕ) + 1) % (2 * n + 2))).1
    by_cases hi1 : (i : ℕ) + 1 = 2 * n + 2
    · rw [hi1, Nat.mod_self, add_zero, hab_ab]
      have hstep := hwalk_arc (a + (i : ℕ)); rwa [show a + (i : ℕ) + 1 = b by omega] at hstep
    · rw [Nat.mod_eq_of_lt (by omega : (i : ℕ) + 1 < 2 * n + 2), ← add_assoc]
      exact hwalk_arc (a + (i : ℕ))
  let n₀ := Nat.find hex_even_cycle; obtain ⟨y, hy_cyc⟩ := Nat.find_spec hex_even_cycle
  have hy_inj : Function.Injective y := by
    suffices hdir : ∀ a b : Fin (2 * n₀ + 2), (a : ℕ) < (b : ℕ) → y a ≠ y b from fun a b hab ↦
      by_contra fun hne ↦ (lt_or_gt_of_ne (Fin.val_ne_of_ne hne)).elim
        (fun h ↦ hdir a b h hab) fun h ↦ hdir b a h hab.symm
    intro a b hlt hab
    have ha_par := cyclic_parity_iff (by omega) hy_cyc a.1 a.2
    have hb_par := cyclic_parity_iff (by omega) hy_cyc b.1 b.2; rw [hab] at ha_par
    obtain ⟨k, hk⟩ := (Nat.even_sub (le_of_lt hlt)).mpr (by tauto)
    let m := k - 1; have hm_eq : 2 * m + 2 = (b : ℕ) - (a : ℕ) := by omega
    refine Nat.find_min hex_even_cycle (by omega : m < n₀)
      ⟨fun i ↦ y ⟨(a : ℕ) + (i : ℕ), by omega⟩, fun i ↦ ?_⟩
    have hstep := hy_cyc ⟨(a : ℕ) + (i : ℕ), by omega⟩
    by_cases hi1 : (i : ℕ) + 1 = 2 * m + 2
    · have hmod : ((i : ℕ) + 1) % (2 * m + 2) = 0 := by rw [hi1, Nat.mod_self]
      have heq : y ⟨(a : ℕ) + ((i : ℕ) + 1) % (2 * m + 2), by omega⟩ =
          y ⟨((⟨(a : ℕ) + (i : ℕ), by omega⟩ : Fin (2 * n₀ + 2)).1 + 1) % (2 * n₀ + 2),
            Nat.mod_lt _ (by omega)⟩ := by
        rw [show (⟨(a : ℕ) + ((i : ℕ) + 1) % (2 * m + 2), by omega⟩ : Fin (2 * n₀ + 2)) = a from
            Fin.ext (by simp [hmod]),
          show (⟨((⟨(a : ℕ) + (i : ℕ), by omega⟩ : Fin (2 * n₀ + 2)).1 + 1) % (2 * n₀ + 2),
            Nat.mod_lt _ (by omega)⟩ : Fin (2 * n₀ + 2)) = b from Fin.ext (by
              dsimp only; rw [show (a : ℕ) + (i : ℕ) + 1 = (b : ℕ) by omega, Nat.mod_eq_of_lt b.2]),
          hab]
      rwa [← heq] at hstep
    · have hmod : ((i : ℕ) + 1) % (2 * m + 2) = (i : ℕ) + 1 := Nat.mod_eq_of_lt (by omega)
      rwa [← show (⟨(a : ℕ) + ((i : ℕ) + 1) % (2 * m + 2), by omega⟩ : Fin (2 * n₀ + 2)) =
          ⟨((⟨(a : ℕ) + (i : ℕ), by omega⟩ : Fin (2 * n₀ + 2)).1 + 1) % (2 * n₀ + 2),
            Nat.mod_lt _ (by omega)⟩ from
        Fin.ext (by dsimp only; rw [hmod, Nat.mod_eq_of_lt (by omega)]; omega)] at hstep
  have hy_nochord : ∀ i j : Fin (2 * n₀ + 2),
      M.exchangeArc N I (y i) (y j) ↔ (j : ℕ) = ((i : ℕ) + 1) % (2 * n₀ + 2) := by
    intro i j
    refine ⟨fun harc ↦ by_contra fun hne ↦ ?_, fun h ↦ by
      have hj : j = ⟨((i : ℕ) + 1) % (2 * n₀ + 2), Nat.mod_lt _ (by omega)⟩ := Fin.ext h
      exact hj ▸ hy_cyc i⟩
    let Mlen := 2 * n₀ + 2; have hMpos : 0 < Mlen := by omega
    let r : Fin Mlen → α := fun k ↦ y ⟨((i : ℕ) + (k : ℕ)) % Mlen, Nat.mod_lt _ hMpos⟩
    have hr_cyc : ∀ k : Fin Mlen, M.exchangeArc N I (r k)
        (r ⟨((k : ℕ) + 1) % Mlen, Nat.mod_lt _ hMpos⟩) := fun k ↦ by
      convert hy_cyc ⟨((i : ℕ) + (k : ℕ)) % Mlen, Nat.mod_lt _ hMpos⟩ using 2
      exact Fin.ext (add_mod_succ_mod (m := Mlen) (a := (i : ℕ)) (b := (k : ℕ))).symm
    let j' : Fin Mlen := ⟨((j : ℕ) + Mlen - (i : ℕ)) % Mlen, Nat.mod_lt _ hMpos⟩
    have hr0 : r 0 = y i := congrArg y (Fin.ext (by
      dsimp only; rw [Fin.val_zero, add_zero, Nat.mod_eq_of_lt i.2]))
    have hrj' : r j' = y j := congrArg y (Fin.ext (add_sub_mod_cancel i.2 j.2))
    have harc_r : M.exchangeArc N I (r 0) (r j') := hr0 ▸ hrj' ▸ harc
    have hj'_ne0 : (j' : ℕ) ≠ 0 := fun hj0 ↦ harc_r.ne (congrArg r (Fin.ext hj0)).symm
    have hj'_ne1 : (j' : ℕ) ≠ 1 := fun hj1 ↦ hne <| by
      have h1 := add_sub_mod_cancel i.2 j.2; dsimp only [j'] at hj1; rw [hj1] at h1; exact h1.symm
    have hr_par := cyclic_parity_iff hMpos hr_cyc j'.1 j'.2
    have hdiff_par := harc_r.mem_iff_notMem
    have hj'_odd : Odd (j' : ℕ) := Nat.not_even_iff_odd.mp fun hj'_ev ↦ by
      have heq : (r j' ∈ I) ↔ (r ⟨0, hMpos⟩ ∈ I) := by simpa [hj'_ev] using hr_par
      tauto
    obtain ⟨t, ht⟩ := hj'_odd
    have hj'_lt : (j' : ℕ) < 2 * n₀ + 2 := j'.2
    let m := n₀ - t
    let w : Fin (2 * m + 2) → α := fun k ↦
      if hk0 : (k : ℕ) = 0 then r 0 else r ⟨(j' : ℕ) + (k : ℕ) - 1, by omega⟩
    refine Nat.find_min hex_even_cycle (by omega : m < n₀) ⟨w, fun k ↦ ?_⟩
    by_cases hk0 : (k : ℕ) = 0
    · have hmod : ((k : ℕ) + 1) % (2 * m + 2) = 1 := by
        rw [hk0, zero_add, Nat.mod_eq_of_lt (by omega)]
      dsimp only [w]
      rw [dite_eq_left_of_eq_true (eq_true hk0),
        dite_eq_right_of_eq_false (eq_false (by rw [hmod]; omega))]
      rwa [show (⟨(j' : ℕ) + ((k : ℕ) + 1) % (2 * m + 2) - 1, by omega⟩ : Fin Mlen) = j' from
        Fin.ext (by dsimp only; rw [hmod]; omega)]
    · by_cases hk1 : (k : ℕ) + 1 = 2 * m + 2
      · have hmod : ((k : ℕ) + 1) % (2 * m + 2) = 0 := by rw [hk1, Nat.mod_self]
        dsimp only [w]
        rw [dite_eq_right_of_eq_false (eq_false hk0), dite_eq_left_of_eq_true (eq_true hmod)]
        have hstep := hr_cyc ⟨(j' : ℕ) + (k : ℕ) - 1, by omega⟩
        rwa [show (⟨((⟨(j' : ℕ) + (k : ℕ) - 1, by omega⟩ : Fin Mlen).1 + 1) % Mlen,
          Nat.mod_lt _ hMpos⟩ : Fin Mlen) = 0 from Fin.ext (by
            dsimp only
            rw [show (j' : ℕ) + (k : ℕ) - 1 + 1 = Mlen by dsimp only [Mlen, m] at *; omega,
              Nat.mod_self]; rfl)] at hstep
      · have hmod : ((k : ℕ) + 1) % (2 * m + 2) = (k : ℕ) + 1 := Nat.mod_eq_of_lt (by omega)
        dsimp only [w]
        rw [dite_eq_right_of_eq_false (eq_false hk0),
          dite_eq_right_of_eq_false (eq_false (by rw [hmod]; omega))]
        have hstep := hr_cyc ⟨(j' : ℕ) + (k : ℕ) - 1, by omega⟩
        rwa [show (⟨((⟨(j' : ℕ) + (k : ℕ) - 1, by omega⟩ : Fin Mlen).1 + 1) % Mlen,
          Nat.mod_lt _ hMpos⟩ : Fin Mlen) =
            ⟨(j' : ℕ) + ((k : ℕ) + 1) % (2 * m + 2) - 1, by omega⟩ from Fin.ext (by
              dsimp only
              rw [hmod, show (j' : ℕ) + (k : ℕ) - 1 + 1 = (j' : ℕ) + ((k : ℕ) + 1) - 1 by omega]
              exact Nat.mod_eq_of_lt (by dsimp only [Mlen, m] at *; omega))] at hstep
  by_cases hy0 : y 0 ∈ I
  · let y' : Fin (2 * n₀ + 2) → α := fun i ↦
      y ⟨((i : ℕ) + 1) % (2 * n₀ + 2), Nat.mod_lt _ (by omega)⟩
    refine ⟨range y', n₀, y', fun a b hab ↦
        Fin.ext ((mod_succ_eq_mod_succ_iff a.2 b.2).mp (congrArg Fin.val (hy_inj hab))),
      rfl, by convert (hy_cyc 0).mem_iff_notMem.mp hy0 using 2, fun i j ↦ ?_⟩
    dsimp only [y']; rw [hy_nochord]; exact mod_succ_eq_mod_succ_iff j.2 (Nat.mod_lt _ (by omega))
  · exact ⟨range y, n₀, y, hy_inj, rfl, hy0, hy_nochord⟩

private lemma restrict_contract_closure_eq {M : Matroid α} {K L : Set α}
    (hKM : M.Indep K) (hLM : M.Indep L) (hLK : L ⊆ M.closure K) :
    ((M ／ (K ∩ L)) ↾ symmDiff K L).closure (K \ L) = symmDiff K L := by
  have hE'M : symmDiff K L ⊆ M.E :=
    symmDiff_subset_union.trans (union_subset hKM.subset_ground hLM.subset_ground)
  have hdj : Disjoint (symmDiff K L) (K ∩ L) := disjoint_left.mpr fun _ hzE hzC ↦
    hzE.elim (fun h ↦ h.2 hzC.2) (fun h ↦ h.2 hzC.1)
  have hsub : K \ L ⊆ symmDiff K L := subset_union_left
  rw [restrict_closure_eq _ hsub (subset_sdiff.mpr ⟨hE'M, hdj⟩),
    contract_closure_eq, sdiff_union_inter]
  refine inter_eq_right.mpr fun _ hzE ↦ ⟨?_, fun hzC ↦ hdj.notMem_of_mem_left hzE hzC⟩
  exact hzE.elim (fun h ↦ M.mem_closure_of_mem' h.1 (hKM.subset_ground h.1)) fun h ↦ hLK h.1

private lemma exchangeArc_restrict_contract_notMem (hIM : M.Indep I) (hJM : M.Indep J)
    (hJI : J ⊆ M.closure I) {u v : α} (hu : u ∈ symmDiff I J) (hv : v ∈ symmDiff I J)
    (huI : u ∉ I) :
    ((M ／ (I ∩ J)) ↾ symmDiff I J).exchangeArc ((N ／ (I ∩ J)) ↾ symmDiff I J) (I \ J) u v ↔
      M.exchangeArc N I u v := by
  let C := I ∩ J; let E' := symmDiff I J; let M' := (M ／ C) ↾ E'
  have hE'M : E' ⊆ M.E :=
    symmDiff_subset_union.trans (union_subset hIM.subset_ground hJM.subset_ground)
  have hdj : Disjoint E' C := disjoint_left.mpr fun _ hzE hzC ↦
    hzE.elim (fun h ↦ h.2 hzC.2) (fun h ↦ h.2 hzC.1)
  have hIJ_eq : I \ C = I \ J := by ext z; simp only [mem_sdiff, mem_inter_iff, C]; tauto
  have hI_M' : M'.Indep (I \ J) :=
    ⟨hIJ_eq ▸ hIM.diff_indep_contract_of_subset inter_subset_left, subset_union_left⟩
  have hM'_cl : M'.closure (I \ J) = E' := restrict_contract_closure_eq hIM hJM hJI
  have hv_iff : v ∈ I \ J ↔ v ∈ I :=
    ⟨fun h ↦ h.1, fun hvI ↦ ⟨hvI, fun hvJ ↦ hv.elim (fun h ↦ h.2 hvJ) (fun h ↦ h.2 hvI)⟩⟩
  have huI' : u ∉ I \ J := fun h ↦ huI h.1
  rw [exchangeArc_iff_of_notMem huI', exchangeArc_iff_of_notMem huI]
  by_cases hvI : v ∈ I
  · have hvI' : v ∈ I \ J := hv_iff.mpr hvI
    have hucl' : u ∈ M'.closure (I \ J) := hM'_cl.symm ▸ hu
    have hucl : u ∈ M.closure I := hJI (hu.resolve_left fun h ↦ huI h.1).1
    rw [and_iff_right ⟨hu, huI'⟩, and_iff_right hvI', and_iff_right hucl',
      and_iff_right ⟨hE'M hu, huI⟩, and_iff_right hvI, and_iff_right hucl,
      hI_M'.mem_fundCircuit_iff hucl' huI', hIM.mem_fundCircuit_iff hucl huI]
    have hsub : insert u (I \ J) \ {v} ⊆ E' :=
      sdiff_subset.trans (insert_subset hu subset_union_left)
    rw [restrict_indep_iff, and_iff_left hsub, (hIM.subset inter_subset_left).contract_indep_iff,
      and_iff_right (disjoint_of_subset_left hsub hdj)]
    have hunion : (insert u (I \ J) \ {v}) ∪ C = insert u I \ {v} := by
      ext z; simp only [mem_union, mem_sdiff, mem_insert_iff, mem_singleton_iff, C]; constructor
      · rintro (⟨rfl | ⟨hzI, _⟩, hzv⟩ | ⟨hzI, hzJ⟩)
        · exact ⟨Or.inl rfl, hzv⟩
        · exact ⟨Or.inr hzI, hzv⟩
        · exact ⟨Or.inr hzI, fun hzv ↦ hdj.notMem_of_mem_left (hzv ▸ hv) ⟨hzI, hzJ⟩⟩
      · rintro ⟨rfl | hzI, hzv⟩
        · exact Or.inl ⟨Or.inl rfl, hzv⟩
        · by_cases hzJ : z ∈ J
          · exact Or.inr ⟨hzI, hzJ⟩
          · exact Or.inl ⟨Or.inr ⟨hzI, hzJ⟩, hzv⟩
    rw [hunion]
  · simp [hvI, mt hv_iff.mp hvI]

private lemma exchangeArc_restrict_contract_iff (hIM : M.Indep I) (hIN : N.Indep I)
    (hJM : M.Indep J) (hJN : N.Indep J) (hIJ : SpanEquiv M N I J)
    {u v : α} (hu : u ∈ symmDiff I J) (hv : v ∈ symmDiff I J) :
    ((M ／ (I ∩ J)) ↾ symmDiff I J).exchangeArc
        ((N ／ (I ∩ J)) ↾ symmDiff I J) (I \ J) u v ↔ M.exchangeArc N I u v := by
  by_cases huI : u ∈ I
  · have huI' : u ∈ I \ J := ⟨huI, fun huJ ↦ hu.elim (fun h ↦ h.2 huJ) (fun h ↦ h.2 huI)⟩
    conv_lhs => rw [exchangeArc_swap]
    conv_rhs => rw [exchangeArc_swap]
    by_cases hvI : v ∈ I
    · have hvI' : v ∈ I \ J := ⟨hvI, fun hvJ ↦ hv.elim (fun h ↦ h.2 hvJ) (fun h ↦ h.2 hvI)⟩
      rw [exchangeArc_iff_of_mem hvI', exchangeArc_iff_of_mem hvI]; simp [huI, huI']
    · exact exchangeArc_restrict_contract_notMem hIN hJN (Subset.trans hIJ.2 inter_subset_right)
        hv hu hvI
  · exact exchangeArc_restrict_contract_notMem hIM hJM (Subset.trans hIJ.2 inter_subset_left)
      hu hv huI

private lemma restrict_contract_isBase_sdiff {M : Matroid α} {K L : Set α}
    (hKM : M.Indep K) (hLM : M.Indep L) (hLK : L ⊆ M.closure K) :
    ((M ／ (K ∩ L)) ↾ symmDiff K L).IsBase (K \ L) := by
  have hKL_eq : K \ (K ∩ L) = K \ L := by ext z; simp only [mem_sdiff, mem_inter_iff]; tauto
  refine Indep.isBase_of_spanning
    ⟨hKL_eq ▸ hKM.diff_indep_contract_of_subset inter_subset_left, subset_union_left⟩
    ((spanning_iff_ground_subset_closure subset_union_left).mpr ?_)
  rw [restrict_ground_eq, restrict_contract_closure_eq hKM hLM hLK]

/-- Two finite common independent sets `I` and `J` are span-equivalent (`I ~ J`) if and only
if `J` is reachable from `I` by finitely many switching-cycle steps. -/
theorem spanEquiv_iff_switchCycleReachable (hIM : M.Indep I) (hIN : N.Indep I)
    (hIfin : I.Finite) (hJM : M.Indep J) (hJN : N.Indep J) (hJfin : J.Finite) :
    SpanEquiv M N I J ↔ SwitchCycleReachable M N I J := by
  refine ⟨fun hIJ ↦ ?_, fun h ↦ (h.indep_equiv hIM hIN).2.2⟩
  suffices ∀ m : ℕ, ∀ I : Set α, M.Indep I → N.Indep I → I.Finite → SpanEquiv M N I J →
      (symmDiff I J).ncard = m → SwitchCycleReachable M N I J from
    this (symmDiff I J).ncard I hIM hIN hIfin hIJ rfl
  intro m; induction m using Nat.strongRecOn with
  | ind m ih =>
    intro I hIM hIN hIfin hIJ hm
    by_cases hEq : I = J
    · subst hEq; exact .refl
    · have hE'ne : (symmDiff I J).Nonempty := by
        by_contra hemp; rw [not_nonempty_iff_eq_empty, symmDiff_eq_empty] at hemp; exact hEq hemp
      have hE'fin : (symmDiff I J).Finite := (hIfin.union hJfin).subset symmDiff_subset_union
      let C := I ∩ J; let E' := symmDiff I J; let M' := (M ／ C) ↾ E'; let N' := (N ／ C) ↾ E'
      have hM'N' : M'.E = N'.E := rfl
      have hJI_eq : M'.E \ (I \ J) = J \ I := by
        ext z; simp only [M', restrict_ground_eq, E', mem_sdiff, Set.mem_symmDiff]; tauto
      have hCB_M : M'.IsBase (M'.E \ (I \ J)) := by
        rw [hJI_eq]; dsimp only [M', C, E']; rw [inter_comm, symmDiff_comm]
        exact restrict_contract_isBase_sdiff hJM hIM (Subset.trans hIJ.1 inter_subset_left)
      have hCB_N : N'.IsBase (M'.E \ (I \ J)) := by
        rw [hJI_eq]; dsimp only [N', C, E']; rw [inter_comm, symmDiff_comm]
        exact restrict_contract_isBase_sdiff hJN hIN (Subset.trans hIJ.1 inter_subset_right)
      obtain ⟨O, n, x, hxinj, rfl, hx0, harc'⟩ := exists_isSwitchingCycle_of_bases hM'N'
        hE'ne hE'fin (restrict_contract_isBase_sdiff hIM hJM (Subset.trans hIJ.2 inter_subset_left))
        (restrict_contract_isBase_sdiff hIN hJN (Subset.trans hIJ.2 inter_subset_right)) hCB_M hCB_N
      have hxE' : ∀ i : Fin (2 * n + 2), x i ∈ E' := fun i ↦ by
        by_cases hodd : Odd (i : ℕ)
        · exact subset_union_left ((isSwitchingCycle_mem_iff_odd hx0 harc' i).mpr hodd)
        · have hne : x i ∉ I \ J := fun h ↦ hodd ((isSwitchingCycle_mem_iff_odd hx0 harc' i).mp h)
          exact ((harc' i ⟨((i : ℕ) + 1) % (2 * n + 2), Nat.mod_lt _ (by omega)⟩).mpr
            rfl).left_mem_ground subset_union_left
      have hx0_notI : x 0 ∉ I := fun hx0I ↦ hx0 ⟨hx0I, fun hx0J ↦
        (hxE' 0).elim (fun h ↦ h.2 hx0J) (fun h ↦ h.2 hx0I)⟩
      have hO : IsSwitchingCycle M N I (range x) := ⟨n, x, hxinj, rfl, hx0_notI, fun i j ↦ by
        rw [← exchangeArc_restrict_contract_iff hIM hIN hJM hJN hIJ (hxE' i) (hxE' j)]
        exact harc' i j⟩
      obtain ⟨hI'M, hI'N, hII'⟩ := hO.symmDiff_indep_equiv hIM hIN
      have hO_sub : range x ⊆ E' := by rintro _ ⟨i, rfl⟩; exact hxE' i
      have hsd_eq : symmDiff (symmDiff I (range x)) J = E' \ range x := by
        ext z; simp only [Set.mem_symmDiff, mem_sdiff, E']
        by_cases hzO : z ∈ range x
        · have hzE' := hO_sub hzO; dsimp only [E'] at hzE'
          simp only [Set.mem_symmDiff] at hzE'
          simp only [hzO, not_true_eq_false, and_false, iff_false]; tauto
        · simp [hzO]
      have hlt_card : (symmDiff (symmDiff I (range x)) J).ncard < m := by
        rw [hsd_eq, ncard_sdiff hO_sub hO.finite, ← hm]
        have hpos := (ncard_pos hO.finite).mpr (range_nonempty x)
        have hle := ncard_le_ncard hO_sub hE'fin
        dsimp only [E'] at hle ⊢; omega
      exact (ih _ hlt_card (symmDiff I (range x)) hI'M hI'N
        ((hIfin.union hO.finite).subset symmDiff_subset_union) (hII'.symm.trans hIJ) rfl).head hO

end SwitchCycleReachable

/-! ### 4. Digraph Reachability Invariance -/

section ReachabilityInvariance

variable {α : Type*} {M N : Matroid α} {I J O F : Set α}

private lemma no_exchangeArc_leaving_symmDiff_of_subset (hE : M.E = N.E) (hIM : M.Indep I)
    (hIN : N.Indep I) (hO : IsSwitchingCycle M N I O) (hFE : F ⊆ M.E) (hOF : O ⊆ F)
    (hno : ∀ u ∈ F, ∀ v, M.exchangeArc N I u v → v ∈ F) :
    ∀ u ∈ F, ∀ v, M.exchangeArc N (symmDiff I O) u v → v ∈ F := by
  let J := symmDiff I O
  let M₁ := M ↾ F
  let N₁ := (N ／ (I \ F)) ↾ F
  have hFI_N : F ⊆ (N ／ (I \ F)).E := subset_sdiff.mpr ⟨hE ▸ hFE, disjoint_sdiff_right⟩
  have hIF_union : (I ∩ F) ∪ (I \ F) = I := inter_union_sdiff I F
  have hIF_M : M₁.Indep (I ∩ F) := ⟨hIM.inter_right F, inter_subset_right⟩
  have hIF_N : N₁.Indep (I ∩ F) :=
    ⟨(hIN.sdiff F).contract_indep_iff.mpr
      ⟨disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2,
        by simpa [hIF_union] using hIN⟩, inter_subset_right⟩
  have hM_fund : ∀ u ∈ F \ I, u ∈ M.closure I → M.fundCircuit u I \ {u} ⊆ I ∩ F := by
    intro u ⟨huF, huI⟩ hucl z ⟨hzC, hzu⟩
    have hzI := (M.fundCircuit_subset_insert u I hzC).resolve_left hzu
    exact ⟨hzI, hno u huF z ((exchangeArc_iff_of_notMem huI).mpr ⟨⟨hFE huF, huI⟩, hzI, hucl, hzC⟩)⟩
  have hM_cl_eq : M.closure I ∩ F = M.closure (I ∩ F) ∩ F := by
    refine Subset.antisymm (fun u ⟨hucl, huF⟩ ↦ ⟨?_, huF⟩)
      (inter_subset_inter_left F (M.closure_subset_closure inter_subset_left))
    by_cases huI : u ∈ I
    · exact M.mem_closure_of_mem ⟨huI, huF⟩
    · exact (mem_closure_and_fundCircuit_eq_of_sdiff_sub hIM hIF_M.1 hucl huI
        (hM_fund u ⟨huF, huI⟩ hucl)).1
  have hN_cl_eq : N.closure I \ F = N.closure (I \ F) \ F := by
    refine Subset.antisymm (fun v ⟨hvcl, hvF⟩ ↦ ⟨?_, hvF⟩)
      (sdiff_subset_sdiff_left (N.closure_subset_closure sdiff_subset))
    by_cases hvI : v ∈ I
    · exact N.mem_closure_of_mem ⟨hvI, hvF⟩
    · have hsub : N.fundCircuit v I \ {v} ⊆ I \ F := fun u ⟨huC, huv⟩ ↦
        have huI := (N.fundCircuit_subset_insert v I huC).resolve_left huv
        ⟨huI, fun huF ↦ hvF (hno u huF v
          ((exchangeArc_iff_of_mem huI).mpr ⟨⟨N.closure_subset_ground I hvcl, hvI⟩, hvcl, huC⟩))⟩
      exact N.closure_subset_closure hsub
        ((hIN.fundCircuit_isCircuit hvcl hvI).mem_closure_sdiff_singleton_of_mem
          (N.mem_fundCircuit v I))
  have harc_eq : ∀ u ∈ F, ∀ v ∈ F, M₁.exchangeArc N₁ (I ∩ F) u v ↔ M.exchangeArc N I u v := by
    intro u huF v hvF
    by_cases huI : u ∈ I
    · have huI' : u ∈ I ∩ F := ⟨huI, huF⟩
      rw [exchangeArc_iff_of_mem huI', exchangeArc_iff_of_mem huI]
      have hN₁_cl : N₁.closure (I ∩ F) = N.closure I ∩ F := by
        dsimp only [N₁]
        rw [restrict_closure_eq _ inter_subset_right hFI_N, contract_closure_eq, hIF_union]
        ext z; simp only [mem_inter_iff, mem_sdiff]; tauto
      by_cases hvI : v ∈ I
      · simp [hvI, show v ∈ I ∩ F from ⟨hvI, hvF⟩]
      · have hvI' : v ∉ I ∩ F := fun h ↦ hvI h.1
        have hvNE₁ : v ∈ N₁.E := hvF
        have hvcl_iff : v ∈ N₁.closure (I ∩ F) ↔ v ∈ N.closure I := by
          rw [hN₁_cl, mem_inter_iff, and_iff_left hvF]
        simp only [hvNE₁, mem_sdiff, hvI', not_false_eq_true, and_self, hvcl_iff, hE ▸ hFE hvF,
          hvI, true_and, and_congr_right_iff]
        intro hvcl
        rw [hIF_N.mem_fundCircuit_iff (hvcl_iff.mpr hvcl) hvI', hIN.mem_fundCircuit_iff hvcl hvI]
        have hsub : insert v (I ∩ F) \ {u} ⊆ F :=
          sdiff_subset.trans (insert_subset hvF inter_subset_right)
        dsimp only [N₁]
        rw [restrict_indep_iff, and_iff_left hsub, (hIN.sdiff F).contract_indep_iff,
          and_iff_right (disjoint_of_subset_left hsub disjoint_sdiff_right)]
        have hunion : (insert v (I ∩ F) \ {u}) ∪ (I \ F) = insert v I \ {u} := by
          ext z; simp only [mem_union, mem_sdiff, mem_inter_iff, mem_insert_iff, mem_singleton_iff]
          by_cases hzu : z = u
          · subst hzu; simp [huF]
          · by_cases hzv : z = v
            · subst hzv; simp [hzu, hvF]
            · simp [hzu, hzv]; tauto
        rw [hunion]
    · have huI' : u ∉ I ∩ F := fun h ↦ huI h.1
      rw [exchangeArc_iff_of_notMem huI', exchangeArc_iff_of_notMem huI]
      have hM₁_cl : M₁.closure (I ∩ F) = M.closure I ∩ F := by
        dsimp only [M₁]; rw [restrict_closure_eq _ inter_subset_right hFE, ← hM_cl_eq]
      by_cases hvI : v ∈ I
      · have huME₁ : u ∈ M₁.E := huF
        have hucl_iff : u ∈ M₁.closure (I ∩ F) ↔ u ∈ M.closure I := by
          rw [hM₁_cl, mem_inter_iff, and_iff_left huF]
        simp only [huME₁, mem_sdiff, huI', not_false_eq_true, and_self,
          show v ∈ I ∩ F from ⟨hvI, hvF⟩, hucl_iff, hFE huF, huI, hvI, true_and,
          and_congr_right_iff]
        intro hucl
        have hfeq := (mem_closure_and_fundCircuit_eq_of_sdiff_sub hIM hIF_M.1 hucl huI
          (hM_fund u ⟨huF, huI⟩ hucl)).2
        rw [show M₁.fundCircuit u (I ∩ F) = M.fundCircuit u (I ∩ F) from
          fundCircuit_restrict inter_subset_right huF hFE, hfeq]
      · simp [hvI, show v ∉ I ∩ F from fun h ↦ hvI h.1]
  have hO₁ : IsSwitchingCycle M₁ N₁ (I ∩ F) O := by
    obtain ⟨n, x, hxinj, rfl, hx0, harc⟩ := hO
    exact ⟨n, x, hxinj, rfl, fun h ↦ hx0 h.1, fun i j ↦
      (harc_eq _ (hOF (mem_range_self i)) _ (hOF (mem_range_self j))).trans (harc i j)⟩
  obtain ⟨hJM, hJN, hIJ⟩ := hO.symmDiff_indep_equiv hIM hIN
  obtain ⟨-, -, hIF_equiv⟩ := hO₁.symmDiff_indep_equiv hIF_M hIF_N
  have hJ_inter : symmDiff (I ∩ F) O = J ∩ F := by
    ext z; simp only [J, Set.mem_symmDiff, mem_inter_iff]; by_cases hzF : z ∈ F
    · simp [hzF]
    · simp [hzF, show z ∉ O from fun h ↦ hzF (hOF h)]
  have hJ_sdiff : J \ F = I \ F := by
    ext z; simp only [J, mem_sdiff, Set.mem_symmDiff]; by_cases hzF : z ∈ F
    · simp [hzF]
    · simp [hzF, show z ∉ O from fun h ↦ hzF (hOF h)]
  have hMJ_cl_eq : M.closure J ∩ F = M.closure (J ∩ F) ∩ F := by
    rw [← hIJ.closure_left_eq, hM_cl_eq]
    have h1 : M₁.closure (I ∩ F) = M₁.closure (symmDiff (I ∩ F) O) := hIF_equiv.closure_left_eq
    dsimp only [M₁] at h1
    rwa [restrict_closure_eq _ inter_subset_right hFE, hJ_inter,
      restrict_closure_eq _ inter_subset_right hFE] at h1
  have hNJ_cl_eq : N.closure J \ F = N.closure (J \ F) \ F := by
    rw [← hIJ.closure_right_eq, hN_cl_eq, hJ_sdiff]
  intro u huF v harc
  by_cases huJ : u ∈ J
  · by_contra hvF
    obtain ⟨⟨_, hvJ⟩, hvcl, huC⟩ := (exchangeArc_iff_of_mem huJ).mp harc
    have hvcl' : v ∈ N.closure (J \ F) := (hNJ_cl_eq ▸ ⟨hvcl, hvF⟩ : v ∈ N.closure (J \ F) \ F).1
    have hCeq :=
      ((hJN.sdiff F).fundCircuit_isCircuit hvcl' fun h ↦ hvJ h.1).eq_fundCircuit_of_subset
        hJN (N.fundCircuit_subset_insert v (J \ F) |>.trans (insert_subset_insert sdiff_subset))
    exact ((N.fundCircuit_subset_insert v (J \ F) (hCeq ▸ huC)).resolve_left
      fun huv ↦ hvF (huv ▸ huF)).2 huF
  · obtain ⟨-, hvJ, hucl, huC⟩ := (exchangeArc_iff_of_notMem huJ).mp harc
    have hucl' : u ∈ M.closure (J ∩ F) := (hMJ_cl_eq ▸ ⟨hucl, huF⟩ : u ∈ M.closure (J ∩ F) ∩ F).1
    have hCeq :=
      ((hJM.inter_right F).fundCircuit_isCircuit hucl' fun h ↦ huJ h.1).eq_fundCircuit_of_subset
        hJM
        (M.fundCircuit_subset_insert u (J ∩ F) |>.trans (insert_subset_insert inter_subset_left))
    exact ((M.fundCircuit_subset_insert u (J ∩ F) (hCeq ▸ huC)).resolve_left
      fun hvu ↦ huJ (hvu ▸ hvJ)).2

/-- Cut-closure invariance under one switching cycle: if no arc of `D(I)` leaves `F`, then
no arc of `D(symmDiff I O)` leaves `F`. -/
theorem no_exchangeArc_leaving_symmDiff_of_isSwitchingCycle (hE : M.E = N.E) (hIM : M.Indep I)
    (hIN : N.Indep I) (hO : IsSwitchingCycle M N I O)
    (hno : ∀ u ∈ F, ∀ v, M.exchangeArc N I u v → v ∈ F) :
    ∀ u ∈ F, ∀ v, M.exchangeArc N (symmDiff I O) u v → v ∈ F := by
  let F₀ := F ∩ M.E
  have hF₀E : F₀ ⊆ M.E := inter_subset_right
  have hno₀ : ∀ u ∈ F₀, ∀ v, M.exchangeArc N I u v → v ∈ F₀ := fun u ⟨huF, _⟩ v harc ↦
    ⟨hno u huF v harc, harc.right_mem_ground hE hIM.subset_ground⟩
  obtain ⟨hJM, -, -⟩ := hO.symmDiff_indep_equiv hIM hIN
  suffices hcut : ∀ u ∈ F₀, ∀ v, M.exchangeArc N (symmDiff I O) u v → v ∈ F₀ from
    fun u huF v harc ↦ (hcut u ⟨huF, harc.left_mem_ground hJM.subset_ground⟩ v harc).1
  by_cases hhit : ∃ z ∈ O, z ∈ F₀
  · obtain ⟨z, hzO, hzF⟩ := hhit
    have hOF₀ : O ⊆ F₀ := by
      obtain ⟨n, x, _, rfl, _, harc⟩ := hO; obtain ⟨i₀, rfl⟩ := hzO
      have hwalk : ∀ t : ℕ, x ⟨((i₀ : ℕ) + t) % (2 * n + 2), Nat.mod_lt _ (by omega)⟩ ∈ F₀ := by
        intro t; induction t with
        | zero => simpa [Nat.mod_eq_of_lt i₀.2] using hzF
        | succ t ih =>
          exact hno₀ _ ih _ ((harc _ _).mpr (by
            dsimp only; rw [← Nat.add_mod_mod i₀.1 (t + 1) (2 * n + 2)]
            exact (add_mod_succ_mod (m := 2 * n + 2) (a := i₀.1) (b := t)).symm))
      rintro _ ⟨j, rfl⟩
      convert hwalk (j.1 + (2 * n + 2) - i₀.1) using 2
      exact Fin.ext (by
        dsimp only
        rw [show (i₀ : ℕ) + (j.1 + (2 * n + 2) - i₀.1) = j.1 + (2 * n + 2) by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt j.2])
    exact no_exchangeArc_leaving_symmDiff_of_subset hE hIM hIN hO hF₀E hOF₀ hno₀
  · have hOF₁ : O ⊆ M.E \ F₀ := fun z hzO ↦
      ⟨hO.subset_ground_left hIM.subset_ground hzO, fun hzF ↦ hhit ⟨z, hzO, hzF⟩⟩
    have hno₁ : ∀ u ∈ M.E \ F₀, ∀ v, N.exchangeArc M I u v → v ∈ M.E \ F₀ := by
      rintro u ⟨-, huF⟩ v harc
      have harc' : M.exchangeArc N I v u := exchangeArc_swap.mp harc
      exact ⟨harc'.left_mem_ground hIM.subset_ground, fun hvF ↦ huF (hno₀ v hvF u harc')⟩
    have hcut₁ := no_exchangeArc_leaving_symmDiff_of_subset hE.symm hIN hIM hO.symm
      (hE ▸ sdiff_subset) hOF₁ hno₁
    intro u huF₀ v harc
    by_contra hvF₀
    exact (hcut₁ v ⟨harc.right_mem_ground hE hJM.subset_ground, hvF₀⟩ u
      (exchangeArc_swap.mpr harc)).2 huF₀

/-- Cut-closure invariance under `SwitchCycleReachable`. -/
lemma no_exchangeArc_leaving_of_switchCycleReachable (hE : M.E = N.E) (hIM : M.Indep I)
    (hIN : N.Indep I) (hIJ : SwitchCycleReachable M N I J)
    (hno : ∀ u ∈ F, ∀ v, M.exchangeArc N I u v → v ∈ F) :
    ∀ u ∈ F, ∀ v, M.exchangeArc N J u v → v ∈ F := by
  induction hIJ with
  | refl => exact hno
  | step hIK hO hKJ ih =>
    subst hKJ; obtain ⟨hKM, hKN, -⟩ := hIK.indep_equiv hIM hIN
    exact no_exchangeArc_leaving_symmDiff_of_isSwitchingCycle hE hKM hKN hO ih

/-- Span equivalence preserves directed reachability in Edmonds' auxiliary exchange digraph
`D(I)`. -/
theorem reachability_of_spanEquiv (hE : M.E = N.E) (hIM : M.Indep I) (hIN : N.Indep I)
    (hIfin : I.Finite) (hJM : M.Indep J) (hJN : N.Indep J) (hJfin : J.Finite)
    (hIJ : SpanEquiv M N I J) (x y : α) :
    Relation.ReflTransGen (M.exchangeArc N I) x y ↔
      Relation.ReflTransGen (M.exchangeArc N J) x y := by
  suffices hdir : ∀ A B : Set α, M.Indep A → N.Indep A → A.Finite → M.Indep B → N.Indep B →
      B.Finite → SpanEquiv M N A B → ∀ z, Relation.ReflTransGen (M.exchangeArc N B) x z →
        Relation.ReflTransGen (M.exchangeArc N A) x z from
    ⟨fun h ↦ hdir J I hJM hJN hJfin hIM hIN hIfin hIJ.symm y h,
      fun h ↦ hdir I J hIM hIN hIfin hJM hJN hJfin hIJ y h⟩
  intro A B hAM hAN hAfin hBM hBN hBfin hAB z hxz
  by_cases hxM : x ∈ M.E
  · have hAB_reach := (spanEquiv_iff_switchCycleReachable hAM hAN hAfin hBM hBN hBfin).mp hAB
    have hnoA : ∀ u ∈ M.exchangeReachable N A x, ∀ v, M.exchangeArc N A u v →
        v ∈ M.exchangeReachable N A x := fun u hu v huv ↦ by
      rw [← exchangeReachableSet_singleton] at hu ⊢
      exact mem_exchangeReachableSet_of_exchangeArc hE hAM.subset_ground hu huv
    have hnoB := no_exchangeArc_leaving_of_switchCycleReachable hE hAM hAN hAB_reach hnoA
    have hzA : z ∈ M.exchangeReachable N A x := by
      induction hxz with
      | refl =>
        rw [← exchangeReachableSet_singleton]
        exact subset_exchangeReachableSet (singleton_subset_iff.mpr hxM) rfl
      | tail _ hstep ih => exact hnoB _ ih _ hstep
    exact hzA.2
  · rcases hxz.cases_head with rfl | ⟨_, hxw, _⟩
    · exact .refl
    · exact absurd (hxw.left_mem_ground hBM.subset_ground) hxM

/-- Span equivalence preserves the reachable vertex set `M.exchangeReachable N I x`. -/
theorem exchangeReachable_eq_of_spanEquiv (hE : M.E = N.E) (hIM : M.Indep I)
    (hIN : N.Indep I) (hIfin : I.Finite) (hJM : M.Indep J) (hJN : N.Indep J) (hJfin : J.Finite)
    (hIJ : SpanEquiv M N I J) (x : α) :
    M.exchangeReachable N I x = M.exchangeReachable N J x := by
  ext y; simp only [mem_exchangeReachable_iff]
  exact and_congr_right fun _ ↦ reachability_of_spanEquiv hE hIM hIN hIfin hJM hJN hJfin hIJ x y

/-- Span equivalence preserves the set-sourced reachable set `exchangeReachableSet M N I X`. -/
theorem exchangeReachableSet_eq_of_spanEquiv (hE : M.E = N.E) (hIM : M.Indep I)
    (hIN : N.Indep I) (hIfin : I.Finite) (hJM : M.Indep J) (hJN : N.Indep J) (hJfin : J.Finite)
    (hIJ : SpanEquiv M N I J) (X : Set α) :
    exchangeReachableSet M N I X = exchangeReachableSet M N J X := by
  ext y; simp only [mem_exchangeReachableSet_iff]
  exact and_congr_right fun _ ↦ exists_congr fun x ↦ and_congr_right fun _ ↦
    reachability_of_spanEquiv hE hIM hIN hIfin hJM hJN hJfin hIJ x y

end ReachabilityInvariance

/-! ### 5. Equivalence-Class Augmentations `𝒜([I])` and Poset Characterization -/

section ClassAugmentations

variable {α : Type*} {M N : Matroid α} {I J K P Q : Set α}

private lemma exists_walk_of_reflTransGen {x y : α}
    (hxy : Relation.ReflTransGen (M.exchangeArc N I) x y) :
    ∃ (m : ℕ) (z : Fin (m + 1) → α), z 0 = x ∧ z ⟨m, by omega⟩ = y ∧
      ∀ k : Fin m, M.exchangeArc N I (z k.castSucc) (z k.succ) := by
  induction hxy with
  | refl => exact ⟨0, fun _ ↦ x, rfl, rfl, Fin.elim0⟩
  | @tail b c _ hbc ih =>
    obtain ⟨m, z, hz0, hzm, hwalk⟩ := ih
    let z' : Fin (m + 2) → α := fun i ↦ if hi : (i : ℕ) ≤ m then z ⟨i, by omega⟩ else c
    refine ⟨m + 1, z', by simp [z', hz0], by simp [z'], fun k ↦ ?_⟩
    by_cases hk : (k : ℕ) < m
    · simpa [z', le_of_lt hk, show (k : ℕ) + 1 ≤ m by omega] using hwalk ⟨k, hk⟩
    · have hkeq : (k : ℕ) = m := by omega
      simpa [z', hkeq, hzm, show ¬ ((k : ℕ) + 1 ≤ m) by omega] using hbc

private lemma exists_isAugmentingPath_endpoints_of_reflTransGen (hE : M.E = N.E)
    (hIM : M.Indep I) (hIN : N.Indep I) {x y : α}
    (hx : x ∈ M.E \ N.closure I) (hy : y ∈ M.E \ M.closure I)
    (hxy : Relation.ReflTransGen (M.exchangeArc N I) x y) :
    ∃ (P : Set α) (hP : M.IsAugmentingPath N I P),
      Matroid.augmentingPathStart hP = x ∧ Matroid.augmentingPathEnd hP = y := by
  classical
  have hx_notI : x ∉ I := fun h ↦ hx.2 (N.subset_closure I hIN.subset_ground h)
  have hy_notI : y ∉ I := fun h ↦ hy.2 (M.subset_closure I hIM.subset_ground h)
  obtain ⟨m, z0, hz0, hzm, hwalk⟩ := exists_walk_of_reflTransGen hxy
  have hpar := walk_parity_iff hwalk m (by omega); rw [hz0, hzm] at hpar
  have hm_even : Even m := by by_contra hnot; simp [hx_notI, hy_notI, hnot] at hpar
  obtain ⟨n₁, hn₁⟩ := hm_even
  have hm_eq : m = 2 * n₁ := by omega
  subst hm_eq
  have hex : ∃ n : ℕ, ∃ z : Fin (2 * n + 1) → α, z 0 = x ∧ z ⟨2 * n, by omega⟩ = y ∧
      ∀ k : Fin (2 * n), M.exchangeArc N I (z k.castSucc) (z k.succ) := ⟨n₁, z0, hz0, hzm, hwalk⟩
  let n₀ := Nat.find hex; obtain ⟨z, hz0, hzlast, hzwalk⟩ := Nat.find_spec hex
  have hcut : ∀ d : ℕ, 0 < d → d ≤ n₀ → ∀ (a : ℕ) (ha : a + 2 * d ≤ 2 * (Nat.find hex)),
      ((a + 2 * d = 2 * (Nat.find hex) ∧ z ⟨a, by omega⟩ = y) ∨
        ∃ hb : a + 2 * d + 1 < 2 * (Nat.find hex) + 1,
          M.exchangeArc N I (z ⟨a, by omega⟩) (z ⟨a + 2 * d + 1, hb⟩)) → False := by
    intro d hd hdn a ha hcond; let m := n₀ - d
    let w : Fin (2 * m + 1) → α := fun i ↦
      if (i : ℕ) ≤ a then z ⟨i.1, by omega⟩ else z ⟨i.1 + 2 * d, by omega⟩
    have hw_last : w ⟨2 * m, by omega⟩ = y := by
      dsimp only [w, m, n₀] at *; split_ifs with h
      · rcases hcond with ⟨ha_end, hza⟩ | ⟨hb, -⟩
        · convert hza using 2; exact Fin.ext (by dsimp only; omega)
        · omega
      · convert hzlast using 2; exact Fin.ext (by dsimp only; omega)
    refine Nat.find_min hex (by omega : m < n₀) ⟨w, by simp [w, hz0], hw_last, fun k ↦ ?_⟩
    dsimp only [w] at *; split_ifs with h1 h2 h2
    · exact hzwalk ⟨k.1, by omega⟩
    · have hka : (k : ℕ) = a := by simp only [Fin.val_castSucc, Fin.val_succ] at h1 h2; omega
      rcases hcond with ⟨ha_end, -⟩ | ⟨hb, harc⟩
      · dsimp only [m, n₀] at *; omega
      · convert harc using 2
        · exact Fin.ext (by simp only [Fin.val_castSucc, hka])
        · exact Fin.ext (by simp only [Fin.val_succ]; omega)
    · exfalso; simp only [Fin.val_castSucc, Fin.val_succ] at h1 h2; omega
    · convert hzwalk ⟨k.1 + 2 * d, by dsimp only [m, n₀] at *; omega⟩ using 2
      · exact Fin.ext (by simp only [Fin.val_castSucc])
      · exact Fin.ext (by simp only [Fin.val_succ]; omega)
  have hz_inj : Function.Injective z := by
    suffices hdir : ∀ a b : Fin (2 * n₀ + 1), (a : ℕ) < (b : ℕ) → z a ≠ z b from fun a b hab ↦
      by_contra fun hne ↦ (lt_or_gt_of_ne (Fin.val_ne_of_ne hne)).elim
        (fun h ↦ hdir a b h hab) fun h ↦ hdir b a h hab.symm
    intro a b hlt hab
    have hpar_a := walk_parity_iff hzwalk a.1 a.2
    have hpar_b := walk_parity_iff hzwalk b.1 b.2; rw [hab] at hpar_a
    obtain ⟨d, hd⟩ := (Nat.even_sub (le_of_lt hlt)).mpr (by tauto)
    by_cases hbend : (b : ℕ) = 2 * n₀
    · exact hcut d (by omega) (by omega) a.1 (by omega)
        (Or.inl ⟨by omega, hab.trans ((congrArg z (Fin.ext hbend)).trans hzlast)⟩)
    · refine hcut d (by omega) (by omega) a.1 (by omega) (Or.inr ⟨by omega, ?_⟩)
      convert hab ▸ hzwalk ⟨b.1, by omega⟩ using 2
      exact Fin.ext (by dsimp only [Fin.val_succ]; omega)
  have hz_nojump : ∀ i j : Fin (2 * n₀ + 1), (i : ℕ) + 1 < (j : ℕ) →
      ¬ M.exchangeArc N I (z i) (z j) := by
    intro i j hij harc
    have hpar_i := walk_parity_iff hzwalk i.1 i.2
    have hpar_j := walk_parity_iff hzwalk j.1 j.2; have hdiff := harc.mem_iff_notMem
    have hodd : Odd ((j : ℕ) - (i : ℕ)) := Nat.not_even_iff_odd.mp fun hev ↦ by
      rw [Nat.even_sub (by omega)] at hev; tauto
    obtain ⟨d, hd⟩ := hodd
    refine hcut d (by omega) (by omega) i.1 (by omega)
      (Or.inr ⟨show (i : ℕ) + 2 * d + 1 < 2 * Nat.find hex + 1 by omega, ?_⟩)
    convert harc using 2; exact Fin.ext (by dsimp only; omega)
  have hz_chain : M.IsAugmentingChain N I z := ⟨hz_inj, hz0.symm ▸ hx, hzlast.symm ▸ hy, hzwalk⟩
  have hP := isAugmentingPath_of_isAugmentingChain_no_jump hE hIM.subset_ground hz_chain hz_nojump
  exact ⟨range z, hP,
    (hP.augmentingPathStart_eq_of_chain hE hIM.subset_ground hz_chain rfl).trans hz0,
    (hP.augmentingPathEnd_eq_of_chain hE hIM.subset_ground hz_chain rfl).trans hzlast⟩

/-- Span equivalence preserves the pairs `(x, y)` admitting an `xy`-augmenting path. -/
theorem exists_augPath_endpoints_iff_of_spanEquiv (hE : M.E = N.E) (hIM : M.Indep I)
    (hIN : N.Indep I) (hIfin : I.Finite) (hJM : M.Indep J) (hJN : N.Indep J) (hJfin : J.Finite)
    (hIJ : SpanEquiv M N I J) (x y : α) :
    (∃ (P : Set α) (hP : M.IsAugmentingPath N I P),
      Matroid.augmentingPathStart hP = x ∧ Matroid.augmentingPathEnd hP = y) ↔
    (∃ (Q : Set α) (hQ : M.IsAugmentingPath N J Q),
      Matroid.augmentingPathStart hQ = x ∧ Matroid.augmentingPathEnd hQ = y) := by
  suffices hdir : ∀ A B : Set α, M.Indep A → N.Indep A → A.Finite → M.Indep B → N.Indep B →
      B.Finite → SpanEquiv M N A B →
      (∃ (P : Set α) (hP : M.IsAugmentingPath N A P),
        Matroid.augmentingPathStart hP = x ∧ Matroid.augmentingPathEnd hP = y) →
      (∃ (Q : Set α) (hQ : M.IsAugmentingPath N B Q),
        Matroid.augmentingPathStart hQ = x ∧ Matroid.augmentingPathEnd hQ = y) from
    ⟨hdir I J hIM hIN hIfin hJM hJN hJfin hIJ, hdir J I hJM hJN hJfin hIM hIN hIfin hIJ.symm⟩
  rintro A B hAM hAN hAfin hBM hBN hBfin hAB ⟨P, hP, rfl, rfl⟩
  obtain ⟨n, z, hz, rfl⟩ := hP.exists_chain
  have hreach : ∀ k : ℕ, (hk : k ≤ 2 * n) →
      Relation.ReflTransGen (M.exchangeArc N A) (z 0) (z ⟨k, by omega⟩) := fun k ↦ by
    induction k with
    | zero => intro _; exact .refl
    | succ k ih => intro hk; exact (ih (by omega)).tail (hz.exchangeArc_step ⟨k, by omega⟩)
  have hreach' : Relation.ReflTransGen (M.exchangeArc N B)
      (Matroid.augmentingPathStart hP) (Matroid.augmentingPathEnd hP) := by
    rw [hP.augmentingPathStart_eq_of_chain hE hAM.subset_ground hz rfl,
      hP.augmentingPathEnd_eq_of_chain hE hAM.subset_ground hz rfl]
    exact (reachability_of_spanEquiv hE hAM hAN hAfin hBM hBN hBfin hAB _ _).mp
      (hreach (2 * n) le_rfl)
  exact exists_isAugmentingPath_endpoints_of_reflTransGen hE hBM hBN
    (by simpa [hAB.closure_right_eq] using (Matroid.augmentingPathStart_mem hP).2)
    (by simpa [hAB.closure_left_eq] using (Matroid.augmentingPathEnd_mem hP).2) hreach'

/-- Augmenting span-equivalent sets `I ~ J` along augmenting paths with the same endpoints `(x, y)`
produces span-equivalent sets `symmDiff I P ~ symmDiff J Q`. -/
theorem spanEquiv_symmDiff_augPath_of_spanEquiv (hE : M.E = N.E) (hIM : M.Indep I)
    (hIN : N.Indep I) (hJM : M.Indep J) (hJN : N.Indep J) (hIJ : SpanEquiv M N I J)
    (hP : M.IsAugmentingPath N I P) (hQ : M.IsAugmentingPath N J Q)
    (hstart : Matroid.augmentingPathStart hP = Matroid.augmentingPathStart hQ)
    (hend : Matroid.augmentingPathEnd hP = Matroid.augmentingPathEnd hQ) :
    SpanEquiv M N (symmDiff I P) (symmDiff J Q) := by
  obtain ⟨hPM, hPN, hPMcl, hPNcl⟩ := augPath_symmDiff hE hIM hIN hP
  obtain ⟨hQM, hQN, hQMcl, hQNcl⟩ := augPath_symmDiff hE hJM hJN hQ
  have hM : M.closure (symmDiff I P) = M.closure (symmDiff J Q) :=
    by rw [hPMcl, hQMcl, hend, ← closure_insert_congr_right hIJ.closure_left_eq]
  have hN : N.closure (symmDiff I P) = N.closure (symmDiff J Q) :=
    by rw [hPNcl, hQNcl, hstart, ← closure_insert_congr_right hIJ.closure_right_eq]
  exact ⟨subset_inter (hM ▸ M.subset_closure _ hPM.subset_ground)
      (hN ▸ N.subset_closure _ hPN.subset_ground),
    subset_inter (hM.symm ▸ M.subset_closure _ hQM.subset_ground)
      (hN.symm ▸ N.subset_closure _ hQN.subset_ground)⟩

/-- `ClassAugXYStep M N C₁ C₂ x y` holds when `C₂` is obtained from `C₁` by `xy`-augmentation. -/
def ClassAugXYStep (M N : Matroid α) (C₁ C₂ : SpanClass M N) (x y : α) : Prop :=
  ∃ (I : FinCommonIndep M N) (P : Set α) (hP : M.IsAugmentingPath N I.1 P)
    (hJM : M.Indep (symmDiff I.1 P)) (hJN : N.Indep (symmDiff I.1 P))
    (hJfin : (symmDiff I.1 P).Finite), (⟦I⟧ : SpanClass M N) = C₁ ∧
    Matroid.augmentingPathStart hP = x ∧ Matroid.augmentingPathEnd hP = y ∧
    (⟦⟨symmDiff I.1 P, hJM, hJN, hJfin⟩⟧ : SpanClass M N) = C₂

/-- `ClassAugXYStep` is independent of representative choice in `C₁`. -/
lemma classAugXYStep_mk_iff (hE : M.E = N.E) (I : FinCommonIndep M N) (C₂ : SpanClass M N)
    (x y : α) :
    ClassAugXYStep M N (⟦I⟧ : SpanClass M N) C₂ x y ↔
      ∃ (P : Set α) (hP : M.IsAugmentingPath N I.1 P),
        Matroid.augmentingPathStart hP = x ∧ Matroid.augmentingPathEnd hP = y ∧
        (⟦⟨symmDiff I.1 P, hP.indep_symmDiff_left hE I.indep_left,
          hP.indep_symmDiff_right hE I.indep_right,
          (I.finite.union hP.finite).subset symmDiff_subset_union⟩⟧ : SpanClass M N) = C₂ := by
  refine ⟨?_, fun ⟨P, hP, hx, hy, hC⟩ ↦ hC ▸ ⟨I, P, hP, _, _, _, rfl, hx, hy, rfl⟩⟩
  rintro ⟨I', P', hP', _, _, _, hI', hx, hy, rfl⟩
  have hII' : SpanEquiv M N I.1 I'.1 := SpanClass.mk_eq_mk_iff.mp hI'.symm
  obtain ⟨P, hP, hxP, hyP⟩ := (exists_augPath_endpoints_iff_of_spanEquiv hE I.indep_left
    I.indep_right I.finite I'.indep_left I'.indep_right I'.finite hII' x y).mpr ⟨P', hP', hx, hy⟩
  exact ⟨P, hP, hxP, hyP, SpanClass.mk_eq_mk_iff.mpr (spanEquiv_symmDiff_augPath_of_spanEquiv hE
    I.indep_left I.indep_right I'.indep_left I'.indep_right hII' hP hP'
    (hxP.trans hx.symm) (hyP.trans hy.symm))⟩

/-- Uniqueness of the `xy`-augmentation `[I] + xy` on equivalence classes. -/
lemma ClassAugXYStep.unique (hE : M.E = N.E) {C₁ C₂ C₃ : SpanClass M N} {x y : α}
    (h₂ : ClassAugXYStep M N C₁ C₂ x y) (h₃ : ClassAugXYStep M N C₁ C₃ x y) : C₂ = C₃ := by
  induction C₁ using Quotient.ind with
  | _ I =>
    obtain ⟨P, hP, hxP, hyP, rfl⟩ := (classAugXYStep_mk_iff hE I C₂ x y).mp h₂
    obtain ⟨Q, hQ, hxQ, hyQ, rfl⟩ := (classAugXYStep_mk_iff hE I C₃ x y).mp h₃
    exact SpanClass.mk_eq_mk_iff.mpr (spanEquiv_symmDiff_augPath_of_spanEquiv hE I.indep_left
      I.indep_right I.indep_left I.indep_right (SpanClass.mk_eq_mk_iff.mp rfl)
      hP hQ (hxP.trans hxQ.symm) (hyP.trans hyQ.symm))

/-- `ClassAugXStep M N C₁ C₂ x` holds when `C₂` is an `x`-augmentation of `C₁`. -/
def ClassAugXStep (M N : Matroid α) (C₁ C₂ : SpanClass M N) (x : α) : Prop :=
  ∃ y, ClassAugXYStep M N C₁ C₂ x y

/-- `ClassIterAugReachable M N C₁ C₂` holds when `C₂ ∈ 𝒜(C₁)` is obtainable by a finite sequence
of equivalence-class augmentations starting from `C₁`. -/
inductive ClassIterAugReachable (M N : Matroid α) : SpanClass M N → SpanClass M N → Prop
  | refl {C : SpanClass M N} : ClassIterAugReachable M N C C
  | step {C₁ C₂ C₃ : SpanClass M N} {x : α} (h₁₂ : ClassIterAugReachable M N C₁ C₂)
      (h₂₃ : ClassAugXStep M N C₂ C₃ x) : ClassIterAugReachable M N C₁ C₃

/-- Transitivity of `ClassIterAugReachable`. -/
lemma ClassIterAugReachable.trans {C₁ C₂ C₃ : SpanClass M N}
    (h₁₂ : ClassIterAugReachable M N C₁ C₂) (h₂₃ : ClassIterAugReachable M N C₂ C₃) :
    ClassIterAugReachable M N C₁ C₃ := by
  induction h₂₃ with | refl => exact h₁₂ | step _ hstep ih => exact ih.step hstep

/-- Every `ClassIterAugReachable` relation respects the quotient partial order `C₁ ≤ C₂`. -/
lemma ClassIterAugReachable.le (hE : M.E = N.E) {C₁ C₂ : SpanClass M N}
    (h : ClassIterAugReachable M N C₁ C₂) : C₁ ≤ C₂ := by
  induction h with
  | refl => exact le_rfl
  | step _ h₂₃ ih =>
    refine ih.trans ?_; obtain ⟨y, I, P, hP, _, _, _, rfl, -, -, rfl⟩ := h₂₃
    exact SpanClass.mk_le_mk_iff.mpr (subset_inter
      ((M.subset_closure I.1 I.indep_left.subset_ground).trans
        ((iterAugReachable_single hP).closure_left_mono hE I.indep_left))
      ((N.subset_closure I.1 I.indep_right.subset_ground).trans
        ((iterAugReachable_single hP).closure_right_mono hE I.indep_right)))

/-- Iterated augmenting-path reachability `IterAugReachable` descends to `ClassIterAugReachable`. -/
lemma classIterAugReachable_of_iterAugReachable (hE : M.E = N.E) (I J : FinCommonIndep M N)
    (h : IterAugReachable M N I.1 J.1) : ClassIterAugReachable M N (⟦I⟧ : SpanClass M N) ⟦J⟧ := by
  suffices ∀ K : Set α, IterAugReachable M N I.1 K →
      ∀ (hKM : M.Indep K) (hKN : N.Indep K) (hKfin : K.Finite),
        ClassIterAugReachable M N (⟦I⟧ : SpanClass M N) ⟦⟨K, hKM, hKN, hKfin⟩⟧ from
    this J.1 h J.indep_left J.indep_right J.finite
  intro K hIK; induction hIK with
  | refl =>
    intro hKM hKN hKfin
    exact (SpanClass.mk_eq_mk_iff.mpr (SpanClass.mk_eq_mk_iff.mp rfl) :
      (⟦I⟧ : SpanClass M N) = ⟦⟨I.1, hKM, hKN, hKfin⟩⟧) ▸ .refl
  | step hIK' P hP hAB ih =>
    intro _ _ _; subst hAB
    have hAM := hIK'.indep_left hE I.indep_left; have hAN := hIK'.indep_right hE I.indep_right
    refine (ih hAM hAN (hIK'.finite I.finite)).step ⟨Matroid.augmentingPathEnd hP,
      (classAugXYStep_mk_iff hE ⟨_, hAM, hAN, hIK'.finite I.finite⟩ _ _ _).mpr
        ⟨P, hP, rfl, rfl, rfl⟩⟩

private lemma exchangeArc_restrict_notMem {R : Set α} (hRE : R ⊆ M.E) (hKR : K ⊆ R)
    {u v : α} (hu : u ∈ R) (huK : u ∉ K) :
    (M ↾ R).exchangeArc (N ↾ R) K u v ↔ M.exchangeArc N K u v := by
  rw [exchangeArc_iff_of_notMem huK, exchangeArc_iff_of_notMem huK]
  by_cases hvK : v ∈ K
  · have hcl : u ∈ (M ↾ R).closure K ↔ u ∈ M.closure K := by
      rw [restrict_closure_eq _ hKR hRE]; simp [hu]
    simp only [restrict_ground_eq, mem_sdiff, hu, huK, not_false_eq_true, and_self, hvK, hcl,
      hRE hu, true_and, and_congr_right_iff]
    intro _; rw [fundCircuit_restrict hKR hu hRE]
  · simp [hvK]

private lemma exchangeArc_restrict_iff {R : Set α} (hRE : R ⊆ M.E) (hE : M.E = N.E) (hKR : K ⊆ R)
    {u v : α} (hu : u ∈ R) (hv : v ∈ R) :
    (M ↾ R).exchangeArc (N ↾ R) K u v ↔ M.exchangeArc N K u v := by
  by_cases huK : u ∈ K
  · conv_lhs => rw [exchangeArc_swap]
    conv_rhs => rw [exchangeArc_swap]
    by_cases hvK : v ∈ K
    · rw [exchangeArc_iff_of_mem hvK, exchangeArc_iff_of_mem hvK]; simp [huK]
    · exact exchangeArc_restrict_notMem (hE ▸ hRE) hKR hv hvK
  · exact exchangeArc_restrict_notMem hRE hKR hu huK

private lemma isAugmentingPath_of_restrict {R : Set α} (hRE : R ⊆ M.E) (hE : M.E = N.E)
    (hKR : K ⊆ R) (hKM : M.Indep K) (hP : (M ↾ R).IsAugmentingPath (N ↾ R) K P) :
    M.IsAugmentingPath N K P := by
  obtain ⟨n, x, hx, hnojump, rfl⟩ :=
    (isAugmentingPath_iff_exists_chain_no_jump (M := M ↾ R) (N := N ↾ R) rfl hKR).mp hP
  have hxR := hx.mem_ground (M := M ↾ R) (N := N ↾ R) rfl hKR
  have hstart : x 0 ∈ M.E \ N.closure K := by
    have hs := hx.start_mem; rw [restrict_ground_eq, restrict_closure_eq _ hKR (hE ▸ hRE)] at hs
    exact ⟨hRE hs.1, fun hcl ↦ hs.2 ⟨hcl, hs.1⟩⟩
  have hend : x ⟨2 * n, by omega⟩ ∈ M.E \ M.closure K := by
    have he := hx.end_mem; rw [restrict_ground_eq, restrict_closure_eq _ hKR hRE] at he
    exact ⟨hRE he.1, fun hcl ↦ he.2 ⟨hcl, he.1⟩⟩
  refine isAugmentingPath_of_isAugmentingChain_no_jump hE hKM.subset_ground
    ⟨hx.injective, hstart, hend, fun k ↦ (exchangeArc_restrict_iff hRE hE hKR (hxR _) (hxR _)).mp
      (hx.exchangeArc_step k)⟩ fun i j hij harc ↦ hnojump i j hij
    ((exchangeArc_restrict_iff hRE hE hKR (hxR _) (hxR _)).mpr harc)

/-- If `I ⊴ J` for finite common independent sets `I` and `J`, then there exists `J' ∈ 𝒜(I)`
with `J' ~ J`. -/
theorem exists_iterAugReachable_spanEquiv_of_spanLe (hE : M.E = N.E)
    (hIM : M.Indep I) (hIN : N.Indep I) (hIfin : I.Finite)
    (hJM : M.Indep J) (hJN : N.Indep J) (hJfin : J.Finite) (hIJ : SpanLe M N I J) :
    ∃ J', IterAugReachable M N I J' ∧ SpanEquiv M N J' J := by
  let R := I ∪ J; have hRfin : R.Finite := hIfin.union hJfin
  have hRE : R ⊆ M.E := union_subset hIM.subset_ground hJM.subset_ground
  let M' := M ↾ R; let N' := N ↾ R
  have hJB_M : M'.IsBase J := Indep.isBase_of_spanning ⟨hJM, subset_union_right⟩
    ((spanning_iff_ground_subset_closure subset_union_right).mpr <| by
      rw [restrict_ground_eq, restrict_closure_eq _ subset_union_right hRE]
      exact subset_inter (union_subset (Subset.trans hIJ inter_subset_left)
        (M.subset_closure J hJM.subset_ground)) Subset.rfl)
  have hJB_N : N'.IsBase J := Indep.isBase_of_spanning ⟨hJN, subset_union_right⟩
    ((spanning_iff_ground_subset_closure subset_union_right).mpr <| by
      rw [restrict_ground_eq, restrict_closure_eq _ subset_union_right (hE ▸ hRE)]
      exact subset_inter (union_subset (Subset.trans hIJ inter_subset_right)
        (N.subset_closure J hJN.subset_ground)) Subset.rfl)
  suffices ∀ d : ℕ, ∀ K : Set α, K ⊆ R → IterAugReachable M N I K → M'.Indep K → N'.Indep K →
      R.ncard - K.ncard = d → ∃ J', IterAugReachable M N I J' ∧ SpanEquiv M N J' J from
    this (R.ncard - I.ncard) I subset_union_left .refl ⟨hIM, subset_union_left⟩
      ⟨hIN, subset_union_left⟩ rfl
  intro d; induction d using Nat.strongRecOn with
  | ind d ih =>
    intro K hKR hIK hKM' hKN' hd
    by_cases hex : ∃ P, M'.IsAugmentingPath N' K P
    · obtain ⟨P, hP'⟩ := hex; obtain ⟨n, x, hx, rfl⟩ := hP'.exists_chain
      have hP := isAugmentingPath_of_restrict hRE hE hKR hKM'.1 hP'
      have hsubR : symmDiff K (range x) ⊆ R := symmDiff_subset_union.trans
        (union_subset hKR (hx.range_subset_ground (M := M') (N := N') rfl hKR))
      have hlt : R.ncard - (symmDiff K (range x)).ncard < d := by
        have := hP.ncard_symmDiff hE (hRfin.subset hKR); have := ncard_le_ncard hsubR hRfin; omega
      exact ih _ hlt _ hsubR (hIK.step' _ hP) ⟨hP.indep_symmDiff_left hE hKM'.1, hsubR⟩
        ⟨hP.indep_symmDiff_right hE hKN'.1, hsubR⟩ rfl
    · obtain ⟨-, hbM, hbN⟩ :=
        exists_bipartition_of_not_exists_isAugmentingPath (M := M') (N := N') rfl hKM' hKN' hex
      let E_M := {y ∈ M'.E |
        ∃ x ∈ M'.E \ N'.closure K, Relation.ReflTransGen (M'.exchangeArc N' K) x y}
      have hJK_card : J.ncard ≤ K.ncard := by
        have h1 : ((J ∩ E_M).ncard : ℕ∞) ≤ (K ∩ E_M).ncard := by
          rw [(hJfin.inter_of_left E_M).cast_ncard_eq,
            ((hRfin.subset hKR).inter_of_left E_M).cast_ncard_eq]
          dsimp only [E_M]; rw [hbM.encard_eq_eRk]
          exact (hJB_M.indep.inter_right _).encard_le_eRk_of_subset inter_subset_right
        have h2 : ((J \ E_M).ncard : ℕ∞) ≤ (K \ E_M).ncard := by
          rw [hJfin.sdiff.cast_ncard_eq, (hRfin.subset hKR).sdiff.cast_ncard_eq]
          dsimp only [E_M]; rw [hbN.encard_eq_eRk]
          exact (hJB_N.indep.sdiff _).encard_le_eRk_of_subset
            (sdiff_subset_sdiff_left subset_union_right)
        rw [Nat.cast_le] at h1 h2
        rw [← ncard_inter_add_ncard_sdiff_eq_ncard J E_M hJfin,
          ← ncard_inter_add_ncard_sdiff_eq_ncard K E_M (hRfin.subset hKR)]; omega
      obtain ⟨BM, hBM, hKB_M⟩ := hKM'.exists_isBase_superset
      obtain ⟨BN, hBN, hKB_N⟩ := hKN'.exists_isBase_superset
      have hKM_base : M'.IsBase K := (eq_of_subset_of_ncard_le hKB_M
        ((hBM.ncard_eq_ncard_of_isBase hJB_M).le.trans hJK_card)
        (hRfin.subset hBM.subset_ground)) ▸ hBM
      have hKN_base : N'.IsBase K := (eq_of_subset_of_ncard_le hKB_N
        ((hBN.ncard_eq_ncard_of_isBase hJB_N).le.trans hJK_card)
        (hRfin.subset hBN.subset_ground)) ▸ hBN
      have hclM : R ⊆ M.closure K ∩ R := by
        simpa [M', restrict_ground_eq, restrict_closure_eq _ hKR hRE] using hKM_base.closure_eq.symm
      have hclN : R ⊆ N.closure K ∩ R := by
        simpa [N', restrict_ground_eq, restrict_closure_eq _ hKR (hE ▸ hRE)] using
          hKN_base.closure_eq.symm
      exact ⟨K, hIK, hKR.trans (union_subset hIJ (subset_inter
          (M.subset_closure J hJM.subset_ground) (N.subset_closure J hJN.subset_ground))),
        subset_inter ((subset_union_right.trans hclM).trans inter_subset_left)
          ((subset_union_right.trans hclN).trans inter_subset_left)⟩

/-- On equivalence classes of finite common independent sets, `[I] ≤ [J]` if and only if `[J]`
is obtainable from `[I]` by iterated equivalence-class augmentations (`[J] ∈ 𝒜([I])`). -/
theorem spanLe_iff_classIterAugReachable (hE : M.E = N.E) (I J : FinCommonIndep M N) :
    (⟦I⟧ : SpanClass M N) ≤ ⟦J⟧ ↔ ClassIterAugReachable M N (⟦I⟧ : SpanClass M N) ⟦J⟧ := by
  refine ⟨fun hIJ ↦ ?_, ClassIterAugReachable.le hE⟩
  obtain ⟨J', hIJ', hJ'J⟩ := exists_iterAugReachable_spanEquiv_of_spanLe hE I.indep_left
    I.indep_right I.finite J.indep_left J.indep_right J.finite (SpanClass.mk_le_mk_iff.mp hIJ)
  let J'box : FinCommonIndep M N :=
    ⟨J', hIJ'.indep_left hE I.indep_left, hIJ'.indep_right hE I.indep_right, hIJ'.finite I.finite⟩
  have heq : (⟦J'box⟧ : SpanClass M N) = ⟦J⟧ := SpanClass.mk_eq_mk_iff.mpr hJ'J
  simpa [heq] using classIterAugReachable_of_iterAugReachable hE I J'box hIJ'

end ClassAugmentations

end Papers.arxiv_2305_12803
