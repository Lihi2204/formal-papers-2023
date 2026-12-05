module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florent P. Baudier, Christian Rosendal,
   "Abstract embeddability ranks", arXiv:2305.13505, https://arxiv.org/abs/2305.13505, DOI:
   https://doi.org/10.1016/j.exmath.2024.125563. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.SetTheory.Ordinal.SchreierFamily
public import Mathlib.Topology.MetricSpace.Completion
public import Papers.arxiv_2305_13505.SchauderRanks
public import Papers.arxiv_2305_13505.SimpleRanks

import PaperLib.Topology.MetricSpace.Aharoni

/-!
# Schreier Universality Theorem

Formalizes Section 2.4 ("Schreier spaces") and the Introduction's main coarse universality
theorem of Baudier–Rosendal, *Abstract embeddability ranks* (`arXiv:2305.13505`,
`main.tex` lines 208–224 and 581–643): the Schreier metric
subspaces $R[\mathcal{S}_\alpha]_X$, $\mathbb{Z}[\mathcal{S}_\alpha]_{c_0}$, and
$\mathbb{Q}[\mathcal{S}_\alpha]_{c_0}$, non-additivity of $\mathbb{Z}[\mathcal{S}_0]_{c_0}$,
the ordinal rank lower bound $\omega^\alpha + 1 \le \mathrm{rk}(\mathcal{Coa}(\mathbb{Z}, (e_n),
E), <)$ from a coarse embedding of $\mathbb{Z}[\mathcal{S}_\alpha]_X$, the characterization of
coarse embeddability of $c_0$ via the spaces $\mathbb{Z}[\mathcal{S}_\alpha]_{c_0}$ (for both
complete and general separable metric targets via metric completion), Aharoni-mediated coarse
universality for all separable metric spaces, and concrete positive and negative witnesses.

## Main declarations

- `Papers.arxiv_2305_13505.schreierSpaceSet`, `Papers.arxiv_2305_13505.schreierSpaceSet_def`,
  `Papers.arxiv_2305_13505.mem_schreierSpaceSet_iff`,
  `Papers.arxiv_2305_13505.mem_schreierSpaceSet_iff_exists_sum`,
  `Papers.arxiv_2305_13505.zero_mem_schreierSpaceSet`,
  `Papers.arxiv_2305_13505.basisSpanSet_subset_schreierSpaceSet`,
  `Papers.arxiv_2305_13505.schreierSpaceSet_subset_basisSpanSet_univ`,
  `Papers.arxiv_2305_13505.intSchreierC0Set`, `Papers.arxiv_2305_13505.ratSchreierC0Set`,
  `Papers.arxiv_2305_13505.c0SchauderBasis_mem_intSchreierC0Set`,
  `Papers.arxiv_2305_13505.not_add_closed_intSchreierC0Set_zero`.
- `Papers.arxiv_2305_13505.lift_omega0_opow_add_one_le_relRank_schauderCoa`,
  `Papers.arxiv_2305_13505.omega0_opow_add_one_le_relRank_schauderCoa`.
- `Papers.arxiv_2305_13505.exists_isCoarseEmbeddingMap_completion_iff`,
  `Papers.arxiv_2305_13505.exists_isCoarseEmbeddingMap_c0_iff_forall_intSchreierC0`,
  `Papers.arxiv_2305_13505.exists_isCoarseEmbeddingMap_c0_iff_forall_intSchreierC0_of_separable`,
  `Papers.arxiv_2305_13505.coarse_universality_of_forall_intSchreierC0`,
  `Papers.arxiv_2305_13505.coarse_universality_coarseSpace_of_forall_intSchreierC0`.
- `Papers.arxiv_2305_13505.forall_intSchreierC0_embeds_c0`,
  `Papers.arxiv_2305_13505.exists_isCoarseEmbeddingMap_real_c0_via_schreier`,
  `Papers.arxiv_2305_13505.not_exists_isCoarseEmbeddingMap_intSchreierC0_zero_Icc`.

## Source correspondence

- `main.tex` (`arXiv:2305.13505`):
  - Section 1 (`lines 210–212`): `intSchreierC0Set`, `ratSchreierC0Set`.
  - Section 1, `\label{T:B}` (`lines 220–222`): `coarse_universality_of_forall_intSchreierC0`,
    `coarse_universality_coarseSpace_of_forall_intSchreierC0`.
  - Section 2.4 (`lines 609–614`): `schreierSpaceSet`, `not_add_closed_intSchreierC0Set_zero`.
  - Section 2.4 (`lines 615–642`): `omega0_opow_add_one_le_relRank_schauderCoa`,
    `exists_isCoarseEmbeddingMap_c0_iff_forall_intSchreierC0`,
    `exists_isCoarseEmbeddingMap_c0_iff_forall_intSchreierC0_of_separable`.

## Formalization Notes

None.
-/

@[expose] public section

universe u v

open Filter Function Metric Ordinal Set TopologicalSpace Topology
open scoped ENNReal NNReal Ordinal Topology ZeroAtInfty ZeroAtInftyContinuousMap
open scoped PaperLib.ZeroAtInftyContinuousMap

namespace Papers.arxiv_2305_13505

/-! ### Schreier Metric Subspaces $R[\mathcal{S}_\alpha]_X$ -/

section SchreierSubspaces

/-- The Schreier metric subspace $R[\mathcal{S}_\alpha]_X = \bigcup_{A \in \mathcal{S}_\alpha}
R[(e_i)_{i \in A}]$ as a subset of `X`. -/
def schreierSpaceSet (R : Type*) [Ring R] {X : Type*} [AddCommGroup X] [Module R X]
    (e : ℕ → X) (α : Ordinal.{0}) : Set X :=
  ⋃ A ∈ Ordinal.schreierFamily α, basisSpanSet R e (A : Set ℕ)

/-- Definitional unfolding of `schreierSpaceSet`. -/
theorem schreierSpaceSet_def (R : Type*) [Ring R] {X : Type*} [AddCommGroup X] [Module R X]
    (e : ℕ → X) (α : Ordinal.{0}) :
    schreierSpaceSet R e α = ⋃ A ∈ Ordinal.schreierFamily α, basisSpanSet R e (A : Set ℕ) :=
  rfl

theorem mem_schreierSpaceSet_iff (R : Type*) [Ring R] {X : Type*} [AddCommGroup X] [Module R X]
    (e : ℕ → X) (α : Ordinal.{0}) {x : X} :
    x ∈ schreierSpaceSet R e α ↔
      ∃ A ∈ Ordinal.schreierFamily α, x ∈ basisSpanSet R e (A : Set ℕ) := by
  simp [schreierSpaceSet_def]

/-- Sum-over-Schreier-set characterization of membership in `schreierSpaceSet`. -/
theorem mem_schreierSpaceSet_iff_exists_sum (R : Type*) [Ring R] {X : Type*} [AddCommGroup X]
    [Module R X] (e : ℕ → X) (α : Ordinal.{0}) {x : X} :
    x ∈ schreierSpaceSet R e α ↔
      ∃ A ∈ Ordinal.schreierFamily α, ∃ t : ℕ → R, x = ∑ i ∈ A, t i • e i := by
  rw [mem_schreierSpaceSet_iff]
  constructor
  · rintro ⟨A, hA, hx⟩
    obtain ⟨a, ha_supp, rfl⟩ := (mem_basisSpanSet_iff_exists_finsupp R e (A : Set ℕ)).mp hx
    refine ⟨A, hA, fun i ↦ a i, ?_⟩
    rw [Finsupp.linearCombination_apply, Finsupp.sum]
    exact Finset.sum_subset (Finset.coe_subset.mp ha_supp) fun i _ hi ↦ by
      simp [Finsupp.notMem_support_iff.mp hi]
  · rintro ⟨A, hA, t, rfl⟩
    refine ⟨A, hA, (mem_basisSpanSet_iff R e (A : Set ℕ)).mpr ?_⟩
    exact Submodule.sum_mem _ fun i hi ↦
      Submodule.smul_mem _ (t i) (Submodule.subset_span ⟨i, Finset.mem_coe.mpr hi, rfl⟩)

@[simp]
theorem zero_mem_schreierSpaceSet (R : Type*) [Ring R] {X : Type*} [AddCommGroup X] [Module R X]
    (e : ℕ → X) (α : Ordinal.{0}) : (0 : X) ∈ schreierSpaceSet R e α :=
  (mem_schreierSpaceSet_iff R e α).mpr
    ⟨∅, Ordinal.empty_mem_schreierFamily α, zero_mem_basisSpanSet R e _⟩

/-- For `A ∈ Ordinal.schreierFamily α`, `basisSpanSet R e (A : Set ℕ)` is contained in
`schreierSpaceSet R e α`. -/
theorem basisSpanSet_subset_schreierSpaceSet (R : Type*) [Ring R] {X : Type*} [AddCommGroup X]
    [Module R X] (e : ℕ → X) {α : Ordinal.{0}} {A : Finset ℕ}
    (hA : A ∈ Ordinal.schreierFamily α) :
    basisSpanSet R e (A : Set ℕ) ⊆ schreierSpaceSet R e α :=
  fun _ hx ↦ (mem_schreierSpaceSet_iff R e α).mpr ⟨A, hA, hx⟩

/-- Every `schreierSpaceSet R e α` is contained in the full finitely supported `R`-span
`basisSpanSet R e Set.univ`. -/
theorem schreierSpaceSet_subset_basisSpanSet_univ (R : Type*) [Ring R] {X : Type*} [AddCommGroup X]
    [Module R X] (e : ℕ → X) (α : Ordinal.{0}) :
    schreierSpaceSet R e α ⊆ basisSpanSet R e Set.univ := by
  intro x hx
  obtain ⟨A, _, hxA⟩ := (mem_schreierSpaceSet_iff R e α).mp hx
  exact basisSpanSet_mono R e (Set.subset_univ _) hxA

/-- The integer Schreier subspace $\mathbb{Z}[\mathcal{S}_\alpha]_{c_0} \subseteq
C_0(\mathbb{N}, \mathbb{R})$. -/
noncomputable abbrev intSchreierC0Set (α : Ordinal.{0}) : Set C₀(ℕ, ℝ) :=
  schreierSpaceSet ℤ (fun n ↦ c0SchauderBasis n) α

/-- The rational Schreier subspace $\mathbb{Q}[\mathcal{S}_\alpha]_{c_0} \subseteq
C_0(\mathbb{N}, \mathbb{R})$. -/
noncomputable abbrev ratSchreierC0Set (α : Ordinal.{0}) : Set C₀(ℕ, ℝ) :=
  schreierSpaceSet ℚ (fun n ↦ c0SchauderBasis n) α

/-- Every basis vector `c0SchauderBasis n` belongs to `intSchreierC0Set α` for all countable
ordinals `α < ω₁`. -/
theorem c0SchauderBasis_mem_intSchreierC0Set {α : Ordinal.{0}} (hα : α < ω₁) (n : ℕ) :
    c0SchauderBasis n ∈ intSchreierC0Set α := by
  rw [mem_schreierSpaceSet_iff_exists_sum]
  exact ⟨{n}, Ordinal.singleton_mem_schreierFamily hα n, fun _ ↦ (1 : ℤ), by simp⟩

/-- `intSchreierC0Set 0` is not closed under addition: `c0SchauderBasis 0` and
`c0SchauderBasis 1` lie in `intSchreierC0Set 0`, while their sum does not. -/
theorem not_add_closed_intSchreierC0Set_zero :
    c0SchauderBasis 0 ∈ intSchreierC0Set 0 ∧ c0SchauderBasis 1 ∈ intSchreierC0Set 0 ∧
      c0SchauderBasis 0 + c0SchauderBasis 1 ∉ intSchreierC0Set 0 := by
  have h01 : (0 : Ordinal.{0}) < ω₁ := Ordinal.omega_pos 1
  refine ⟨c0SchauderBasis_mem_intSchreierC0Set h01 0,
    c0SchauderBasis_mem_intSchreierC0Set h01 1, fun hsum ↦ ?_⟩
  obtain ⟨A, hA_mem, t, heq⟩ := (mem_schreierSpaceSet_iff_exists_sum _ _ _).mp hsum
  rw [Ordinal.schreierFamily_zero] at hA_mem
  have heval : ∀ k : ℕ, (c0SchauderBasis 0 + c0SchauderBasis 1) k =
      if k ∈ A then (t k : ℝ) else 0 := fun k ↦ by
    have hsum_single : (∑ i ∈ A, t i • c0SchauderBasis i) =
        ∑ i ∈ A, ZeroAtInftyContinuousMap.single i (t i : ℝ) :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [c0SchauderBasis_apply, ← Int.cast_smul_eq_zsmul ℝ,
          ZeroAtInftyContinuousMap.smul_single_one]
    rw [heq, hsum_single]
    exact ZeroAtInftyContinuousMap.sum_single_apply (fun i ↦ (t i : ℝ)) A k
  have h0A : 0 ∈ A := by
    by_contra h0
    have hval := heval 0
    simp [c0SchauderBasis_apply, h0] at hval
  have h1A : 1 ∈ A := by
    by_contra h1
    have hval := heval 1
    simp [c0SchauderBasis_apply, h1] at hval
  have hsub : ({0, 1} : Finset ℕ) ⊆ A := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi'
    · exact h0A
    · rw [Finset.mem_singleton.mp hi']
      exact h1A
  have hcard : 2 ≤ A.card := by
    simpa using Finset.card_le_card hsub
  have hcard1 : A.card ≤ 1 := hA_mem
  omega

end SchreierSubspaces

/-! ### Rank Lower Bound from $\mathbb{Z}[\mathcal{S}_\alpha]_X$ -/

section RankLowerBound

private lemma rank_le_of_relHom_lift {α : Type u} {β : Type v}
    {r : α → α → Prop} {s : β → β → Prop}
    (f : α → β) (hf : ∀ ⦃a b : α⦄, r a b → s (f a) (f b))
    (hr : WellFounded r) (hs : WellFounded s) (a : α) :
    Ordinal.lift.{v, u} (@WellFounded.rank α r hr a) ≤
      Ordinal.lift.{u, v} (@WellFounded.rank β s hs (f a)) := by
  induction a using hr.induction with
  | h a ih =>
    rw [@WellFounded.rank_eq α r hr a, @WellFounded.rank_eq β s hs (f a)]
    refine le_of_forall_lt fun d hd ↦ ?_
    obtain ⟨d', hd', rfl⟩ := Ordinal.lt_lift_iff.mp hd
    rw [Ordinal.lt_iSup_iff] at hd'
    obtain ⟨⟨b, hb⟩, hdb⟩ := hd'
    rw [Order.lt_succ_iff] at hdb
    have h1 : Ordinal.lift.{v, u} d' ≤
        Ordinal.lift.{u, v} (@WellFounded.rank β s hs (f b)) :=
      (Ordinal.lift_le.mpr hdb).trans (ih b hb)
    have h2 : Ordinal.lift.{u, v} (@WellFounded.rank β s hs (f b)) <
        Ordinal.lift.{u, v} (⨆ w : {w : β // s w (f a)},
          Order.succ (@WellFounded.rank β s hs w.1)) := by
      rw [Ordinal.lift_lt]
      exact (Order.lt_succ _).trans_le
        (Ordinal.le_iSup
          (fun w : {w : β // s w (f a)} ↦ Order.succ (@WellFounded.rank β s hs w.1))
          ⟨f b, hf hb⟩)
    exact h1.trans_lt h2

private lemma relRank_le_of_relHom_lift {α : Type u} {β : Type v}
    {r : α → α → Prop} {s : β → β → Prop}
    (f : α → β) (hf : ∀ ⦃a b : α⦄, r a b → s (f a) (f b))
    (hwf : WellFounded s) :
    Ordinal.lift.{v, u} (relRank r (wellFounded_of_relHom f hf hwf)) ≤
      Ordinal.lift.{u, v} (relRank s hwf) := by
  refine le_of_forall_lt fun d hd ↦ ?_
  obtain ⟨d', hd', rfl⟩ := Ordinal.lt_lift_iff.mp hd
  rw [lt_relRank_iff] at hd'
  obtain ⟨a, ha⟩ := hd'
  have h1 : Ordinal.lift.{v, u} d' ≤
      Ordinal.lift.{u, v} (@WellFounded.rank β s hwf (f a)) :=
    (Ordinal.lift_le.mpr ha).trans
      (rank_le_of_relHom_lift f hf (wellFounded_of_relHom f hf hwf) hwf a)
  have h2 : Ordinal.lift.{u, v} (@WellFounded.rank β s hwf (f a)) <
      Ordinal.lift.{u, v} (relRank s hwf) :=
    Ordinal.lift_lt.mpr (rank_lt_relRank hwf (f a))
  exact h1.trans_lt h2

private noncomputable def extendSchreierCoaMap {X E : Type*} [NormedAddCommGroup X]
    (e : ℕ → X) (α : Ordinal.{0}) (φ : schreierSpaceSet ℤ e α → E) :
    basisSpanSet ℤ e Set.univ → E := by
  classical
  exact fun x ↦ if hx : x.1 ∈ schreierSpaceSet ℤ e α then φ ⟨x.1, hx⟩
    else φ ⟨0, zero_mem_schreierSpaceSet ℤ e α⟩

private lemma schauderCoaOfSchreier_mem {X E : Type*} [NormedAddCommGroup X]
    (e : ℕ → X) [PseudoMetricSpace E] {α : Ordinal.{0}}
    {φ : schreierSpaceSet ℤ e α → E} (hφ : IsCoarseEmbeddingMap φ)
    (A : Ordinal.schreierFamily α) :
    (compressionModulus φ, expansionModulus φ, A.1, extendSchreierCoaMap e α φ) ∈
      schauderCoa ℤ e E := by
  classical
  refine mem_schauderCoa_iff.mpr ⟨mem_schauderTheta_iff.mpr fun x y hx hy hne ↦ ?_,
    (isCoarseEmbeddingMap_def φ).mp hφ⟩
  have hsub := basisSpanSet_subset_schreierSpaceSet ℤ e A.2
  have hx' : x.1 ∈ schreierSpaceSet ℤ e α := hsub hx
  have hy' : y.1 ∈ schreierSpaceSet ℤ e α := hsub hy
  let x' : schreierSpaceSet ℤ e α := ⟨x.1, hx'⟩
  let y' : schreierSpaceSet ℤ e α := ⟨y.1, hy'⟩
  have hne' : x' ≠ y' := fun h ↦
    hne (Subtype.ext (congrArg (Subtype.val : schreierSpaceSet ℤ e α → X) h))
  have hdist : dist x y = dist x' y' := rfl
  have hψx : extendSchreierCoaMap e α φ x = φ x' := by
    simp only [extendSchreierCoaMap, hx', ↓reduceDIte]
    rfl
  have hψy : extendSchreierCoaMap e α φ y = φ y' := by
    simp only [extendSchreierCoaMap, hy', ↓reduceDIte]
    rfl
  simpa only [hdist, hψx, hψy] using compressionModulus_le_dist_le_expansionModulus φ hne'

private noncomputable def schauderCoaOfSchreier {X E : Type*} [NormedAddCommGroup X]
    (e : ℕ → X) [PseudoMetricSpace E] {α : Ordinal.{0}}
    {φ : schreierSpaceSet ℤ e α → E} (hφ : IsCoarseEmbeddingMap φ) :
    Ordinal.schreierFamily α → schauderCoa ℤ e E :=
  fun A ↦ ⟨(compressionModulus φ, expansionModulus φ, A.1, extendSchreierCoaMap e α φ),
    schauderCoaOfSchreier_mem e hφ A⟩

private lemma schauderCoaOfSchreier_relHom {X E : Type*} [NormedAddCommGroup X]
    (e : ℕ → X) [PseudoMetricSpace E] {α : Ordinal.{0}}
    {φ : schreierSpaceSet ℤ e α → E} (hφ : IsCoarseEmbeddingMap φ)
    ⦃A B : Ordinal.schreierFamily α⦄ (hAB : Finset.EndExtRel (Ordinal.schreierFamily α) A B) :
    schauderCoaRel ℤ e E (schauderCoaOfSchreier e hφ A) (schauderCoaOfSchreier e hφ B) :=
  schauderCoaRel_iff.mpr (schauderRel_iff.mpr
    ⟨rfl, rfl, (Finset.endExtRel_iff _ A B).mp hAB, fun _ _ ↦ rfl⟩)

/-- Universe-polymorphic rank lower bound: if `schreierSpaceSet ℤ e α` ($\alpha < \omega_1$)
coarsely embeds into `E` and `schauderCoaRel ℤ e E` is well-founded, then
`Ordinal.lift (Ordinal.omega0 ^ α + 1) ≤ relRank (schauderCoaRel ℤ e E) hwf`. -/
theorem lift_omega0_opow_add_one_le_relRank_schauderCoa
    {X : Type u} {E : Type v} [NormedAddCommGroup X] (e : ℕ → X) [PseudoMetricSpace E]
    {α : Ordinal.{0}} (hα : α < ω₁)
    (hφ : ∃ φ : schreierSpaceSet ℤ e α → E, IsCoarseEmbeddingMap φ)
    (hwf : WellFounded (schauderCoaRel ℤ e E)) :
    Ordinal.lift.{max u v, 0} (Ordinal.omega0 ^ α + 1) ≤ relRank (schauderCoaRel ℤ e E) hwf := by
  obtain ⟨_, hφ⟩ := hφ
  let f := schauderCoaOfSchreier e hφ
  have hf : ∀ ⦃A B : Ordinal.schreierFamily α⦄,
      Finset.EndExtRel (Ordinal.schreierFamily α) A B → schauderCoaRel ℤ e E (f A) (f B) :=
    schauderCoaOfSchreier_relHom e hφ
  have hwfS : WellFounded (Finset.EndExtRel (Ordinal.schreierFamily α)) :=
    wellFounded_of_relHom f hf hwf
  have hrank : relRank (Finset.EndExtRel (Ordinal.schreierFamily α)) hwfS =
      Ordinal.omega0 ^ α + 1 :=
    Ordinal.endExtRank_schreierFamily hα hwfS
  have hle := relRank_le_of_relHom_lift f hf hwf
  rw [Ordinal.lift_uzero, hrank] at hle
  exact hle

/-- If `schreierSpaceSet ℤ e α` ($\alpha < \omega_1$) coarsely embeds into `E` and
`schauderCoaRel ℤ e E` is well-founded, then `Ordinal.omega0 ^ α + 1` bounds
`relRank (schauderCoaRel ℤ e E) hwf` from below. -/
theorem omega0_opow_add_one_le_relRank_schauderCoa
    {X E : Type} [NormedAddCommGroup X] (e : ℕ → X) [PseudoMetricSpace E]
    {α : Ordinal.{0}} (hα : α < ω₁)
    (hφ : ∃ φ : schreierSpaceSet ℤ e α → E, IsCoarseEmbeddingMap φ)
    (hwf : WellFounded (schauderCoaRel ℤ e E)) :
    Ordinal.omega0 ^ α + 1 ≤ relRank (schauderCoaRel ℤ e E) hwf := by
  simpa using lift_omega0_opow_add_one_le_relRank_schauderCoa.{0, 0} e hα hφ hwf

end RankLowerBound

/-! ### Coarse Embeddability of $c_0$ and Coarse Universality -/

section CoarseUniversality

/-- A pseudometric space `X` coarsely embeds into a pseudometric space `E` if and only if `X`
coarsely embeds into the uniform completion `UniformSpace.Completion E`. -/
theorem exists_isCoarseEmbeddingMap_completion_iff
    {X : Type u} {E : Type v} [PseudoMetricSpace X] [PseudoMetricSpace E] :
    (∃ φ : X → E, IsCoarseEmbeddingMap φ) ↔
      (∃ φ : X → UniformSpace.Completion E, IsCoarseEmbeddingMap φ) := by
  classical
  constructor
  · rintro ⟨φ, hφ⟩
    have hcoe : IsCoarseEmbeddingMap ((↑) : E → UniformSpace.Completion E) :=
      (isBiLipschitzEmbeddingMap_iff_exists_biLipschitzWith.mpr
        ⟨1, 1, UniformSpace.Completion.coe_isometry.biLipschitzWith⟩).isCoarseEmbeddingMap
    exact ⟨((↑) : E → UniformSpace.Completion E) ∘ φ, hcoe.comp hφ⟩
  · rintro ⟨φ, hφ⟩
    have hex : ∀ y : UniformSpace.Completion E,
        ∃ a : E, dist y (a : UniformSpace.Completion E) < 1 := fun y ↦ by
      obtain ⟨z, ⟨a, rfl⟩, hz⟩ :=
        Metric.mem_closure_iff.mp (UniformSpace.Completion.denseRange_coe y) 1 one_pos
      exact ⟨a, hz⟩
    let p : UniformSpace.Completion E → E := fun y ↦ Classical.choose (hex y)
    have hp_dist : ∀ y : UniformSpace.Completion E,
        dist y (p y : UniformSpace.Completion E) < 1 := fun y ↦ Classical.choose_spec (hex y)
    have hp_coarse : IsCoarseEmbeddingMap p := by
      rw [isCoarseEmbeddingMap_iff_coarseSpace,
        CoarseSpace.isCoarseEmbedding_ofPseudoMetricSpace_iff]
      refine ⟨fun t ↦ t - 2, fun t ↦ t + 2,
        fun _ _ h ↦ sub_le_sub_right h 2, fun _ _ h ↦ add_le_add_left h 2,
        tendsto_atTop_add_const_right _ (-2) tendsto_id, fun y₁ y₂ ↦ ⟨?_, ?_⟩⟩
      · have htri := dist_triangle4 y₁ (p y₁ : UniformSpace.Completion E)
          (p y₂ : UniformSpace.Completion E) y₂
        rw [UniformSpace.Completion.dist_eq (p y₁) (p y₂),
          dist_comm (p y₂ : UniformSpace.Completion E) y₂] at htri
        linarith [hp_dist y₁, hp_dist y₂]
      · have htri := dist_triangle4 (p y₁ : UniformSpace.Completion E) y₁ y₂
          (p y₂ : UniformSpace.Completion E)
        rw [UniformSpace.Completion.dist_eq (p y₁) (p y₂),
          dist_comm (p y₁ : UniformSpace.Completion E) y₁] at htri
        linarith [hp_dist y₁, hp_dist y₂]
    exact ⟨p ∘ φ, hp_coarse.comp hφ⟩

/-- For any separable complete metric space `E`, `C₀(ℕ, ℝ)` coarsely embeds into `E` if and only
if `intSchreierC0Set α` coarsely embeds into `E` for every countable ordinal `α < ω₁`. -/
theorem exists_isCoarseEmbeddingMap_c0_iff_forall_intSchreierC0
    {E : Type u} [MetricSpace E] [SeparableSpace E] [CompleteSpace E] :
    (∃ φ : C₀(ℕ, ℝ) → E, IsCoarseEmbeddingMap φ) ↔
      ∀ α : Ordinal.{0}, α < ω₁ → ∃ φ : intSchreierC0Set α → E, IsCoarseEmbeddingMap φ := by
  constructor
  · rintro ⟨φ, hφ⟩ α _
    exact ⟨φ ∘ Subtype.val, hφ.comp (isCoarseEmbeddingMap_subtypeVal _)⟩
  · intro hE
    rcases exists_isCoarseEmbeddingMap_c0_or_rank_schauderCoa_int_lt_omega_one (E := E) with
      hco | ⟨hwf, hlt⟩
    · exact hco
    · exfalso
      let γ : Ordinal.{u} := relRank (schauderCoaRel ℤ c0SchauderBasis E) hwf
      have hγ_lt : γ < Ordinal.lift.{u, 0} (ω₁ : Ordinal.{0}) := by
        simpa only [γ, relRank_def, Ordinal.lift_omega, Ordinal.lift_one] using hlt
      obtain ⟨α, hα, hα_eq⟩ := Ordinal.lt_lift_iff.mp hγ_lt
      have hlb := lift_omega0_opow_add_one_le_relRank_schauderCoa c0SchauderBasis hα (hE α hα) hwf
      change Ordinal.lift.{max 0 u, 0} (Ordinal.omega0 ^ α + 1) ≤ γ at hlb
      rw [← hα_eq, Ordinal.lift_le] at hlb
      have hstrict : α < Ordinal.omega0 ^ α + 1 :=
        (Ordinal.right_le_opow α Ordinal.one_lt_omega0).trans_lt
          ((Order.lt_succ (Ordinal.omega0 ^ α)).trans_eq (Order.succ_eq_add_one _))
      exact hstrict.not_ge hlb

/-- For any separable metric space `E` (without requiring completeness), `C₀(ℕ, ℝ)` coarsely embeds
into `E` if and only if `intSchreierC0Set α` coarsely embeds into `E` for every countable ordinal
`α < ω₁`. -/
theorem exists_isCoarseEmbeddingMap_c0_iff_forall_intSchreierC0_of_separable
    {E : Type u} [MetricSpace E] [SeparableSpace E] :
    (∃ φ : C₀(ℕ, ℝ) → E, IsCoarseEmbeddingMap φ) ↔
      ∀ α : Ordinal.{0}, α < ω₁ → ∃ φ : intSchreierC0Set α → E, IsCoarseEmbeddingMap φ := by
  rw [exists_isCoarseEmbeddingMap_completion_iff,
    exists_isCoarseEmbeddingMap_c0_iff_forall_intSchreierC0]
  exact forall₂_congr fun _ _ ↦ (exists_isCoarseEmbeddingMap_completion_iff).symm

/-- **Coarse Universality Theorem**: if a separable metric space `E` contains a coarse copy of
$\mathbb{Z}[\mathcal{S}_\alpha]_{c_0}$ for every countable ordinal $\alpha < \omega_1$, then `E`
contains a coarse copy of every separable metric space `X`. -/
theorem coarse_universality_of_forall_intSchreierC0
    {E : Type u} [MetricSpace E] [SeparableSpace E]
    (hE : ∀ α : Ordinal.{0}, α < ω₁ → ∃ φ : intSchreierC0Set α → E, IsCoarseEmbeddingMap φ) :
    ∀ (X : Type v) [MetricSpace X] [SeparableSpace X],
      ∃ φ : X → E, IsCoarseEmbeddingMap φ := by
  obtain ⟨φ₁, hφ₁⟩ := exists_isCoarseEmbeddingMap_c0_iff_forall_intSchreierC0_of_separable.mpr hE
  intro X _ _
  obtain ⟨φ₀, hφ₀⟩ := PaperLib.Metric.exists_biLipschitzWith_zeroAtInfty X
  have hφ₀_coarse : IsCoarseEmbeddingMap φ₀ :=
    (isBiLipschitzEmbeddingMap_iff_exists_biLipschitzWith.mpr ⟨10, 1, hφ₀⟩).isCoarseEmbeddingMap
  exact ⟨φ₁ ∘ φ₀, hφ₁.comp hφ₀_coarse⟩

/-- **`CoarseSpace` Coarse Universality Theorem**: if a separable metric space `E` admits a
`CoarseSpace.IsCoarseEmbedding` from $\mathbb{Z}[\mathcal{S}_\alpha]_{c_0}$ for every countable
ordinal $\alpha < \omega_1$, then every separable metric space `X` admits a
`CoarseSpace.IsCoarseEmbedding` into `E`. -/
theorem coarse_universality_coarseSpace_of_forall_intSchreierC0
    {E : Type u} [MetricSpace E] [SeparableSpace E]
    (hE : ∀ α : Ordinal.{0}, α < ω₁ →
      ∃ φ : intSchreierC0Set α → E,
        @CoarseSpace.IsCoarseEmbedding (intSchreierC0Set α) E
          (CoarseSpace.ofPseudoMetricSpace (intSchreierC0Set α))
          (CoarseSpace.ofPseudoMetricSpace E) φ) :
    ∀ (X : Type v) [MetricSpace X] [SeparableSpace X],
      ∃ φ : X → E,
        @CoarseSpace.IsCoarseEmbedding X E
          (CoarseSpace.ofPseudoMetricSpace X) (CoarseSpace.ofPseudoMetricSpace E) φ := by
  intro X _ _
  obtain ⟨φ, hφ⟩ := coarse_universality_of_forall_intSchreierC0
    (fun α hα ↦ let ⟨ψ, hψ⟩ := hE α hα; ⟨ψ, isCoarseEmbeddingMap_iff_coarseSpace.mpr hψ⟩) X
  exact ⟨φ, isCoarseEmbeddingMap_iff_coarseSpace.mp hφ⟩

end CoarseUniversality

/-! ### Non-Vacuity Witnesses -/

section Witnesses

/-- Positive witness: `C₀(ℕ, ℝ)` contains a coarse copy of `intSchreierC0Set α` for every
countable ordinal `α < ω₁`. -/
theorem forall_intSchreierC0_embeds_c0 :
    ∀ α : Ordinal.{0}, α < ω₁ → ∃ φ : intSchreierC0Set α → C₀(ℕ, ℝ), IsCoarseEmbeddingMap φ :=
  fun _ _ ↦ ⟨Subtype.val, isCoarseEmbeddingMap_subtypeVal _⟩

/-- Positive witness: applying `coarse_universality_of_forall_intSchreierC0` to `C₀(ℕ, ℝ)` yields
a coarse embedding of `ℝ` (and every separable metric space) into `C₀(ℕ, ℝ)`. -/
theorem exists_isCoarseEmbeddingMap_real_c0_via_schreier :
    ∃ φ : ℝ → C₀(ℕ, ℝ), IsCoarseEmbeddingMap φ :=
  coarse_universality_of_forall_intSchreierC0 forall_intSchreierC0_embeds_c0 ℝ

/-- Negative witness: `intSchreierC0Set 0` contains an isometric copy of `ℤ` and therefore does
not coarsely embed into the bounded interval `[0, 1]`. -/
theorem not_exists_isCoarseEmbeddingMap_intSchreierC0_zero_Icc :
    ¬ ∃ φ : intSchreierC0Set 0 → Set.Icc (0 : ℝ) 1, IsCoarseEmbeddingMap φ := by
  rintro ⟨φ, hφ⟩
  obtain ⟨_, hφ_top⟩ := (isCoarseEmbeddingMap_iff φ).mp hφ
  rw [ENNReal.tendsto_nhds_top_iff_nat] at hφ_top
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hφ_top 2)
  have hx₀ : (((N + 1 : ℕ) : ℤ) • c0SchauderBasis 0) ∈ intSchreierC0Set 0 := by
    rw [mem_schreierSpaceSet_iff_exists_sum]
    refine ⟨{0}, by simp [Ordinal.schreierFamily_zero], fun _ ↦ ((N + 1 : ℕ) : ℤ), by simp⟩
  let x : intSchreierC0Set 0 := ⟨((N + 1 : ℕ) : ℤ) • c0SchauderBasis 0, hx₀⟩
  let z : intSchreierC0Set 0 := ⟨0, zero_mem_schreierSpaceSet _ _ _⟩
  have hdist_x : (Scale.ofNat (N + 1) (Nat.succ_pos N) : ℝ) ≤ dist x z := by
    dsimp only [x, z]
    rw [Scale.coe_ofNat, Subtype.dist_eq, dist_zero_right, Subtype.coe_mk, c0SchauderBasis_apply,
      ← Int.cast_smul_eq_zsmul ℝ, ZeroAtInftyContinuousMap.smul_single_one,
      ZeroAtInftyContinuousMap.norm_single, Int.cast_natCast, Real.norm_of_nonneg (by positivity)]
  have hle_two : (2 : ℝ≥0∞) ≤ ENNReal.ofReal (dist (φ x) (φ z)) :=
    (hN N le_rfl).le.trans (compressionModulus_le_of_le_dist φ hdist_x)
  have hdist_le_one : dist (φ x) (φ z) ≤ 1 := by
    rw [Subtype.dist_eq]
    simpa only [_root_.sub_zero] using Real.dist_le_of_mem_Icc (φ x).2 (φ z).2
  have hcontr : (2 : ℝ≥0∞) ≤ 1 :=
    hle_two.trans ((ENNReal.ofReal_le_ofReal hdist_le_one).trans (by simp))
  norm_num at hcontr

end Witnesses

end Papers.arxiv_2305_13505

end
