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

public import PaperLib.SetTheory.Descriptive.KunenMartin
public import Papers.arxiv_2305_13505.FunctionalModuli

import Mathlib.Analysis.Real.Cardinality
import Mathlib.Data.Rat.Encodable
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Topology.Instances.Rat
import Mathlib.Topology.UniformSpace.DiscreteUniformity

/-!
# Simple Embeddability Ranks

Formalizes Section 2.2 ("Simple embeddability ranks") of Baudier–Rosendal,
*Abstract embeddability ranks* (`arXiv:2305.13505`, `main.tex`
lines 330–468): the simple embeddability spaces $\Omega(D, E)$, $\mathcal{Coa}(D, E)$,
$\mathcal{Uni}(D, E)$, $\mathcal{Lip}(D, E)$ and their extension order $<$, the ill-foundedness
characterization, general well-founded relation ranks and the Kunen–Martin boundedness theorem,
the countable-rank dichotomy for separable complete target spaces, completeness counterexamples
over $\mathbb{Q}$, and concrete non-vacuity witnesses.

## Main declarations

- `Papers.arxiv_2305_13505.relRank`, `Papers.arxiv_2305_13505.relRank_def`,
  `Papers.arxiv_2305_13505.rank_lt_relRank`, `Papers.arxiv_2305_13505.relRank_le_iff`,
  `Papers.arxiv_2305_13505.lt_relRank_iff`, `Papers.arxiv_2305_13505.relRank_eq_zero_iff`,
  `Papers.arxiv_2305_13505.wellFounded_of_relHom`, `Papers.arxiv_2305_13505.rank_le_of_relHom`,
  `Papers.arxiv_2305_13505.relRank_le_of_relHom`,
  `Papers.arxiv_2305_13505.rank_eq_zero_iff_minimal`,
  `Papers.arxiv_2305_13505.natCast_le_rank_iff`, `Papers.arxiv_2305_13505.omega_le_rank_iff`,
  `Papers.arxiv_2305_13505.relRank_lt_omega_one_of_analytic`,
  `Papers.arxiv_2305_13505.analyticSet_subtype_rel_iff`,
  `Papers.arxiv_2305_13505.relRank_lt_omega_one_of_analytic_borel`.
- `Papers.arxiv_2305_13505.SimpleAmbient`, `Papers.arxiv_2305_13505.simpleOmega`,
  `Papers.arxiv_2305_13505.simpleCoa`, `Papers.arxiv_2305_13505.simpleUni`,
  `Papers.arxiv_2305_13505.simpleLip`, `Papers.arxiv_2305_13505.SimpleRel`,
  `Papers.arxiv_2305_13505.simpleCoaRel`, `Papers.arxiv_2305_13505.simpleUniRel`,
  `Papers.arxiv_2305_13505.simpleLipRel`, `Papers.arxiv_2305_13505.isClosed_simpleOmega`,
  `Papers.arxiv_2305_13505.measurableSet_simpleOmega`,
  `Papers.arxiv_2305_13505.measurableSet_simpleCoa`,
  `Papers.arxiv_2305_13505.measurableSet_simpleUni`,
  `Papers.arxiv_2305_13505.measurableSet_simpleLip`,
  `Papers.arxiv_2305_13505.isClosed_simpleRel`.
- `Papers.arxiv_2305_13505.not_wellFounded_simpleCoaRel_iff`,
  `Papers.arxiv_2305_13505.not_wellFounded_simpleUniRel_iff_range`,
  `Papers.arxiv_2305_13505.not_wellFounded_simpleLipRel_iff_range`,
  `Papers.arxiv_2305_13505.not_wellFounded_simpleUniRel_iff`,
  `Papers.arxiv_2305_13505.not_wellFounded_simpleLipRel_iff`.
- `Papers.arxiv_2305_13505.ratEnum`, `Papers.arxiv_2305_13505.range_ratEnum`,
  `Papers.arxiv_2305_13505.dense_range_ratEnum`,
  `Papers.arxiv_2305_13505.exists_illFounded_simpleUniRel_not_exists_uniformEmbedding_rat`,
  `Papers.arxiv_2305_13505.exists_illFounded_simpleLipRel_not_exists_biLipschitzEmbedding_rat`.
- `Papers.arxiv_2305_13505.exists_isCoarseEmbeddingMap_or_relRank_simpleCoa_lt_omega_one`,
  `Papers.arxiv_2305_13505.exists_isUniformEmbeddingMap_or_relRank_simpleUni_lt_omega_one`,
  `Papers.arxiv_2305_13505.exists_isBiLipschitzEmbeddingMap_or_relRank_simpleLip_lt_omega_one`.
- Non-vacuity witnesses:
  `Papers.arxiv_2305_13505.not_wellFounded_simpleLipRel_rat_real`,
  `Papers.arxiv_2305_13505.not_exists_isCoarseEmbeddingMap_real_Icc`,
  `Papers.arxiv_2305_13505.not_exists_isUniformEmbeddingMap_real_Icc`,
  `Papers.arxiv_2305_13505.not_exists_isBiLipschitzEmbeddingMap_real_Icc`,
  `Papers.arxiv_2305_13505.exists_wellFounded_relRank_simpleCoa_lt_omega_one_real_Icc`,
  `Papers.arxiv_2305_13505.exists_wellFounded_relRank_simpleUni_lt_omega_one_real_Icc`,
  `Papers.arxiv_2305_13505.exists_wellFounded_relRank_simpleLip_lt_omega_one_real_Icc`.

## Source correspondence

- `main.tex` (`arXiv:2305.13505`), Section 2.2 (`lines 330–468`):
  - Simple embeddability spaces and relation `<` (`lines 331–351`): `SimpleAmbient`,
    `simpleOmega`, `simpleCoa`, `simpleUni`, `simpleLip`, `SimpleRel`, `simpleCoaRel`,
    `simpleUniRel`, `simpleLipRel`.
  - `\label{lem:elementary}` (`lines 362–421`): `not_wellFounded_simpleCoaRel_iff`,
    `not_wellFounded_simpleUniRel_iff_range`, `not_wellFounded_simpleLipRel_iff_range`,
    `not_wellFounded_simpleUniRel_iff`, `not_wellFounded_simpleLipRel_iff`.
  - Well-founded relation ranks (`lines 423–434`): `relRank`, `rank_eq_zero_iff_minimal`,
    `omega_le_rank_iff`.
  - `\label{boundedness}` (`lines 443–445`): `relRank_lt_omega_one_of_analytic`,
    `analyticSet_subtype_rel_iff`, `relRank_lt_omega_one_of_analytic_borel`.
  - `\label{thm:elementary}` (`lines 449–468`): `isClosed_simpleOmega`,
    `measurableSet_simpleCoa`, `measurableSet_simpleUni`, `measurableSet_simpleLip`,
    `isClosed_simpleRel`, `exists_isCoarseEmbeddingMap_or_relRank_simpleCoa_lt_omega_one`,
    `exists_isUniformEmbeddingMap_or_relRank_simpleUni_lt_omega_one`,
    `exists_isBiLipschitzEmbeddingMap_or_relRank_simpleLip_lt_omega_one`.

## Formalization Notes

In `main.tex` (`arXiv:2305.13505`), Lemma `\ref{lem:elementary}`
(`lines 362–370`) states that ill-foundedness of `<` on $\mathcal{Coa}(D, E)$,
$\mathcal{Uni}(D, E)$, and $\mathcal{Lip}(D, E)$ is equivalent to coarse, uniform, and
bi-Lipschitz embeddability of $X$ into $E$, with no completeness hypothesis on $E$. While the
coarse extension requires no completeness (`not_wellFounded_simpleCoaRel_iff`), an ill-founded
descending chain in $\mathcal{Uni}(D, E)$ or $\mathcal{Lip}(D, E)$ yields unconditionally an
embedding on the dense subset $D \to E$ (`not_wellFounded_simpleUniRel_iff_range`,
`not_wellFounded_simpleLipRel_iff_range`), and extending it to $X \to E$ requires completeness
of $E$ (`not_wellFounded_simpleUniRel_iff`, `not_wellFounded_simpleLipRel_iff`). When $E$ is
incomplete, e.g. $X = \mathbb{R}$, $E = \mathbb{Q}$, and $D = \mathbb{Q} \subseteq \mathbb{R}$,
both $\mathcal{Uni}(D, \mathbb{Q})$ and $\mathcal{Lip}(D, \mathbb{Q})$ are ill-founded whereas no
uniform or bi-Lipschitz embedding $\mathbb{R} \to \mathbb{Q}$ exists
(`exists_illFounded_simpleUniRel_not_exists_uniformEmbedding_rat`,
`exists_illFounded_simpleLipRel_not_exists_biLipschitzEmbedding_rat`). Completeness of $E$ is
assumed in Theorem `\ref{thm:elementary}` (`lines 449–455`), so all three conclusions there hold
unmodified.
-/

@[expose] public section

universe u

open Filter Function MeasureTheory Metric Ordinal Set TopologicalSpace Topology
open scoped ENNReal NNReal Topology Uniformity

namespace Papers.arxiv_2305_13505

/-! ### General Well-Founded Relation Ranks and Boundedness -/

section WellFoundedRank

/-- The ordinal rank $\mathrm{rk}(\alpha, r) = \sup\{\rho(x) + 1 \mid x \in \alpha\}$ of a
well-founded relation `r` on `α`. -/
noncomputable def relRank {α : Type u} (r : α → α → Prop) (hwf : WellFounded r) : Ordinal.{u} :=
  ⨆ x : α, Order.succ (@WellFounded.rank α r hwf x)

/-- Definitional unfolding of `relRank`. -/
theorem relRank_def {α : Type u} (r : α → α → Prop) (hwf : WellFounded r) :
    relRank r hwf = ⨆ x : α, Order.succ (@WellFounded.rank α r hwf x) :=
  rfl

/-- Every element's node rank lies strictly below `relRank r hwf`. -/
theorem rank_lt_relRank {α : Type u} {r : α → α → Prop} (hwf : WellFounded r) (x : α) :
    @WellFounded.rank α r hwf x < relRank r hwf :=
  (Order.lt_succ _).trans_le
    (Ordinal.le_iSup (fun y : α ↦ Order.succ (@WellFounded.rank α r hwf y)) x)

/-- Upper bound characterization for `relRank r hwf`. -/
theorem relRank_le_iff {α : Type u} {r : α → α → Prop} (hwf : WellFounded r) {γ : Ordinal.{u}} :
    relRank r hwf ≤ γ ↔ ∀ x : α, @WellFounded.rank α r hwf x < γ := by
  simp only [relRank_def, Ordinal.iSup_le_iff, Order.succ_le_iff]

/-- Strict lower bound characterization for `relRank r hwf`. -/
theorem lt_relRank_iff {α : Type u} {r : α → α → Prop} (hwf : WellFounded r) {γ : Ordinal.{u}} :
    γ < relRank r hwf ↔ ∃ x : α, γ ≤ @WellFounded.rank α r hwf x := by
  simp only [relRank_def, Ordinal.lt_iSup_iff, Order.lt_succ_iff]

/-- `relRank r hwf = 0` if and only if the carrier `α` is empty. -/
theorem relRank_eq_zero_iff {α : Type u} {r : α → α → Prop} (hwf : WellFounded r) :
    relRank r hwf = 0 ↔ IsEmpty α := by
  refine ⟨fun h ↦ ⟨fun x ↦ ?_⟩, fun h ↦ ?_⟩
  · have hlt := rank_lt_relRank hwf x
    rw [h] at hlt
    exact hlt.not_ge zero_le
  · rw [relRank_def]
    exact le_antisymm (Ordinal.iSup_le fun x ↦ h.elim x) zero_le

/-- A relation homomorphism into a well-founded relation pulls back well-foundedness. -/
theorem wellFounded_of_relHom {α β : Type*} {r : α → α → Prop} {s : β → β → Prop}
    (f : α → β) (hf : ∀ ⦃a b : α⦄, r a b → s (f a) (f b)) (hwf : WellFounded s) :
    WellFounded r :=
  Subrelation.wf (fun h ↦ hf h) (InvImage.wf f hwf)

/-- Pointwise rank monotonicity along a relation homomorphism between well-founded relations. -/
theorem rank_le_of_relHom {α β : Type u} {r : α → α → Prop} {s : β → β → Prop}
    (f : α → β) (hf : ∀ ⦃a b : α⦄, r a b → s (f a) (f b)) (hr : WellFounded r)
    (hs : WellFounded s) (a : α) :
    @WellFounded.rank α r hr a ≤ @WellFounded.rank β s hs (f a) := by
  induction a using hr.induction with
  | h a ih =>
    rw [@WellFounded.rank_eq α r hr a, @WellFounded.rank_eq β s hs (f a)]
    refine Ordinal.iSup_le fun ⟨b, hb⟩ ↦ ?_
    exact (Order.succ_le_succ (ih b hb)).trans
      (Ordinal.le_iSup (fun w : {w : β // s w (f a)} ↦ Order.succ (@WellFounded.rank β s hs w.1))
        ⟨f b, hf hb⟩)

/-- Global rank monotonicity along a relation homomorphism into a well-founded relation. -/
theorem relRank_le_of_relHom {α β : Type u} {r : α → α → Prop} {s : β → β → Prop}
    (f : α → β) (hf : ∀ ⦃a b : α⦄, r a b → s (f a) (f b)) (hwf : WellFounded s) :
    relRank r (Subrelation.wf (fun h ↦ hf h) (InvImage.wf f hwf)) ≤ relRank s hwf := by
  rw [relRank_le_iff]
  intro a
  exact (rank_le_of_relHom f hf (wellFounded_of_relHom f hf hwf) hwf a).trans_lt
    (rank_lt_relRank hwf (f a))

/-- An element has rank `0` if and only if it is `r`-minimal. -/
theorem rank_eq_zero_iff_minimal {α : Type u} {r : α → α → Prop} (hwf : WellFounded r) (x : α) :
    @WellFounded.rank α r hwf x = 0 ↔ ∀ y : α, ¬ r y x := by
  refine ⟨fun h y hy ↦ ?_, fun h ↦ ?_⟩
  · have hlt := @WellFounded.rank_lt_of_rel α y x r hwf hy
    rw [h] at hlt
    exact hlt.not_ge zero_le
  · rw [@WellFounded.rank_eq α r hwf x]
    exact le_antisymm (Ordinal.iSup_le fun y ↦ False.elim (h y.1 y.2)) zero_le

/-- Finite-chain characterization of `m ≤ @WellFounded.rank α r hwf x`. -/
theorem natCast_le_rank_iff {α : Type u} {r : α → α → Prop} (hwf : WellFounded r) (x : α) :
    ∀ m : ℕ, (m : Ordinal.{u}) ≤ @WellFounded.rank α r hwf x ↔
      ∃ c : Fin (m + 1) → α,
        c ⟨m, Nat.lt_succ_self m⟩ = x ∧ ∀ i : Fin m, r (c i.castSucc) (c i.succ)
  | 0 => by
    rw [Nat.cast_zero]
    exact ⟨fun _ ↦ ⟨fun _ ↦ x, rfl, fun i ↦ Fin.elim0 i⟩, fun _ ↦ zero_le⟩
  | m + 1 => by
    rw [Nat.cast_succ, ← Order.succ_eq_add_one, Order.succ_le_iff,
      @WellFounded.rank_eq α r hwf x, Ordinal.lt_iSup_iff]
    constructor
    · rintro ⟨⟨y, hyx⟩, hlt⟩
      rw [Order.lt_succ_iff, natCast_le_rank_iff hwf y m] at hlt
      obtain ⟨c, hcm, hcrel⟩ := hlt
      refine ⟨fun j : Fin (m + 2) ↦ if hj : j.1 < m + 1 then c ⟨j.1, hj⟩ else x, ?_, fun i ↦ ?_⟩
      · simp
      · by_cases him : i.1 < m
        · have h1 : (i.castSucc : Fin (m + 2)).1 < m + 1 := by simp [Fin.val_castSucc]; omega
          have h2 : (i.succ : Fin (m + 2)).1 < m + 1 := by simp; omega
          simp only [h1, ↓reduceDIte, h2]
          exact hcrel ⟨i.1, him⟩
        · have him_eq : i.1 = m := by omega
          have h1 : (i.castSucc : Fin (m + 2)).1 < m + 1 := by simp [Fin.val_castSucc]; omega
          have h2 : ¬ (i.succ : Fin (m + 2)).1 < m + 1 := by simp [him_eq]
          simp only [h1, ↓reduceDIte, h2]
          have hidx : (⟨(i.castSucc : Fin (m + 2)).1, h1⟩ : Fin (m + 1)) =
              ⟨m, Nat.lt_succ_self m⟩ := by
            ext; simp [Fin.val_castSucc, him_eq]
          rwa [hidx, hcm]
    · rintro ⟨c, hc_last, hc_rel⟩
      have hpred : (m : Ordinal.{u}) ≤ @WellFounded.rank α r hwf (c ⟨m, by omega⟩) := by
        rw [natCast_le_rank_iff hwf (c ⟨m, by omega⟩) m]
        refine ⟨fun j ↦ c j.castSucc, rfl, fun i ↦ ?_⟩
        convert hc_rel i.castSucc using 2
        ext; simp [Fin.val_castSucc]
      have hrel : r (c ⟨m, by omega⟩) x := by
        simpa [hc_last] using hc_rel ⟨m, Nat.lt_succ_self m⟩
      exact ⟨⟨c ⟨m, by omega⟩, hrel⟩, Order.lt_succ_iff.mpr hpred⟩

/-- Transfinite-chain characterization of `Ordinal.omega0 ≤ @WellFounded.rank α r hwf x`. -/
theorem omega_le_rank_iff {α : Type u} {r : α → α → Prop} (hwf : WellFounded r) (x : α) :
    Ordinal.omega0 ≤ @WellFounded.rank α r hwf x ↔
      ∀ m : ℕ, ∃ c : Fin (m + 1) → α,
        c ⟨m, Nat.lt_succ_self m⟩ = x ∧ ∀ i : Fin m, r (c i.castSucc) (c i.succ) := by
  rw [Ordinal.omega0_le]
  exact forall_congr' (natCast_le_rank_iff hwf x)

/-- **Kunen–Martin boundedness for `relRank`** on any Hausdorff space (in particular, any Borel
subset of a Polish space with the subtype topology). -/
theorem relRank_lt_omega_one_of_analytic {A : Type u} [TopologicalSpace A] [T2Space A]
    {R : A → A → Prop} (hwf : WellFounded R) (hR : AnalyticSet {p : A × A | R p.1 p.2}) :
    relRank R hwf < ω₁ := by
  obtain ⟨γ, hγ, hbound⟩ := MeasureTheory.AnalyticSet.exists_wellFoundedRank_lt_omega_one hwf hR
  exact ((relRank_le_iff hwf).mpr hbound).trans_lt hγ

private lemma analyticSet_subtype_rel_of_finer {A : Type u} (tA : TopologicalSpace A)
    (ht2 : @T2Space A tA) {B : Set A} {R : B → B → Prop} [t' : TopologicalSpace A]
    [PolishSpace A] (hle : t' ≤ tA) (hcl : IsClosed B)
    (hR : @AnalyticSet (A × A) (@instTopologicalSpaceProd A A tA tA)
      {p : A × A | ∃ h1 : p.1 ∈ B, ∃ h2 : p.2 ∈ B, R ⟨p.1, h1⟩ ⟨p.2, h2⟩}) :
    @AnalyticSet (B × B) (@instTopologicalSpaceProd B B
      (@instTopologicalSpaceSubtype A (· ∈ B) tA)
      (@instTopologicalSpaceSubtype A (· ∈ B) tA))
      {p : B × B | R p.1 p.2} := by
  have hpolB : PolishSpace B := hcl.polishSpace
  have hpolProd : PolishSpace (B × B) := PolishSpace.mk
  let ι : B × B → A × A := Prod.map Subtype.val Subtype.val
  have hval : Continuous[inferInstance, tA] (Subtype.val : B → A) :=
    (@continuous_def B A inferInstance tA).2 fun s hs ↦
      continuous_subtype_val.isOpen_preimage s (hle s hs)
  have hι : Continuous[inferInstance, @instTopologicalSpaceProd A A tA tA] ι :=
    @Continuous.prodMap A A B B tA tA inferInstance inferInstance Subtype.val Subtype.val hval hval
  have hpre : ι ⁻¹' {p : A × A | ∃ h1 : p.1 ∈ B, ∃ h2 : p.2 ∈ B, R ⟨p.1, h1⟩ ⟨p.2, h2⟩} =
      {p : B × B | R p.1 p.2} := by ext ⟨a, b⟩; simp [ι]
  have hT2Prod : @T2Space (A × A) (@instTopologicalSpaceProd A A tA tA) := by
    let _ : TopologicalSpace A := tA; have _ : T2Space A := ht2; infer_instance
  have hA' : AnalyticSet {p : B × B | R p.1 p.2} :=
    hpre ▸ @AnalyticSet.preimage (B × B) (A × A) inferInstance
      (@instTopologicalSpaceProd A A tA tA) hpolProd hT2Prod _ hR ι hι
  have hid_le : @instTopologicalSpaceProd B B inferInstance inferInstance ≤
      @instTopologicalSpaceProd B B (@instTopologicalSpaceSubtype A (· ∈ B) tA)
        (@instTopologicalSpaceSubtype A (· ∈ B) tA) :=
    prod_mono (induced_mono hle) (induced_mono hle)
  simpa only [id, Set.image_id'] using @AnalyticSet.image_of_continuous (B × B) inferInstance
    (B × B) (@instTopologicalSpaceProd B B (@instTopologicalSpaceSubtype A (· ∈ B) tA)
      (@instTopologicalSpaceSubtype A (· ∈ B) tA)) _ hA' id (continuous_id_of_le hid_le)

/-- For a Borel subset `B` of a Polish space `A`, a relation `R` on `B` has analytic graph in
`B × B` if and only if its zero-extension to `A × A` is analytic. -/
theorem analyticSet_subtype_rel_iff {A : Type u} [tA : TopologicalSpace A] [PolishSpace A]
    [MeasurableSpace A] [BorelSpace A] {B : Set A} (hB : MeasurableSet B) (R : B → B → Prop) :
    AnalyticSet {p : B × B | R p.1 p.2} ↔
      AnalyticSet {p : A × A | ∃ h1 : p.1 ∈ B, ∃ h2 : p.2 ∈ B, R ⟨p.1, h1⟩ ⟨p.2, h2⟩} := by
  constructor
  · intro hR
    let ι : B × B → A × A := Prod.map Subtype.val Subtype.val
    have himg : ι '' {p : B × B | R p.1 p.2} =
        {p : A × A | ∃ h1 : p.1 ∈ B, ∃ h2 : p.2 ∈ B, R ⟨p.1, h1⟩ ⟨p.2, h2⟩} := by
      ext ⟨a, b⟩
      simp only [ι, Set.mem_image, Set.mem_ofPred_eq, Prod.map_apply, Prod.mk.injEq, Prod.exists]
      exact ⟨fun ⟨⟨_, ha'⟩, ⟨_, hb'⟩, hR', rfl, rfl⟩ ↦ ⟨ha', hb', hR'⟩,
        fun ⟨ha, hb, hR'⟩ ↦ ⟨⟨a, ha⟩, ⟨b, hb⟩, hR', rfl, rfl⟩⟩
    rw [← himg]
    exact hR.image_of_continuous (continuous_subtype_val.prodMap continuous_subtype_val)
  · intro hR
    obtain ⟨τ', hle, hpol', hcl', _⟩ := hB.isClopenable
    exact @analyticSet_subtype_rel_of_finer A tA inferInstance B R τ' hpol' hle hcl' hR

/-- **Kunen–Martin boundedness for `relRank`** on a Borel subset `B` of a Polish space `A` via
ambient analyticity of the graph in `A × A`. -/
theorem relRank_lt_omega_one_of_analytic_borel {A : Type u} [TopologicalSpace A] [PolishSpace A]
    [MeasurableSpace A] [BorelSpace A] {B : Set A} (hB : MeasurableSet B) {R : B → B → Prop}
    (hwf : WellFounded R)
    (hR : AnalyticSet {p : A × A | ∃ h1 : p.1 ∈ B, ∃ h2 : p.2 ∈ B, R ⟨p.1, h1⟩ ⟨p.2, h2⟩}) :
    relRank R hwf < ω₁ :=
  relRank_lt_omega_one_of_analytic hwf ((analyticSet_subtype_rel_iff hB R).mpr hR)

end WellFoundedRank

/-! ### Simple Embeddability Spaces and Relation `<` -/

section SimpleSpaces

/-- The ambient Polish product space $\mathcal{N} \times \mathcal{N} \times \mathbb{N} \times
E^D$ for the simple embeddability ranks associated to an enumeration `x : ℕ → X` of `D`. -/
abbrev SimpleAmbient {X : Type*} (x : ℕ → X) (E : Type*) : Type _ :=
  Modulus × Modulus × ℕ × (Set.range x → E)

section MetricDefs

variable {X : Type*} [MetricSpace X]

/-- The closed space $\Omega(D, E) \subseteq \mathcal{N} \times \mathcal{N} \times \mathbb{N}
\times E^D$ of quadruples $(\kappa, \omega, k, \phi)$ satisfying the two-sided modulus bounds on
distinct points among $\{x_0, \dots, x_{k-1}\}$. -/
def simpleOmega (x : ℕ → X) (E : Type*) [MetricSpace E] : Set (SimpleAmbient x E) :=
  {q | ∀ (i j : ℕ), i < q.2.2.1 → j < q.2.2.1 → ∀ hne : x i ≠ x j,
    q.1.1 (Scale.floor (dist (x i) (x j)) (dist_pos.mpr hne)) ≤
      ENNReal.ofReal (dist (q.2.2.2 ⟨x i, i, rfl⟩) (q.2.2.2 ⟨x j, j, rfl⟩)) ∧
    ENNReal.ofReal (dist (q.2.2.2 ⟨x i, i, rfl⟩) (q.2.2.2 ⟨x j, j, rfl⟩)) ≤
      q.2.1.1 (Scale.ceil (dist (x i) (x j)) (dist_pos.mpr hne))}

/-- Definitional unfolding of `simpleOmega`. -/
theorem simpleOmega_def (x : ℕ → X) (E : Type*) [MetricSpace E] :
    simpleOmega x E = {q : SimpleAmbient x E | ∀ (i j : ℕ), i < q.2.2.1 → j < q.2.2.1 →
      ∀ hne : x i ≠ x j,
        q.1.1 (Scale.floor (dist (x i) (x j)) (dist_pos.mpr hne)) ≤
          ENNReal.ofReal (dist (q.2.2.2 ⟨x i, i, rfl⟩) (q.2.2.2 ⟨x j, j, rfl⟩)) ∧
        ENNReal.ofReal (dist (q.2.2.2 ⟨x i, i, rfl⟩) (q.2.2.2 ⟨x j, j, rfl⟩)) ≤
          q.2.1.1 (Scale.ceil (dist (x i) (x j)) (dist_pos.mpr hne))} :=
  rfl

@[simp] theorem mem_simpleOmega_iff {x : ℕ → X} {E : Type*} [MetricSpace E]
    {q : SimpleAmbient x E} :
    q ∈ simpleOmega x E ↔ ∀ (i j : ℕ), i < q.2.2.1 → j < q.2.2.1 → ∀ hne : x i ≠ x j,
      q.1.1 (Scale.floor (dist (x i) (x j)) (dist_pos.mpr hne)) ≤
        ENNReal.ofReal (dist (q.2.2.2 ⟨x i, i, rfl⟩) (q.2.2.2 ⟨x j, j, rfl⟩)) ∧
      ENNReal.ofReal (dist (q.2.2.2 ⟨x i, i, rfl⟩) (q.2.2.2 ⟨x j, j, rfl⟩)) ≤
        q.2.1.1 (Scale.ceil (dist (x i) (x j)) (dist_pos.mpr hne)) :=
  Iff.rfl

private def simpleSub (M : Set (Modulus × Modulus)) (x : ℕ → X) (E : Type*) [MetricSpace E] :
    Set (SimpleAmbient x E) :=
  {q ∈ simpleOmega x E | (q.1, q.2.1) ∈ M}

/-- The coarse embeddability space $\mathcal{Coa}(D, E) \subseteq \Omega(D, E)$. -/
def simpleCoa (x : ℕ → X) (E : Type*) [MetricSpace E] : Set (SimpleAmbient x E) :=
  {q ∈ simpleOmega x E | (q.1, q.2.1) ∈ coarseModuli}

/-- Definitional unfolding of `simpleCoa`. -/
theorem simpleCoa_def (x : ℕ → X) (E : Type*) [MetricSpace E] :
    simpleCoa x E = {q ∈ simpleOmega x E | (q.1, q.2.1) ∈ coarseModuli} :=
  rfl

@[simp] theorem mem_simpleCoa_iff {x : ℕ → X} {E : Type*} [MetricSpace E]
    {q : SimpleAmbient x E} :
    q ∈ simpleCoa x E ↔ q ∈ simpleOmega x E ∧ (q.1, q.2.1) ∈ coarseModuli :=
  Iff.rfl

/-- The uniform embeddability space $\mathcal{Uni}(D, E) \subseteq \Omega(D, E)$. -/
def simpleUni (x : ℕ → X) (E : Type*) [MetricSpace E] : Set (SimpleAmbient x E) :=
  {q ∈ simpleOmega x E | (q.1, q.2.1) ∈ uniformModuli}

/-- Definitional unfolding of `simpleUni`. -/
theorem simpleUni_def (x : ℕ → X) (E : Type*) [MetricSpace E] :
    simpleUni x E = {q ∈ simpleOmega x E | (q.1, q.2.1) ∈ uniformModuli} :=
  rfl

@[simp] theorem mem_simpleUni_iff {x : ℕ → X} {E : Type*} [MetricSpace E]
    {q : SimpleAmbient x E} :
    q ∈ simpleUni x E ↔ q ∈ simpleOmega x E ∧ (q.1, q.2.1) ∈ uniformModuli :=
  Iff.rfl

/-- The bi-Lipschitz embeddability space $\mathcal{Lip}(D, E) \subseteq \Omega(D, E)$. -/
def simpleLip (x : ℕ → X) (E : Type*) [MetricSpace E] : Set (SimpleAmbient x E) :=
  {q ∈ simpleOmega x E | (q.1, q.2.1) ∈ lipschitzModuli}

/-- Definitional unfolding of `simpleLip`. -/
theorem simpleLip_def (x : ℕ → X) (E : Type*) [MetricSpace E] :
    simpleLip x E = {q ∈ simpleOmega x E | (q.1, q.2.1) ∈ lipschitzModuli} :=
  rfl

@[simp] theorem mem_simpleLip_iff {x : ℕ → X} {E : Type*} [MetricSpace E]
    {q : SimpleAmbient x E} :
    q ∈ simpleLip x E ↔ q ∈ simpleOmega x E ∧ (q.1, q.2.1) ∈ lipschitzModuli :=
  Iff.rfl

end MetricDefs

section RelDefs

/-- The extension order $<$ on `SimpleAmbient x E`: `q` extends `q'` by one step with the same
moduli `(κ, ω)` and matching values on $\{x_0, \dots, x_{k'-1}\}$. -/
def SimpleRel {X : Type*} (x : ℕ → X) (E : Type*) (q q' : SimpleAmbient x E) : Prop :=
  q.1 = q'.1 ∧ q.2.1 = q'.2.1 ∧ q.2.2.1 = q'.2.2.1 + 1 ∧
    ∀ i < q'.2.2.1, q.2.2.2 ⟨x i, i, rfl⟩ = q'.2.2.2 ⟨x i, i, rfl⟩

/-- Definitional unfolding of `SimpleRel`. -/
theorem simpleRel_def {X : Type*} (x : ℕ → X) (E : Type*) (q q' : SimpleAmbient x E) :
    SimpleRel x E q q' ↔ q.1 = q'.1 ∧ q.2.1 = q'.2.1 ∧ q.2.2.1 = q'.2.2.1 + 1 ∧
      ∀ i < q'.2.2.1, q.2.2.2 ⟨x i, i, rfl⟩ = q'.2.2.2 ⟨x i, i, rfl⟩ :=
  Iff.rfl

variable {X : Type*} [MetricSpace X]

private def simpleSubRel (M : Set (Modulus × Modulus)) (x : ℕ → X) (E : Type*) [MetricSpace E]
    (q q' : simpleSub M x E) : Prop :=
  SimpleRel x E q.1 q'.1

/-- Restriction of `SimpleRel` to `simpleCoa x E`. -/
def simpleCoaRel (x : ℕ → X) (E : Type*) [MetricSpace E] (q q' : simpleCoa x E) : Prop :=
  SimpleRel x E q.1 q'.1

/-- Definitional unfolding of `simpleCoaRel`. -/
theorem simpleCoaRel_def (x : ℕ → X) (E : Type*) [MetricSpace E] (q q' : simpleCoa x E) :
    simpleCoaRel x E q q' ↔ SimpleRel x E q.1 q'.1 :=
  Iff.rfl

@[simp] theorem simpleCoaRel_iff {x : ℕ → X} {E : Type*} [MetricSpace E] {q q' : simpleCoa x E} :
    simpleCoaRel x E q q' ↔ SimpleRel x E q.1 q'.1 :=
  Iff.rfl

/-- Restriction of `SimpleRel` to `simpleUni x E`. -/
def simpleUniRel (x : ℕ → X) (E : Type*) [MetricSpace E] (q q' : simpleUni x E) : Prop :=
  SimpleRel x E q.1 q'.1

/-- Definitional unfolding of `simpleUniRel`. -/
theorem simpleUniRel_def (x : ℕ → X) (E : Type*) [MetricSpace E] (q q' : simpleUni x E) :
    simpleUniRel x E q q' ↔ SimpleRel x E q.1 q'.1 :=
  Iff.rfl

@[simp] theorem simpleUniRel_iff {x : ℕ → X} {E : Type*} [MetricSpace E] {q q' : simpleUni x E} :
    simpleUniRel x E q q' ↔ SimpleRel x E q.1 q'.1 :=
  Iff.rfl

/-- Restriction of `SimpleRel` to `simpleLip x E`. -/
def simpleLipRel (x : ℕ → X) (E : Type*) [MetricSpace E] (q q' : simpleLip x E) : Prop :=
  SimpleRel x E q.1 q'.1

/-- Definitional unfolding of `simpleLipRel`. -/
theorem simpleLipRel_def (x : ℕ → X) (E : Type*) [MetricSpace E] (q q' : simpleLip x E) :
    simpleLipRel x E q q' ↔ SimpleRel x E q.1 q'.1 :=
  Iff.rfl

@[simp] theorem simpleLipRel_iff {x : ℕ → X} {E : Type*} [MetricSpace E] {q q' : simpleLip x E} :
    simpleLipRel x E q q' ↔ SimpleRel x E q.1 q'.1 :=
  Iff.rfl

end RelDefs

section TopologyBorel

private lemma continuous_simpleMap {X E : Type*} [TopologicalSpace E] (x : ℕ → X) :
    Continuous (fun q : SimpleAmbient x E ↦ q.2.2.2) :=
  continuous_snd.comp (continuous_snd.comp continuous_snd)

private lemma continuous_simpleEval {X E : Type*} [TopologicalSpace E] (x : ℕ → X) (i : ℕ) :
    Continuous (fun q : SimpleAmbient x E ↦ q.2.2.2 ⟨x i, i, rfl⟩) :=
  (continuous_apply ⟨x i, i, rfl⟩).comp (continuous_simpleMap x)

private lemma continuous_simpleLen {X E : Type*} [TopologicalSpace E] (x : ℕ → X) :
    Continuous (fun q : SimpleAmbient x E ↦ q.2.2.1) :=
  continuous_fst.comp (continuous_snd.comp continuous_snd)

/-- $\Omega(D, E)$ is a closed subset of `SimpleAmbient x E`. -/
theorem isClosed_simpleOmega {X E : Type*} [MetricSpace X] [MetricSpace E] (x : ℕ → X) :
    IsClosed (simpleOmega x E) := by
  have heq : simpleOmega x E = ⋂ (i : ℕ) (j : ℕ) (hne : x i ≠ x j),
      {q : SimpleAmbient x E | ¬ (i < q.2.2.1 ∧ j < q.2.2.1)} ∪
        ({q : SimpleAmbient x E |
            q.1.1 (Scale.floor (dist (x i) (x j)) (dist_pos.mpr hne)) ≤
              ENNReal.ofReal (dist (q.2.2.2 ⟨x i, i, rfl⟩) (q.2.2.2 ⟨x j, j, rfl⟩))} ∩
          {q : SimpleAmbient x E |
            ENNReal.ofReal (dist (q.2.2.2 ⟨x i, i, rfl⟩) (q.2.2.2 ⟨x j, j, rfl⟩)) ≤
              q.2.1.1 (Scale.ceil (dist (x i) (x j)) (dist_pos.mpr hne))}) := by
    ext q
    simp only [mem_simpleOmega_iff, Set.mem_iInter, Set.mem_union, Set.mem_inter_iff,
      Set.mem_ofPred_eq, not_and]
    constructor
    · intro h i j hne
      by_cases hi : i < q.2.2.1
      · by_cases hj : j < q.2.2.1
        · exact Or.inr (h i j hi hj hne)
        · exact Or.inl fun _ ↦ hj
      · exact Or.inl fun h0 ↦ absurd h0 hi
    · intro h i j hi hj hne
      rcases h i j hne with hno | hok
      · exact absurd hj (hno hi)
      · exact hok
  rw [heq]
  refine isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun hne ↦ ?_
  refine IsClosed.union ?_ (IsClosed.inter ?_ ?_)
  · exact (isClosed_discrete {k : ℕ | ¬ (i < k ∧ j < k)}).preimage (continuous_simpleLen x)
  · exact isClosed_le
      ((continuous_eval_modulus _).comp continuous_fst)
      (ENNReal.continuous_ofReal.comp
        ((continuous_simpleEval x i).dist (continuous_simpleEval x j)))
  · exact isClosed_le
      (ENNReal.continuous_ofReal.comp
        ((continuous_simpleEval x i).dist (continuous_simpleEval x j)))
      ((continuous_eval_modulus _).comp (continuous_fst.comp continuous_snd))

/-- `SimpleRel x E` is a closed relation on `SimpleAmbient x E`. -/
theorem isClosed_simpleRel {X E : Type*} [TopologicalSpace E] [T2Space E] (x : ℕ → X) :
    IsClosed {p : SimpleAmbient x E × SimpleAmbient x E | SimpleRel x E p.1 p.2} := by
  have heq : {p : SimpleAmbient x E × SimpleAmbient x E | SimpleRel x E p.1 p.2} =
      {p | p.1.1 = p.2.1} ∩ {p | p.1.2.1 = p.2.2.1} ∩ {p | p.1.2.2.1 = p.2.2.2.1 + 1} ∩
        ⋂ i : ℕ, {p | ¬ (i < p.2.2.2.1)} ∪
          {p | p.1.2.2.2 ⟨x i, i, rfl⟩ = p.2.2.2.2 ⟨x i, i, rfl⟩} := by
    ext ⟨q, q'⟩
    simp only [simpleRel_def, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_union, ← imp_iff_not_or, and_assoc]
  rw [heq]
  refine (((IsClosed.inter ?_ ?_).inter ?_).inter (isClosed_iInter fun i ↦ IsClosed.union ?_ ?_))
  · exact isClosed_eq (continuous_fst.comp continuous_fst) (continuous_fst.comp continuous_snd)
  · exact isClosed_eq (continuous_fst.comp (continuous_snd.comp continuous_fst))
      (continuous_fst.comp (continuous_snd.comp continuous_snd))
  · exact isClosed_eq ((continuous_simpleLen x).comp continuous_fst)
      (continuous_of_discreteTopology.comp ((continuous_simpleLen x).comp continuous_snd))
  · exact (isClosed_discrete {k : ℕ | ¬ (i < k)}).preimage
      ((continuous_simpleLen x).comp continuous_snd)
  · exact isClosed_eq ((continuous_simpleEval x i).comp continuous_fst)
      ((continuous_simpleEval x i).comp continuous_snd)

section BorelSpaces

private lemma borelSpace_simpleAmbient {X E : Type*} [TopologicalSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] (x : ℕ → X) :
    BorelSpace (SimpleAmbient x E) := by
  have _ : Countable (Set.range x) := (Set.countable_range x).to_subtype
  have _ : SecondCountableTopology (Set.range x → E) := inferInstance
  have _ : BorelSpace (Set.range x → E) := inferInstance
  infer_instance

variable {X E : Type*} [MetricSpace X] [MetricSpace E] [SeparableSpace E]
  [MeasurableSpace E] [BorelSpace E]

/-- $\Omega(D, E)$ is Borel measurable in `SimpleAmbient x E`. -/
theorem measurableSet_simpleOmega (x : ℕ → X) : MeasurableSet (simpleOmega x E) := by
  have _ : SecondCountableTopology E := UniformSpace.secondCountable_of_separable E
  have _ : BorelSpace (SimpleAmbient x E) := borelSpace_simpleAmbient x
  exact (isClosed_simpleOmega x).measurableSet

private lemma measurableSet_simpleSub (x : ℕ → X) {M : Set (Modulus × Modulus)}
    (hM : MeasurableSet M) : MeasurableSet (simpleSub M x E) := by
  have _ : SecondCountableTopology E := UniformSpace.secondCountable_of_separable E
  have _ : BorelSpace (SimpleAmbient x E) := borelSpace_simpleAmbient x
  exact (measurableSet_simpleOmega x).inter
    (hM.preimage (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))

/-- $\mathcal{Coa}(D, E)$ is Borel measurable in `SimpleAmbient x E`. -/
theorem measurableSet_simpleCoa (x : ℕ → X) : MeasurableSet (simpleCoa x E) :=
  measurableSet_simpleSub x measurableSet_coarseModuli

/-- $\mathcal{Uni}(D, E)$ is Borel measurable in `SimpleAmbient x E`. -/
theorem measurableSet_simpleUni (x : ℕ → X) : MeasurableSet (simpleUni x E) :=
  measurableSet_simpleSub x measurableSet_uniformModuli

/-- $\mathcal{Lip}(D, E)$ is Borel measurable in `SimpleAmbient x E`. -/
theorem measurableSet_simpleLip (x : ℕ → X) : MeasurableSet (simpleLip x E) :=
  measurableSet_simpleSub x measurableSet_lipschitzModuli

end BorelSpaces

end TopologyBorel

end SimpleSpaces

/-! ### Ill-Foundedness Characterization -/

section IllFoundedness

private lemma not_wellFounded_simpleSubRel_iff {X E : Type*} [MetricSpace X] [MetricSpace E]
    (x : ℕ → X) {M : Set (Modulus × Modulus)}
    (hM_mono : ∀ {κ κ' μ μ' : Modulus}, (κ, μ) ∈ M →
      (∀ r : Scale, κ.1 r ≤ κ'.1 r) → (∀ r : Scale, μ'.1 r ≤ μ.1 r) → (κ', μ') ∈ M) :
    ¬ WellFounded (simpleSubRel M x E) ↔
      ∃ φ : Set.range x → E, (compressionModulus φ, expansionModulus φ) ∈ M := by
  classical
  constructor
  · intro hnwf
    have hne : ¬ IsEmpty {f : ℕ → simpleSub M x E //
        ∀ n : ℕ, simpleSubRel M x E (f (n + 1)) (f n)} := by
      rw [← wellFounded_iff_isEmpty_descending_chain]
      exact hnwf
    rw [not_isEmpty_iff] at hne
    obtain ⟨⟨f, hf⟩⟩ := hne
    let κ : Modulus := (f 0).1.1
    let μ : Modulus := (f 0).1.2.1
    let k₀ : ℕ := (f 0).1.2.2.1
    have hM0 : (κ, μ) ∈ M := (f 0).2.2
    have hshape : ∀ n : ℕ,
        (f n).1.1 = κ ∧ (f n).1.2.1 = μ ∧ (f n).1.2.2.1 = k₀ + n := by
      intro n
      induction n with
      | zero => exact ⟨rfl, rfl, rfl⟩
      | succ n ih =>
        obtain ⟨h1, h2, h3, _⟩ := hf n
        exact ⟨h1.trans ih.1, h2.trans ih.2.1, by omega⟩
    have hagree : ∀ (d n i : ℕ), i < k₀ + n →
        (f (n + d)).1.2.2.2 ⟨x i, i, rfl⟩ = (f n).1.2.2.2 ⟨x i, i, rfl⟩ := by
      intro d n i hi
      induction d with
      | zero => rfl
      | succ d ih =>
        obtain ⟨_, _, _, hstep⟩ := hf (n + d)
        have hi' : i < (f (n + d)).1.2.2.1 := by
          rw [(hshape (n + d)).2.2]
          omega
        exact (hstep i hi').trans ih
    let φ : Set.range x → E := fun u ↦ (f (u.2.choose + 1)).1.2.2.2 u
    have hφ_eval : ∀ (n i : ℕ), i < k₀ + n →
        φ ⟨x i, i, rfl⟩ = (f n).1.2.2.2 ⟨x i, i, rfl⟩ := by
      intro n i hin
      let u : Set.range x := ⟨x i, i, rfl⟩
      let j : ℕ := u.2.choose
      have hj_lt : j < k₀ + (j + 1) := by omega
      have hu_j : (⟨x j, j, rfl⟩ : Set.range x) = u := Subtype.ext u.2.choose_spec
      have h1 : (f ((j + 1) + n)).1.2.2.2 u = (f (j + 1)).1.2.2.2 u := by
        simpa only [hu_j] using hagree n (j + 1) j hj_lt
      have h2 : (f (n + (j + 1))).1.2.2.2 u = (f n).1.2.2.2 u :=
        hagree (j + 1) n i hin
      change (f (j + 1)).1.2.2.2 u = (f n).1.2.2.2 u
      rw [← h1, Nat.add_comm (j + 1) n, h2]
    have hbound : ∀ ⦃u v : Set.range x⦄ (hne : u ≠ v),
        κ.1 (Scale.floor (dist u v) (dist_pos.mpr hne)) ≤ ENNReal.ofReal (dist (φ u) (φ v)) ∧
        ENNReal.ofReal (dist (φ u) (φ v)) ≤ μ.1 (Scale.ceil (dist u v) (dist_pos.mpr hne)) := by
      intro u v hne
      obtain ⟨i, hi⟩ := u.2
      obtain ⟨j, hj⟩ := v.2
      have hxne : x i ≠ x j := fun h ↦ hne (Subtype.ext (hi.symm.trans (h.trans hj)))
      let n : ℕ := max i j + 1
      have hin : i < (f n).1.2.2.1 := by rw [(hshape n).2.2]; omega
      have hjn : j < (f n).1.2.2.1 := by rw [(hshape n).2.2]; omega
      have hmem := (mem_simpleOmega_iff.mp (f n).2.1) i j hin hjn hxne
      rw [(hshape n).1, (hshape n).2.1] at hmem
      have hφi := hφ_eval n i (by omega)
      have hφj := hφ_eval n j (by omega)
      have hui : (⟨x i, i, rfl⟩ : Set.range x) = u := Subtype.ext hi
      have hvj : (⟨x j, j, rfl⟩ : Set.range x) = v := Subtype.ext hj
      rw [← hφi, ← hφj, hui, hvj] at hmem
      simpa [Subtype.dist_eq, hi, hj] using hmem
    refine ⟨φ, hM_mono hM0 (fun r ↦ ?_) (fun r ↦ ?_)⟩
    · rw [le_compressionModulus_iff]
      intro u v huv
      have hne : u ≠ v := dist_pos.mp (r.pos.trans_le huv)
      exact (κ.mono ((Scale.le_floor_iff (dist_pos.mpr hne)).mpr huv)).trans (hbound hne).1
    · rw [expansionModulus_le_iff]
      intro u v huv
      by_cases huv_eq : u = v
      · subst huv_eq; simp
      · exact (hbound huv_eq).2.trans
          (μ.mono ((Scale.ceil_le_iff (dist_pos.mpr huv_eq)).mpr huv))
  · rintro ⟨φ, hφ⟩
    rw [wellFounded_iff_isEmpty_descending_chain, not_isEmpty_iff]
    have hmem : ∀ n : ℕ, (compressionModulus φ, expansionModulus φ, n, φ) ∈ simpleSub M x E := by
      intro n
      refine ⟨?_, hφ⟩
      intro i j _ _ hne
      have hne' : (⟨x i, i, rfl⟩ : Set.range x) ≠ ⟨x j, j, rfl⟩ := fun h ↦
        hne (congrArg Subtype.val h)
      simpa [Subtype.dist_eq] using compressionModulus_le_dist_le_expansionModulus φ hne'
    refine ⟨⟨fun n ↦ ⟨(compressionModulus φ, expansionModulus φ, n, φ), hmem n⟩, fun n ↦ ?_⟩⟩
    exact ⟨rfl, rfl, rfl, fun _ _ ↦ rfl⟩

/-- Dense-subset uniform ill-foundedness (no completeness required): `<` on `simpleUni x E` is
ill-founded if and only if `Set.range x` uniformly embeds into `E`. -/
theorem not_wellFounded_simpleUniRel_iff_range {X E : Type*} [MetricSpace X] [MetricSpace E]
    (x : ℕ → X) :
    ¬ WellFounded (simpleUniRel x E) ↔ ∃ φ : Set.range x → E, IsUniformEmbeddingMap φ :=
  not_wellFounded_simpleSubRel_iff x (fun h hκ hω ↦ uniformModuli_mono h hκ hω)

/-- Dense-subset bi-Lipschitz ill-foundedness (no completeness required): `<` on `simpleLip x E`
is ill-founded if and only if `Set.range x` bi-Lipschitz embeds into `E`. -/
theorem not_wellFounded_simpleLipRel_iff_range {X E : Type*} [MetricSpace X] [MetricSpace E]
    (x : ℕ → X) :
    ¬ WellFounded (simpleLipRel x E) ↔ ∃ φ : Set.range x → E, IsBiLipschitzEmbeddingMap φ :=
  not_wellFounded_simpleSubRel_iff x (fun h hκ hω ↦ lipschitzModuli_mono h hκ hω)

/-- For a dense sequence `x : ℕ → X`, `<` on `simpleCoa x E` is ill-founded if and only if `X`
coarsely embeds into `E` (requiring no completeness of `E`). -/
theorem not_wellFounded_simpleCoaRel_iff {X E : Type*} [MetricSpace X] [MetricSpace E]
    {x : ℕ → X} (hD : Dense (Set.range x)) :
    ¬ WellFounded (simpleCoaRel x E) ↔ ∃ φ : X → E, IsCoarseEmbeddingMap φ := by
  have hsub : ¬ WellFounded (simpleCoaRel x E) ↔
      ∃ φ : Set.range x → E, IsCoarseEmbeddingMap φ :=
    not_wellFounded_simpleSubRel_iff x (fun h hκ hω ↦ coarseModuli_mono h hκ hω)
  rw [hsub]
  constructor
  · rintro ⟨φ, hφ⟩
    obtain ⟨ψ, _, hψ⟩ := exists_isCoarseEmbeddingMap_of_dense hD hφ
    exact ⟨ψ, hψ⟩
  · rintro ⟨φ, hφ⟩
    exact ⟨φ ∘ Subtype.val, hφ.comp (isCoarseEmbeddingMap_subtypeVal (Set.range x))⟩

/-- For a dense sequence `x : ℕ → X` and complete `E`, `<` on `simpleUni x E` is ill-founded if
and only if `X` uniformly embeds into `E`. -/
theorem not_wellFounded_simpleUniRel_iff {X E : Type*} [MetricSpace X] [MetricSpace E]
    [CompleteSpace E] {x : ℕ → X} (hD : Dense (Set.range x)) :
    ¬ WellFounded (simpleUniRel x E) ↔ ∃ φ : X → E, IsUniformEmbeddingMap φ := by
  rw [not_wellFounded_simpleUniRel_iff_range]
  constructor
  · rintro ⟨φ, hφ⟩
    obtain ⟨ψ, _, hψ⟩ := exists_isUniformEmbeddingMap_of_dense hD hφ
    exact ⟨ψ, hψ⟩
  · rintro ⟨φ, hφ⟩
    exact ⟨φ ∘ Subtype.val, hφ.comp (isUniformEmbeddingMap_subtypeVal (Set.range x))⟩

/-- For a dense sequence `x : ℕ → X` and complete `E`, `<` on `simpleLip x E` is ill-founded if
and only if `X` bi-Lipschitz embeds into `E`. -/
theorem not_wellFounded_simpleLipRel_iff {X E : Type*} [MetricSpace X] [MetricSpace E]
    [CompleteSpace E] {x : ℕ → X} (hD : Dense (Set.range x)) :
    ¬ WellFounded (simpleLipRel x E) ↔ ∃ φ : X → E, IsBiLipschitzEmbeddingMap φ := by
  rw [not_wellFounded_simpleLipRel_iff_range]
  constructor
  · rintro ⟨φ, hφ⟩
    obtain ⟨ψ, _, hψ⟩ := exists_isBiLipschitzEmbeddingMap_of_dense hD hφ
    exact ⟨ψ, hψ⟩
  · rintro ⟨φ, hφ⟩
    exact ⟨φ ∘ Subtype.val, hφ.comp (isBiLipschitzEmbeddingMap_subtypeVal (Set.range x))⟩

/-! ### Completeness Counterexample on `ℚ` -/

/-- Explicit enumeration of $\mathbb{Q} \subseteq \mathbb{R}$. -/
noncomputable def ratEnum (n : ℕ) : ℝ :=
  ((Encodable.decode (α := ℚ) n).getD 0 : ℝ)

/-- The range of `ratEnum` equals the image of `ℚ` in `ℝ`. -/
theorem range_ratEnum : Set.range ratEnum = Set.range ((↑) : ℚ → ℝ) := by
  ext y
  refine ⟨?_, ?_⟩
  · rintro ⟨n, rfl⟩
    exact ⟨_, rfl⟩
  · rintro ⟨q, rfl⟩
    exact ⟨Encodable.encode q, by simp [ratEnum]⟩

/-- `Set.range ratEnum` is dense in `ℝ`. -/
theorem dense_range_ratEnum : Dense (Set.range ratEnum) := by
  rw [range_ratEnum]
  exact Rat.denseRange_cast

private lemma exists_isBiLipschitzEmbeddingMap_range_ratEnum :
    ∃ φ : Set.range ratEnum → ℚ, IsBiLipschitzEmbeddingMap φ := by
  classical
  let φ : Set.range ratEnum → ℚ := fun u ↦ (range_ratEnum.subset u.2).choose
  have hφ_spec : ∀ u : Set.range ratEnum, (φ u : ℝ) = u.1 := fun u ↦
    (range_ratEnum.subset u.2).choose_spec
  have hφ_iso : Isometry φ := by
    rw [isometry_iff_dist_eq]
    intro u v
    calc dist (φ u) (φ v) = dist (φ u : ℝ) (φ v : ℝ) := by simp [Rat.dist_eq, Real.dist_eq]
      _ = dist u v := by simp [hφ_spec u, hφ_spec v, Subtype.dist_eq]
  exact ⟨φ, isBiLipschitzEmbeddingMap_iff_exists_biLipschitzWith.mpr
    ⟨1, 1, hφ_iso.biLipschitzWith⟩⟩

private lemma not_exists_isUniformEmbeddingMap_real_rat :
    ¬ ∃ φ : ℝ → ℚ, IsUniformEmbeddingMap φ := by
  rintro ⟨φ, hφ⟩
  have hinj : Function.Injective φ :=
    (isUniformEmbeddingMap_iff_isUniformEmbedding.mp hφ).injective
  exact not_countable (α := ℝ) hinj.countable

/-- For $X = \mathbb{R}$ and the incomplete target $E = \mathbb{Q}$ with $D = \mathbb{Q}$,
`<` on `simpleUni ratEnum ℚ` is ill-founded while no uniform embedding $\mathbb{R} \to \mathbb{Q}$
exists. -/
theorem exists_illFounded_simpleUniRel_not_exists_uniformEmbedding_rat :
    Dense (Set.range ratEnum) ∧
      ¬ WellFounded (simpleUniRel ratEnum ℚ) ∧
      ¬ ∃ φ : ℝ → ℚ, IsUniformEmbeddingMap φ := by
  obtain ⟨φ, hφ⟩ := exists_isBiLipschitzEmbeddingMap_range_ratEnum
  exact ⟨dense_range_ratEnum,
    (not_wellFounded_simpleUniRel_iff_range ratEnum).mpr ⟨φ, hφ.isUniformEmbeddingMap⟩,
    not_exists_isUniformEmbeddingMap_real_rat⟩

/-- For $X = \mathbb{R}$ and the incomplete target $E = \mathbb{Q}$ with $D = \mathbb{Q}$,
`<` on `simpleLip ratEnum ℚ` is ill-founded while no bi-Lipschitz embedding
$\mathbb{R} \to \mathbb{Q}$ exists. -/
theorem exists_illFounded_simpleLipRel_not_exists_biLipschitzEmbedding_rat :
    Dense (Set.range ratEnum) ∧
      ¬ WellFounded (simpleLipRel ratEnum ℚ) ∧
      ¬ ∃ φ : ℝ → ℚ, IsBiLipschitzEmbeddingMap φ := by
  obtain ⟨φ, hφ⟩ := exists_isBiLipschitzEmbeddingMap_range_ratEnum
  exact ⟨dense_range_ratEnum,
    (not_wellFounded_simpleLipRel_iff_range ratEnum).mpr ⟨φ, hφ⟩,
    fun ⟨ψ, hψ⟩ ↦ not_exists_isUniformEmbeddingMap_real_rat ⟨ψ, hψ.isUniformEmbeddingMap⟩⟩

end IllFoundedness

/-! ### Countable-Rank Dichotomy -/

section MainTheorem

private lemma polishSpace_nat : PolishSpace ℕ := by
  let _ : UniformSpace ℕ := ⊥
  have _ : (𝓤 ℕ).IsCountablyGenerated := by
    rw [DiscreteUniformity.eq_principal_setRelId]; infer_instance
  have _ : IsCompletelyMetrizableSpace ℕ :=
    IsCompletelyMetrizableSpace.of_completeSpace_metrizable
  exact PolishSpace.mk

private lemma relRank_simpleSub_lt_omega_one {X E : Type*} [MetricSpace X] [MetricSpace E]
    [SeparableSpace E] [CompleteSpace E] (x : ℕ → X) {M : Set (Modulus × Modulus)}
    (hM : MeasurableSet M) (hwf : WellFounded (simpleSubRel M x E)) :
    relRank (simpleSubRel M x E) hwf < ω₁ := by
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  have _ : Countable (Set.range x) := (Set.countable_range x).to_subtype
  have _ : SecondCountableTopology E := UniformSpace.secondCountable_of_separable E
  have _ : SecondCountableTopology (Set.range x → E) := inferInstance
  have _ : SeparableSpace (Set.range x → E) := inferInstance
  have _ : PolishSpace (Set.range x → E) := PolishSpace.mk
  have _ : PolishSpace ℕ := polishSpace_nat
  have _ : PolishSpace (SimpleAmbient x E) := PolishSpace.mk
  have _ : BorelSpace (SimpleAmbient x E) := borelSpace_simpleAmbient x
  have hB : MeasurableSet (simpleSub M x E) := measurableSet_simpleSub x hM
  have hrel_meas : MeasurableSet {p : SimpleAmbient x E × SimpleAmbient x E |
      ∃ h1 : p.1 ∈ simpleSub M x E, ∃ h2 : p.2 ∈ simpleSub M x E,
        simpleSubRel M x E ⟨p.1, h1⟩ ⟨p.2, h2⟩} := by
    convert (isClosed_simpleRel x).measurableSet.inter (hB.prod hB) using 1
    ext ⟨a, b⟩
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_prod]
    exact ⟨fun ⟨ha, hb, h⟩ ↦ ⟨h, ha, hb⟩, fun ⟨h, ha, hb⟩ ↦ ⟨ha, hb, h⟩⟩
  exact relRank_lt_omega_one_of_analytic_borel hB hwf hrel_meas.analyticSet

/-- Coarse countable-rank dichotomy: for a dense sequence `x : ℕ → X` and a separable complete
metric space `E`, either `X` coarsely embeds into `E` or `simpleCoaRel x E` is well-founded with
countable rank `< ω₁`. -/
theorem exists_isCoarseEmbeddingMap_or_relRank_simpleCoa_lt_omega_one {X E : Type*}
    [MetricSpace X] [MetricSpace E] [SeparableSpace E] [CompleteSpace E]
    {x : ℕ → X} (hD : Dense (Set.range x)) :
    (∃ φ : X → E, IsCoarseEmbeddingMap φ) ∨
      ∃ hwf : WellFounded (simpleCoaRel x E), relRank (simpleCoaRel x E) hwf < ω₁ := by
  by_cases hwf : WellFounded (simpleCoaRel x E)
  · exact Or.inr ⟨hwf, relRank_simpleSub_lt_omega_one x measurableSet_coarseModuli hwf⟩
  · exact Or.inl ((not_wellFounded_simpleCoaRel_iff hD).mp hwf)

/-- Uniform countable-rank dichotomy: for a dense sequence `x : ℕ → X` and a separable complete
metric space `E`, either `X` uniformly embeds into `E` or `simpleUniRel x E` is well-founded with
countable rank `< ω₁`. -/
theorem exists_isUniformEmbeddingMap_or_relRank_simpleUni_lt_omega_one {X E : Type*}
    [MetricSpace X] [MetricSpace E] [SeparableSpace E] [CompleteSpace E]
    {x : ℕ → X} (hD : Dense (Set.range x)) :
    (∃ φ : X → E, IsUniformEmbeddingMap φ) ∨
      ∃ hwf : WellFounded (simpleUniRel x E), relRank (simpleUniRel x E) hwf < ω₁ := by
  by_cases hwf : WellFounded (simpleUniRel x E)
  · exact Or.inr ⟨hwf, relRank_simpleSub_lt_omega_one x measurableSet_uniformModuli hwf⟩
  · exact Or.inl ((not_wellFounded_simpleUniRel_iff hD).mp hwf)

/-- Bi-Lipschitz countable-rank dichotomy: for a dense sequence `x : ℕ → X` and a separable complete
metric space `E`, either `X` bi-Lipschitz embeds into `E` or `simpleLipRel x E` is well-founded
with countable rank `< ω₁`. -/
theorem exists_isBiLipschitzEmbeddingMap_or_relRank_simpleLip_lt_omega_one {X E : Type*}
    [MetricSpace X] [MetricSpace E] [SeparableSpace E] [CompleteSpace E]
    {x : ℕ → X} (hD : Dense (Set.range x)) :
    (∃ φ : X → E, IsBiLipschitzEmbeddingMap φ) ∨
      ∃ hwf : WellFounded (simpleLipRel x E), relRank (simpleLipRel x E) hwf < ω₁ := by
  by_cases hwf : WellFounded (simpleLipRel x E)
  · exact Or.inr ⟨hwf, relRank_simpleSub_lt_omega_one x measurableSet_lipschitzModuli hwf⟩
  · exact Or.inl ((not_wellFounded_simpleLipRel_iff hD).mp hwf)

end MainTheorem

/-! ### Non-Vacuity Witnesses -/

section Witnesses

/-- Positive-branch witness: for `X = ℝ`, `E = ℝ`, and `ratEnum`, the embedding branch holds and
`<` is ill-founded on `simpleLip ratEnum ℝ`. -/
theorem not_wellFounded_simpleLipRel_rat_real :
    (∃ φ : ℝ → ℝ, IsBiLipschitzEmbeddingMap φ) ∧ ¬ WellFounded (simpleLipRel ratEnum ℝ) :=
  ⟨⟨id, isBiLipschitzEmbeddingMap_id_real⟩,
    (not_wellFounded_simpleLipRel_iff dense_range_ratEnum).mpr
      ⟨id, isBiLipschitzEmbeddingMap_id_real⟩⟩

/-- `ℝ` does not coarsely embed into the compact interval `[0, 1]`. -/
theorem not_exists_isCoarseEmbeddingMap_real_Icc :
    ¬ ∃ φ : ℝ → Set.Icc (0 : ℝ) 1, IsCoarseEmbeddingMap φ := by
  rintro ⟨φ, hφ⟩
  rw [isCoarseEmbeddingMap_iff, ENNReal.tendsto_nhds_top_iff_nat] at hφ
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hφ.2 2)
  have hbd : (2 : ℝ≥0∞) ≤
      (compressionModulus φ).1 (Scale.ofNat (N + 1) (Nat.succ_pos N)) :=
    (hN N le_rfl).le
  have hle : (compressionModulus φ).1 (Scale.ofNat (N + 1) (Nat.succ_pos N)) ≤
      ENNReal.ofReal (dist (φ 0) (φ ((N + 1 : ℕ) : ℝ))) :=
    compressionModulus_le_of_le_dist φ (by
      rw [Scale.coe_ofNat, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (by positivity))]
      linarith)
  have hdist : dist (φ 0) (φ ((N + 1 : ℕ) : ℝ)) ≤ 1 := by
    rw [Subtype.dist_eq, Real.dist_eq, abs_sub_le_iff]
    have h0 := (φ 0).2
    have h1 := (φ ((N + 1 : ℕ) : ℝ)).2
    constructor <;> linarith [h0.1, h0.2, h1.1, h1.2]
  have h21 : (2 : ℝ≥0∞) ≤ ENNReal.ofReal 1 :=
    hbd.trans (hle.trans (ENNReal.ofReal_le_ofReal hdist))
  rw [ENNReal.ofReal_one] at h21
  exact absurd h21 (by norm_num)

/-- `ℝ` does not uniformly embed into the compact interval `[0, 1]`. -/
theorem not_exists_isUniformEmbeddingMap_real_Icc :
    ¬ ∃ φ : ℝ → Set.Icc (0 : ℝ) 1, IsUniformEmbeddingMap φ := by
  rintro ⟨φ, hφ⟩
  obtain ⟨_, hrefl⟩ :=
    Metric.isUniformInducing_iff.mp (isUniformEmbeddingMap_iff_isUniformEmbedding.mp hφ).1
  obtain ⟨ε, hε_pos, hε⟩ := hrefl 1 one_pos
  obtain ⟨z, -, f, hf_mono, hf_lim⟩ :=
    isCompact_univ.tendsto_subseq (x := fun n : ℕ ↦ φ (n : ℝ)) (fun _ ↦ Set.mem_univ _)
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hf_lim.cauchySeq ε hε_pos
  have hdist1 : dist ((f N : ℕ) : ℝ) ((f (N + 1) : ℕ) : ℝ) < 1 :=
    hε (hN N le_rfl (N + 1) (Nat.le_succ N))
  have hlt : ((f N : ℕ) : ℝ) + 1 ≤ ((f (N + 1) : ℕ) : ℝ) := by
    exact_mod_cast hf_mono (Nat.lt_succ_self N)
  rw [Real.dist_eq, abs_sub_comm, abs_of_pos (by linarith)] at hdist1
  linarith

/-- `ℝ` does not bi-Lipschitz embed into the compact interval `[0, 1]`. -/
theorem not_exists_isBiLipschitzEmbeddingMap_real_Icc :
    ¬ ∃ φ : ℝ → Set.Icc (0 : ℝ) 1, IsBiLipschitzEmbeddingMap φ := fun ⟨φ, hφ⟩ ↦
  not_exists_isCoarseEmbeddingMap_real_Icc ⟨φ, hφ.isCoarseEmbeddingMap⟩

private noncomputable def unitModulus : Modulus where
  val r := ENNReal.ofReal (r : ℝ)
  property _ _ hrs := ENNReal.ofReal_le_ofReal (Scale.le_iff_coe.mp hrs)

private lemma unitModuli_mem_lipschitzModuli : (unitModulus, unitModulus) ∈ lipschitzModuli := by
  refine ⟨1 / 2, 2, by norm_num, by norm_num, fun r ↦ ⟨?_, ?_⟩⟩
  · exact ENNReal.ofReal_le_ofReal (by nlinarith [r.pos])
  · exact ENNReal.ofReal_le_ofReal (by nlinarith [r.pos])

private lemma one_lt_relRank_simpleSub_real_Icc {M : Set (Modulus × Modulus)}
    (hM : (unitModulus, unitModulus) ∈ M)
    (hwf : WellFounded (simpleSubRel M ratEnum (Set.Icc (0 : ℝ) 1))) :
    1 < relRank (simpleSubRel M ratEnum (Set.Icc (0 : ℝ) 1)) hwf := by
  let φ₀ : Set.range ratEnum → Set.Icc (0 : ℝ) 1 := fun _ ↦ ⟨0, by norm_num⟩
  let q₀ : simpleSub M ratEnum (Set.Icc (0 : ℝ) 1) :=
    ⟨(unitModulus, unitModulus, 0, φ₀), ⟨fun _ _ hi _ _ ↦ absurd hi (Nat.not_lt_zero _), hM⟩⟩
  let q₁ : simpleSub M ratEnum (Set.Icc (0 : ℝ) 1) :=
    ⟨(unitModulus, unitModulus, 1, φ₀),
      ⟨fun i j hi hj hne ↦ by
        dsimp only at hi hj
        exact absurd (by omega : i = j) (fun h ↦ hne (congrArg ratEnum h)), hM⟩⟩
  have hrel : simpleSubRel M ratEnum (Set.Icc (0 : ℝ) 1) q₁ q₀ :=
    ⟨rfl, rfl, rfl, fun i hi ↦ absurd hi (Nat.not_lt_zero _)⟩
  have hrk1 : (1 : Ordinal.{0}) ≤ @WellFounded.rank _ _ hwf q₀ := by
    rw [← Nat.cast_one]
    exact (natCast_le_rank_iff hwf q₀ 1).mpr
      ⟨![q₁, q₀], rfl, fun i ↦ by fin_cases i; exact hrel⟩
  exact hrk1.trans_lt (rank_lt_relRank hwf q₀)

/-- Well-founded countable-rank witness (coarse): for $X = \mathbb{R}$, $E = [0, 1]$, and
`ratEnum`, `simpleCoaRel` is well-founded with countable rank `1 < relRank < ω₁`. -/
theorem exists_wellFounded_relRank_simpleCoa_lt_omega_one_real_Icc :
    ∃ hwf : WellFounded (simpleCoaRel ratEnum (Set.Icc (0 : ℝ) 1)),
      1 < relRank (simpleCoaRel ratEnum (Set.Icc (0 : ℝ) 1)) hwf ∧
      relRank (simpleCoaRel ratEnum (Set.Icc (0 : ℝ) 1)) hwf < ω₁ := by
  rcases exists_isCoarseEmbeddingMap_or_relRank_simpleCoa_lt_omega_one
      (E := Set.Icc (0 : ℝ) 1) dense_range_ratEnum with hex | ⟨hwf, hlt⟩
  · exact absurd hex not_exists_isCoarseEmbeddingMap_real_Icc
  · exact ⟨hwf, one_lt_relRank_simpleSub_real_Icc
      (lipschitzModuli_subset_coarseModuli unitModuli_mem_lipschitzModuli) hwf, hlt⟩

/-- Well-founded countable-rank witness (uniform): for $X = \mathbb{R}$, $E = [0, 1]$, and
`ratEnum`, `simpleUniRel` is well-founded with countable rank `1 < relRank < ω₁`. -/
theorem exists_wellFounded_relRank_simpleUni_lt_omega_one_real_Icc :
    ∃ hwf : WellFounded (simpleUniRel ratEnum (Set.Icc (0 : ℝ) 1)),
      1 < relRank (simpleUniRel ratEnum (Set.Icc (0 : ℝ) 1)) hwf ∧
      relRank (simpleUniRel ratEnum (Set.Icc (0 : ℝ) 1)) hwf < ω₁ := by
  rcases exists_isUniformEmbeddingMap_or_relRank_simpleUni_lt_omega_one
      (E := Set.Icc (0 : ℝ) 1) dense_range_ratEnum with hex | ⟨hwf, hlt⟩
  · exact absurd hex not_exists_isUniformEmbeddingMap_real_Icc
  · exact ⟨hwf, one_lt_relRank_simpleSub_real_Icc
      (lipschitzModuli_subset_uniformModuli unitModuli_mem_lipschitzModuli) hwf, hlt⟩

/-- Well-founded countable-rank witness (bi-Lipschitz): for $X = \mathbb{R}$, $E = [0, 1]$, and
`ratEnum`, `simpleLipRel` is well-founded with countable rank `1 < relRank < ω₁`. -/
theorem exists_wellFounded_relRank_simpleLip_lt_omega_one_real_Icc :
    ∃ hwf : WellFounded (simpleLipRel ratEnum (Set.Icc (0 : ℝ) 1)),
      1 < relRank (simpleLipRel ratEnum (Set.Icc (0 : ℝ) 1)) hwf ∧
      relRank (simpleLipRel ratEnum (Set.Icc (0 : ℝ) 1)) hwf < ω₁ := by
  rcases exists_isBiLipschitzEmbeddingMap_or_relRank_simpleLip_lt_omega_one
      (E := Set.Icc (0 : ℝ) 1) dense_range_ratEnum with hex | ⟨hwf, hlt⟩
  · exact absurd hex not_exists_isBiLipschitzEmbeddingMap_real_Icc
  · exact ⟨hwf, one_lt_relRank_simpleSub_real_Icc unitModuli_mem_lipschitzModuli hwf, hlt⟩

end Witnesses

end Papers.arxiv_2305_13505

end
