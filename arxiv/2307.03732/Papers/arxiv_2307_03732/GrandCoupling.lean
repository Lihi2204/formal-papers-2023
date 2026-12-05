module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Caio Alves, Rodrigo Ribeiro, and Rémy Sanchis,
"Clustering and Cliques in P.A random graphs with edge insertion", arXiv:2307.03732 (v1),
https://arxiv.org/abs/2307.03732. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv-2307.03732/README.md.
-/

public import PaperLib.Probability.StatisticalMechanics.LocalSpecification
public import Papers.arxiv_2307_03732.Model
public import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Coupling

import Mathlib.MeasureTheory.Constructions.Cylinders

/-!
# Grand Coupling via Doubly-Labeled Random Trees and Total Variation Perturbation Bounds

Proves that collapsing the doubly-labeled Barabási--Albert random tree $\mathcal{T}_t$ along any
$f : \mathbb{R} \to \mathbb{R}$ reproduces the finite-horizon, marginal, and full-trajectory laws
of $(G_t(f))_{t \in \mathbb{N}}$, and deduces the $\ell^1(\mathbb{N})$ total variation stability
bound and perturbation limit under standard Lean axioms.

## Main declarations

- `collapsePrefixLaw_eq_paPrefixLaw`, `collapseGraphLaw_eq_paGraphLaw`,
  `collapseProcessLaw_eq_paProcessLaw`, `isCoupling_collapseGraph`, `isCoupling_collapseProcess`
- `coinDisagreeSet`, `paMeasure_collapseProcess_ne_le`, `etvDist_paProcessLaw_le`,
  `tvDist_paProcessLaw_le`, `probTvDist_paProcessLaw_le`, `probTvDist_paGraphLaw_le`
- `tendsto_etvDist_paProcessLaw_of_tendsto_l1`, `tendsto_tvDist_paProcessLaw_of_tendsto_l1`,
  `tendsto_probTvDist_paProcessLaw_of_tendsto_l1`,
  `tendsto_tvDist_paProcessLaw_of_summable_tendsto_l1`,
  `tendsto_probTvDist_paProcessLaw_of_summable_tendsto_l1`

## Source correspondence
Corresponds to `{intro,treeprocess,applications}.tex`
(`arXiv:2307.03732v1`): `\label{prop:gcoupling}` and `\label{t:dtv}` (`\label{eq:dtv}`,
`\label{eq:dtv2}`).

## Formalization notes
None.
-/

public section

namespace Papers.arxiv_2307_03732

open Filter Graph MeasureTheory ProbabilityTheory Set
open scoped ENNReal Graph MeasureTheory ProbabilityTheory Sym2 Topology

/-! ### 1. Prefix Invariance, Finite-Range Measurability, and Step Independence -/

private def MeasFinite {α β : Type*} [MeasurableSpace α] (F : α → β) : Prop :=
  (range F).Finite ∧ ∀ b : β, MeasurableSet (F ⁻¹' {b})
private lemma MeasFinite.measurable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {F : α → β} (hF : MeasFinite F) : Measurable F :=
  Measurable.mono (fun T _ ↦ by
    classical
    rw [show F ⁻¹' T = ⋃ b ∈ hF.1.toFinset.filter (· ∈ T), F ⁻¹' {b} by ext a; simp]
    exact Finset.measurableSet_biUnion _ fun b _ ↦ hF.2 b) le_rfl le_top
private lemma measFinite_const {α β : Type*} [MeasurableSpace α] (c : β) :
    MeasFinite (fun _ : α ↦ c) :=
  ⟨(finite_singleton c).subset (by rintro _ ⟨_, rfl⟩; rfl),
    fun b ↦ by by_cases h : c = b <;> simp [h]⟩
private lemma MeasFinite.bind {α β₁ β₂ : Type*} [MeasurableSpace α] {F₁ : α → β₁}
    {F₂ : β₁ → α → β₂} (h₁ : MeasFinite F₁) (h₂ : ∀ b₁, MeasFinite (F₂ b₁)) :
    MeasFinite (fun a ↦ F₂ (F₁ a) a) := by
  classical
  refine ⟨(h₁.1.biUnion fun b₁ _ ↦ (h₂ b₁).1).subset
    (by rintro _ ⟨a, rfl⟩; exact mem_biUnion (mem_range_self a) (mem_range_self a)), fun b₂ ↦ ?_⟩
  rw [show (fun a ↦ F₂ (F₁ a) a) ⁻¹' {b₂} =
      ⋃ b₁ ∈ h₁.1.toFinset, (F₁ ⁻¹' {b₁} ∩ F₂ b₁ ⁻¹' {b₂}) by
    ext a; simp only [mem_preimage, mem_singleton_iff, mem_iUnion, Finite.mem_toFinset, mem_range,
      mem_inter_iff]
    exact ⟨fun h ↦ ⟨F₁ a, ⟨a, rfl⟩, rfl, h⟩, fun ⟨b₁, _, hb₁, hb₂⟩ ↦ hb₁.symm ▸ hb₂⟩]
  exact h₁.1.toFinset.measurableSet_biUnion fun b₁ _ ↦ (h₁.2 b₁).inter ((h₂ b₁).2 b₂)
private lemma MeasFinite.comp {α β γ : Type*} [MeasurableSpace α] {F : α → β}
    (hF : MeasFinite F) (g : β → γ) : MeasFinite (fun a ↦ g (F a)) :=
  hF.bind fun b ↦ measFinite_const (g b)
private lemma MeasFinite.prod {α β₁ β₂ : Type*} [MeasurableSpace α] {F₁ : α → β₁} {F₂ : α → β₂}
    (h₁ : MeasFinite F₁) (h₂ : MeasFinite F₂) : MeasFinite (fun a ↦ (F₁ a, F₂ a)) :=
  h₁.bind fun b₁ ↦ h₂.comp fun b₂ ↦ (b₁, b₂)
private lemma MeasFinite.ite {α β : Type*} [MeasurableSpace α] (p : α → Prop) [DecidablePred p]
    (hp : MeasurableSet {a | p a}) {F₁ F₂ : α → β} (h₁ : MeasFinite F₁) (h₂ : MeasFinite F₂) :
    MeasFinite (fun a ↦ if p a then F₁ a else F₂ a) :=
  ⟨(h₁.1.union h₂.1).subset fun _ ⟨a, ha⟩ ↦ by rw [← ha]; by_cases h : p a <;> simp [h], fun b ↦ by
    rw [show (fun a ↦ if p a then F₁ a else F₂ a) ⁻¹' {b} =
        ({a | p a} ∩ F₁ ⁻¹' {b}) ∪ ({a | p a}ᶜ ∩ F₂ ⁻¹' {b}) by
      ext a; by_cases h : p a <;> simp [h]]
    exact (hp.inter (h₁.2 b)).union (hp.compl.inter (h₂.2 b))⟩
private lemma measFinite_pi_fin {α : Type*} [MeasurableSpace α] :
    ∀ {n : ℕ} {β : Fin n → Type*} {F : ∀ i : Fin n, α → β i},
      (∀ i, MeasFinite (F i)) → MeasFinite (fun a (i : Fin n) ↦ F i a)
  | 0, β, _, _ => ⟨(finite_singleton (fun i : Fin 0 ↦ (i.elim0 : β i))).subset
      fun _ _ ↦ funext fun i ↦ i.elim0, fun f ↦ by
      rw [show (fun (_ : α) (i : Fin 0) ↦ _) ⁻¹' {f} = univ by ext a; simp [funext_iff]]
      exact MeasurableSet.univ⟩
  | n + 1, _, F, hF => by
    have hinit := measFinite_pi_fin (n := n) (F := fun i : Fin n ↦ F i.castSucc) fun i ↦
      hF i.castSucc
    rw [show (fun a (i : Fin (n + 1)) ↦ F i a) =
        fun a ↦ Fin.snoc (fun i : Fin n ↦ F i.castSucc a) (F (Fin.last n) a) from
      funext fun a ↦ funext fun i ↦ by cases i using Fin.lastCases <;> simp]
    exact hinit.bind fun g₀ ↦ (hF (Fin.last n)).comp fun b ↦ Fin.snoc g₀ b
private lemma measFinite_sampleByDegree (G : Graph ℕ ℕ) (s : ℕ) {g : PASample → ℝ}
    (hg : Measurable g) : MeasFinite (fun ω ↦ sampleByDegree G s (g ω)) := by
  refine ⟨(Finset.finite_toSet (Finset.Icc 1 (max 1 s))).subset fun _ ⟨ω, hω⟩ ↦ ?_,
    fun k ↦ ((measurable_sampleByDegree G s).comp hg) (measurableSet_singleton k)⟩
  rw [← hω]; dsimp only
  by_cases hD : 0 < cumDegree G (s + 1)
  · have := sampleByDegree_mem_Icc hD (g ω); simp only [Finset.mem_coe, Finset.mem_Icc]; omega
  · rw [show sampleByDegree G s (g ω) = 1 from
      ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl (by omega)) h]; simp
private lemma paMeasure_map_eq_of_measFinite {β : Type*} [MeasurableSpace β] {X Y : PASample → β}
    (hX : MeasFinite X) (hY : MeasFinite Y)
    (heq : ∀ b : β, paMeasure (X ⁻¹' {b}) = paMeasure (Y ⁻¹' {b})) :
    paMeasure.map X = paMeasure.map Y := by
  ext S hS; rw [Measure.map_apply hX.measurable hS, Measure.map_apply hY.measurable hS]
  classical
  let U : Finset β := (hX.1.union hY.1).toFinset.filter (· ∈ S)
  have hU_eq : ∀ {Z : PASample → β}, (∀ ω, Z ω ∈ range X ∪ range Y) →
      Z ⁻¹' S = ⋃ b ∈ U, Z ⁻¹' {b} := fun {Z} hZ ↦ by
    ext ω; simp only [U, mem_preimage, mem_iUnion, Finset.mem_filter, Finite.mem_toFinset,
      mem_singleton_iff]
    exact ⟨fun h ↦ ⟨Z ω, ⟨hZ ω, h⟩, rfl⟩, fun ⟨b, ⟨_, hbS⟩, hb⟩ ↦ hb ▸ hbS⟩
  have hdisj : ∀ (Z : PASample → β), (U : Set β).PairwiseDisjoint (fun b ↦ Z ⁻¹' {b}) :=
    fun _ _ _ _ _ hne ↦ disjoint_left.mpr fun _ h₁ h₂ ↦ hne (h₁.symm.trans h₂)
  rw [hU_eq fun ω ↦ Or.inl ⟨ω, rfl⟩, hU_eq fun ω ↦ Or.inr ⟨ω, rfl⟩,
    measure_biUnion_finset (hdisj X) fun b _ ↦ hX.2 b,
    measure_biUnion_finset (hdisj Y) fun b _ ↦ hY.2 b]
  exact Finset.sum_congr rfl fun b _ ↦ heq b

/-- `doublyLabeledTree t ω` depends only on the prefix `(ω 0, ..., ω t)`. -/
theorem doublyLabeledTree_eq_of_prefix_eq {t : ℕ} {ω₁ ω₂ : PASample}
    (h : ∀ i ≤ t, ω₁ i = ω₂ i) : doublyLabeledTree t ω₁ = doublyLabeledTree t ω₂ := by
  induction t with | zero => rfl | succ s ih =>
    rcases s.eq_zero_or_pos with rfl | hs; · rfl
    rw [doublyLabeledTree_succ hs, doublyLabeledTree_succ hs, treeAttachParent_succ hs,
      treeAttachParent_succ hs, ih fun i hi ↦ h i (by omega),
      show attachW (s + 1) ω₁ = attachW (s + 1) ω₂ from congrFun (h (s + 1) le_rfl) 1]
/-- `treeAttachParent t ω` depends only on the prefix `(ω 0, ..., ω t)`. -/
theorem treeAttachParent_eq_of_prefix_eq {t : ℕ} {ω₁ ω₂ : PASample}
    (h : ∀ i ≤ t, ω₁ i = ω₂ i) : treeAttachParent t ω₁ = treeAttachParent t ω₂ := by
  rcases lt_or_ge t 2 with ht | ht
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : t ≤ 1) with rfl | rfl <;> rfl
  · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' ht; have hs : 1 ≤ s + 1 := Nat.succ_pos s
    rw [show s + 2 = (s + 1) + 1 by omega, treeAttachParent_succ hs, treeAttachParent_succ hs,
      doublyLabeledTree_eq_of_prefix_eq fun i hi ↦ h i (by omega),
      show attachW (s + 1 + 1) ω₁ = attachW (s + 1 + 1) ω₂ from congrFun (h _ le_rfl) 1]
private lemma measFinite_doublyLabeledTree (t : ℕ) : MeasFinite (doublyLabeledTree t) := by
  induction t with | zero => exact measFinite_const initialPAGraph | succ s ih =>
    rcases s.eq_zero_or_pos with rfl | hs; · exact measFinite_const initialPAGraph
    rw [funext (doublyLabeledTree_succ hs), funext (treeAttachParent_succ hs)]
    exact ih.bind fun T ↦ (measFinite_sampleByDegree T s (measurable_attachW (s + 1))).comp
      fun u ↦ addLink T (s + 1) u (s + 1)
/-- Finite range of `doublyLabeledTree t` on `PASample`. -/
theorem finite_range_doublyLabeledTree (t : ℕ) : (range (doublyLabeledTree t)).Finite :=
  (measFinite_doublyLabeledTree t).1
/-- `doublyLabeledTree t` is measurable on `PASample`. -/
theorem measurable_doublyLabeledTree (t : ℕ) : Measurable (doublyLabeledTree t) :=
  (measFinite_doublyLabeledTree t).measurable
/-- `doublyLabeledTree t` is measurable with respect to `paFiltration t`. -/
theorem measurable_doublyLabeledTree_paFiltration (t : ℕ) :
    Measurable[paFiltration t] (doublyLabeledTree t) :=
  measurable_paFiltration_of_prefix_eq (measurable_doublyLabeledTree t) fun _ _ h ↦
    doublyLabeledTree_eq_of_prefix_eq h
private lemma measFinite_treeSel {F : ℕ → PASample → ℕ} {g : ℕ → PASample → ℝ}
    (h01 : ∀ t ≤ 1, F t = fun _ ↦ 1) (hsucc : ∀ s ≥ 1, ∀ ω, F (s + 1) ω =
      sampleByDegree (doublyLabeledTree s ω) s (g (s + 1) ω))
    (hg : ∀ t, Measurable (g t)) (t : ℕ) : MeasFinite (F t) := by
  rcases lt_or_ge t 2 with ht | ht
  · rw [h01 t (by omega)]; exact measFinite_const 1
  · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' ht
    rw [show s + 2 = (s + 1) + 1 by omega, funext (hsucc (s + 1) (Nat.succ_pos s))]
    exact (measFinite_doublyLabeledTree (s + 1)).bind fun T ↦
      measFinite_sampleByDegree T (s + 1) (hg _)
private lemma measFinite_treeAttachParent (t : ℕ) : MeasFinite (treeAttachParent t) :=
  measFinite_treeSel (fun k hk ↦ by rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl <;>
    rfl) (fun _ hs ↦ treeAttachParent_succ hs) measurable_attachW t
private lemma measFinite_treeGhostLabel (t : ℕ) : MeasFinite (treeGhostLabel t) :=
  measFinite_treeSel (fun k hk ↦ by rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl <;>
    rfl) (fun _ hs ↦ treeGhostLabel_succ hs) measurable_labelV t
/-- Measurability of `treeAttachParent t` on `PASample`. -/
theorem measurable_treeAttachParent (t : ℕ) : Measurable (treeAttachParent t) :=
  (measFinite_treeAttachParent t).measurable
/-- Measurability of `treeGhostLabel t` on `PASample`. -/
theorem measurable_treeGhostLabel (t : ℕ) : Measurable (treeGhostLabel t) :=
  (measFinite_treeGhostLabel t).measurable
private lemma measFinite_collapseRep (f : ℝ → ℝ) (j : ℕ) :
    MeasFinite (fun ω : PASample ↦ collapseRep f ω j) := by
  refine Nat.strong_induction_on j fun j ih ↦ ?_
  rcases lt_or_ge j 2 with hj1 | hj2
  · rw [show (fun ω : PASample ↦ collapseRep f ω j) = fun _ ↦ j from
      funext fun ω ↦ collapseRep_of_le_one f ω (by omega)]; exact measFinite_const j
  · rw [show (fun ω : PASample ↦ collapseRep f ω j) = fun ω ↦ if coinU j ω ≤ f (j : ℝ) then j else
        if treeGhostLabel j ω < j then collapseRep f ω (treeGhostLabel j ω) else 1 from
      funext fun ω ↦ by
        rw [collapseRep_of_two_le f ω hj2]; obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hj2
        simp [Nat.lt_succ_of_le (treeGhostLabel_bounds (s := s + 1) (Nat.succ_pos s) ω).2]]
    refine MeasFinite.ite (fun ω ↦ coinU j ω ≤ f (j : ℝ))
      (measurable_coinU j measurableSet_Iic) (measFinite_const j) <|
      (measFinite_treeGhostLabel j).bind
        (F₂ := fun v ω ↦ if v < j then collapseRep f ω v else 1) fun v ↦ ?_
    by_cases hv : v < j
    exacts [by simpa [hv] using ih v hv, by simpa [hv] using measFinite_const (α := PASample) 1]
/-- Measurability of `ω ↦ collapseRep f ω j` on `PASample`. -/
theorem measurable_collapseRep (f : ℝ → ℝ) (j : ℕ) :
    Measurable (fun ω : PASample ↦ collapseRep f ω j) := (measFinite_collapseRep f j).measurable
private lemma measFinite_collapseGraph (f : ℝ → ℝ) (t : ℕ) : MeasFinite (collapseGraph f t) := by
  let mapPair (p : Graph ℕ ℕ × (Fin (max 1 t + 1) → ℕ)) : Graph ℕ ℕ :=
    p.1.map fun v ↦ if hv : v < max 1 t + 1 then p.2 ⟨v, hv⟩ else 0
  have heq : collapseGraph f t = fun ω ↦
      mapPair (doublyLabeledTree t ω, fun k ↦ collapseRep f ω k.1) := funext fun ω ↦
    Graph.map_eq_of_eqOn fun v hv ↦ by
      rw [vertexSet_doublyLabeledTree] at hv; simp only [Finset.mem_coe, Finset.mem_Icc] at hv
      exact (dite_eq_left_iff.mpr fun h ↦ absurd (by omega : v < max 1 t + 1) h).symm
  rw [heq]; exact ((measFinite_doublyLabeledTree t).prod
    (measFinite_pi_fin fun k : Fin (max 1 t + 1) ↦ measFinite_collapseRep f k.1)).comp mapPair
/-- Finite range of `collapseGraph f t` on `PASample`. -/
theorem finite_range_collapseGraph (f : ℝ → ℝ) (t : ℕ) : (range (collapseGraph f t)).Finite :=
  (measFinite_collapseGraph f t).1
private lemma measFinite_paGraph' (f : ℝ → ℝ) (t : ℕ) : MeasFinite (paGraph f t) :=
  ⟨finite_range_paGraph f t, fun G ↦ measurable_paGraph f t (measurableSet_singleton G)⟩

/-- Any map depending only on `paPrefix s` is independent of a measurable function of
`ω (s + 1)`. -/
theorem indepFun_of_prefix_eq_step_succ {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {s : ℕ} {F : PASample → α} {G : StepSample → β} (hF : Measurable F)
    (hpref : ∀ ω₁ ω₂ : PASample, (∀ i ≤ s, ω₁ i = ω₂ i) → F ω₁ = F ω₂) (hG : Measurable G) :
    IndepFun F (fun ω : PASample ↦ G (ω (s + 1))) paMeasure := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]; intro A B hA hB
  have hF_filt := measurable_paFiltration_of_prefix_eq hF hpref hA
  rw [paFiltration_apply, MeasurableSpace.measurableSet_comap] at hF_filt
  obtain ⟨A', hA', hpre⟩ := hF_filt
  have hind := indepFun_iff_measure_inter_preimage_eq_mul.mp (indepFun_step_succ_paPrefix s).symm
    A' (G ⁻¹' B) hA' (hG hB)
  rwa [hpre] at hind
/-- Product-measure factorization of an event `E` depending only on `paPrefix s` intersected with
a measurable condition on step `s + 1`. -/
theorem paMeasure_inter_step_succ_of_prefix {s : ℕ} {E : Set PASample} (hE : MeasurableSet E)
    (hpref : ∀ ω₁ ω₂ : PASample, (∀ i ≤ s, ω₁ i = ω₂ i) → (ω₁ ∈ E ↔ ω₂ ∈ E))
    {C : Set StepSample} (hC : MeasurableSet C) :
    paMeasure (E ∩ (fun ω : PASample ↦ ω (s + 1)) ⁻¹' C) = paMeasure E * stepMeasure C := by
  let ind : PASample → ℕ := E.indicator fun _ ↦ 1
  have hind_pref : ∀ ω₁ ω₂ : PASample, (∀ i ≤ s, ω₁ i = ω₂ i) → ind ω₁ = ind ω₂ := fun ω₁ ω₂ h ↦ by
    by_cases h1 : ω₁ ∈ E
    exacts [by simp [ind, h1, (hpref ω₁ ω₂ h).mp h1],
      by simp [ind, h1, mt (hpref ω₁ ω₂ h).mpr h1]]
  have hpreE : ind ⁻¹' {(1 : ℕ)} = E := by ext ω; by_cases h : ω ∈ E <;> simp [ind, h]
  have hmul := indepFun_iff_measure_inter_preimage_eq_mul.mp
    (indepFun_of_prefix_eq_step_succ (measurable_const.indicator hE) hind_pref measurable_id)
    {(1 : ℕ)} C (measurableSet_singleton 1) hC
  dsimp only [id] at hmul; rw [hpreE] at hmul
  rw [hmul, ← Measure.map_apply (measurable_pi_apply (s + 1)) hC,
    (hasLaw_paMeasure_step (s + 1)).map_eq]

/-! ### 2. Grand Coupling Distribution Equality -/

/-- Definitional unfolding of `collapseGraph`. -/
theorem collapseGraph_def (f : ℝ → ℝ) (t : ℕ) (ω : PASample) :
    collapseGraph f t ω = (doublyLabeledTree t ω).map (collapseRep f ω) := by rfl
/-- Definitional unfolding of `paGraphLaw`. -/
theorem paGraphLaw_def (f : ℝ → ℝ) (t : ℕ) : paGraphLaw f t = paMeasure.map (paGraph f t) := by rfl
/-- Definitional unfolding of `collapseGraphLaw`. -/
theorem collapseGraphLaw_def (f : ℝ → ℝ) (t : ℕ) :
    collapseGraphLaw f t = paMeasure.map (collapseGraph f t) := by rfl
/-- Definitional unfolding of `paProcessLaw`. -/
theorem paProcessLaw_def (f : ℝ → ℝ) :
    paProcessLaw f = paMeasure.map fun ω t ↦ paGraph f t ω := by rfl
/-- Definitional unfolding of `collapseProcessLaw`. -/
theorem collapseProcessLaw_def (f : ℝ → ℝ) :
    collapseProcessLaw f = paMeasure.map fun ω t ↦ collapseGraph f t ω := by rfl
/-- Total cumulative degree identity
`cumDegree (collapseGraph f t ω) (max 1 t + 1) = 2 * max 1 t`. -/
theorem cumDegree_collapseGraph (f : ℝ → ℝ) (t : ℕ) (ω : PASample) :
    cumDegree (collapseGraph f t ω) (max 1 t + 1) = 2 * max 1 t := by
  rcases t.eq_zero_or_pos with rfl | ht
  · simpa [collapseGraph_zero] using cumDegree_paGraph f 0 ω
  · have hs : 1 ≤ t := ht; rw [max_eq_right hs]
    set T := doublyLabeledTree t ω; set r := collapseRep f ω
    have hVT : V(T).Finite := by rw [vertexSet_doublyLabeledTree]; exact Finset.finite_toSet _
    have hVT_eq : hVT.toFinset = Finset.Icc 1 t := by
      ext v; simp [T, vertexSet_doublyLabeledTree, max_eq_right hs]
    have hET : E(T).Finite := by rw [edgeSet_doublyLabeledTree]; exact Finset.finite_toSet _
    have hmaps : ∀ w ∈ Finset.Icc 1 t, r w ∈ Finset.Icc 1 t := fun w hw ↦ by
      obtain ⟨h1, hle⟩ := collapseRep_bounds f ω (Finset.mem_Icc.mp hw).1
      exact Finset.mem_Icc.mpr ⟨h1, hle.trans (Finset.mem_Icc.mp hw).2⟩
    have hIco : Finset.Ico 1 (t + 1) = Finset.Icc 1 t := by ext v; simp [Finset.mem_Icc]
    rw [cumDegree_def, hIco, collapseGraph_def, show ∑ y ∈ Finset.Icc 1 t, (T.map r).degree y =
      ∑ y ∈ Finset.Icc 1 t, ∑ w ∈ (Finset.Icc 1 t).filter (fun w ↦ r w = y), T.degree w from
        Finset.sum_congr rfl fun y _ ↦ by rw [degree_map_eq_sum_filter r hVT hET y, hVT_eq],
      Finset.sum_fiberwise_of_maps_to hmaps, ← hIco, ← cumDegree_def]
    simpa [T, max_eq_right hs] using cumDegree_doublyLabeledTree t ω

private lemma measure_eq_of_forall_singleton_nat {μ ν : Measure ℕ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (h : ∀ y : ℕ, μ.real {y} = ν.real {y}) : μ = ν := by
  classical
  have hsing (y : ℕ) : μ {y} = ν {y} := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ {y}),
      ← ENNReal.ofReal_toReal (measure_ne_top ν {y}), ← measureReal_def, ← measureReal_def, h y]
  ext S _; let piece (y : ℕ) : Set ℕ := if y ∈ S then {y} else ∅
  have hU : S = ⋃ y : ℕ, piece y := by ext y; by_cases hy : y ∈ S <;> simp [piece, hy]
  have hdisj : Pairwise fun y₁ y₂ ↦ Disjoint (piece y₁) (piece y₂) := fun y₁ y₂ hne ↦
    disjoint_left.mpr fun z hz₁ hz₂ ↦ by
      by_cases h1 : y₁ ∈ S <;> by_cases h2 : y₂ ∈ S
      · simp only [piece, h1, h2, ↓reduceIte, mem_singleton_iff] at hz₁ hz₂
        exact hne (hz₁.symm.trans hz₂)
      all_goals simp [piece, h1, h2] at hz₁ hz₂
  rw [hU, measure_iUnion hdisj fun _ ↦ .of_discrete, measure_iUnion hdisj fun _ ↦ .of_discrete]
  exact tsum_congr fun y ↦ by by_cases hy : y ∈ S <;> simp [piece, hy, hsing y]

private lemma unitUniform_map_collapseRep_sampleByDegree (f : ℝ → ℝ) {s : ℕ} (hs : 1 ≤ s)
    (ω₀ : PASample) :
    unitUniform.map (fun x : ℝ ↦ collapseRep f ω₀ (sampleByDegree (doublyLabeledTree s ω₀) s x)) =
      unitUniform.map (sampleByDegree (collapseGraph f s ω₀) s) := by
  set T := doublyLabeledTree s ω₀; set r := collapseRep f ω₀; set G := collapseGraph f s ω₀
  have hDT_eq : cumDegree T (s + 1) = 2 * s := by
    simpa [T, max_eq_right hs] using cumDegree_doublyLabeledTree s ω₀
  have hDG_eq : cumDegree G (s + 1) = 2 * s := by
    simpa [G, max_eq_right hs] using cumDegree_collapseGraph f s ω₀
  have hDT : 0 < cumDegree T (s + 1) := by omega
  have hDG : 0 < cumDegree G (s + 1) := by omega
  have hm₁ : Measurable (fun x : ℝ ↦ r (sampleByDegree T s x)) :=
    (measurable_of_countable r).comp (measurable_sampleByDegree T s)
  have hm₂ : Measurable (sampleByDegree G s) := measurable_sampleByDegree G s
  have : IsProbabilityMeasure (unitUniform.map (fun x : ℝ ↦ r (sampleByDegree T s x))) :=
    (Measure.isProbabilityMeasure_map_iff hm₁.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (unitUniform.map (sampleByDegree G s)) :=
    (Measure.isProbabilityMeasure_map_iff hm₂.aemeasurable).mpr inferInstance
  refine measure_eq_of_forall_singleton_nat fun y ↦ ?_
  rw [map_measureReal_apply hm₁ (measurableSet_singleton y),
    map_measureReal_apply hm₂ (measurableSet_singleton y)]
  by_cases hy : y ∈ Finset.Icc 1 s
  · have hVT : V(T).Finite := by rw [vertexSet_doublyLabeledTree]; exact Finset.finite_toSet _
    have hVT_eq : hVT.toFinset = Finset.Icc 1 s := by
      ext v; simp [T, vertexSet_doublyLabeledTree, max_eq_right hs]
    have hET : E(T).Finite := by rw [edgeSet_doublyLabeledTree]; exact Finset.finite_toSet _
    let F : Finset ℕ := (Finset.Icc 1 s).filter fun w ↦ r w = y
    have hpre : (fun x : ℝ ↦ r (sampleByDegree T s x)) ⁻¹' {y} =
        ⋃ w ∈ F, {x : ℝ | sampleByDegree T s x = w} := by
      ext x; have hmem := Finset.mem_Icc.mpr (sampleByDegree_mem_Icc hDT x)
      simp only [F, mem_preimage, mem_singleton_iff, mem_iUnion, Finset.mem_filter, mem_ofPred_eq]
      exact ⟨fun hx ↦ ⟨sampleByDegree T s x, ⟨hmem, hx⟩, rfl⟩, fun ⟨w, ⟨_, hrw⟩, hxw⟩ ↦ hxw ▸ hrw⟩
    have hdisj : (F : Set ℕ).PairwiseDisjoint (fun w ↦ {x : ℝ | sampleByDegree T s x = w}) :=
      fun _ _ _ _ hne ↦ disjoint_left.mpr fun _ h₁ h₂ ↦ hne (h₁.symm.trans h₂)
    rw [hpre, measureReal_biUnion_finset hdisj
      (fun w _ ↦ measurable_sampleByDegree T s (measurableSet_singleton w)),
      show ∑ w ∈ F, unitUniform.real {x : ℝ | sampleByDegree T s x = w} =
        (∑ w ∈ F, (T.degree w : ℝ)) / (2 * s : ℕ) by
        rw [Finset.sum_div]; refine Finset.sum_congr rfl fun w hw ↦ ?_
        rw [unitUniform_real_sampleByDegree_eq hDT (Finset.mem_of_mem_filter w hw), hDT_eq],
      show (sampleByDegree G s ⁻¹' {y}) = {x : ℝ | sampleByDegree G s x = y} from rfl,
      unitUniform_real_sampleByDegree_eq hDG hy, hDG_eq,
      show G.degree y = ∑ w ∈ F, T.degree w by
        rw [show G = T.map r from collapseGraph_def f s ω₀, degree_map_eq_sum_filter r hVT hET y,
          hVT_eq], Nat.cast_sum]
  · have hemp₁ : (fun x : ℝ ↦ r (sampleByDegree T s x)) ⁻¹' {y} = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun x hx ↦ hy <| by
        have hw := sampleByDegree_mem_Icc hDT x; obtain ⟨h1, hle⟩ := collapseRep_bounds f ω₀ hw.1
        rw [mem_preimage, mem_singleton_iff] at hx
        exact hx ▸ Finset.mem_Icc.mpr ⟨h1, hle.trans hw.2⟩
    have hemp₂ : sampleByDegree G s ⁻¹' {y} = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun x hx ↦ hy <| by
        rw [mem_preimage, mem_singleton_iff] at hx
        exact hx ▸ Finset.mem_Icc.mpr (sampleByDegree_mem_Icc hDG x)
    simp [hemp₁, hemp₂]

private noncomputable def mkStepCoord (f : ℝ → ℝ) (s : ℕ) (g₁ g₂ : ℝ → ℕ) : Fin 3 → ℝ → ℕ
  | 0 => fun x ↦ if x ≤ f (((s + 1 : ℕ) : ℝ)) then 1 else 0 | 1 => g₁ | 2 => g₂
private noncomputable def stepTripleGraph (f : ℝ → ℝ) (s : ℕ) (G : Graph ℕ ℕ) (g : ℝ → ℕ)
    (x : StepSample) : Graph ℕ ℕ :=
  if x 0 ≤ f (((s + 1 : ℕ) : ℝ)) then addLink G (s + 1) (g (x 1)) (s + 1)
  else addLink G (s + 1) (g (x 1)) (g (x 2))
private lemma measurable_mkStepCoord (f : ℝ → ℝ) (s : ℕ) {g : ℝ → ℕ} (hg : Measurable g) :
    ∀ i : Fin 3, Measurable (mkStepCoord f s g g i) := fun i ↦ by
  fin_cases i
  exacts [Measurable.ite measurableSet_Iic measurable_const measurable_const, hg, hg]
private lemma measurable_mkStepCoord_pi (f : ℝ → ℝ) (s : ℕ) {g : ℝ → ℕ} (hg : Measurable g) :
    Measurable (fun x : StepSample ↦ fun i : Fin 3 ↦ mkStepCoord f s g g i (x i)) :=
  measurable_pi_iff.mpr fun i ↦ (measurable_mkStepCoord f s hg i).comp (measurable_pi_apply i)
private lemma stepTripleGraph_preimage_eq (f : ℝ → ℝ) (s : ℕ) (G G_next : Graph ℕ ℕ) (g : ℝ → ℕ) :
    {x : StepSample | stepTripleGraph f s G g x = G_next} =
      (fun x : StepSample ↦ fun i : Fin 3 ↦ mkStepCoord f s g g i (x i)) ⁻¹'
        {z : Fin 3 → ℕ | (if z 0 = 1 then addLink G (s + 1) (z 1) (s + 1)
          else addLink G (s + 1) (z 1) (z 2)) = G_next} := by
  ext x; simp only [mem_ofPred_eq, mem_preimage, stepTripleGraph, mkStepCoord]; split_ifs <;> tauto
private lemma measurableSet_stepTripleGraph_eq (f : ℝ → ℝ) (s : ℕ) (G G_next : Graph ℕ ℕ)
    {g : ℝ → ℕ} (hg : Measurable g) :
    MeasurableSet {x : StepSample | stepTripleGraph f s G g x = G_next} := by
  rw [stepTripleGraph_preimage_eq]; exact (measurable_mkStepCoord_pi f s hg) .of_discrete
private lemma stepMeasure_colStep_eq_paStep (f : ℝ → ℝ) {s : ℕ} (hs : 1 ≤ s) (ω₀ : PASample)
    (G_next : Graph ℕ ℕ) :
    stepMeasure {x | stepTripleGraph f s (collapseGraph f s ω₀)
        (fun u ↦ collapseRep f ω₀ (sampleByDegree (doublyLabeledTree s ω₀) s u)) x = G_next} =
      stepMeasure {x | stepTripleGraph f s (collapseGraph f s ω₀)
        (sampleByDegree (collapseGraph f s ω₀) s) x = G_next} := by
  set T := doublyLabeledTree s ω₀; set r := collapseRep f ω₀; set G := collapseGraph f s ω₀
  let g₁ : ℝ → ℕ := fun u ↦ r (sampleByDegree T s u); let g₂ : ℝ → ℕ := sampleByDegree G s
  have hg₁ : Measurable g₁ := (measurable_of_countable r).comp (measurable_sampleByDegree T s)
  have hg₂ : Measurable g₂ := measurable_sampleByDegree G s
  have hpi : stepMeasure.map (fun x : StepSample ↦ fun i : Fin 3 ↦ mkStepCoord f s g₁ g₁ i (x i)) =
      stepMeasure.map (fun x : StepSample ↦ fun i : Fin 3 ↦ mkStepCoord f s g₂ g₂ i (x i)) := by
    rw [stepMeasure_def, Measure.pi_map_pi fun i ↦ (measurable_mkStepCoord f s hg₁ i).aemeasurable,
      Measure.pi_map_pi fun i ↦ (measurable_mkStepCoord f s hg₂ i).aemeasurable]
    congr 1; funext i; fin_cases i
    exacts [rfl, unitUniform_map_collapseRep_sampleByDegree f hs ω₀,
      unitUniform_map_collapseRep_sampleByDegree f hs ω₀]
  let S : Set (Fin 3 → ℕ) := {z | (if z 0 = 1 then addLink G (s + 1) (z 1) (s + 1)
    else addLink G (s + 1) (z 1) (z 2)) = G_next}
  have happ := congrArg (fun μ : Measure (Fin 3 → ℕ) ↦ μ S) hpi
  rw [Measure.map_apply (measurable_mkStepCoord_pi f s hg₁) .of_discrete,
    Measure.map_apply (measurable_mkStepCoord_pi f s hg₂) .of_discrete] at happ
  rwa [stepTripleGraph_preimage_eq, stepTripleGraph_preimage_eq]

/-- Finite-horizon grand coupling law equality: for every $f : \mathbb{R} \to \mathbb{R}$ and
$T \in \mathbb{N}$, the prefix trajectories $(f(\mathcal{T}_0), \dots, f(\mathcal{T}_T))$ and
$(G_0(f), \dots, G_T(f))$ have the same distribution under `paMeasure`. -/
theorem collapsePrefixLaw_eq_paPrefixLaw (f : ℝ → ℝ) (T : ℕ) :
    paMeasure.map (fun ω (t : Fin (T + 1)) ↦ collapseGraph f t.1 ω) =
      paMeasure.map (fun ω (t : Fin (T + 1)) ↦ paGraph f t.1 ω) := by
  let colPref (n : ℕ) (ω : PASample) : Fin (n + 1) → Graph ℕ ℕ := fun t ↦ collapseGraph f t.1 ω
  let paPref (n : ℕ) (ω : PASample) : Fin (n + 1) → Graph ℕ ℕ := fun t ↦ paGraph f t.1 ω
  have hmCol (n : ℕ) : MeasFinite (colPref n) :=
    measFinite_pi_fin fun t ↦ measFinite_collapseGraph f t.1
  have hmPa (n : ℕ) : MeasFinite (paPref n) := measFinite_pi_fin fun t ↦ measFinite_paGraph' f t.1
  refine paMeasure_map_eq_of_measFinite (hmCol T) (hmPa T) ?_
  induction T with
  | zero => intro gs; congr 2; funext ω ⟨k, hk⟩; obtain rfl : k = 0 := (by omega); simp
  | succ s ih =>
    intro gs; rcases s.eq_zero_or_pos with rfl | hs
    · congr 2; funext ω ⟨k, hk⟩
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : k ≤ 1) with rfl | rfl <;> simp
    · have hs1 : 1 ≤ s := hs
      let gs₀ : Fin (s + 1) → Graph ℕ ℕ := fun i ↦ gs i.castSucc
      let G_s : Graph ℕ ℕ := gs₀ (Fin.last s); let G_next : Graph ℕ ℕ := gs (Fin.last (s + 1))
      have hsplit (h : Fin (s + 2) → Graph ℕ ℕ) :
          h = gs ↔ (fun i : Fin (s + 1) ↦ h i.castSucc) = gs₀ ∧ h (Fin.last (s + 1)) = G_next :=
        ⟨fun heq ↦ heq ▸ ⟨rfl, rfl⟩, fun ⟨h₁, h₂⟩ ↦ funext fun i ↦ by
          cases i using Fin.lastCases; exacts [h₂, congrFun h₁ _]⟩
      have hpa_set : paPref (s + 1) ⁻¹' {gs} = (paPref s ⁻¹' {gs₀}) ∩ (fun ω ↦ ω (s + 1)) ⁻¹'
          {x | stepTripleGraph f s G_s (sampleByDegree G_s s) x = G_next} := by
        ext ω; simp only [mem_preimage, mem_singleton_iff, mem_inter_iff, mem_ofPred_eq, hsplit]
        refine and_congr_right fun h₀ ↦ ?_
        have hGs : paGraph f s ω = G_s := congrFun h₀ (Fin.last s)
        dsimp only [paPref, Fin.val_last, stepTripleGraph]
        rw [paGraph_succ f hs1 ω, hGs, coinU_def, attachW_def, labelV_def]
      have hpa_eq : paMeasure (paPref (s + 1) ⁻¹' {gs}) = paMeasure (paPref s ⁻¹' {gs₀}) *
          stepMeasure {x | stepTripleGraph f s G_s (sampleByDegree G_s s) x = G_next} := by
        rw [hpa_set]; exact paMeasure_inter_step_succ_of_prefix ((hmPa s).2 gs₀) (fun ω₁ ω₂ h ↦ by
          have heq : paPref s ω₁ = paPref s ω₂ := funext fun t ↦
            paGraph_eq_of_prefix_eq f fun i hi ↦ h i (hi.trans (Nat.le_of_lt_succ t.2))
          simp [heq])
          (measurableSet_stepTripleGraph_eq f s G_s G_next (measurable_sampleByDegree G_s s))
      let state (ω : PASample) : Graph ℕ ℕ × (Fin (s + 1) → ℕ) :=
        (doublyLabeledTree s ω, fun k ↦ collapseRep f ω k.1)
      have hmState : MeasFinite state := (measFinite_doublyLabeledTree s).prod
        (measFinite_pi_fin fun k ↦ measFinite_collapseRep f k.1)
      have hstate_pref (ω₁ ω₂ : PASample) (h : ∀ i ≤ s, ω₁ i = ω₂ i) : state ω₁ = state ω₂ :=
        Prod.ext (doublyLabeledTree_eq_of_prefix_eq h) (funext fun k ↦
          collapseRep_eq_of_prefix_eq f fun i hi ↦ h i (hi.trans (Nat.le_of_lt_succ k.2)))
      classical
      let R : Finset (Graph ℕ ℕ × (Fin (s + 1) → ℕ)) := hmState.1.toFinset
      let E (p : Graph ℕ ℕ × (Fin (s + 1) → ℕ)) : Set PASample :=
        colPref s ⁻¹' {gs₀} ∩ state ⁻¹' {p}
      have hE_meas (p) : MeasurableSet (E p) := ((hmCol s).2 gs₀).inter (hmState.2 p)
      have hE_disj : (R : Set _).PairwiseDisjoint E := fun _ _ _ _ hne ↦
        disjoint_left.mpr fun _ h₁ h₂ ↦ hne (h₁.2.symm.trans h₂.2)
      have hcol_union : colPref s ⁻¹' {gs₀} = ⋃ p ∈ R, E p := by
        ext ω; simp only [R, E, mem_preimage, mem_singleton_iff, mem_iUnion, Finite.mem_toFinset,
          mem_range, mem_inter_iff]
        exact ⟨fun h ↦ ⟨state ω, ⟨ω, rfl⟩, h, rfl⟩, fun ⟨_, _, h, _⟩ ↦ h⟩
      have hcol_step_union : colPref (s + 1) ⁻¹' {gs} =
          ⋃ p ∈ R, (E p ∩ {ω | collapseGraph f (s + 1) ω = G_next}) := by
        ext ω; simp only [R, E, mem_preimage, mem_singleton_iff, hsplit, mem_iUnion,
          Finite.mem_toFinset, mem_range, mem_inter_iff, mem_ofPred_eq]
        exact ⟨fun ⟨h₀, hlast⟩ ↦ ⟨state ω, ⟨ω, rfl⟩, ⟨h₀, rfl⟩, hlast⟩,
          fun ⟨_, _, ⟨h₀, _⟩, hlast⟩ ↦ ⟨h₀, hlast⟩⟩
      have hdisj_step : (R : Set _).PairwiseDisjoint
          (fun p ↦ E p ∩ {ω | collapseGraph f (s + 1) ω = G_next}) :=
        fun p₁ hp₁ p₂ hp₂ hne ↦ (hE_disj hp₁ hp₂ hne).mono inter_subset_left inter_subset_left
      have hmeas_step : ∀ p ∈ R, MeasurableSet (E p ∩ {ω | collapseGraph f (s + 1) ω = G_next}) :=
        fun p _ ↦ (hE_meas p).inter ((measFinite_collapseGraph f (s + 1)).2 G_next)
      have hterm : ∀ p ∈ R, paMeasure (E p ∩ {ω | collapseGraph f (s + 1) ω = G_next}) =
          paMeasure (E p) *
            stepMeasure {x | stepTripleGraph f s G_s (sampleByDegree G_s s) x = G_next} := by
        intro p _; rcases (E p).eq_empty_or_nonempty with hemp | ⟨ω₀, hω₀⟩; · simp [hemp]
        have hGs₀ : collapseGraph f s ω₀ = G_s := congrFun hω₀.1 (Fin.last s)
        let sel₀ (u : ℝ) : ℕ := collapseRep f ω₀ (sampleByDegree (doublyLabeledTree s ω₀) s u)
        have hset_eq : E p ∩ {ω | collapseGraph f (s + 1) ω = G_next} = E p ∩
            (fun ω : PASample ↦ ω (s + 1)) ⁻¹'
              {x | stepTripleGraph f s (collapseGraph f s ω₀) sel₀ x = G_next} := by
          ext ω; simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage]
          refine and_congr_right fun hω ↦ ?_
          have hp_eq : state ω = state ω₀ := hω.2.trans hω₀.2.symm
          have hT_eq : doublyLabeledTree s ω = doublyLabeledTree s ω₀ := congrArg Prod.fst hp_eq
          have hr_eq (w : ℕ) (hw : w ≤ s) : collapseRep f ω w = collapseRep f ω₀ w :=
            congrFun (congrArg Prod.snd hp_eq) ⟨w, Nat.lt_succ_of_le hw⟩
          have hG_eq : collapseGraph f s ω = collapseGraph f s ω₀ :=
            (congrFun hω.1 (Fin.last s)).trans hGs₀.symm
          have hu_eq : collapseRep f ω (treeAttachParent (s + 1) ω) = sel₀ (attachW (s + 1) ω) := by
            rw [hr_eq _ (treeAttachParent_bounds hs1 ω).2, treeAttachParent_succ hs1 ω, hT_eq]
          have hv_eq : collapseRep f ω (treeGhostLabel (s + 1) ω) = sel₀ (labelV (s + 1) ω) := by
            rw [hr_eq _ (treeGhostLabel_bounds hs1 ω).2, treeGhostLabel_succ hs1 ω, hT_eq]
          rw [collapseGraph_succ f hs1 ω, hG_eq, hu_eq, hv_eq, coinU_def, attachW_def, labelV_def]
          rfl
        have hC_meas := measurableSet_stepTripleGraph_eq (g := sel₀) f s (collapseGraph f s ω₀)
          G_next ((measurable_of_countable (collapseRep f ω₀)).comp
            (measurable_sampleByDegree (doublyLabeledTree s ω₀) s))
        have hE_pref (ω₁ ω₂ : PASample) (h : ∀ i ≤ s, ω₁ i = ω₂ i) : ω₁ ∈ E p ↔ ω₂ ∈ E p := by
          have h1 : colPref s ω₁ = colPref s ω₂ := funext fun t ↦
            collapseGraph_eq_of_prefix_eq f fun i hi ↦ h i (hi.trans (Nat.le_of_lt_succ t.2))
          simp [E, h1, hstate_pref ω₁ ω₂ h]
        rw [hset_eq, paMeasure_inter_step_succ_of_prefix (hE_meas p) hE_pref hC_meas,
          stepMeasure_colStep_eq_paStep f hs1 ω₀ G_next, hGs₀]
      rw [hcol_step_union, measure_biUnion_finset hdisj_step hmeas_step,
        Finset.sum_congr rfl hterm, ← Finset.sum_mul,
        ← measure_biUnion_finset hE_disj fun p _ ↦ hE_meas p, ← hcol_union, ih gs₀, hpa_eq]

/-- Marginal grand coupling law equality: for every $f : \mathbb{R} \to \mathbb{R}$ and
$t \in \mathbb{N}$, $f(\mathcal{T}_t)$ and $G_t(f)$ have the same distribution under `paMeasure`. -/
theorem collapseGraphLaw_eq_paGraphLaw (f : ℝ → ℝ) (t : ℕ) :
    collapseGraphLaw f t = paGraphLaw f t := by
  have heval : Measurable (fun gs : Fin (t + 1) → Graph ℕ ℕ ↦ gs (Fin.last t)) :=
    measurable_pi_apply (Fin.last t)
  have h := congrArg (fun μ ↦ μ.map fun gs : Fin (t + 1) → Graph ℕ ℕ ↦ gs (Fin.last t))
    (collapsePrefixLaw_eq_paPrefixLaw f t)
  rwa [Measure.map_map heval (measurable_pi_iff.mpr fun i ↦ measurable_collapseGraph f i.1),
    Measure.map_map heval (measurable_pi_iff.mpr fun i ↦ measurable_paGraph f i.1)] at h

/-- Full-trajectory grand coupling law equality: for every $f : \mathbb{R} \to \mathbb{R}$, the
processes $(f(\mathcal{T}_t))_{t \in \mathbb{N}}$ and $(G_t(f))_{t \in \mathbb{N}}$ have the same
distribution on `ℕ → Graph ℕ ℕ`. -/
theorem collapseProcessLaw_eq_paProcessLaw (f : ℝ → ℝ) :
    collapseProcessLaw f = paProcessLaw f := by
  refine ext_of_generate_finite (measurableCylinders fun _ : ℕ ↦ Graph ℕ ℕ)
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders (fun C hC ↦ ?_) (by simp)
  rw [measurableCylinders_nat] at hC; simp only [mem_iUnion, exists_prop, mem_singleton_iff] at hC
  obtain ⟨T, S, hS, rfl⟩ := hC
  let proj : (Fin (T + 1) → Graph ℕ ℕ) → (Finset.Iic T → Graph ℕ ℕ) :=
    fun gs i ↦ gs ⟨i.1, Nat.lt_succ_of_le (Finset.mem_Iic.mp i.2)⟩
  have hproj : Measurable proj := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
  have hmap_eq := congrArg (fun μ ↦ (μ.map proj) S) (collapsePrefixLaw_eq_paPrefixLaw f T)
  rw [Measure.map_apply hproj hS, Measure.map_apply hproj hS,
    Measure.map_apply (measurable_pi_iff.mpr fun t ↦ measurable_collapseGraph f t.1) (hproj hS),
    Measure.map_apply (measurable_pi_iff.mpr fun t ↦ measurable_paGraph f t.1)
      (hproj hS)] at hmap_eq
  rwa [collapseProcessLaw_def, paProcessLaw_def,
    Measure.map_apply (measurable_pi_iff.mpr (measurable_collapseGraph f)) hS.cylinder,
    Measure.map_apply (measurable_pi_iff.mpr (measurable_paGraph f)) hS.cylinder]

/-- At any time $t$, `(collapseGraph f t, collapseGraph h t)` under `paMeasure` is a coupling of
`paGraphLaw f t` and `paGraphLaw h t`. -/
theorem isCoupling_collapseGraph (f h : ℝ → ℝ) (t : ℕ) :
    TauCeti.IsCoupling (paMeasure.map fun ω ↦ (collapseGraph f t ω, collapseGraph h t ω))
      (paGraphLaw f t) (paGraphLaw h t) := by
  have hm := (measurable_collapseGraph f t).prodMk (measurable_collapseGraph h t)
  exact ⟨by rw [Measure.fst, Measure.map_map measurable_fst hm, ← collapseGraphLaw_eq_paGraphLaw,
    collapseGraphLaw_def]; rfl, by rw [Measure.snd, Measure.map_map measurable_snd hm,
    ← collapseGraphLaw_eq_paGraphLaw, collapseGraphLaw_def]; rfl⟩
/-- The joint pushforward of `(collapseGraph f ·, collapseGraph h ·)` under `paMeasure` is a
coupling of the trajectory laws `paProcessLaw f` and `paProcessLaw h`. -/
theorem isCoupling_collapseProcess (f h : ℝ → ℝ) :
    TauCeti.IsCoupling
      (paMeasure.map fun ω ↦ (fun t ↦ collapseGraph f t ω, fun t ↦ collapseGraph h t ω))
      (paProcessLaw f) (paProcessLaw h) := by
  have hm := (measurable_pi_iff.mpr (measurable_collapseGraph f)).prodMk
    (measurable_pi_iff.mpr (measurable_collapseGraph h))
  refine ⟨?_, ?_⟩
  · rw [Measure.fst, Measure.map_map measurable_fst hm, ← collapseProcessLaw_eq_paProcessLaw,
      collapseProcessLaw_def]; rfl
  · rw [Measure.snd, Measure.map_map measurable_snd hm, ← collapseProcessLaw_eq_paProcessLaw,
      collapseProcessLaw_def]; rfl

/-! ### 3. Coupling Disagreement Bound and Total Variation Stability -/

/-- If `coinU s ω ≤ f s ↔ coinU s ω ≤ h s` for all `2 ≤ s ≤ j`, then `collapseRep f ω j` and
`collapseRep h ω j` coincide. -/
theorem collapseRep_eq_of_coinU_iff {f h : ℝ → ℝ} {ω : PASample} {j : ℕ}
    (hc : ∀ s : ℕ, 2 ≤ s → s ≤ j → (coinU s ω ≤ f (s : ℝ) ↔ coinU s ω ≤ h (s : ℝ))) :
    collapseRep f ω j = collapseRep h ω j := by
  revert hc; refine Nat.strong_induction_on j fun j ih hc ↦ ?_
  rcases lt_or_ge j 2 with hj1 | hj2
  · rw [collapseRep_of_le_one f ω (by omega), collapseRep_of_le_one h ω (by omega)]
  · rw [collapseRep_of_two_le f ω hj2, collapseRep_of_two_le h ω hj2]
    have hiff := hc j hj2 le_rfl
    by_cases hcf : coinU j ω ≤ f (j : ℝ)
    · simp [hcf, hiff.mp hcf]
    · simp only [hcf, mt hiff.mpr hcf, ↓reduceIte]
      obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hj2
      have hgle : treeGhostLabel (s + 2) ω ≤ s + 1 :=
        (treeGhostLabel_bounds (s := s + 1) (Nat.succ_pos s) ω).2
      exact ih _ (by omega) fun r hr2 hrl ↦ hc r hr2 (by omega)
/-- If `coinU s ω ≤ f s ↔ coinU s ω ≤ h s` for all `2 ≤ s ≤ t`, then `collapseGraph f t ω` and
`collapseGraph h t ω` coincide. -/
theorem collapseGraph_eq_of_coinU_iff {f h : ℝ → ℝ} {ω : PASample} {t : ℕ}
    (hc : ∀ s : ℕ, 2 ≤ s → s ≤ t → (coinU s ω ≤ f (s : ℝ) ↔ coinU s ω ≤ h (s : ℝ))) :
    collapseGraph f t ω = collapseGraph h t ω := by
  refine Graph.map_eq_of_eqOn fun v hv ↦ ?_
  rw [vertexSet_doublyLabeledTree] at hv; simp only [Finset.mem_coe, Finset.mem_Icc] at hv
  rcases t.eq_zero_or_pos with rfl | ht
  · obtain rfl : v = 1 := (by omega); simp [collapseRep_of_le_one]
  · exact collapseRep_eq_of_coinU_iff fun s hs2 hsv ↦ hc s hs2 (by omega)
/-- If all coin comparisons for `s ≥ 2` agree for `f` and `h`, the collapsed trajectories coincide
at every time `t`. -/
theorem collapseProcess_eq_of_forall_coinU_iff {f h : ℝ → ℝ} {ω : PASample}
    (hc : ∀ s : ℕ, 2 ≤ s → (coinU s ω ≤ f (s : ℝ) ↔ coinU s ω ≤ h (s : ℝ))) :
    (fun t : ℕ ↦ collapseGraph f t ω) = (fun t : ℕ ↦ collapseGraph h t ω) :=
  funext fun _ ↦ collapseGraph_eq_of_coinU_iff fun s hs2 _ ↦ hc s hs2

private lemma not_le_iff_le_iff_mem_Ioc (u a b : ℝ) :
    ¬ (u ≤ a ↔ u ≤ b) ↔ u ∈ Ioc (min a b) (max a b) := by
  simp only [mem_Ioc, min_lt_iff, le_max_iff]; refine ⟨fun h ↦ ?_, fun ⟨hlt, hle⟩ hiff ↦ ?_⟩
  · by_cases ha : u ≤ a
    · exact ⟨Or.inr (lt_of_not_ge fun hb ↦ h ⟨fun _ ↦ hb, fun _ ↦ ha⟩), Or.inl ha⟩
    · have hb : u ≤ b := by_contra fun hb ↦ h ⟨fun h₁ ↦ (ha h₁).elim, fun h₂ ↦ (hb h₂).elim⟩
      exact ⟨Or.inl (lt_of_not_ge ha), Or.inr hb⟩
  · rcases hlt with ha | hb <;> rcases hle with ha' | hb'
    exacts [ha.not_ge ha', ha.not_ge (hiff.mpr hb'), hb.not_ge (hiff.mp ha'), hb.not_ge hb']
private lemma paMeasure_coinU_mem_Ioc_eq_unitUniform (f h : ℝ → ℝ) (s : ℕ) :
    paMeasure {ω | coinU s ω ∈ Ioc (min (f (s : ℝ)) (h (s : ℝ))) (max (f (s : ℝ)) (h (s : ℝ)))} =
      unitUniform (Ioc (min (f (s : ℝ)) (h (s : ℝ))) (max (f (s : ℝ)) (h (s : ℝ)))) := by
  rw [← (hasLaw_coinU s).map_eq, Measure.map_apply (measurable_coinU s) measurableSet_Ioc]; rfl
private lemma paMeasure_coinU_mem_Ioc_le (f h : ℝ → ℝ) (s : ℕ) :
    paMeasure {ω | coinU s ω ∈ Ioc (min (f (s : ℝ)) (h (s : ℝ))) (max (f (s : ℝ)) (h (s : ℝ)))} ≤
      ENNReal.ofReal |f (s : ℝ) - h (s : ℝ)| := by
  rw [paMeasure_coinU_mem_Ioc_eq_unitUniform, unitUniform_def]
  exact (Measure.restrict_apply_le _ _).trans_eq <| by
    rw [Real.volume_Ioc, max_sub_min_eq_abs, abs_sub_comm]
/-- Exact coin-disagreement probability `|f s - h s|` when `f s, h s ∈ [0, 1]`. -/
theorem paMeasure_coinU_mem_Ioc_eq {f h : ℝ → ℝ} {s : ℕ}
    (hf : f (s : ℝ) ∈ Icc (0 : ℝ) 1) (hh : h (s : ℝ) ∈ Icc (0 : ℝ) 1) :
    paMeasure {ω | coinU s ω ∈ Ioc (min (f (s : ℝ)) (h (s : ℝ))) (max (f (s : ℝ)) (h (s : ℝ)))} =
      ENNReal.ofReal |f (s : ℝ) - h (s : ℝ)| := by
  have hsub : Ioc (min (f (s : ℝ)) (h (s : ℝ))) (max (f (s : ℝ)) (h (s : ℝ))) ⊆ Icc (0 : ℝ) 1 :=
    fun _ hx ↦ ⟨(le_min hf.1 hh.1).trans hx.1.le, hx.2.trans (max_le hf.2 hh.2)⟩
  rw [paMeasure_coinU_mem_Ioc_eq_unitUniform, unitUniform_def,
    Measure.restrict_apply measurableSet_Ioc, inter_eq_left.mpr hsub, Real.volume_Ioc,
    max_sub_min_eq_abs, abs_sub_comm]

/-- Countable union of coin-disagreement events over positive integer steps $i = s + 1 \ge 1$. -/
def coinDisagreeSet (f h : ℝ → ℝ) : Set PASample :=
  ⋃ s : ℕ, {ω | coinU (s + 1) ω ∈
    Ioc (min (f ((s : ℝ) + 1)) (h ((s : ℝ) + 1))) (max (f ((s : ℝ) + 1)) (h ((s : ℝ) + 1)))}
/-- Definitional unfolding of `coinDisagreeSet`. -/
theorem coinDisagreeSet_def (f h : ℝ → ℝ) : coinDisagreeSet f h = ⋃ s : ℕ, {ω | coinU (s + 1) ω ∈
    Ioc (min (f ((s : ℝ) + 1)) (h ((s : ℝ) + 1))) (max (f ((s : ℝ) + 1)) (h ((s : ℝ) + 1)))} := by
  rfl
/-- Membership characterization of `coinDisagreeSet`. -/
@[grind =] theorem mem_coinDisagreeSet_iff {f h : ℝ → ℝ} {ω : PASample} :
    ω ∈ coinDisagreeSet f h ↔ ∃ s : ℕ, coinU (s + 1) ω ∈
      Ioc (min (f ((s : ℝ) + 1)) (h ((s : ℝ) + 1))) (max (f ((s : ℝ) + 1)) (h ((s : ℝ) + 1))) := by
  simp [coinDisagreeSet]
/-- `coinDisagreeSet f h` is measurable in `PASample`. -/
theorem measurableSet_coinDisagreeSet (f h : ℝ → ℝ) : MeasurableSet (coinDisagreeSet f h) :=
  MeasurableSet.iUnion fun s ↦ measurable_coinU (s + 1) measurableSet_Ioc
/-- Union bound on the `paMeasure` of `coinDisagreeSet f h`. -/
theorem paMeasure_coinDisagreeSet_le (f h : ℝ → ℝ) :
    paMeasure (coinDisagreeSet f h) ≤
      ∑' s : ℕ, ENNReal.ofReal |f ((s : ℝ) + 1) - h ((s : ℝ) + 1)| :=
  (measure_iUnion_le _).trans <| tsum_le_tsum fun s ↦ by
    simpa [Nat.cast_add, Nat.cast_one] using paMeasure_coinU_mem_Ioc_le f h (s + 1)
/-- Trajectory disagreement implies membership in `coinDisagreeSet f h`. -/
theorem setOf_collapseProcess_ne_subset_coinDisagreeSet (f h : ℝ → ℝ) :
    {ω : PASample | (fun t : ℕ ↦ collapseGraph f t ω) ≠ (fun t : ℕ ↦ collapseGraph h t ω)} ⊆
      coinDisagreeSet f h := fun ω hne ↦ by
  by_contra hnot; apply hne; refine collapseProcess_eq_of_forall_coinU_iff fun k hk2 ↦ ?_
  by_contra hnk; rw [not_le_iff_le_iff_mem_Ioc] at hnk
  apply hnot; rw [mem_coinDisagreeSet_iff]; refine ⟨k - 1, ?_⟩
  have hk1 : k - 1 + 1 = k := by omega
  rwa [hk1, show ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) by exact_mod_cast hk1]
/-- Outer-measure coupling disagreement bound
$\mathbb{P}((f(\mathcal{T}_t))_{t \ge 0} \ne (h(\mathcal{T}_t))_{t \ge 0})
\le \sum_{i=1}^\infty |f(i) - h(i)|$. -/
theorem paMeasure_collapseProcess_ne_le (f h : ℝ → ℝ) :
    paMeasure {ω | (fun t : ℕ ↦ collapseGraph f t ω) ≠ (fun t : ℕ ↦ collapseGraph h t ω)} ≤
      ∑' s : ℕ, ENNReal.ofReal |f ((s : ℝ) + 1) - h ((s : ℝ) + 1)| :=
  (measure_mono (setOf_collapseProcess_ne_subset_coinDisagreeSet f h)).trans
    (paMeasure_coinDisagreeSet_le f h)

/-- Extended total variation bound between `paProcessLaw f` and `paProcessLaw h`. -/
theorem etvDist_paProcessLaw_le (f h : ℝ → ℝ) :
    MeasureTheory.etvDist (paProcessLaw f) (paProcessLaw h) ≤
      2 * ∑' s : ℕ, ENNReal.ofReal |f ((s : ℝ) + 1) - h ((s : ℝ) + 1)| := by
  rw [MeasureTheory.etvDist_le_two_mul_iff (by simp)]; intro A hA
  rw [← collapseProcessLaw_eq_paProcessLaw f, ← collapseProcessLaw_eq_paProcessLaw h,
    collapseProcessLaw_def, collapseProcessLaw_def,
    Measure.map_apply (measurable_pi_iff.mpr (measurable_collapseGraph f)) hA,
    Measure.map_apply (measurable_pi_iff.mpr (measurable_collapseGraph h)) hA]
  have hsub : (fun ω (t : ℕ) ↦ collapseGraph f t ω) ⁻¹' A ⊆
      (fun ω (t : ℕ) ↦ collapseGraph h t ω) ⁻¹' A ∪ coinDisagreeSet f h := fun ω hω ↦ by
    by_cases heq : (fun t : ℕ ↦ collapseGraph f t ω) = (fun t : ℕ ↦ collapseGraph h t ω)
    exacts [Or.inl (by simpa [mem_preimage, heq] using hω),
      Or.inr (setOf_collapseProcess_ne_subset_coinDisagreeSet f h heq)]
  exact (measure_mono hsub).trans
    ((measure_union_le _ _).trans (add_le_add le_rfl (paMeasure_coinDisagreeSet_le f h)))
/-- Signed-measure total variation bound `tvDist (paProcessLaw f) (paProcessLaw h) ≤ 2 * ‖f - h‖₁`
when `s ↦ |f (s + 1) - h (s + 1)|` is summable. -/
theorem tvDist_paProcessLaw_le {f h : ℝ → ℝ}
    (hsum : Summable fun s : ℕ ↦ |f ((s : ℝ) + 1) - h ((s : ℝ) + 1)|) :
    MeasureTheory.tvDist (paProcessLaw f) (paProcessLaw h) ≤
      2 * ∑' s : ℕ, |f ((s : ℝ) + 1) - h ((s : ℝ) + 1)| := by
  have hle := etvDist_paProcessLaw_le f h
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ abs_nonneg _) hsum, ← ENNReal.ofReal_ofNat 2,
    ← ENNReal.ofReal_mul (by positivity)] at hle
  rw [MeasureTheory.tvDist, ← ENNReal.toReal_ofReal
    (mul_nonneg (by positivity) (tsum_nonneg fun _ ↦ abs_nonneg _))]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
/-- Probability total variation bound `probTvDist (paProcessLaw f) (paProcessLaw h) ≤ ‖f - h‖₁`
when `s ↦ |f (s + 1) - h (s + 1)|` is summable. -/
theorem probTvDist_paProcessLaw_le {f h : ℝ → ℝ}
    (hsum : Summable fun s : ℕ ↦ |f ((s : ℝ) + 1) - h ((s : ℝ) + 1)|) :
    ProbabilityTheory.probTvDist (paProcessLaw f) (paProcessLaw h) ≤
      ∑' s : ℕ, |f ((s : ℝ) + 1) - h ((s : ℝ) + 1)| := by
  rw [ProbabilityTheory.probTvDist_def]; linarith [tvDist_paProcessLaw_le hsum]

/-- Finite-horizon marginal probability total variation bound at time $t$. -/
theorem probTvDist_paGraphLaw_le (f h : ℝ → ℝ) (t : ℕ) :
    ProbabilityTheory.probTvDist (paGraphLaw f t) (paGraphLaw h t) ≤
      ∑ s ∈ Finset.Icc 1 t, |f (s : ℝ) - h (s : ℝ)| := by
  have hetv : MeasureTheory.etvDist (paGraphLaw f t) (paGraphLaw h t) ≤
      2 * ∑ s ∈ Finset.Icc 1 t, ENNReal.ofReal |f (s : ℝ) - h (s : ℝ)| := by
    rw [MeasureTheory.etvDist_le_two_mul_iff (by simp)]; intro A hA
    rw [← collapseGraphLaw_eq_paGraphLaw f t, ← collapseGraphLaw_eq_paGraphLaw h t,
      collapseGraphLaw_def, collapseGraphLaw_def,
      Measure.map_apply (measurable_collapseGraph f t) hA,
      Measure.map_apply (measurable_collapseGraph h t) hA]
    let D : Set PASample := ⋃ s ∈ Finset.Icc 1 t,
      {ω | coinU s ω ∈ Ioc (min (f (s : ℝ)) (h (s : ℝ))) (max (f (s : ℝ)) (h (s : ℝ)))}
    have hsub : collapseGraph f t ⁻¹' A ⊆ collapseGraph h t ⁻¹' A ∪ D := fun ω hω ↦ by
      by_cases heq : collapseGraph f t ω = collapseGraph h t ω
      · exact Or.inl (by simpa [mem_preimage, heq] using hω)
      · refine Or.inr ?_; by_contra hnot; apply heq
        refine collapseGraph_eq_of_coinU_iff fun s hs2 hst ↦ ?_
        by_contra hns; rw [not_le_iff_le_iff_mem_Ioc] at hns
        exact hnot (mem_biUnion (Finset.mem_Icc.mpr ⟨by omega, hst⟩) hns)
    exact (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add le_rfl
      ((measure_biUnion_finset_le _ _).trans
        (Finset.sum_le_sum fun s _ ↦ paMeasure_coinU_mem_Ioc_le f h s))))
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ abs_nonneg _, ← ENNReal.ofReal_ofNat 2,
    ← ENNReal.ofReal_mul (by positivity)] at hetv
  have htv : MeasureTheory.tvDist (paGraphLaw f t) (paGraphLaw h t) ≤
      2 * ∑ s ∈ Finset.Icc 1 t, |f (s : ℝ) - h (s : ℝ)| := by
    rw [MeasureTheory.tvDist, ← ENNReal.toReal_ofReal
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hetv
  rw [ProbabilityTheory.probTvDist_def]; linarith

/-- Extended total variation convergence of `paProcessLaw (fn n)` to `paProcessLaw f` under
$\ell^1(\mathbb{N})$ convergence in `ℝ≥0∞`. -/
theorem tendsto_etvDist_paProcessLaw_of_tendsto_l1 {fn : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (hl1 : Tendsto (fun n ↦ ∑' s : ℕ, ENNReal.ofReal |fn n ((s : ℝ) + 1) - f ((s : ℝ) + 1)|)
      atTop (𝓝 0)) :
    Tendsto (fun n ↦ MeasureTheory.etvDist (paProcessLaw (fn n)) (paProcessLaw f)) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using ENNReal.Tendsto.const_mul hl1 (Or.inr (by simp : (2 : ℝ≥0∞) ≠ ⊤)))
    (fun _ ↦ by positivity) fun n ↦ etvDist_paProcessLaw_le (fn n) f
/-- Real total variation convergence `tvDist (paProcessLaw (fn n)) (paProcessLaw f) → 0` under
$\ell^1(\mathbb{N})$ convergence in `ℝ≥0∞`. -/
theorem tendsto_tvDist_paProcessLaw_of_tendsto_l1 {fn : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (hl1 : Tendsto (fun n ↦ ∑' s : ℕ, ENNReal.ofReal |fn n ((s : ℝ) + 1) - f ((s : ℝ) + 1)|)
      atTop (𝓝 0)) :
    Tendsto (fun n ↦ MeasureTheory.tvDist (paProcessLaw (fn n)) (paProcessLaw f)) atTop (𝓝 0) := by
  have h0 := (ENNReal.continuousAt_toReal (by simp : (0 : ℝ≥0∞) ≠ ⊤)).tendsto.comp
    (tendsto_etvDist_paProcessLaw_of_tendsto_l1 hl1)
  rwa [ENNReal.toReal_zero] at h0
/-- Probability total variation convergence `probTvDist (paProcessLaw (fn n)) (paProcessLaw f) → 0`
under $\ell^1(\mathbb{N})$ convergence in `ℝ≥0∞`. -/
theorem tendsto_probTvDist_paProcessLaw_of_tendsto_l1 {fn : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (hl1 : Tendsto (fun n ↦ ∑' s : ℕ, ENNReal.ofReal |fn n ((s : ℝ) + 1) - f ((s : ℝ) + 1)|)
      atTop (𝓝 0)) :
    Tendsto (fun n ↦ ProbabilityTheory.probTvDist (paProcessLaw (fn n)) (paProcessLaw f))
      atTop (𝓝 0) := by
  simp_rw [ProbabilityTheory.probTvDist_def]
  simpa using (tendsto_tvDist_paProcessLaw_of_tendsto_l1 hl1).const_mul (1 / 2 : ℝ)
/-- Real total variation convergence `tvDist (paProcessLaw (fn n)) (paProcessLaw f) → 0` under
summable real $\ell^1(\mathbb{N})$ convergence. -/
theorem tendsto_tvDist_paProcessLaw_of_summable_tendsto_l1 {fn : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (hsum : ∀ n : ℕ, Summable fun s : ℕ ↦ |fn n ((s : ℝ) + 1) - f ((s : ℝ) + 1)|)
    (hl1 : Tendsto (fun n : ℕ ↦ ∑' s : ℕ, |fn n ((s : ℝ) + 1) - f ((s : ℝ) + 1)|) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ MeasureTheory.tvDist (paProcessLaw (fn n)) (paProcessLaw f))
      atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using hl1.const_mul (2 : ℝ)) (fun _ ↦ MeasureTheory.tvDist_nonneg)
    fun n ↦ tvDist_paProcessLaw_le (hsum n)
/-- Probability total variation convergence `probTvDist (paProcessLaw (fn n)) (paProcessLaw f) → 0`
under summable real $\ell^1(\mathbb{N})$ convergence. -/
theorem tendsto_probTvDist_paProcessLaw_of_summable_tendsto_l1 {fn : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (hsum : ∀ n : ℕ, Summable fun s : ℕ ↦ |fn n ((s : ℝ) + 1) - f ((s : ℝ) + 1)|)
    (hl1 : Tendsto (fun n : ℕ ↦ ∑' s : ℕ, |fn n ((s : ℝ) + 1) - f ((s : ℝ) + 1)|) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ ProbabilityTheory.probTvDist (paProcessLaw (fn n)) (paProcessLaw f))
      atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl1
    (fun _ ↦ ProbabilityTheory.probTvDist_nonneg _ _) fun n ↦ probTvDist_paProcessLaw_le (hsum n)

end Papers.arxiv_2307_03732
