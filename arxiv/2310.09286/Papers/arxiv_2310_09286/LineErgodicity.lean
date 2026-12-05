module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillaume Blanc, "Percolation with
   invariant Poisson processes of lines in the $3$-regular tree", arXiv:2310.09286 (v1),
   https://arxiv.org/abs/2310.09286. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_09286.LineProcess
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Mixing and Ergodicity of the Poisson Line Process under $\mathrm{Aut}(\mathbb{T})$

This module proves mixing and ergodicity of the Poisson point process $\Pi$ on $\mathbb{L}$
with intensity $\alpha\mu$ ($\alpha \ge 0$) under the action of $\mathrm{Aut}(\mathbb{T})$,
corresponding to Section 2 (`\label{sec:lines}`, lines 313–317) of Guillaume Blanc
(arXiv:2310.09286v1):

- Exhaustion of $\mathbb{L}$ by the compact-open finite-ball hitting sets
  $K_R = \langle [\mathbb{T}, \varnothing]_R \rangle$ (`lineBallHits`).
- Quantitative decoupling for events determined by $\Pi|_{K_R}$ when
  $d(\varnothing, \varphi(\varnothing)) > 2R$, using disjoint-restriction independence of Poisson
  random measures and the bound
  $\mu(\langle B_R(x)\rangle \cap \langle B_R(y)\rangle) \le |B_R(x)||B_R(y)| 2^{-(d(x,y)-2R)}$.
- Density of finite-ball cylinder events in the Giry $\sigma$-algebra on `Measure Line3` via
  Dynkin's $\pi$-$\lambda$ theorem (`exists_ballEvent_symmDiff_lt`).
- Mixing along any sequence $\varphi_n \in \mathrm{Aut}(\mathbb{T})$ with
  $d(\varnothing, \varphi_n(\varnothing)) \to \infty$
  (`tendsto_measure_inter_autLine_linePoissonLaw`) and the ergodic $0$--$1$ law
  (`isInvariantEvent_measure_zero_or_one`).

## Main declarations

- `Papers.«arxiv-2310.09286».lineBallHits`: hitting set
  $\langle [\mathbb{T}, \varnothing]_R \rangle$.
- `Papers.«arxiv-2310.09286».isAutLineInvariant`: invariance of an event on `Measure Line3`
  under all automorphisms $\phi \in \mathrm{Aut}(\mathbb{T})$.
- `Papers.«arxiv-2310.09286».tendsto_measure_inter_autLine_linePoissonLaw`: mixing of
  `linePoissonLaw α` along automorphisms sending $\varnothing$ to infinity.
- `Papers.«arxiv-2310.09286».isInvariantEvent_measureReal_zero_or_one`,
  `Papers.«arxiv-2310.09286».isInvariantEvent_measure_zero_or_one`: ergodic $0$--$1$ law.

## Source correspondence

- `3_1.tex`, Section 2 (`\label{sec:lines}`, lines 313–317):
  mixing and ergodicity of $\Pi$ under $\mathrm{Aut}(\mathbb{T})$.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory SimpleGraph
open scoped ENNReal NNReal Topology symmDiff

namespace Papers.arxiv_2310_09286

/-! ### 1. Finite-Ball Exhaustion and Restriction Measurability -/

section FiniteBallFiltration

/-- The set of lines $\langle [\mathbb{T}, \varnothing]_R \rangle$ hitting the ball of radius
$R$ centered at the root $\varnothing$. -/
noncomputable def lineBallHits (R : ℕ) : Set Line3 :=
  lineHitsSet (isTree_tree3.ballFinset root3 R : Set Tree3)

theorem measurableSet_lineBallHits (R : ℕ) : MeasurableSet (lineBallHits R) :=
  measurableSet_lineHitsSet_finset _

theorem lineBallHits_mono {R₁ R₂ : ℕ} (h : R₁ ≤ R₂) :
    lineBallHits R₁ ⊆ lineBallHits R₂ := by
  intro ℓ ⟨x, hxℓ, hxB⟩
  refine ⟨x, hxℓ, ?_⟩
  rw [Finset.mem_coe, isTree_tree3.mem_ballFinset_iff] at hxB ⊢
  exact hxB.trans h

theorem iUnion_lineBallHits_eq_univ : (⋃ R : ℕ, lineBallHits R) = Set.univ := by
  ext ℓ
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  obtain ⟨a, _, ha_range⟩ := exists_biInfiniteGeodesic_lineVerts ℓ
  refine ⟨tree3.dist root3 (a 0), a 0, ha_range ▸ ⟨0, rfl⟩, ?_⟩
  rw [Finset.mem_coe, isTree_tree3.mem_ballFinset_iff, SimpleGraph.vertexLength_def]

theorem preimage_autLine_lineBallHits (φ : tree3 ≃g tree3) (R : ℕ) :
    autLine φ ⁻¹' lineBallHits R =
      lineHitsSet (isTree_tree3.ballFinset (φ.symm root3) R : Set Tree3) := by
  ext ℓ
  rw [Set.mem_preimage, lineBallHits, mem_lineHitsSet_iff, mem_lineHitsSet_iff,
    autLine_lineVerts]
  constructor
  · rintro ⟨_, ⟨x, hxℓ, rfl⟩, hφx⟩
    refine ⟨x, hxℓ, ?_⟩
    rw [Finset.mem_coe, isTree_tree3.mem_ballFinset_iff, SimpleGraph.vertexLength_def] at hφx ⊢
    have hd := φ.symm.dist_eq root3 (φ x)
    rw [φ.symm_apply_apply] at hd
    rw [hd]
    exact hφx
  · rintro ⟨x, hxℓ, hx⟩
    rw [Finset.mem_coe, isTree_tree3.mem_ballFinset_iff, SimpleGraph.vertexLength_def] at hx
    refine ⟨φ x, ⟨x, hxℓ, rfl⟩, ?_⟩
    rw [Finset.mem_coe, isTree_tree3.mem_ballFinset_iff, SimpleGraph.vertexLength_def]
    have hd := φ.dist_eq (φ.symm root3) x
    rw [φ.apply_symm_apply] at hd
    rw [hd]
    exact hx

theorem measurable_restrict_of_measurableSet {K : Set Line3} (hK : MeasurableSet K) :
    Measurable (fun π : Measure Line3 ↦ π.restrict K) :=
  Measure.measurable_of_measurable_coe _ fun s hs ↦ by
    simpa only [Measure.restrict_apply hs] using Measure.measurable_coe (hs.inter hK)

/-- Event on `Measure Line3` determined by the restriction of the point process to `K`. -/
def ballEvent (K : Set Line3) (G : Set (Measure Line3)) : Set (Measure Line3) :=
  {π : Measure Line3 | π.restrict K ∈ G}

theorem measurableSet_ballEvent {K : Set Line3} (hK : MeasurableSet K)
    {G : Set (Measure Line3)} (hG : MeasurableSet G) :
    MeasurableSet (ballEvent K G) :=
  (measurable_restrict_of_measurableSet hK) hG

theorem ballEvent_mono {K₁ K₂ : Set Line3} (hK₁ : MeasurableSet K₁) (hsub : K₁ ⊆ K₂)
    {G : Set (Measure Line3)} (hG : MeasurableSet G) :
    ∃ G' : Set (Measure Line3), MeasurableSet G' ∧ ballEvent K₁ G = ballEvent K₂ G' := by
  refine ⟨{μ : Measure Line3 | μ.restrict K₁ ∈ G},
    (measurable_restrict_of_measurableSet hK₁) hG, ?_⟩
  ext π
  simp only [ballEvent, Set.mem_ofPred_eq, Measure.restrict_restrict hK₁,
    Set.inter_eq_left.mpr hsub]

/-- Collection of all finite-ball cylinder events on `Measure Line3`. -/
def finiteBallEventSet : Set (Set (Measure Line3)) :=
  {E : Set (Measure Line3) |
    ∃ (R : ℕ) (G : Set (Measure Line3)), MeasurableSet G ∧ E = ballEvent (lineBallHits R) G}

theorem isPiSystem_finiteBallEventSet : IsPiSystem finiteBallEventSet := by
  rintro E₁ ⟨R₁, G₁, hG₁, rfl⟩ E₂ ⟨R₂, G₂, hG₂, rfl⟩ _
  let R := max R₁ R₂
  obtain ⟨G₁', hG₁', hE₁⟩ :=
    ballEvent_mono (measurableSet_lineBallHits R₁) (lineBallHits_mono (le_max_left R₁ R₂)) hG₁
  obtain ⟨G₂', hG₂', hE₂⟩ :=
    ballEvent_mono (measurableSet_lineBallHits R₂) (lineBallHits_mono (le_max_right R₁ R₂)) hG₂
  refine ⟨R, G₁' ∩ G₂', hG₁'.inter hG₂', ?_⟩
  rw [hE₁, hE₂]
  ext π
  simp [ballEvent, R]

theorem generateFrom_finiteBallEventSet_eq :
    MeasurableSpace.generateFrom finiteBallEventSet =
      (inferInstance : MeasurableSpace (Measure Line3)) := by
  refine le_antisymm ?_ ?_
  · refine MeasurableSpace.generateFrom_le ?_
    rintro E ⟨R, G, hG, rfl⟩
    exact measurableSet_ballEvent (measurableSet_lineBallHits R) hG
  · intro E hE
    let m₀ := MeasurableSpace.generateFrom finiteBallEventSet
    have heval : ∀ s : Set Line3, MeasurableSet s →
        @Measurable (Measure Line3) ℝ≥0∞ m₀ _ (fun π : Measure Line3 ↦ π s) := by
      intro s hs
      have hlim : ∀ π : Measure Line3,
          Tendsto (fun R : ℕ ↦ (π.restrict (lineBallHits R)) s) atTop (nhds (π s)) := by
        intro π
        have hmono : Monotone (fun R : ℕ ↦ s ∩ lineBallHits R) := fun a b hab ↦
          Set.inter_subset_inter_right s (lineBallHits_mono hab)
        have hunion : (⋃ R : ℕ, s ∩ lineBallHits R) = s := by
          rw [← Set.inter_iUnion, iUnion_lineBallHits_eq_univ, Set.inter_univ]
        have ht := tendsto_measure_iUnion_atTop (μ := π) hmono
        rw [hunion] at ht
        refine ht.congr fun R ↦ ?_
        dsimp only [Function.comp_apply]
        rw [Measure.restrict_apply hs]
      refine @measurable_of_tendsto_metrizable (Measure Line3) ℝ≥0∞ m₀ _ _ _ _
        (fun R π ↦ (π.restrict (lineBallHits R)) s) (fun π ↦ π s)
        (fun R ↦ ?_) (tendsto_pi_nhds.mpr hlim)
      intro U hU
      refine MeasurableSpace.measurableSet_generateFrom ⟨R, {μ : Measure Line3 | μ s ∈ U},
        (Measure.measurable_coe hs) hU, ?_⟩
      ext π
      simp [ballEvent]
    have hmeas_id : @Measurable (Measure Line3) (Measure Line3) m₀
        Measure.instMeasurableSpace id :=
      @Measure.measurable_of_measurable_coe Line3 (Measure Line3) _ m₀ id fun s hs ↦ heval s hs
    exact hmeas_id hE

end FiniteBallFiltration

/-! ### 2. Approximation of Measurable Events by Finite-Ball Cylinders -/

section CylinderApproximation

/-- Symmetric-difference approximation of any measurable event on `Measure Line3` by a
finite-ball cylinder event under `linePoissonLaw α`. -/
theorem exists_ballEvent_symmDiff_lt (α : ℝ) {E : Set (Measure Line3)} (hE : MeasurableSet E)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (R : ℕ) (G : Set (Measure Line3)),
      MeasurableSet G ∧
      (linePoissonLaw α).real (E ∆ ballEvent (lineBallHits R) G) < ε := by
  let P : Set (Measure Line3) → Prop := fun A ↦
    ∀ δ : ℝ, 0 < δ → ∃ (R : ℕ) (G : Set (Measure Line3)),
      MeasurableSet G ∧ (linePoissonLaw α).real (A ∆ ballEvent (lineBallHits R) G) < δ
  have hP_empty : P ∅ := fun δ hδ ↦ ⟨0, ∅, MeasurableSet.empty, by simp [ballEvent, hδ]⟩
  have hP_basic : ∀ A ∈ finiteBallEventSet, P A := by
    rintro A ⟨R, G, hG, rfl⟩ δ hδ
    exact ⟨R, G, hG, by simp [hδ]⟩
  have hP_compl : ∀ A : Set (Measure Line3), MeasurableSet A → P A → P Aᶜ := by
    intro A _ hA δ hδ
    obtain ⟨R, G, hG, hlt⟩ := hA δ hδ
    refine ⟨R, Gᶜ, hG.compl, ?_⟩
    have hcomp_eq : ballEvent (lineBallHits R) Gᶜ = (ballEvent (lineBallHits R) G)ᶜ := by
      ext π; simp [ballEvent]
    have hsd : Aᶜ ∆ (ballEvent (lineBallHits R) G)ᶜ = A ∆ ballEvent (lineBallHits R) G := by
      ext π; simp [Set.mem_symmDiff]
    rw [hcomp_eq, hsd]
    exact hlt
  have hP_iUnion : ∀ f : ℕ → Set (Measure Line3),
      Pairwise (Function.onFun Disjoint f) → (∀ n, MeasurableSet (f n)) →
      (∀ n, P (f n)) → P (⋃ n, f n) := by
    intro f hdisj hf hPf δ hδ
    let tailSet : ℕ → Set (Measure Line3) := fun N ↦ ⋃ n : {n : ℕ // N < n}, f n.1
    have htail_anti : Antitone tailSet := by
      intro M N hMN π hπ
      rcases Set.mem_iUnion.mp hπ with ⟨⟨n, hn⟩, hfn⟩
      exact Set.mem_iUnion.mpr ⟨⟨n, lt_of_le_of_lt hMN hn⟩, hfn⟩
    have htail_null : ∀ N, NullMeasurableSet (tailSet N) (linePoissonLaw α) := fun N ↦
      (MeasurableSet.iUnion fun n : {n : ℕ // N < n} ↦ hf n.1).nullMeasurableSet
    have htail_iInter : (⋂ N : ℕ, tailSet N) = ∅ := by
      ext π
      simp only [Set.mem_iInter, tailSet, Set.mem_iUnion, Set.mem_empty_iff_false, iff_false]
      intro hπ
      obtain ⟨⟨n₀, _⟩, hfn₀⟩ := hπ 0
      obtain ⟨⟨n₁, hn₁⟩, hfn₁⟩ := hπ n₀
      exact Set.disjoint_left.mp (hdisj (show n₀ ≠ n₁ by omega)) hfn₀ hfn₁
    have htail_tendsto :
        Tendsto (fun N : ℕ ↦ (linePoissonLaw α).real (tailSet N)) atTop (nhds 0) := by
      have ht := tendsto_measure_iInter_atTop htail_null htail_anti ⟨0, measure_ne_top _ _⟩
      rw [htail_iInter, measure_empty] at ht
      exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
    obtain ⟨N, hN⟩ :=
      eventually_atTop.mp ((tendsto_order.mp htail_tendsto).2 (δ / 2) (half_pos hδ))
    let δ' := (δ / 2) / ((N + 1 : ℕ) : ℝ)
    have hδ' : 0 < δ' := div_pos (half_pos hδ) (Nat.cast_pos.mpr (Nat.succ_pos N))
    choose R_fn G_fn hG_fn happrox_fn using fun i : Fin (N + 1) ↦ hPf i.1 δ' hδ'
    let R := Finset.sup Finset.univ R_fn
    have hlift : ∀ i : Fin (N + 1), ∃ G' : Set (Measure Line3),
        MeasurableSet G' ∧ ballEvent (lineBallHits (R_fn i)) (G_fn i) =
          ballEvent (lineBallHits R) G' := fun i ↦
      ballEvent_mono (measurableSet_lineBallHits (R_fn i))
        (lineBallHits_mono (Finset.le_sup (Finset.mem_univ i))) (hG_fn i)
    choose G'_fn hG'_fn hlift_eq using hlift
    let G_union : Set (Measure Line3) := ⋃ i : Fin (N + 1), G'_fn i
    refine ⟨R, G_union, MeasurableSet.iUnion hG'_fn, ?_⟩
    have hunion_eq : ballEvent (lineBallHits R) G_union =
        ⋃ i : Fin (N + 1), ballEvent (lineBallHits (R_fn i)) (G_fn i) := by
      ext π
      simp only [ballEvent, G_union, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨_, ⟨i, rfl⟩, hi⟩
        have hi' : π ∈ ballEvent (lineBallHits (R_fn i)) (G_fn i) := by
          rw [hlift_eq i]
          exact hi
        exact Set.mem_iUnion.mpr ⟨i, hi'⟩
      · intro h
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h
        have hi' : π ∈ ballEvent (lineBallHits R) (G'_fn i) := by
          rw [← hlift_eq i]
          exact hi
        exact ⟨_, ⟨i, rfl⟩, hi'⟩
    rw [hunion_eq]
    have hsub : (⋃ n, f n) ∆ (⋃ i : Fin (N + 1), ballEvent (lineBallHits (R_fn i)) (G_fn i)) ⊆
        tailSet N ∪
          (⋃ i : Fin (N + 1), f i.1 ∆ ballEvent (lineBallHits (R_fn i)) (G_fn i)) := by
      intro π hπ
      rw [Set.mem_symmDiff] at hπ
      rcases hπ with ⟨hfn_u, hnot⟩ | ⟨hi_u, hnot⟩
      · obtain ⟨n, hfn⟩ := Set.mem_iUnion.mp hfn_u
        by_cases hn : n ≤ N
        · right
          let idx : Fin (N + 1) := ⟨n, Nat.lt_succ_of_le hn⟩
          refine Set.mem_iUnion.mpr ⟨idx, Set.mem_symmDiff.mpr (Or.inl ⟨hfn, ?_⟩)⟩
          intro hmem
          exact hnot (Set.mem_iUnion.mpr ⟨idx, hmem⟩)
        · left
          exact Set.mem_iUnion.mpr ⟨⟨n, Nat.lt_of_not_ge hn⟩, hfn⟩
      · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hi_u
        right
        refine Set.mem_iUnion.mpr ⟨i, Set.mem_symmDiff.mpr (Or.inr ⟨hi, ?_⟩)⟩
        intro hmem
        exact hnot (Set.mem_iUnion.mpr ⟨i.1, hmem⟩)
    have hmeas_union : (linePoissonLaw α).real
        (tailSet N ∪
          (⋃ i : Fin (N + 1), f i.1 ∆ ballEvent (lineBallHits (R_fn i)) (G_fn i))) ≤
        (linePoissonLaw α).real (tailSet N) +
          (linePoissonLaw α).real
            (⋃ i : Fin (N + 1), f i.1 ∆ ballEvent (lineBallHits (R_fn i)) (G_fn i)) :=
      measureReal_union_le _ _
    have hfin_le : (linePoissonLaw α).real
        (⋃ i : Fin (N + 1), f i.1 ∆ ballEvent (lineBallHits (R_fn i)) (G_fn i)) ≤
        ∑ i : Fin (N + 1), (linePoissonLaw α).real
          (f i.1 ∆ ballEvent (lineBallHits (R_fn i)) (G_fn i)) :=
      measureReal_iUnion_fintype_le _
    have hfin_lt : ∑ i : Fin (N + 1), (linePoissonLaw α).real
        (f i.1 ∆ ballEvent (lineBallHits (R_fn i)) (G_fn i)) ≤ δ / 2 := by
      have hle : ∑ i : Fin (N + 1), (linePoissonLaw α).real
          (f i.1 ∆ ballEvent (lineBallHits (R_fn i)) (G_fn i)) ≤
          ∑ _ : Fin (N + 1), δ' :=
        Finset.sum_le_sum fun i _ ↦ (happrox_fn i).le
      refine hle.trans (le_of_eq ?_)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, δ']
      field_simp
    have htotal : (linePoissonLaw α).real
        ((⋃ n, f n) ∆ (⋃ i : Fin (N + 1), ballEvent (lineBallHits (R_fn i)) (G_fn i))) ≤
        (linePoissonLaw α).real
          (tailSet N ∪
            (⋃ i : Fin (N + 1), f i.1 ∆ ballEvent (lineBallHits (R_fn i)) (G_fn i))) :=
      measureReal_mono hsub
    have hN_lt := hN N le_rfl
    linarith
  exact MeasurableSpace.induction_on_inter
    generateFrom_finiteBallEventSet_eq.symm isPiSystem_finiteBallEventSet
    hP_empty hP_basic hP_compl hP_iUnion E hE ε hε

end CylinderApproximation

/-! ### 3. Quantitative Finite-Ball Mixing and Ergodicity -/

section MixingAndErgodicity

private theorem symmDiff_inter_subset_symmDiff_union_symmDiff {α : Type*}
    {s₁ t₁ s₂ t₂ : Set α} :
    (s₁ ∩ t₁) ∆ (s₂ ∩ t₂) ⊆ (s₁ ∆ s₂) ∪ (t₁ ∆ t₂) := by
  intro x hx
  simp only [Set.mem_symmDiff, Set.mem_inter_iff, Set.mem_union] at hx ⊢
  tauto

private theorem abs_measureReal_sub_le_symmDiff {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] {s t : Set α}
    (hs : MeasurableSet s) (ht : MeasurableSet t) :
    |μ.real s - μ.real t| ≤ μ.real (s ∆ t) := by
  have h1 : μ.real (s \ t) + μ.real (s ∩ t) = μ.real s := by
    rw [add_comm]
    exact measureReal_inter_add_sdiff ht
  have h2 : μ.real (t \ s) + μ.real (s ∩ t) = μ.real t := by
    rw [add_comm, Set.inter_comm]
    exact measureReal_inter_add_sdiff hs
  have hsd : μ.real (s ∆ t) = μ.real (s \ t) + μ.real (t \ s) :=
    measureReal_union disjoint_sdiff_sdiff (ht.diff hs)
  have hnonneg₁ : 0 ≤ μ.real (s \ t) := measureReal_nonneg
  have hnonneg₂ : 0 ≤ μ.real (t \ s) := measureReal_nonneg
  rw [hsd, abs_sub_le_iff]
  constructor <;> linarith

private theorem probReal_le_one {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (s : Set α) :
    μ.real s ≤ 1 :=
  (measureReal_mono (Set.subset_univ s)).trans_eq (by simp)

/-- Explicit quantitative mixing bound on finite-ball events `ballEvent (lineBallHits R) Gᵢ`
whenever $d(\varnothing, \varphi(\varnothing)) > 2R$. -/
theorem abs_sub_inter_autLine_ballEvent_le {α : ℝ} (hα : 0 ≤ α) (R : ℕ)
    {G₁ G₂ : Set (Measure Line3)} (hG₁ : MeasurableSet G₁) (hG₂ : MeasurableSet G₂)
    (φ : tree3 ≃g tree3) (hsep : 2 * R < tree3.dist root3 (φ root3)) :
    |(linePoissonLaw α).real
        (ballEvent (lineBallHits R) G₁ ∩
          (Measure.map (autLine φ)) ⁻¹' ballEvent (lineBallHits R) G₂) -
      (linePoissonLaw α).real (ballEvent (lineBallHits R) G₁) *
        (linePoissonLaw α).real (ballEvent (lineBallHits R) G₂)| ≤
      3 * α * ((isTree_tree3.ballFinset root3 R).card : ℝ) ^ 2 *
        (2 : ℝ) ^ (-((tree3.dist root3 (φ root3) - 2 * R : ℕ) : ℝ)) := by
  let K₁ : Set Line3 := lineBallHits R
  let K₂ : Set Line3 := autLine φ ⁻¹' lineBallHits R
  have hK₁ : MeasurableSet K₁ := measurableSet_lineBallHits R
  have hK₂ : MeasurableSet K₂ := (measurable_autLine φ) (measurableSet_lineBallHits R)
  let A : Fin 3 → Set Line3 := ![K₁ \ K₂, K₂ \ K₁, K₁ ∩ K₂]
  have hA : ∀ i : Fin 3, MeasurableSet (A i) := fun i ↦ by
    fin_cases i
    · exact hK₁.diff hK₂
    · exact hK₂.diff hK₁
    · exact hK₁.inter hK₂
  have hdA : Pairwise (Function.onFun Disjoint A) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [A, Function.onFun, Set.disjoint_left]
  have hind := (isPoissonRandomMeasure_linePoissonLaw α).iIndepFun_restrict hA hdA
  have hind01 : IndepFun (fun π : Measure Line3 ↦ π.restrict (K₁ \ K₂))
      (fun π : Measure Line3 ↦ π.restrict (K₂ \ K₁)) (linePoissonLaw α) :=
    hind.indepFun (show (0 : Fin 3) ≠ 1 by decide)
  let E₁ : Set (Measure Line3) := ballEvent K₁ G₁
  let E₂ : Set (Measure Line3) := (Measure.map (autLine φ)) ⁻¹' ballEvent (lineBallHits R) G₂
  let F₁ : Set (Measure Line3) := {π : Measure Line3 | π.restrict (K₁ \ K₂) ∈ G₁}
  let F₂ : Set (Measure Line3) :=
    {π : Measure Line3 | Measure.map (autLine φ) (π.restrict (K₂ \ K₁)) ∈ G₂}
  have hmap_meas : Measurable (fun μ : Measure Line3 ↦ Measure.map (autLine φ) μ) :=
    Measure.measurable_of_measurable_coe _ fun s hs ↦ by
      simpa only [Measure.map_apply (measurable_autLine φ) hs] using
        Measure.measurable_coe ((measurable_autLine φ) hs)
  have hF₁ : MeasurableSet F₁ := (measurable_restrict_of_measurableSet (hA 0)) hG₁
  have hF₂ : MeasurableSet F₂ :=
    (hmap_meas.comp (measurable_restrict_of_measurableSet (hA 1))) hG₂
  have hE₁ : MeasurableSet E₁ := measurableSet_ballEvent hK₁ hG₁
  have hE₂ : MeasurableSet E₂ :=
    (hmap_meas (measurableSet_ballEvent (measurableSet_lineBallHits R) hG₂))
  have hind_F : (linePoissonLaw α).real (F₁ ∩ F₂) =
      (linePoissonLaw α).real F₁ * (linePoissonLaw α).real F₂ := by
    have hpre₁ : F₁ = (fun π : Measure Line3 ↦ π.restrict (K₁ \ K₂)) ⁻¹' G₁ := rfl
    have hpre₂ : F₂ = (fun π : Measure Line3 ↦ π.restrict (K₂ \ K₁)) ⁻¹'
        ((Measure.map (autLine φ)) ⁻¹' G₂) := rfl
    have hmeas_ind := hind01.measure_inter_preimage_eq_mul _ _ hG₁ (hmap_meas hG₂)
    rw [hpre₁, hpre₂, measureReal_def, measureReal_def, measureReal_def, hmeas_ind,
      ENNReal.toReal_mul]
  let Bad : Set (Measure Line3) := {π : Measure Line3 | π (K₁ ∩ K₂) ≠ 0}
  have hBad_meas : MeasurableSet Bad :=
    ((Measure.measurable_coe (hA 2)) (measurableSet_singleton 0)).compl
  have hsymm₁ : E₁ ∆ F₁ ⊆ Bad := by
    intro π hπ
    by_contra hnot
    simp only [Bad, Set.mem_ofPred_eq, ne_eq, not_not] at hnot
    have hrest : π.restrict K₁ = π.restrict (K₁ \ K₂) := by
      ext s hs
      rw [Measure.restrict_apply hs, Measure.restrict_apply hs]
      have hunion : s ∩ K₁ = (s ∩ (K₁ \ K₂)) ∪ (s ∩ (K₁ ∩ K₂)) := by
        ext x; simp; tauto
      have hdisj : Disjoint (s ∩ (K₁ \ K₂)) (s ∩ (K₁ ∩ K₂)) :=
        Set.disjoint_left.mpr fun x hx1 hx2 ↦ by
          simp only [Set.mem_inter_iff, Set.mem_sdiff] at hx1 hx2
          exact hx1.2.2 hx2.2.2
      rw [hunion, measure_union hdisj (hs.inter (hA 2)),
        measure_mono_null Set.inter_subset_right hnot, add_zero]
    rw [Set.mem_symmDiff] at hπ
    simp only [E₁, F₁, ballEvent, Set.mem_ofPred_eq, hrest] at hπ
    tauto
  have hsymm₂ : E₂ ∆ F₂ ⊆ Bad := by
    intro π hπ
    by_contra hnot
    simp only [Bad, Set.mem_ofPred_eq, ne_eq, not_not] at hnot
    have hrest : π.restrict K₂ = π.restrict (K₂ \ K₁) := by
      ext s hs
      rw [Measure.restrict_apply hs, Measure.restrict_apply hs]
      have hunion : s ∩ K₂ = (s ∩ (K₂ \ K₁)) ∪ (s ∩ (K₁ ∩ K₂)) := by
        ext x; simp; tauto
      have hdisj : Disjoint (s ∩ (K₂ \ K₁)) (s ∩ (K₁ ∩ K₂)) :=
        Set.disjoint_left.mpr fun x hx1 hx2 ↦ by
          simp only [Set.mem_inter_iff, Set.mem_sdiff] at hx1 hx2
          exact hx1.2.2 hx2.2.1
      rw [hunion, measure_union hdisj (hs.inter (hA 2)),
        measure_mono_null Set.inter_subset_right hnot, add_zero]
    have hmap_rest : (Measure.map (autLine φ) π).restrict (lineBallHits R) =
        Measure.map (autLine φ) (π.restrict K₂) := by
      ext s hs
      rw [Measure.restrict_apply hs,
        Measure.map_apply (measurable_autLine φ) (hs.inter (measurableSet_lineBallHits R)),
        Measure.map_apply (measurable_autLine φ) hs,
        Measure.restrict_apply ((measurable_autLine φ) hs), Set.preimage_inter]
    rw [Set.mem_symmDiff] at hπ
    simp only [E₂, F₂, ballEvent, Set.mem_ofPred_eq, Set.mem_preimage, hmap_rest, hrest] at hπ
    tauto
  have hsymm_inter : (E₁ ∩ E₂) ∆ (F₁ ∩ F₂) ⊆ Bad := by
    intro π hπ
    have hsub := symmDiff_inter_subset_symmDiff_union_symmDiff (s₁ := E₁) (t₁ := E₂)
      (s₂ := F₁) (t₂ := F₂) hπ
    rcases hsub with h1 | h2
    · exact hsymm₁ h1
    · exact hsymm₂ h2
  have hE₂_prob : (linePoissonLaw α).real E₂ =
      (linePoissonLaw α).real (ballEvent (lineBallHits R) G₂) := by
    simp only [E₂, measureReal_def]
    rw [← Measure.map_apply_of_aemeasurable hmap_meas.aemeasurable
      (measurableSet_ballEvent (measurableSet_lineBallHits R) hG₂),
      map_autLine_linePoissonLaw]
  have hd₁ : |(linePoissonLaw α).real E₁ - (linePoissonLaw α).real F₁| ≤
      (linePoissonLaw α).real Bad :=
    (abs_measureReal_sub_le_symmDiff _ hE₁ hF₁).trans (measureReal_mono hsymm₁)
  have hd₂ : |(linePoissonLaw α).real E₂ - (linePoissonLaw α).real F₂| ≤
      (linePoissonLaw α).real Bad :=
    (abs_measureReal_sub_le_symmDiff _ hE₂ hF₂).trans (measureReal_mono hsymm₂)
  have hd12 : |(linePoissonLaw α).real (E₁ ∩ E₂) - (linePoissonLaw α).real (F₁ ∩ F₂)| ≤
      (linePoissonLaw α).real Bad :=
    (abs_measureReal_sub_le_symmDiff _ (hE₁.inter hE₂) (hF₁.inter hF₂)).trans
      (measureReal_mono hsymm_inter)
  have hBad_bound : (linePoissonLaw α).real Bad ≤
      α * ((isTree_tree3.ballFinset root3 R).card : ℝ) ^ 2 *
        (2 : ℝ) ^ (-((tree3.dist root3 (φ root3) - 2 * R : ℕ) : ℝ)) := by
    have hK₂_eq : K₂ = lineHitsSet (isTree_tree3.ballFinset (φ.symm root3) R : Set Tree3) :=
      preimage_autLine_lineBallHits φ R
    have hdist_symm : tree3.dist root3 (φ.symm root3) = tree3.dist root3 (φ root3) := by
      have h1 := φ.dist_eq (φ.symm root3) root3
      rw [φ.apply_symm_apply] at h1
      calc tree3.dist root3 (φ.symm root3)
        _ = tree3.dist (φ.symm root3) root3 := SimpleGraph.dist_comm
        _ = tree3.dist root3 (φ root3) := h1.symm
    have hsep' : 2 * R < tree3.dist root3 (φ.symm root3) := hdist_symm ▸ hsep
    have hint_le := lineMeasure_ballFinset_inter_le hsep'
    rw [← hK₂_eq] at hint_le
    have hcard_eq : (isTree_tree3.ballFinset (φ.symm root3) R).card =
        (isTree_tree3.ballFinset root3 R).card := by
      refine Finset.card_bij (fun x _ ↦ φ x) ?_ ?_ ?_
      · intro x hx
        rw [isTree_tree3.mem_ballFinset_iff, SimpleGraph.vertexLength_def] at hx ⊢
        have h1 := φ.dist_eq (φ.symm root3) x
        rw [φ.apply_symm_apply] at h1
        rw [h1]
        exact hx
      · intro x₁ _ x₂ _ h
        exact φ.injective h
      · intro y hy
        rw [isTree_tree3.mem_ballFinset_iff, SimpleGraph.vertexLength_def] at hy
        refine ⟨φ.symm y, ?_, φ.apply_symm_apply y⟩
        rw [isTree_tree3.mem_ballFinset_iff, SimpleGraph.vertexLength_def]
        have h1 := φ.symm.dist_eq root3 y
        rw [h1]
        exact hy
    have hint_fin : lineProcessIntensity α (K₁ ∩ K₂) < ⊤ := by
      refine lt_of_le_of_lt (measure_mono Set.inter_subset_left) ?_
      rw [lineProcessIntensity_apply]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lineMeasure_lineHitsSet_finset_lt_top _)
    have hA2 : A 2 = K₁ ∩ K₂ := rfl
    have hlaw_zero := (isPoissonRandomMeasure_linePoissonLaw α).hasLaw (hA 2) hint_fin
    have hprob_zero : (linePoissonLaw α).real {π : Measure Line3 | π (K₁ ∩ K₂) = 0} =
        Real.exp (-(lineProcessIntensity α (K₁ ∩ K₂)).toReal) := by
      have hpre : {π : Measure Line3 | π (A 2) = 0} =
          (fun π : Measure Line3 ↦ π (A 2)) ⁻¹' {0} := rfl
      rw [← hA2, hpre, measureReal_def,
        ← Measure.map_apply (Measure.measurable_coe (hA 2)) (measurableSet_singleton 0)]
      change ((Measure.map (fun ω : Measure Line3 ↦ (id ω) (A 2))
        (linePoissonLaw α)) {0}).toReal = _
      rw [hlaw_zero.map_eq, Measure.map_apply Measurable.of_discrete (measurableSet_singleton 0)]
      have hpre0 : (Nat.cast : ℕ → ℝ≥0∞) ⁻¹' {0} = {0} := by
        ext n; simp
      rw [hpre0, ← measureReal_def, TauCeti.Probability.poissonMeasure_real_singleton_zero]
      rfl
    have hBad_compl : Bad = {π : Measure Line3 | π (K₁ ∩ K₂) = 0}ᶜ := by
      ext π; simp [Bad]
    have hzero_meas : MeasurableSet {π : Measure Line3 | π (K₁ ∩ K₂) = 0} :=
      (Measure.measurable_coe (hA 2)) (measurableSet_singleton 0)
    rw [hBad_compl, measureReal_compl hzero_meas, probReal_univ, hprob_zero]
    have hexp_bound : 1 - Real.exp (-(lineProcessIntensity α (K₁ ∩ K₂)).toReal) ≤
        (lineProcessIntensity α (K₁ ∩ K₂)).toReal := by
      have h1 := Real.add_one_le_exp (-(lineProcessIntensity α (K₁ ∩ K₂)).toReal)
      linarith
    have hint_real_le : (lineProcessIntensity α (K₁ ∩ K₂)).toReal ≤
        α * ((isTree_tree3.ballFinset root3 R).card : ℝ) ^ 2 *
          (2 : ℝ) ^ (-((tree3.dist root3 (φ root3) - 2 * R : ℕ) : ℝ)) := by
      rw [lineProcessIntensity_apply, ENNReal.toReal_mul, ENNReal.toReal_ofReal hα]
      have hle_r : (lineMeasure (K₁ ∩ K₂)).toReal ≤
          ((isTree_tree3.ballFinset root3 R).card : ℝ) *
            ((isTree_tree3.ballFinset (φ.symm root3) R).card : ℝ) *
            (2 : ℝ) ^ (-((tree3.dist root3 (φ.symm root3) - 2 * R : ℕ) : ℝ)) := by
        exact ENNReal.toReal_le_of_le_ofReal (by positivity) hint_le
      have hmul := mul_le_mul_of_nonneg_left hle_r hα
      rw [hcard_eq, hdist_symm] at hmul
      refine hmul.trans (le_of_eq ?_)
      ring
    exact hexp_bound.trans hint_real_le
  have hE₁_le1 : (linePoissonLaw α).real E₁ ≤ 1 := probReal_le_one _ _
  have hF₂_le1 : (linePoissonLaw α).real F₂ ≤ 1 := probReal_le_one _ _
  have hprod_diff : |(linePoissonLaw α).real E₁ * (linePoissonLaw α).real E₂ -
      (linePoissonLaw α).real F₁ * (linePoissonLaw α).real F₂| ≤
      2 * (linePoissonLaw α).real Bad := by
    have heq : (linePoissonLaw α).real E₁ * (linePoissonLaw α).real E₂ -
        (linePoissonLaw α).real F₁ * (linePoissonLaw α).real F₂ =
        (linePoissonLaw α).real E₁ *
          ((linePoissonLaw α).real E₂ - (linePoissonLaw α).real F₂) +
        ((linePoissonLaw α).real E₁ - (linePoissonLaw α).real F₁) *
          (linePoissonLaw α).real F₂ := by ring
    rw [heq]
    calc |(linePoissonLaw α).real E₁ *
            ((linePoissonLaw α).real E₂ - (linePoissonLaw α).real F₂) +
          ((linePoissonLaw α).real E₁ - (linePoissonLaw α).real F₁) *
            (linePoissonLaw α).real F₂|
      _ ≤ |(linePoissonLaw α).real E₁ *
            ((linePoissonLaw α).real E₂ - (linePoissonLaw α).real F₂)| +
          |((linePoissonLaw α).real E₁ - (linePoissonLaw α).real F₁) *
            (linePoissonLaw α).real F₂| := abs_add_le _ _
      _ = (linePoissonLaw α).real E₁ *
            |(linePoissonLaw α).real E₂ - (linePoissonLaw α).real F₂| +
          |(linePoissonLaw α).real E₁ - (linePoissonLaw α).real F₁| *
            (linePoissonLaw α).real F₂ := by
          rw [abs_mul, abs_mul, abs_of_nonneg measureReal_nonneg,
            abs_of_nonneg measureReal_nonneg]
      _ ≤ 1 * (linePoissonLaw α).real Bad + (linePoissonLaw α).real Bad * 1 := by
          gcongr
      _ = 2 * (linePoissonLaw α).real Bad := by ring
  rw [← hE₂_prob]
  calc |(linePoissonLaw α).real (E₁ ∩ E₂) -
        (linePoissonLaw α).real E₁ * (linePoissonLaw α).real E₂|
    _ ≤ |(linePoissonLaw α).real (E₁ ∩ E₂) - (linePoissonLaw α).real (F₁ ∩ F₂)| +
        |(linePoissonLaw α).real (F₁ ∩ F₂) -
          (linePoissonLaw α).real E₁ * (linePoissonLaw α).real E₂| :=
        abs_sub_le _ _ _
    _ = |(linePoissonLaw α).real (E₁ ∩ E₂) - (linePoissonLaw α).real (F₁ ∩ F₂)| +
        |(linePoissonLaw α).real E₁ * (linePoissonLaw α).real E₂ -
          (linePoissonLaw α).real F₁ * (linePoissonLaw α).real F₂| := by
        rw [hind_F, abs_sub_comm ((linePoissonLaw α).real F₁ * (linePoissonLaw α).real F₂)]
    _ ≤ (linePoissonLaw α).real Bad + 2 * (linePoissonLaw α).real Bad :=
        add_le_add hd12 hprod_diff
    _ = 3 * (linePoissonLaw α).real Bad := by ring
    _ ≤ 3 * (α * ((isTree_tree3.ballFinset root3 R).card : ℝ) ^ 2 *
          (2 : ℝ) ^ (-((tree3.dist root3 (φ root3) - 2 * R : ℕ) : ℝ))) := by
        gcongr
    _ = 3 * α * ((isTree_tree3.ballFinset root3 R).card : ℝ) ^ 2 *
          (2 : ℝ) ^ (-((tree3.dist root3 (φ root3) - 2 * R : ℕ) : ℝ)) := by ring

/-- **Mixing of the Poisson line process**: for any $\alpha \ge 0$, any measurable events
$A, B$, and any sequence of automorphisms $\varphi_n \in \mathrm{Aut}(\mathbb{T})$ with
$d(\varnothing, \varphi_n(\varnothing)) \to \infty$,
$\mathbb{P}(\Pi \in A,\ \varphi_{n*} \Pi \in B) \to \mathbb{P}(\Pi \in A)\mathbb{P}(\Pi \in B)$. -/
theorem tendsto_measure_inter_autLine_linePoissonLaw {α : ℝ} (hα : 0 ≤ α)
    {φ : ℕ → tree3 ≃g tree3}
    (hφ : Tendsto (fun n ↦ tree3.dist root3 (φ n root3)) atTop atTop)
    {A B : Set (Measure Line3)} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    Tendsto (fun n ↦ (linePoissonLaw α).real (A ∩ (Measure.map (autLine (φ n))) ⁻¹' B))
      atTop (nhds ((linePoissonLaw α).real A * (linePoissonLaw α).real B)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨R₁, G₁, hG₁, happrox₁⟩ := exists_ballEvent_symmDiff_lt α hA (by linarith : 0 < ε / 8)
  obtain ⟨R₂, G₂, hG₂, happrox₂⟩ := exists_ballEvent_symmDiff_lt α hB (by linarith : 0 < ε / 8)
  let R := max R₁ R₂
  obtain ⟨G₁', hG₁', hE₁_eq⟩ :=
    ballEvent_mono (measurableSet_lineBallHits R₁) (lineBallHits_mono (le_max_left R₁ R₂)) hG₁
  obtain ⟨G₂', hG₂', hE₂_eq⟩ :=
    ballEvent_mono (measurableSet_lineBallHits R₂) (lineBallHits_mono (le_max_right R₁ R₂)) hG₂
  rw [hE₁_eq] at happrox₁
  rw [hE₂_eq] at happrox₂
  let E₁ := ballEvent (lineBallHits R) G₁'
  let E₂ := ballEvent (lineBallHits R) G₂'
  have hE₁ : MeasurableSet E₁ := measurableSet_ballEvent (measurableSet_lineBallHits R) hG₁'
  have hE₂ : MeasurableSet E₂ := measurableSet_ballEvent (measurableSet_lineBallHits R) hG₂'
  let C := 3 * α * ((isTree_tree3.ballFinset root3 R).card : ℝ) ^ 2
  have hC : 0 ≤ C := by positivity
  have hpow_tendsto : Tendsto
      (fun n ↦ C * (2 : ℝ) ^ (-((tree3.dist root3 (φ n root3) - 2 * R : ℕ) : ℝ)))
      atTop (nhds 0) := by
    have hsub_tendsto : Tendsto (fun n ↦ tree3.dist root3 (φ n root3) - 2 * R) atTop atTop := by
      refine tendsto_atTop.mpr fun b ↦ ?_
      filter_upwards [tendsto_atTop.mp hφ (b + 2 * R)] with n hn
      omega
    have hrpow : Tendsto (fun k : ℕ ↦ ((2 : ℝ)⁻¹) ^ k) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hcomp := (hrpow.comp hsub_tendsto).const_mul C
    rw [mul_zero] at hcomp
    refine hcomp.congr fun n ↦ ?_
    dsimp only [Function.comp_apply]
    rw [← Real.rpow_natCast, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hpow_tendsto) (ε / 2) (half_pos hε)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (tendsto_atTop.mp hφ (2 * R + 1))
  refine ⟨max N₀ N₁, fun n hn ↦ ?_⟩
  have hsep : 2 * R < tree3.dist root3 (φ n root3) := by
    have := hN₁ n (le_of_max_le_right hn)
    omega
  have hmap_meas : Measurable (fun π : Measure Line3 ↦ Measure.map (autLine (φ n)) π) :=
    Measure.measurable_of_measurable_coe _ fun s hs ↦ by
      simpa only [Measure.map_apply (measurable_autLine (φ n)) hs] using
        Measure.measurable_coe ((measurable_autLine (φ n)) hs)
  let Bn := (Measure.map (autLine (φ n))) ⁻¹' B
  let E₂n := (Measure.map (autLine (φ n))) ⁻¹' E₂
  have hBn : MeasurableSet Bn := hmap_meas hB
  have hE₂n : MeasurableSet E₂n := hmap_meas hE₂
  have happrox₂n : (linePoissonLaw α).real (Bn ∆ E₂n) < ε / 8 := by
    have hpre_sd : Bn ∆ E₂n = (Measure.map (autLine (φ n))) ⁻¹' (B ∆ E₂) := rfl
    rw [hpre_sd, measureReal_def,
      ← Measure.map_apply_of_aemeasurable hmap_meas.aemeasurable (hB.symmDiff hE₂),
      map_autLine_linePoissonLaw]
    exact happrox₂
  have hd_inter : |(linePoissonLaw α).real (A ∩ Bn) -
      (linePoissonLaw α).real (E₁ ∩ E₂n)| < ε / 4 := by
    have hsub : (A ∩ Bn) ∆ (E₁ ∩ E₂n) ⊆ (A ∆ E₁) ∪ (Bn ∆ E₂n) :=
      symmDiff_inter_subset_symmDiff_union_symmDiff
    have hle :=
      (abs_measureReal_sub_le_symmDiff (linePoissonLaw α) (hA.inter hBn) (hE₁.inter hE₂n)).trans
        ((measureReal_mono hsub).trans (measureReal_union_le _ _))
    linarith
  have hd_prod : |(linePoissonLaw α).real E₁ * (linePoissonLaw α).real E₂ -
      (linePoissonLaw α).real A * (linePoissonLaw α).real B| < ε / 4 := by
    have hdA : |(linePoissonLaw α).real E₁ - (linePoissonLaw α).real A| < ε / 8 := by
      rw [abs_sub_comm]
      exact (abs_measureReal_sub_le_symmDiff (linePoissonLaw α) hA hE₁).trans_lt happrox₁
    have hdB : |(linePoissonLaw α).real E₂ - (linePoissonLaw α).real B| < ε / 8 := by
      rw [abs_sub_comm]
      exact (abs_measureReal_sub_le_symmDiff (linePoissonLaw α) hB hE₂).trans_lt happrox₂
    have heq : (linePoissonLaw α).real E₁ * (linePoissonLaw α).real E₂ -
        (linePoissonLaw α).real A * (linePoissonLaw α).real B =
        (linePoissonLaw α).real E₁ *
          ((linePoissonLaw α).real E₂ - (linePoissonLaw α).real B) +
        ((linePoissonLaw α).real E₁ - (linePoissonLaw α).real A) *
          (linePoissonLaw α).real B := by ring
    rw [heq]
    calc |(linePoissonLaw α).real E₁ *
            ((linePoissonLaw α).real E₂ - (linePoissonLaw α).real B) +
          ((linePoissonLaw α).real E₁ - (linePoissonLaw α).real A) *
            (linePoissonLaw α).real B|
      _ ≤ (linePoissonLaw α).real E₁ *
            |(linePoissonLaw α).real E₂ - (linePoissonLaw α).real B| +
          |(linePoissonLaw α).real E₁ - (linePoissonLaw α).real A| *
            (linePoissonLaw α).real B := by
          refine (abs_add_le _ _).trans_eq ?_
          rw [abs_mul, abs_mul, abs_of_nonneg measureReal_nonneg,
            abs_of_nonneg measureReal_nonneg]
      _ ≤ 1 * |(linePoissonLaw α).real E₂ - (linePoissonLaw α).real B| +
          |(linePoissonLaw α).real E₁ - (linePoissonLaw α).real A| * 1 := by
          gcongr <;> exact probReal_le_one (linePoissonLaw α) _
      _ < 1 * (ε / 8) + (ε / 8) * 1 := by linarith
      _ = ε / 4 := by ring
  have hd_mid : |(linePoissonLaw α).real (E₁ ∩ E₂n) -
      (linePoissonLaw α).real E₁ * (linePoissonLaw α).real E₂| < ε / 2 := by
    have hbound := abs_sub_inter_autLine_ballEvent_le hα R hG₁' hG₂' (φ n) hsep
    have hN₀' := hN₀ n (le_of_max_le_left hn)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hC (by positivity))] at hN₀'
    exact hbound.trans_lt hN₀'
  rw [Real.dist_eq]
  calc |(linePoissonLaw α).real (A ∩ Bn) -
        (linePoissonLaw α).real A * (linePoissonLaw α).real B|
    _ ≤ |(linePoissonLaw α).real (A ∩ Bn) - (linePoissonLaw α).real (E₁ ∩ E₂n)| +
        (|(linePoissonLaw α).real (E₁ ∩ E₂n) -
          (linePoissonLaw α).real E₁ * (linePoissonLaw α).real E₂| +
        |(linePoissonLaw α).real E₁ * (linePoissonLaw α).real E₂ -
          (linePoissonLaw α).real A * (linePoissonLaw α).real B|) :=
        (abs_sub_le _ _ _).trans
          (add_le_add_right (abs_sub_le _ _ _)
            |(linePoissonLaw α).real (A ∩ Bn) - (linePoissonLaw α).real (E₁ ∩ E₂n)|)
    _ < ε / 4 + (ε / 2 + ε / 4) := by linarith
    _ = ε := by ring

/-- Predicate asserting that an event $E$ on `Measure Line3` is invariant under every
automorphism $\phi \in \mathrm{Aut}(\mathbb{T})$. -/
def isAutLineInvariant (E : Set (Measure Line3)) : Prop :=
  ∀ φ : tree3 ≃g tree3, (Measure.map (autLine φ)) ⁻¹' E = E

/-- **Ergodic $0$--$1$ law (real probability)**: every $\mathrm{Aut}(\mathbb{T})$-invariant
measurable event has probability $0$ or $1$ under `linePoissonLaw α`. -/
theorem isInvariantEvent_measureReal_zero_or_one {α : ℝ} (hα : 0 ≤ α)
    {E : Set (Measure Line3)} (hE : MeasurableSet E) (hinv : isAutLineInvariant E) :
    (linePoissonLaw α).real E = 0 ∨ (linePoissonLaw α).real E = 1 := by
  let ξ₀ : Boundary3 := nonempty_offDiagBoundary3.some.1.1
  have hex_aut : ∀ n : ℕ, ∃ φ : tree3 ≃g tree3, φ root3 = ξ₀ n := fun n ↦
    (exists_aut_pair_of_dist_eq (x := root3) (y := root3) (x' := ξ₀ n) (y' := ξ₀ n)
      (by simp only [SimpleGraph.dist_self])).imp fun _ h ↦ h.1
  choose φ hφ_eq using hex_aut
  have hdist_tendsto : Tendsto (fun n ↦ tree3.dist root3 (φ n root3)) atTop atTop := by
    have heq : (fun n ↦ tree3.dist root3 (φ n root3)) = id := by
      ext n
      rw [hφ_eq n, ← SimpleGraph.vertexLength_def]
      exact ξ₀.vertexLength_apply n
    rw [heq]
    exact tendsto_id
  have hmix := tendsto_measure_inter_autLine_linePoissonLaw hα hdist_tendsto hE hE
  have hconst : (fun n ↦ (linePoissonLaw α).real (E ∩ (Measure.map (autLine (φ n))) ⁻¹' E)) =
      fun _ ↦ (linePoissonLaw α).real E := by
    ext n
    rw [hinv (φ n), Set.inter_self]
  rw [hconst] at hmix
  have hsq : (linePoissonLaw α).real E = (linePoissonLaw α).real E * (linePoissonLaw α).real E :=
    (tendsto_nhds_unique hmix tendsto_const_nhds).symm
  have hfac : (linePoissonLaw α).real E * (1 - (linePoissonLaw α).real E) = 0 := by linarith
  rcases mul_eq_zero.mp hfac with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (by linarith)

/-- **Ergodic $0$--$1$ law (`ℝ≥0∞` measure)**: every $\mathrm{Aut}(\mathbb{T})$-invariant
measurable event has measure $0$ or $1$ under `linePoissonLaw α`. -/
theorem isInvariantEvent_measure_zero_or_one {α : ℝ} (hα : 0 ≤ α)
    {E : Set (Measure Line3)} (hE : MeasurableSet E) (hinv : isAutLineInvariant E) :
    linePoissonLaw α E = 0 ∨ linePoissonLaw α E = 1 := by
  rcases isInvariantEvent_measureReal_zero_or_one hα hE hinv with h0 | h1
  · left
    rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at h0
    rcases h0 with hzero | htop
    · exact hzero
    · exact absurd htop (measure_ne_top _ _)
  · right
    have hfin := measure_ne_top (linePoissonLaw α) E
    rw [measureReal_def] at h1
    rw [← ENNReal.ofReal_toReal hfin, h1, ENNReal.ofReal_one]

end MixingAndErgodicity

end Papers.arxiv_2310_09286
