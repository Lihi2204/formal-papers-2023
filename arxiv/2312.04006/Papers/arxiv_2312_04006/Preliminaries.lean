module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luc Tri Tuyen, Vu Thai Luan, "A
   representation theorem for set-valued submartingales", arXiv:2312.04006v1,
   https://arxiv.org/abs/2312.04006. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.SetValuedMartingale.Representation
public import Mathlib.Analysis.Normed.Lp.lpSpace

import PaperLib.Probability.SetValuedMartingale.Decomposable
import Mathlib.Analysis.PSeries

/-!
# Section 2: Notations and Preliminaries (`arXiv:2312.04006v1`)

This module formalizes Section 2 of Luc T. Tuyen and Vu T. Luan,
*"A representation theorem for set-valued submartingales"* (`arXiv:2312.04006v1`), on canonical
`Mathlib`, `TauCeti`, and `PaperLib` carriers:

* Set families $\mathbf{K}(\mathfrak{X})$, $\mathbf{K}_c(\mathfrak{X})$,
  $\mathbf{K}_{bc}(\mathfrak{X})$, $\mathbf{K}_{kc}(\mathfrak{X})$ and the set norm
  $\|C\| = \sup\{\|x\| : x \in C\}$.
* Random sets $U[\Omega; \mathbf{K}(\mathfrak{X})]$, $L^p$-integrable selections
  $S_F^p(\mathcal{F})$, and $\mathcal{F}$-decomposability.
* **Theorem 2.1**: characterization of $S_F^p(\mathcal{F})$
  as closed $\mathcal{F}$-decomposable subsets of $L^p[\Omega; \mathfrak{X}]$.
* **Theorem 2.2**: Hiai--Umegaki Castaing representation and
  decomposable closure $S_F^p(\mathcal{F}) = \overline{\mathrm{dec}}\{f^i : i \in \mathbb{N}\}$.
* Aumann integral $\int_\Omega F\,dP$, set-valued expectation $E[F] = \mathrm{cl}\int_\Omega F\,dP$,
  set-valued conditional expectation $E[F \mid \mathcal{A}]$ (`\eqref{eq:kyvongdk}`), and
  set-valued $\mathbb{F}$-martingales, submartingales, and supermartingales.
* Generalized set-valued stochastic integral $\int_0^t \mathcal{G}\,dB_\tau$,
  **Theorem 2.3**, and **Remark 2.1** (singleton degeneracy when
  $F_0 = \{0\}$ a.s. and submartingale property of $\int_0^t \mathcal{G}\,dB_\tau$).
* **Theorem 2.4** and **Remark 2.2**: equivalence of (i), (ii),
  and (iii) for $\mathbf{K}_c(H)$-valued martingales.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TopologicalSpace
open TauCeti TauCeti.Finance TauCeti.Probability
open scoped NNReal ENNReal Topology InnerProductSpace Pointwise

namespace Papers.arxiv_2312_04006

section SetFamiliesAndRandomSets

variable {E : Type*} [NormedAddCommGroup E]

/-- Section 2: the family $\mathbf{K}(\mathfrak{X})$ of nonempty closed subsets of $\mathfrak{X}$,
matching `SetValuedMap.IsClosedNonempty`. -/
abbrev InFamilyK (C : Set E) : Prop :=
  SetValuedMap.IsClosedNonempty C

/-- Section 2: the family $\mathbf{K}_c(\mathfrak{X})$ of nonempty closed convex subsets of
$\mathfrak{X}$, matching `SetValuedMap.IsClosedConvexNonempty`. -/
abbrev InFamilyKc [NormedSpace ℝ E] (C : Set E) : Prop :=
  SetValuedMap.IsClosedConvexNonempty C

/-- Section 2: the family $\mathbf{K}_{bc}(\mathfrak{X})$ of nonempty bounded closed convex
subsets of $\mathfrak{X}$, matching `SetValuedMap.IsBoundedClosedConvexNonempty`. -/
abbrev InFamilyKbc [NormedSpace ℝ E] (C : Set E) : Prop :=
  SetValuedMap.IsBoundedClosedConvexNonempty C

/-- Section 2: the family $\mathbf{K}_{kc}(\mathfrak{X})$ of nonempty compact convex subsets of
$\mathfrak{X}$, matching `SetValuedMap.IsCompactConvexNonempty`. -/
abbrev InFamilyKkc [NormedSpace ℝ E] (C : Set E) : Prop :=
  SetValuedMap.IsCompactConvexNonempty C

/-- Section 2: inclusion hierarchy $\mathbf{K}_{kc} \subseteq \mathbf{K}_{bc} \subseteq
\mathbf{K}_c \subseteq \mathbf{K}$. -/
theorem family_inclusions [NormedSpace ℝ E] {C : Set E} :
    (InFamilyKkc C → InFamilyKbc C) ∧
    (InFamilyKbc C → InFamilyKc C) ∧
    (InFamilyKc C → InFamilyK C) :=
  ⟨fun h ↦ h.isBoundedClosedConvexNonempty,
   fun h ↦ h.isClosedConvexNonempty,
   fun h ↦ h.isClosedNonempty⟩

/-- Section 2: the set norm $\|C\| = \sup\{\|x\| : x \in C\}$ for $C \in \mathbf{K}(\mathfrak{X})$,
matching `SetValuedMap.setNorm`. -/
abbrev setNorm (C : Set E) : ℝ :=
  SetValuedMap.setNorm C

/-- Section 2: a random set $F \in U[\Omega; \mathbf{K}(\mathfrak{X})]$ with Effros measurability
matching the closed-set hitting condition
$\{\omega : F(\omega) \cap C \ne \emptyset\} \in \mathcal{F}$. -/
theorem randomSet_iff_closedHit {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    [SFinite P] [Measure.IsComplete P] [CompleteSpace E] [SeparableSpace E]
    [MeasurableSpace E] [BorelSpace E] (F : Ω → Set E) :
    IsClosedHitRandomSet mΩ F ↔ IsRandomSet mΩ F :=
  isClosedHitRandomSet_iff_isRandomSet (E := E) P

/-- **Theorem 2.1 (`\label{theo:closed_set_selection}`, Li--Ogura--Kreinovich / Hiai--Umegaki)**:
for $1 \le p < \infty$, a nonempty closed subset $\mathcal{M} \subseteq L^p[\Omega; \mathfrak{X}]$
has the form $\mathcal{M} = S_F^p(\mathcal{F})$ for some random set
$F \in U[\Omega; \mathbf{K}(\mathfrak{X})]$ if and only if $\mathcal{M}$ is
$\mathcal{F}$-decomposable. -/
theorem theorem_2_1_closed_set_selection
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    [CompleteSpace E] [SeparableSpace E]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    {M : Set (Lp E p P)} (hM_ne : M.Nonempty) (hM_closed : IsClosed M) :
    (∃ F : Ω → Set E, IsRandomSet mΩ F ∧ M = lpSelections mΩ P p F) ↔
      IsDecomposable mΩ M :=
  (exists_isRandomSet_lpSelections_self_eq_iff hp_top hM_ne hM_closed).symm

/-- **Theorem 2.2 (`\label{Castaing_Rep}`, Hiai--Umegaki Castaing representation)**:
for $1 \le p < \infty$ and $F \in U[\Omega; \mathbf{K}(\mathfrak{X})]$ with
$S_F^p(\mathcal{F}) \ne \emptyset$ (in particular, $F \in L^p[\Omega; \mathbf{K}(\mathfrak{X})]$),
there exists a sequence $(f^i)_{i \in \mathbb{N}} \subseteq S_F^p(\mathcal{F})$ such that
$F(\omega) = \mathrm{cl}\{f^i(\omega) : i \in \mathbb{N}\}$ for all $\omega \in \Omega$ and
$S_F^p(\mathcal{F}) = \overline{\mathrm{dec}}\{f^i : i \in \mathbb{N}\}$. -/
theorem theorem_2_2_castaing_representation
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    [CompleteSpace E] [SeparableSpace E]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    {F : Ω → Set E} (hF_rand : IsRandomSet mΩ F)
    (hF_ne : (lpSelections mΩ P p F).Nonempty) :
    ∃ f : ℕ → Ω → E,
      (∀ i, MemLp (f i) p P) ∧
      (∀ i, StronglyMeasurable[mΩ] (f i)) ∧
      (∀ i, (hf : MemLp (f i) p P) → hf.toLp (f i) ∈ lpSelections mΩ P p F) ∧
      (∀ ω, F ω = closure (Set.range fun i ↦ f i ω)) ∧
      ∀ (hf : ∀ j, MemLp (f j) p P),
        lpSelections mΩ P p F = decomposableClosure mΩ (Set.range fun i ↦ (hf i).toLp (f i)) := by
  obtain ⟨f, hf_lp, hf_sm, hf_in, hf_cl, hf_dec⟩ :=
    exists_lp_castaing_seq (le_rfl : mΩ ≤ mΩ) hp_top hF_rand hF_ne
  refine ⟨f, hf_lp, hf_sm, ?_, hf_cl, fun _ ↦ hf_dec⟩
  intro i hf
  refine ⟨(hf_sm i).aestronglyMeasurable.congr hf.coeFn_toLp.symm, ?_⟩
  filter_upwards [hf.coeFn_toLp] with ω hω
  rw [hω]; exact hf_in i ω

end SetFamiliesAndRandomSets

section BanachCondExpAndMartingales

variable {Ω E : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [SeparableSpace E]

/-- Section 2, equation `\eqref{eq:kyvongdk}`: existence, uniqueness $P$-a.s., and defining
selection identity $S_{E[F \mid \mathcal{A}]}(\mathcal{A}) = \mathrm{cl}\{E[f \mid \mathcal{A}] :
f \in S_F(\mathcal{F})\}$ for the set-valued conditional expectation in a separable real Banach
space $E$. -/
theorem section_2_conditional_expectation_spec [IsFiniteMeasure P]
    {𝒜 : MeasurableSpace Ω} (h𝒜 : 𝒜 ≤ mΩ)
    {F : Ω → Set E}
    (hF_ne : (@lpSelections Ω E _ mΩ mΩ P 1 F).Nonempty) :
    IsRandomSet 𝒜 (@setCondExp Ω E _ _ 𝒜 mΩ P _ _ _ F) ∧
      @lpSelections Ω E _ 𝒜 mΩ P 1 (@setCondExp Ω E _ _ 𝒜 mΩ P _ _ _ F) =
        closure (@condExpSelectionImage Ω E _ _ 𝒜 mΩ P _ _ F) ∧
      ∀ G : Ω → Set E, IsRandomSet 𝒜 G →
        @lpSelections Ω E _ 𝒜 mΩ P 1 G = closure (@condExpSelectionImage Ω E _ _ 𝒜 mΩ P _ _ F) →
        G =ᵐ[P] @setCondExp Ω E _ _ 𝒜 mΩ P _ _ _ F :=
  ⟨isRandomSet_setCondExp h𝒜 hF_ne,
   lpSelections_one_setCondExp h𝒜 hF_ne,
   fun _ hG_rand hG_sel ↦ setCondExp_unique_ae h𝒜 hF_ne hG_rand hG_sel⟩

/-- **Remark 2.1 (1) (Singleton degeneracy of zero-origin set-valued martingales)**:
if $F = (F_t)_{t \ge 0}$ is a set-valued $\mathbb{F}$-martingale in a separable real Banach
space $E$ with $F_0 = \{0\}$ $P$-a.s., then $E[F_t] = \{0\}$ for all $t \ge 0$ and
$(F_t)_{t \ge 0}$ degenerates $P$-a.s. to a single-valued martingale $(f_t)_{t \ge 0}$. -/
theorem remark_2_1_singleton_degeneracy [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ}
    {F : ℝ≥0 → Ω → Set E} (hF : IsSetValuedMartingale F ℱ P)
    (hF0 : F 0 =ᵐ[P] fun _ ↦ {(0 : E)}) :
    (∀ t : ℝ≥0, setExpectation P (F t) = {(0 : E)}) ∧
      ∃ f : ℝ≥0 → Ω → E, Martingale f ℱ P ∧ ∀ t : ℝ≥0, F t =ᵐ[P] fun ω ↦ {f t ω} := by
  obtain ⟨h_exp, f, hf_mart, _, hf_eq⟩ :=
    hF.exists_martingale_eq_singleton_of_bot_eq_singleton hF0
  exact ⟨h_exp, f, hf_mart, hf_eq⟩

end BanachCondExpAndMartingales

section MartingalesAndStochasticIntegrals

variable {Ω H ι : Type*} [Fintype ι] [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [SeparableSpace H]

/-- **Theorem 2.3 (`\label{theo:kisielewicz2014}`, Kisielewicz 2014)**:
for every $L^2$-integrably bounded set-valued $\mathbb{F}$-martingale $F = (F_t)_{t \ge 0}$
in a separable real Hilbert space $H$ with $F_0 = \{0\}$ $P$-a.s., there exists a nonempty family
$G \subseteq \mathcal{L}_{\mathbb{F}}^2(H)$ such that $F_t = \int_0^t G\,dB_\tau$ $P$-a.s.
for every $t \ge 0$. -/
theorem theorem_2_3_kisielewicz2014 [IsProbabilityMeasure P]
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (hmeas : ∀ t, StronglyMeasurable (fun ω (i : ι) ↦ B i t ω))
    (hnat : ∀ T : ℝ≥0,
      ℱ T ≤ (Filtration.natural (fun u ω (i : ι) ↦ B i u ω) hmeas).nullAugment P T)
    {F : ℝ≥0 → Ω → Set H} (hF : IsSetValuedMartingale F ℱ P)
    (hF_ib : ∀ t : ℝ≥0, IsIntegrablyBounded (ℱ t) P 2 (F t))
    (hF0 : F 0 =ᵐ[P] fun _ ↦ {(0 : H)}) :
    ∃ G : Set (ι → ℝ≥0 → Ω → H),
      G.Nonempty ∧ (∀ Z ∈ G, ∀ i, HilbertBrownianIntegrable ℱ P (Z i)) ∧
      ∀ t : ℝ≥0, F t =ᵐ[P] setValuedItoIntegral hB hc G t :=
  hF.exists_setValuedItoIntegral_ae_eq_of_zero hB hc hmeas hnat hF_ib hF0

/-- **Remark 2.1 (2)**: for any nonempty $G \subseteq \mathcal{L}_{\mathbb{F}}^2(H)$, any
$\mathbb{F}$-adapted closed-convex-valued $L^2$-integrably bounded version $F = (F_t)_{t \ge 0}$
of the generalized set-valued stochastic integral $F_t = \int_0^t G\,dB_\tau$ $P$-a.s. is a
set-valued $\mathbb{F}$-submartingale. -/
theorem remark_2_1_integral_is_submartingale [IsProbabilityMeasure P]
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {G : Set (ι → ℝ≥0 → Ω → H)}
    (hG_ne : G.Nonempty) (hG_int : ∀ Z ∈ G, ∀ i, HilbertBrownianIntegrable ℱ P (Z i))
    {F : ℝ≥0 → Ω → Set H}
    (hF_rand : ∀ t, IsRandomSet (ℱ t) (F t))
    (hF_ccn : ∀ t ω, SetValuedMap.IsClosedConvexNonempty (F t ω))
    (hF_ib : ∀ t, IsIntegrablyBounded (ℱ t) P 2 (F t))
    (hF_ae : ∀ t, F t =ᵐ[P] setValuedItoIntegral hB hc G t) :
    IsSetValuedSubmartingale F ℱ P :=
  isSetValuedSubmartingale_setValuedItoIntegral hB hc hG_ne hG_int hF_rand hF_ccn hF_ib hF_ae

private lemma countable_hilbertBasis_prelim {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [SeparableSpace E] :
    ∃ (w : Set E) (_ : HilbertBasis w ℝ E), Countable w := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℝ E
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense E
  have hex (x : w) : ∃ d ∈ D, dist (b x) d < 1 / 2 := by
    obtain ⟨d, hdB, hdD⟩ := hD_dense.inter_open_nonempty (Metric.ball (b x) (1 / 2))
      Metric.isOpen_ball (Metric.nonempty_ball.mpr (by norm_num))
    exact ⟨d, hdD, Metric.mem_ball'.mp hdB⟩
  choose d hdD hd_dist using hex
  have hinj : Function.Injective (fun x : w ↦ (⟨d x, hdD x⟩ : D)) := by
    intro x y hxy
    by_contra hne
    have hxy_eq : d x = d y := Subtype.ext_iff.mp hxy
    have hdist_lt : dist (b x) (b y) < 1 := by
      calc
        dist (b x) (b y) ≤ dist (b x) (d x) + dist (b y) (d y) := by
          rw [hxy_eq]; exact dist_triangle_right _ _ _
        _ < 1 / 2 + 1 / 2 := add_lt_add (hd_dist x) (hd_dist y)
        _ = 1 := by norm_num
    have hnorm_sq : dist (b x) (b y) ^ 2 = 2 := by
      rw [dist_eq_norm, norm_sub_sq_real, b.orthonormal.2 hne, b.orthonormal.1 x, b.orthonormal.1 y]
      ring
    nlinarith [dist_nonneg (x := b x) (y := b y)]
  have : Countable D := hD_count.to_subtype
  exact ⟨w, b, hinj.countable⟩

private lemma multiHilbertIto_zero_time_ae_eq [IsProbabilityMeasure P]
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {g : ι → ℝ≥0 → Ω → H} (hg : ∀ i, HilbertBrownianIntegrable ℱ P (g i)) :
    hB.multiHilbertIto hc g 0 =ᵐ[P] fun _ ↦ (0 : H) := by
  obtain ⟨w, b, hw_count⟩ := countable_hilbertBasis_prelim (E := H)
  have : Countable w := hw_count
  have hk (k : w) :
      (fun ω ↦ ⟪b k, hB.multiHilbertIto hc g 0 ω⟫_ℝ) =ᵐ[P] fun _ ↦ (0 : ℝ) := by
    have h1 := hB.inner_multiHilbertIto_ae_eq hc hg (b k) 0
    have hsq := hB.integral_sq_indepMultiIto_eq_sum hc (fun i ↦ (hg i).coord (b k)) 0
    have htime0 : (timeMeasure (0 : ℝ≥0)).prod P = 0 := by
      rw [timeMeasure_def, Set.Ioc_self, Measure.restrict_empty, Measure.zero_prod]
    simp only [htime0, integral_zero_measure, Finset.sum_const_zero] at hsq
    have hsq_ae : (fun ω ↦ (indepMultiIto hB (fun i s ω' ↦ ⟪g i s ω', b k⟫_ℝ) 0 ω) ^ 2) =ᵐ[P]
        fun _ ↦ (0 : ℝ) :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
        (by
          have hmem : MemLp (indepMultiIto hB (fun i s ω' ↦ ⟪g i s ω', b k⟫_ℝ) 0) 2 P :=
            hB.memLp_indepMultiIto hc (fun i ↦ (hg i).coord (b k)) 0
          exact hmem.integrable_sq)).mp hsq
    filter_upwards [h1, hsq_ae] with ω ha hb
    rw [real_inner_comm (hB.multiHilbertIto hc g 0 ω) (b k), ha]
    exact sq_eq_zero_iff.mp hb
  filter_upwards [ae_all_iff.mpr hk] with ω hω
  apply b.repr.injective
  ext k
  rw [b.repr_apply_apply, map_zero, lp.coeFn_zero, Pi.zero_apply]
  exact hω k

omit [SeparableSpace H] in
private lemma setExpectation_const_add_singleton [IsProbabilityMeasure P]
    {C : Set H} (hC : SetValuedMap.IsBoundedClosedConvexNonempty C) (x : H) :
    setExpectation P (fun _ : Ω ↦ C + ({x} : Set H)) = C + {x} := by
  have hclosed : IsClosed (C + ({x} : Set H)) := by
    simpa [Set.add_singleton] using (Homeomorph.addRight x).isClosedMap C hC.2.2.1
  have hconv : Convex ℝ (C + ({x} : Set H)) := hC.2.2.2.add (convex_singleton x)
  rw [setExpectation_def]
  refine Subset.antisymm (hclosed.closure_subset_iff.mpr ?_) ?_
  · rintro _ ⟨ψ, ⟨_, hψ⟩, rfl⟩
    by_contra hnot
    obtain ⟨f, u, hfm, hfu⟩ := geometric_hahn_banach_point_closed hconv hclosed hnot
    have hle_ae : (fun _ : Ω ↦ u) ≤ᵐ[P] fun ω ↦ f (ψ ω) := by
      filter_upwards [hψ] with ω hω
      exact le_of_lt (hfu _ hω)
    have hint_le : u ≤ ∫ ω, f (ψ ω) ∂P := by
      simpa using integral_mono_ae (integrable_const u)
        (f.integrable_comp (L1.integrable_coeFn ψ)) hle_ae
    have hint_ne : u ≠ ∫ ω, f (ψ ω) ∂P := by
      intro heq
      have hae_eq := (integral_eq_iff_of_ae_le (integrable_const u)
        (f.integrable_comp (L1.integrable_coeFn ψ)) hle_ae).mp (by simpa using heq)
      obtain ⟨ω₀, hψ₀, heq₀⟩ := (hψ.and hae_eq).exists
      have hlt₀ := hfu _ hψ₀
      dsimp only at heq₀
      linarith
    have hcomm : ∫ ω, f (ψ ω) ∂P = f (∫ ω, ψ ω ∂P) :=
      f.integral_comp_comm (L1.integrable_coeFn ψ)
    linarith
  · rintro _ ⟨c, hcC, y, hy, rfl⟩
    rw [mem_singleton_iff] at hy
    rw [hy]
    refine subset_closure ⟨(memLp_const (c + x)).toLp (fun _ ↦ c + x),
      ⟨(stronglyMeasurable_const.aestronglyMeasurable.congr
        (memLp_const (c + x)).coeFn_toLp.symm), ?_⟩, ?_⟩
    · filter_upwards [(memLp_const (c + x)).coeFn_toLp] with ω hω
      rw [hω]; exact ⟨c, hcC, x, rfl, rfl⟩
    · dsimp only
      rw [integral_congr_ae (memLp_const (c + x)).coeFn_toLp, integral_const]
      simp

private lemma surjective_inclusionInDoubleDual_prelim {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E) := by
  intro Φ
  let toD : E →L[ℝ] StrongDual ℝ E :=
    (InnerProductSpace.toDual ℝ E).toContinuousLinearEquiv.toContinuousLinearMap
  let y : E := (InnerProductSpace.toDual ℝ E).symm (Φ.comp toD)
  refine ⟨y, ?_⟩
  ext ψ
  have hy_eq : (InnerProductSpace.toDual ℝ E) y = Φ.comp toD :=
    (InnerProductSpace.toDual ℝ E).apply_symm_apply _
  obtain ⟨z, rfl⟩ := (InnerProductSpace.toDual ℝ E).surjective ψ
  have h1 := congrArg (fun f : StrongDual ℝ E ↦ f z) hy_eq
  have hlhs : ((InnerProductSpace.toDual ℝ E) y) z = ((InnerProductSpace.toDual ℝ E) z) y := by
    rw [InnerProductSpace.toDual_apply_apply, InnerProductSpace.toDual_apply_apply, real_inner_comm]
  exact hlhs.symm.trans h1

private lemma setExpectation_eq_of_isSetValuedMartingale [IsProbabilityMeasure P]
    {M : ℝ≥0 → Ω → Set H} (hM : IsSetValuedMartingale M ℱ P)
    (hM_ib : ∀ t : ℝ≥0, IsIntegrablyBounded (ℱ t) P 1 (M t)) (t : ℝ≥0) :
    setExpectation P (M t) = setExpectation P (M 0) := by
  have hnet_mΩ : (lpSelections mΩ P 1 (M t)).Nonempty := by
    obtain ⟨ψ, hψ⟩ := (hM_ib t).lpSelections_nonempty (ℱ.le t)
    exact ⟨ψ, hψ.1.mono (ℱ.le t), hψ.2⟩
  have hce_eq : lpSelections (ℱ 0) P 1 (M 0) =
      closure (condExpSelectionImage (ℱ 0) P (M t)) :=
    (lpSelections_congr_ae (hM.2.2.2 0 t (bot_le : (0 : ℝ≥0) ≤ t)).symm).trans
      (lpSelections_one_setCondExp (ℱ.le 0) hnet_mΩ)
  obtain ⟨hM0_rand, ρ₀, hρ₀_aem, hρ₀_lp, hρ₀_bd⟩ := hM_ib 0
  have hM0_ib_mΩ : IsIntegrablyBounded mΩ P 1 (M 0) :=
    ⟨⟨hM0_rand.1, fun U hU ↦ ℱ.le 0 _ (hM0_rand.2 U hU)⟩,
     ρ₀, hρ₀_aem.mono (ℱ.le 0), hρ₀_lp, hρ₀_bd⟩
  rw [setExpectation_def, setExpectation_def]
  refine Subset.antisymm ?_ ?_
  · refine isClosed_closure.closure_subset_iff.mpr ?_
    rintro _ ⟨ψ, hψ, rfl⟩
    have hce_mem : condExpL1CLM H (ℱ.le 0) P ψ ∈ lpSelections (ℱ 0) P 1 (M 0) := by
      rw [hce_eq]
      exact subset_closure ((mem_condExpSelectionImage_iff (ℱ.le 0)).mpr ⟨ψ, hψ, rfl⟩)
    obtain ⟨g0, hg0_sm, hg0_ae⟩ := hce_mem.1
    have hce_mem_mΩ : condExpL1CLM H (ℱ.le 0) P ψ ∈ lpSelections mΩ P 1 (M 0) :=
      ⟨(hg0_sm.mono (ℱ.le 0)).aestronglyMeasurable.congr hg0_ae.symm, hce_mem.2⟩
    refine subset_closure ⟨condExpL1CLM H (ℱ.le 0) P ψ, hce_mem_mΩ, ?_⟩
    have hce_ae := condExp_ae_eq_condExpL1CLM (ℱ.le 0) (L1.integrable_coeFn ψ)
    have hto : (L1.integrable_coeFn ψ).toL1 (ψ : Ω → H) = ψ := by
      ext1; exact (L1.integrable_coeFn ψ).coeFn_toL1
    rw [hto] at hce_ae
    dsimp only
    rw [← integral_congr_ae hce_ae, integral_condExp (ℱ.le 0)]
  · refine isClosed_closure.closure_subset_iff.mpr ?_
    rintro _ ⟨φ, hφ, rfl⟩
    have hφ_ce : condExpL1CLM H (ℱ.le 0) P φ ∈ lpSelections (ℱ 0) P 1 (M 0) := by
      rw [← lpSelections_congr_ae (hM.2.2.2 0 0 le_rfl),
        lpSelections_one_setCondExp_eq_image surjective_inclusionInDoubleDual_prelim
          (ℱ.le 0) hM0_ib_mΩ (Eventually.of_forall fun ω ↦ (hM.2.1 0 ω).2.2),
        mem_condExpSelectionImage_iff (ℱ.le 0)]
      exact ⟨φ, hφ, rfl⟩
    rw [hce_eq, Metric.mem_closure_iff] at hφ_ce
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨w, hw, hdist⟩ := hφ_ce ε hε
    rw [mem_condExpSelectionImage_iff (ℱ.le 0)] at hw
    rcases hw with ⟨ψ, hψ, rfl⟩
    refine ⟨∫ ω, ψ ω ∂P, ⟨ψ, hψ, rfl⟩, ?_⟩
    have hce_ae_ψ := condExp_ae_eq_condExpL1CLM (ℱ.le 0) (L1.integrable_coeFn ψ)
    have hto_ψ : (L1.integrable_coeFn ψ).toL1 (ψ : Ω → H) = ψ := by
      ext1; exact (L1.integrable_coeFn ψ).coeFn_toL1
    rw [hto_ψ] at hce_ae_ψ
    have hce_ae_φ := condExp_ae_eq_condExpL1CLM (ℱ.le 0) (L1.integrable_coeFn φ)
    have hto_φ : (L1.integrable_coeFn φ).toL1 (φ : Ω → H) = φ := by
      ext1; exact (L1.integrable_coeFn φ).coeFn_toL1
    rw [hto_φ] at hce_ae_φ
    have hint_ψ : ∫ ω, condExpL1CLM H (ℱ.le 0) P ψ ω ∂P = ∫ ω, ψ ω ∂P := by
      rw [← integral_congr_ae hce_ae_ψ, integral_condExp (ℱ.le 0)]
    have hint_φ : ∫ ω, condExpL1CLM H (ℱ.le 0) P φ ω ∂P = ∫ ω, φ ω ∂P := by
      rw [← integral_congr_ae hce_ae_φ, integral_condExp (ℱ.le 0)]
    dsimp only
    rw [← hint_ψ, ← hint_φ, dist_eq_norm,
      ← integral_sub (L1.integrable_coeFn (condExpL1CLM H (ℱ.le 0) P φ))
        (L1.integrable_coeFn (condExpL1CLM H (ℱ.le 0) P ψ))]
    calc
      ‖∫ ω, (condExpL1CLM H (ℱ.le 0) P φ ω - condExpL1CLM H (ℱ.le 0) P ψ ω) ∂P‖
        ≤ ∫ ω, ‖condExpL1CLM H (ℱ.le 0) P φ ω - condExpL1CLM H (ℱ.le 0) P ψ ω‖ ∂P :=
            norm_integral_le_integral_norm _
      _ = dist (condExpL1CLM H (ℱ.le 0) P φ) (condExpL1CLM H (ℱ.le 0) P ψ) := by
          rw [Lp.dist_eq_norm, L1.norm_eq_integral_norm]
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_add (-condExpL1CLM H (ℱ.le 0) P φ)
            (condExpL1CLM H (ℱ.le 0) P ψ),
            Lp.coeFn_neg (condExpL1CLM H (ℱ.le 0) P φ)] with ω h1 h2
          rw [h1, Pi.add_apply, h2, Pi.neg_apply, ← sub_eq_neg_add, norm_sub_rev]
      _ < ε := hdist

private lemma setExpectation_isBoundedClosedConvexNonempty [IsProbabilityMeasure P]
    {F : Ω → Set H} (hF_conv : ∀ ω, Convex ℝ (F ω))
    (hF_ib : IsIntegrablyBounded mΩ P 1 F) :
    SetValuedMap.IsBoundedClosedConvexNonempty (setExpectation P F) := by
  have hF_ib' := hF_ib
  obtain ⟨_, ρ, _, hρlp, hρbd⟩ := hF_ib'
  have hρ_int : Integrable ρ P := hρlp.integrable le_rfl
  let R : ℝ := ∫ ω, ρ ω ∂P
  have hne : (setExpectation P F).Nonempty := by
    obtain ⟨ψ, hψ⟩ := IsIntegrablyBounded.lpSelections_nonempty (le_rfl : mΩ ≤ mΩ) hF_ib
    exact ⟨∫ ω, ψ ω ∂P, subset_closure ⟨ψ, hψ, rfl⟩⟩
  have hconv : Convex ℝ (setExpectation P F) := by
    rw [setExpectation_def, lpAumannIntegral_def]
    refine Convex.closure ?_
    rintro _ ⟨ψ₁, hψ₁, rfl⟩ _ ⟨ψ₂, hψ₂, rfl⟩ a b ha hb hab
    obtain ⟨g₁, hg₁_sm, hg₁_ae⟩ := hψ₁.1
    obtain ⟨g₂, hg₂_sm, hg₂_ae⟩ := hψ₂.1
    have hsm : StronglyMeasurable[mΩ] (a • g₁ + b • g₂) :=
      (hg₁_sm.const_smul a).add (hg₂_sm.const_smul b)
    have hae_comb : ((a • ψ₁ + b • ψ₂ : Lp H 1 P) : Ω → H) =ᵐ[P] a • g₁ + b • g₂ := by
      filter_upwards [Lp.coeFn_add (a • ψ₁) (b • ψ₂), Lp.coeFn_smul a ψ₁,
        Lp.coeFn_smul b ψ₂, hg₁_ae, hg₂_ae] with ω h1 h2 h3 h4 h5
      rw [h1, Pi.add_apply, h2, h3, Pi.smul_apply, Pi.smul_apply, h4, h5]
      rfl
    refine ⟨a • ψ₁ + b • ψ₂, ⟨hsm.aestronglyMeasurable.congr hae_comb.symm, ?_⟩, ?_⟩
    · filter_upwards [Lp.coeFn_add (a • ψ₁) (b • ψ₂), Lp.coeFn_smul a ψ₁,
        Lp.coeFn_smul b ψ₂, hψ₁.2, hψ₂.2] with ω h1 h2 h3 h4 h5
      rw [h1, Pi.add_apply, h2, h3]
      exact hF_conv ω h4 h5 ha hb hab
    · dsimp only
      rw [integral_congr_ae (Lp.coeFn_add (a • ψ₁) (b • ψ₂))]
      simp only [Pi.add_apply]
      rw [integral_add (L1.integrable_coeFn _) (L1.integrable_coeFn _),
        integral_congr_ae (Lp.coeFn_smul a ψ₁), integral_congr_ae (Lp.coeFn_smul b ψ₂)]
      simp only [Pi.smul_apply]
      rw [integral_smul, integral_smul]
  have hbd_aum : Bornology.IsBounded (lpAumannIntegral P F) := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : H)]
    refine ⟨max R 0, ?_⟩
    rintro _ ⟨ψ, ⟨_, hψ⟩, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hnorm_le : ∀ᵐ ω ∂P, ‖ψ ω‖ ≤ ρ ω := by
      filter_upwards [hψ] with ω hω
      exact hρbd ω (ψ ω) hω
    calc
      ‖∫ ω, ψ ω ∂P‖ ≤ ∫ ω, ‖ψ ω‖ ∂P := norm_integral_le_integral_norm _
      _ ≤ ∫ ω, ρ ω ∂P := integral_mono_ae (L1.integrable_coeFn ψ).norm hρ_int hnorm_le
      _ ≤ max R 0 := le_max_left R 0
  exact ⟨hne, hbd_aum.closure, isClosed_closure, hconv⟩

omit [InnerProductSpace ℝ H] [CompleteSpace H] [SeparableSpace H] in
private lemma decomposableClosure_singleton_eq {𝒜 : MeasurableSpace Ω} (h𝒜 : 𝒜 ≤ mΩ)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (u₀ : Lp H p P) :
    @decomposableClosure Ω H _ 𝒜 mΩ P p _ ({u₀} : Set (Lp H p P)) = {u₀} := by
  refine Set.Subset.antisymm
    (@decomposableClosure_min Ω H _ 𝒜 mΩ P p _ ({u₀}) ({u₀})
      (Set.Subset.refl _) isClosed_singleton ?_)
    (@subset_decomposableClosure Ω H _ 𝒜 mΩ P p _ {u₀})
  intro v₁ hv₁ v₂ hv₂ A hA
  rw [mem_singleton_iff] at hv₁ hv₂
  subst hv₁ hv₂
  rw [mem_singleton_iff]
  ext1
  filter_upwards [@piecewiseLp_ae_eq Ω H _ mΩ P p A ((h𝒜 _ hA).nullMeasurableSet) v₂ v₂] with
    ω ⟨h1, h2⟩
  by_cases hωA : ω ∈ A
  · exact h1 hωA
  · exact h2 hωA

private lemma setValuedItoIntegral_singleton_ae_eq [IsProbabilityMeasure P]
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {g : ι → ℝ≥0 → Ω → H} (hg : ∀ i, HilbertBrownianIntegrable ℱ P (g i))
    (t : ℝ≥0) :
    setValuedItoIntegral hB hc {g} t =ᵐ[P] fun ω ↦ {hB.multiHilbertIto hc g t ω} := by
  let η : Ω → H := hB.multiHilbertIto hc g t
  have hη_lp : MemLp η 2 P := hB.memLp_multiHilbertIto hc hg t
  have hη_sm : StronglyMeasurable[ℱ t] η := (hB.martingale_multiHilbertIto hc hg).1 t
  have hF_rand : IsRandomSet (ℱ t) (fun ω ↦ ({η ω} : Set H)) := by
    let mH : MeasurableSpace H := borel H
    have hBH : @BorelSpace H _ mH := ⟨rfl⟩
    let _ : MeasurableSpace Ω := ℱ t
    let _ : MeasurableSpace H := mH
    refine ⟨fun _ ↦ ⟨Set.singleton_nonempty _, isClosed_singleton⟩, ?_⟩
    exact (isEffrosMeasurable_iff_exists_castaing_seq (fun _ ↦ Set.singleton_nonempty _)
      (fun _ ↦ isClosed_singleton)).mpr
      ⟨fun _ ↦ η, fun _ ↦ hη_sm.measurable, fun _ _ ↦ mem_singleton _,
       fun _ ↦ by simp [Set.range_const]⟩
  have hsel_eq : lpSelections (ℱ t) P 2 (fun ω ↦ ({η ω} : Set H)) =
      decomposableClosure (ℱ t)
        {u : Lp H 2 P | ∃ Z ∈ ({g} : Set _), (u : Ω → H) =ᵐ[P] hB.multiHilbertIto hc Z t} := by
    have hset_eq :
        {u : Lp H 2 P | ∃ Z ∈ ({g} : Set _), (u : Ω → H) =ᵐ[P] hB.multiHilbertIto hc Z t} =
          {hη_lp.toLp η} := by
      ext u
      simp only [Set.mem_ofPred_eq, mem_singleton_iff, exists_eq_left]
      constructor
      · intro hu; ext1; exact hu.trans hη_lp.coeFn_toLp.symm
      · rintro rfl; exact hη_lp.coeFn_toLp
    rw [hset_eq, decomposableClosure_singleton_eq (ℱ.le t)]
    ext u
    constructor
    · rintro ⟨_, hu_mem⟩
      rw [mem_singleton_iff]
      ext1
      filter_upwards [hu_mem, hη_lp.coeFn_toLp] with ω h1 h2
      rw [mem_singleton_iff] at h1; rw [h1, h2]
    · rintro rfl
      refine ⟨hη_sm.aestronglyMeasurable.congr hη_lp.coeFn_toLp.symm, ?_⟩
      filter_upwards [hη_lp.coeFn_toLp] with ω hω
      rw [hω]; exact mem_singleton _
  have hsel_lhs : lpSelections (ℱ t) P 2 (setValuedItoIntegral hB hc {g} t) =
      lpSelections (ℱ t) P 2 (fun ω ↦ ({η ω} : Set H)) :=
    (lpSelections_two_setValuedItoIntegral hB hc (Set.singleton_nonempty g)
      (by rintro _ rfl; exact hg) t).trans hsel_eq.symm
  exact (lpSelections_eq_iff_ae_eq (ℱ.le t) ENNReal.ofNat_ne_top
    (isRandomSet_setValuedItoIntegral hB hc (Set.singleton_nonempty g)
      (by rintro _ rfl; exact hg) t)
    hF_rand
    (hsel_lhs ▸ ⟨hη_lp.toLp η, by
      rw [hsel_eq]; exact subset_decomposableClosure _ ⟨g, rfl, hη_lp.coeFn_toLp⟩⟩)
    ⟨hη_lp.toLp η, by
      rw [hsel_eq]; exact subset_decomposableClosure _ ⟨g, rfl, hη_lp.coeFn_toLp⟩⟩).mp hsel_lhs

private lemma ae_zero_of_setIntegral_eq_zero_hilbert {𝒜 : MeasurableSpace Ω} (h𝒜 : 𝒜 ≤ mΩ)
    {f : Ω → H} (hf_sm : StronglyMeasurable[𝒜] f) (hf_int : Integrable f P)
    (hint : ∀ A : Set Ω, MeasurableSet[𝒜] A → ∫ ω in A, f ω ∂P = 0) :
    f =ᵐ[P] fun _ ↦ (0 : H) := by
  obtain ⟨w, b, hw_count⟩ := countable_hilbertBasis_prelim (E := H)
  have : Countable w := hw_count
  have hk (k : w) : (fun ω ↦ ⟪b k, f ω⟫_ℝ) =ᵐ[P] fun _ ↦ (0 : ℝ) := by
    have hsm_k : Measurable[𝒜] (fun ω ↦ ⟪b k, f ω⟫_ℝ) := by
      let _ : MeasurableSpace Ω := 𝒜
      let _ : MeasurableSpace H := borel H
      have : BorelSpace H := ⟨rfl⟩
      exact ((continuous_const.inner continuous_id).measurable.comp hf_sm.measurable)
    have hint_k : Integrable (fun ω ↦ ⟪b k, f ω⟫_ℝ) P :=
      (hf_int.inner_const (b k)).congr
        (Eventually.of_forall fun ω ↦ (real_inner_comm (f ω) (b k)).symm)
    have hpos_ae : ∀ᵐ ω ∂P, ⟪b k, f ω⟫_ℝ ≤ 0 := by
      let Apos : Set Ω := {ω | 0 < ⟪b k, f ω⟫_ℝ}
      have hApos_meas : MeasurableSet[𝒜] Apos := by
        let _ : MeasurableSpace Ω := 𝒜
        exact measurableSet_lt measurable_const hsm_k
      have hnonneg : 0 ≤ᵐ[P.restrict Apos] fun ω ↦ ⟪b k, f ω⟫_ℝ := by
        refine (ae_restrict_iff' (h𝒜 _ hApos_meas)).mpr (Eventually.of_forall fun ω hω ↦ ?_)
        exact le_of_lt hω
      have hzero_int : ∫ ω in Apos, ⟪b k, f ω⟫_ℝ ∂P = 0 := by
        rw [integral_inner hf_int.integrableOn, hint Apos hApos_meas, inner_zero_right]
      have hae_pos :=
        (setIntegral_eq_zero_iff_of_nonneg_ae hnonneg hint_k.integrableOn).mp hzero_int
      have hres := (ae_restrict_iff' (h𝒜 _ hApos_meas)).mp hae_pos
      filter_upwards [hres] with ω hω
      by_contra hnot
      push Not at hnot
      have hz := hω hnot
      dsimp only [Pi.zero_apply] at hz
      linarith
    have hneg_ae : ∀ᵐ ω ∂P, 0 ≤ ⟪b k, f ω⟫_ℝ := by
      let Aneg : Set Ω := {ω | ⟪b k, f ω⟫_ℝ < 0}
      have hAneg_meas : MeasurableSet[𝒜] Aneg := by
        let _ : MeasurableSpace Ω := 𝒜
        exact measurableSet_lt hsm_k measurable_const
      have hnonneg : 0 ≤ᵐ[P.restrict Aneg] fun ω ↦ -⟪b k, f ω⟫_ℝ := by
        refine (ae_restrict_iff' (h𝒜 _ hAneg_meas)).mpr (Eventually.of_forall fun ω hω ↦ ?_)
        have hlt : ⟪b k, f ω⟫_ℝ < 0 := hω
        dsimp only [Pi.zero_apply, Pi.neg_apply]
        linarith
      have hzero_int : ∫ ω in Aneg, (-⟪b k, f ω⟫_ℝ) ∂P = 0 := by
        rw [integral_neg, integral_inner hf_int.integrableOn, hint Aneg hAneg_meas,
          inner_zero_right, neg_zero]
      have hae_neg :=
        (setIntegral_eq_zero_iff_of_nonneg_ae hnonneg hint_k.neg.integrableOn).mp hzero_int
      have hres := (ae_restrict_iff' (h𝒜 _ hAneg_meas)).mp hae_neg
      filter_upwards [hres] with ω hω
      by_contra hnot
      push Not at hnot
      have hz := hω hnot
      dsimp only [Pi.neg_apply, Pi.zero_apply] at hz
      linarith
    filter_upwards [hpos_ae, hneg_ae] with ω h1 h2
    exact le_antisymm h1 h2
  filter_upwards [ae_all_iff.mpr hk] with ω hω
  apply b.repr.injective
  ext k
  rw [b.repr_apply_apply, map_zero]
  exact hω k

private lemma setValuedItoIntegral_eq_singleton_of_const_add_ae_eq [IsProbabilityMeasure P]
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {M : ℝ≥0 → Ω → Set H} (hM : IsSetValuedMartingale M ℱ P)
    (hM_ib : ∀ t : ℝ≥0, IsIntegrablyBounded (ℱ t) P 2 (M t))
    {G : Set (ι → ℝ≥0 → Ω → H)}
    (hG_ne : G.Nonempty) (hG_int : ∀ Z ∈ G, ∀ i, HilbertBrownianIntegrable ℱ P (Z i))
    (hrep : ∀ t : ℝ≥0,
      M t =ᵐ[P] fun ω ↦ setExpectation P (M 0) + setValuedItoIntegral hB hc G t ω) :
    ∃ g : ι → ℝ≥0 → Ω → H,
      (∀ i, HilbertBrownianIntegrable ℱ P (g i)) ∧
      ∀ t : ℝ≥0, setValuedItoIntegral hB hc G t =ᵐ[P] fun ω ↦ {hB.multiHilbertIto hc g t ω} := by
  have hM_ib1 : ∀ t : ℝ≥0, IsIntegrablyBounded (ℱ t) P 1 (M t) := fun t ↦ by
    obtain ⟨hr, ρ, hρm, hρlp, hρbd⟩ := hM_ib t
    exact ⟨hr, ρ, hρm, hρlp.mono_exponent (by norm_num), hρbd⟩
  have hM0_ib1_mΩ : IsIntegrablyBounded mΩ P 1 (M 0) := by
    obtain ⟨hr, ρ, hρm, hρlp, hρbd⟩ := hM_ib1 0
    exact ⟨⟨hr.1, fun U hU ↦ ℱ.le 0 _ (hr.2 U hU)⟩, ρ, hρm.mono (ℱ.le 0), hρlp, hρbd⟩
  let C : Set H := setExpectation P (M 0)
  have hC : SetValuedMap.IsBoundedClosedConvexNonempty C :=
    setExpectation_isBoundedClosedConvexNonempty (fun ω ↦ (hM.2.1 0 ω).2.2) hM0_ib1_mΩ
  have hG_ne' := hG_ne
  obtain ⟨Z₀, hZ₀⟩ := hG_ne'
  let η : ℝ≥0 → Ω → H := fun t ω ↦ hB.multiHilbertIto hc Z₀ t ω
  have h_integral_zero : ∀ t : ℝ≥0, ∀ ψ : Lp H 2 P,
      ψ ∈ lpSelections (ℱ t) P 2 (setValuedItoIntegral hB hc G t) →
      (∫ ω, ψ ω ∂P) = 0 := by
    intro t ψ hψ
    apply ext_inner_right ℝ
    intro v
    rw [inner_zero_left, real_inner_comm, ← integral_inner ((Lp.memLp ψ).integrable one_le_two) v]
    have hle_zero : ∀ w : H, ∫ ω, ⟪ψ ω, w⟫_ℝ ∂P ≤ 0 := by
      intro w
      obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : H)).mp hC.2.1
      have hsup_bdd : BddAbove ((fun c : H ↦ ⟪c, w⟫_ℝ) '' C) := by
        refine ⟨R * ‖w‖, ?_⟩
        rintro _ ⟨c, hcC, rfl⟩
        have hcR : ‖c‖ ≤ R := by simpa [dist_zero_right] using hR hcC
        exact (real_inner_le_norm c w).trans (mul_le_mul_of_nonneg_right hcR (norm_nonneg w))
      let S : ℝ := sSup ((fun c : H ↦ ⟪c, w⟫_ℝ) '' C)
      have hforall_c : ∀ c ∈ C, ⟪c, w⟫_ℝ + ∫ ω, ⟪ψ ω, w⟫_ℝ ∂P ≤ S := by
        intro c hcC
        have hmem_Mt : ∀ᵐ ω ∂P, c + ψ ω ∈ M t ω := by
          filter_upwards [hrep t, hψ.2] with ω hMt hψω
          rw [hMt]
          exact ⟨c, hcC, ψ ω, hψω, rfl⟩
        obtain ⟨gψ, hgψ_sm, hgψ_ae⟩ := hψ.1
        have hsm_cψ : StronglyMeasurable[ℱ t] (fun ω ↦ c + gψ ω) :=
          stronglyMeasurable_const.add hgψ_sm
        have hlp1_cψ : MemLp (fun ω ↦ c + ψ ω) 1 P :=
          (memLp_const c).add ((Lp.memLp ψ).mono_exponent (by norm_num))
        have hint_in : c + ∫ ω, ψ ω ∂P ∈ C := by
          have haum_mem : c + ∫ ω, ψ ω ∂P ∈ lpAumannIntegral P (M t) := by
            refine ⟨hlp1_cψ.toLp (fun ω ↦ c + ψ ω),
              ⟨(hsm_cψ.mono (ℱ.le t)).aestronglyMeasurable.congr
                (hlp1_cψ.coeFn_toLp.trans (by
                  filter_upwards [hgψ_ae] with ω hω; rw [hω])).symm, ?_⟩, ?_⟩
            · filter_upwards [hlp1_cψ.coeFn_toLp, hmem_Mt] with ω h1 h2
              rwa [h1]
            · dsimp only
              rw [integral_congr_ae hlp1_cψ.coeFn_toLp,
                integral_add (integrable_const c) ((Lp.memLp ψ).integrable one_le_two),
                integral_const]
              simp
          have hMt_eq_C : setExpectation P (M t) = C :=
            setExpectation_eq_of_isSetValuedMartingale hM hM_ib1 t
          rw [← hMt_eq_C, setExpectation_def]
          exact subset_closure haum_mem
        have hinner_le : ⟪c + ∫ ω, ψ ω ∂P, w⟫_ℝ ≤ S :=
          le_csSup hsup_bdd ⟨c + ∫ ω, ψ ω ∂P, hint_in, rfl⟩
        have hcomm_w : ⟪∫ ω, ψ ω ∂P, w⟫_ℝ = ∫ ω, ⟪ψ ω, w⟫_ℝ ∂P := by
          rw [real_inner_comm, ← integral_inner ((Lp.memLp ψ).integrable one_le_two) w]
          simp_rw [real_inner_comm w]
        rwa [inner_add_left, hcomm_w] at hinner_le
      have hS_le : S ≤ S - ∫ ω, ⟪ψ ω, w⟫_ℝ ∂P := by
        refine csSup_le (hC.1.image _) ?_
        rintro _ ⟨c, hcC, rfl⟩
        linarith [hforall_c c hcC]
      linarith
    have h1 : ∫ ω, ⟪v, ψ ω⟫_ℝ ∂P ≤ 0 := by simpa only [real_inner_comm] using hle_zero v
    have h2 : -(∫ ω, ⟪v, ψ ω⟫_ℝ ∂P) ≤ 0 := by
      have h2' := hle_zero (-v)
      simp only [inner_neg_right, integral_neg, real_inner_comm] at h2'
      exact h2'
    linarith
  have hsingle_I : ∀ t : ℝ≥0, setValuedItoIntegral hB hc G t =ᵐ[P] fun ω ↦ {η t ω} := by
    intro t
    have hη_lp : MemLp (η t) 2 P := hB.memLp_multiHilbertIto hc (hG_int Z₀ hZ₀) t
    have hη_sm : StronglyMeasurable[ℱ t] (η t) :=
      (hB.martingale_multiHilbertIto hc (hG_int Z₀ hZ₀)).1 t
    have hη_sel : hη_lp.toLp (η t) ∈ lpSelections (ℱ t) P 2 (setValuedItoIntegral hB hc G t) := by
      rw [lpSelections_two_setValuedItoIntegral hB hc hG_ne hG_int t]
      exact subset_decomposableClosure _ ⟨Z₀, hZ₀, hη_lp.coeFn_toLp⟩
    have h_all_sel_eq : ∀ ψ ∈ lpSelections (ℱ t) P 2 (setValuedItoIntegral hB hc G t),
        (ψ : Ω → H) =ᵐ[P] η t := by
      intro ψ hψ
      obtain ⟨gψ, hgψ_sm, hgψ_ae⟩ := hψ.1
      have hset_int_zero : ∀ A : Set Ω, MeasurableSet[ℱ t] A →
          ∫ ω in A, (gψ ω - η t ω) ∂P = 0 := by
        intro A hA
        have hAnull : NullMeasurableSet A P := (ℱ.le t _ hA).nullMeasurableSet
        have hpw_mem : piecewiseLp P 2 A ψ (hη_lp.toLp (η t)) ∈
            lpSelections (ℱ t) P 2 (setValuedItoIntegral hB hc G t) :=
          isDecomposable_lpSelections (ℱ.le t) (setValuedItoIntegral hB hc G t) hψ hη_sel hA
        have h0_pw := h_integral_zero t _ hpw_mem
        have h0_η := h_integral_zero t _ hη_sel
        have hpw_ind := piecewiseLp_coeFn_indicator hAnull ψ (hη_lp.toLp (η t))
        have hint_pw_eq : ∫ ω, piecewiseLp P 2 A ψ (hη_lp.toLp (η t)) ω ∂P =
            ∫ ω in A, ψ ω ∂P + ∫ ω in Aᶜ, η t ω ∂P := by
          rw [integral_congr_ae hpw_ind]
          simp only [Pi.add_apply]
          rw [integral_add (((Lp.memLp ψ).integrable one_le_two).indicator (ℱ.le t _ hA))
              (((Lp.memLp (hη_lp.toLp (η t))).integrable one_le_two).indicator (ℱ.le t _ hA).compl),
            integral_indicator (ℱ.le t _ hA), integral_indicator (ℱ.le t _ hA).compl]
          congr 1
          exact setIntegral_congr_ae (ℱ.le t _ hA).compl (by
            filter_upwards [hη_lp.coeFn_toLp] with ω hω _; rw [hω])
        have hint_η_split : ∫ ω, (hη_lp.toLp (η t) : Ω → H) ω ∂P =
            ∫ ω in A, η t ω ∂P + ∫ ω in Aᶜ, η t ω ∂P := by
          rw [integral_congr_ae hη_lp.coeFn_toLp,
            ← integral_add_compl (ℱ.le t _ hA) (hη_lp.integrable one_le_two)]
        have hA_g_eq : ∫ ω in A, gψ ω ∂P = ∫ ω in A, ψ ω ∂P :=
          setIntegral_congr_ae (ℱ.le t _ hA) (by
            filter_upwards [hgψ_ae] with ω hω _; exact hω.symm)
        rw [integral_sub (((Lp.memLp ψ).integrable one_le_two).congr hgψ_ae).integrableOn
          (hη_lp.integrable one_le_two).integrableOn, hA_g_eq]
        have heq_sum : ∫ ω in A, ψ ω ∂P + ∫ ω in Aᶜ, η t ω ∂P =
            ∫ ω in A, η t ω ∂P + ∫ ω in Aᶜ, η t ω ∂P := by
          rw [← hint_pw_eq, h0_pw, ← hint_η_split, h0_η]
        exact sub_eq_zero.mpr (add_right_cancel heq_sum)
      have hae_zero := ae_zero_of_setIntegral_eq_zero_hilbert (ℱ.le t)
        (hgψ_sm.sub hη_sm) (((Lp.memLp ψ).integrable one_le_two).congr hgψ_ae |>.sub
          (hη_lp.integrable one_le_two)) hset_int_zero
      filter_upwards [hgψ_ae, hae_zero] with ω h1 h2
      rw [h1]; exact sub_eq_zero.mp h2
    have hsel_eq_single :
        lpSelections (ℱ t) P 2 (setValuedItoIntegral hB hc G t) =
          lpSelections (ℱ t) P 2 (setValuedItoIntegral hB hc {Z₀} t) := by
      have hsing_sel : lpSelections (ℱ t) P 2 (setValuedItoIntegral hB hc {Z₀} t) =
          {hη_lp.toLp (η t)} := by
        rw [lpSelections_two_setValuedItoIntegral hB hc (Set.singleton_nonempty Z₀)
          (by rintro Z hZ; rw [mem_singleton_iff] at hZ; rw [hZ]; exact hG_int Z₀ hZ₀) t]
        have hset_eq :
            {u : Lp H 2 P | ∃ Z ∈ ({Z₀} : Set _), (u : Ω → H) =ᵐ[P] hB.multiHilbertIto hc Z t} =
              {hη_lp.toLp (η t)} := by
          ext u
          simp only [Set.mem_ofPred_eq, mem_singleton_iff, exists_eq_left]
          constructor
          · intro hu; ext1; exact hu.trans hη_lp.coeFn_toLp.symm
          · rintro rfl; exact hη_lp.coeFn_toLp
        rw [hset_eq, decomposableClosure_singleton_eq (ℱ.le t)]
      rw [hsing_sel]
      ext ψ
      constructor
      · intro hψ
        rw [mem_singleton_iff]
        ext1
        exact (h_all_sel_eq ψ hψ).trans hη_lp.coeFn_toLp.symm
      · rintro rfl; exact hη_sel
    have hae_sing := (lpSelections_eq_iff_ae_eq (ℱ.le t) ENNReal.ofNat_ne_top
      (isRandomSet_setValuedItoIntegral hB hc hG_ne hG_int t)
      (isRandomSet_setValuedItoIntegral hB hc (Set.singleton_nonempty Z₀)
        (by rintro Z hZ; rw [mem_singleton_iff] at hZ; rw [hZ]; exact hG_int Z₀ hZ₀) t)
      ⟨hη_lp.toLp (η t), hη_sel⟩
      ⟨hη_lp.toLp (η t), hsel_eq_single ▸ hη_sel⟩).mp hsel_eq_single
    exact hae_sing.trans (setValuedItoIntegral_singleton_ae_eq hB hc (hG_int Z₀ hZ₀) t)
  exact ⟨Z₀, hG_int Z₀ hZ₀, hsingle_I⟩

/-- **Theorem 2.4 (`\label{theo:zhang2020remarks}`, Zhang--Yano 2020) & Remark 2.2**:
for any $L^2$-integrably bounded set-valued $\mathbb{F}$-martingale $M = (M_t)_{t \ge 0}$ in a
separable real Hilbert space $H$, the following are equivalent:
* **(i)** $M_t = E[M_0] + \int_0^t G_s\,dB_s$ $P$-a.s. for all $t \ge 0$ for some nonempty
  $G \subseteq \mathcal{L}_{\mathbb{F}}^2(H)$;
* **(ii)** $M_t = C + \left\{\int_0^t g_s\,dB_s\right\}$ $P$-a.s. for all $t \ge 0$ for some
  bounded closed convex nonempty set $C \subseteq H$ and $g \in \mathcal{L}_{\mathbb{F}}^2(H)$;
* **(iii)** $M_t = \mathrm{cl}\{f_t^1, f_t^2, \dots\}$ $P$-a.s. for all $t \ge 0$ for a sequence
  of $H$-valued $L^2$-martingales $(f^n)_{n \in \mathbb{N}}$ with deterministic time-independent
  differences $f_t^i - f_t^j = c_{i,j}$. -/
theorem theorem_2_4_zhang2020remarks [IsProbabilityMeasure P]
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (hmeas : ∀ t, StronglyMeasurable (fun ω (i : ι) ↦ B i t ω))
    (hnat : ∀ T : ℝ≥0,
      ℱ T ≤ (Filtration.natural (fun u ω (i : ι) ↦ B i u ω) hmeas).nullAugment P T)
    {M : ℝ≥0 → Ω → Set H} (hM : IsSetValuedMartingale M ℱ P)
    (hM_ib : ∀ t : ℝ≥0, IsIntegrablyBounded (ℱ t) P 2 (M t)) :
    ((∃ G : Set (ι → ℝ≥0 → Ω → H),
        G.Nonempty ∧ (∀ Z ∈ G, ∀ i, HilbertBrownianIntegrable ℱ P (Z i)) ∧
        ∀ t : ℝ≥0, M t =ᵐ[P] fun ω ↦ setExpectation P (M 0) + setValuedItoIntegral hB hc G t ω) ↔
      (∃ (C : Set H) (g : ι → ℝ≥0 → Ω → H),
        SetValuedMap.IsBoundedClosedConvexNonempty C ∧
        (∀ i, HilbertBrownianIntegrable ℱ P (g i)) ∧
        ∀ t : ℝ≥0, M t =ᵐ[P] fun ω ↦ C + {hB.multiHilbertIto hc g t ω})) ∧
    ((∃ (C : Set H) (g : ι → ℝ≥0 → Ω → H),
        SetValuedMap.IsBoundedClosedConvexNonempty C ∧
        (∀ i, HilbertBrownianIntegrable ℱ P (g i)) ∧
        ∀ t : ℝ≥0, M t =ᵐ[P] fun ω ↦ C + {hB.multiHilbertIto hc g t ω}) ↔
      (∃ (f : ℕ → ℝ≥0 → Ω → H) (c : ℕ → ℕ → H),
        (∀ n, Martingale (f n) ℱ P) ∧
        (∀ n t, MemLp (f n t) 2 P) ∧
        (∀ t, ∀ᵐ ω ∂P, M t ω = closure (Set.range fun n ↦ f n t ω)) ∧
        ∀ i j t, ∀ᵐ ω ∂P, f i t ω - f j t ω = c i j)) := by
  have hM_ib1 : ∀ t : ℝ≥0, IsIntegrablyBounded (ℱ t) P 1 (M t) := fun t ↦ by
    obtain ⟨hr, ρ, hρm, hρlp, hρbd⟩ := hM_ib t
    exact ⟨hr, ρ, hρm, hρlp.mono_exponent (by norm_num), hρbd⟩
  have hM0_ib1_mΩ : IsIntegrablyBounded mΩ P 1 (M 0) := by
    obtain ⟨hr, ρ, hρm, hρlp, hρbd⟩ := hM_ib1 0
    exact ⟨⟨hr.1, fun U hU ↦ ℱ.le 0 _ (hr.2 U hU)⟩, ρ, hρm.mono (ℱ.le 0), hρlp, hρbd⟩
  have h23 :
      (∃ (C : Set H) (g : ι → ℝ≥0 → Ω → H),
        SetValuedMap.IsBoundedClosedConvexNonempty C ∧
        (∀ i, HilbertBrownianIntegrable ℱ P (g i)) ∧
        ∀ t : ℝ≥0, M t =ᵐ[P] fun ω ↦ C + {hB.multiHilbertIto hc g t ω}) ↔
      (∃ (f : ℕ → ℝ≥0 → Ω → H) (c : ℕ → ℕ → H),
        (∀ n, Martingale (f n) ℱ P) ∧
        (∀ n t, MemLp (f n t) 2 P) ∧
        (∀ t, ∀ᵐ ω ∂P, M t ω = closure (Set.range fun n ↦ f n t ω)) ∧
        ∀ i j t, ∀ᵐ ω ∂P, f i t ω - f j t ω = c i j) := by
    have h_img_cl : ∀ (c : H) (S : Set H),
        closure ((fun y ↦ y + c) '' S) = (fun y ↦ y + c) '' closure S :=
      fun c S ↦ ((Homeomorph.addRight c).image_closure S).symm
    constructor
    · rintro ⟨C, g, hC, hg, hM_eq⟩
      obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense C
      have hD_ne : D.Nonempty := by
        rcases hC.1 with ⟨c₀, hc₀⟩
        obtain ⟨d, hdD, _⟩ := Metric.mem_closure_iff.mp (hD_dense ⟨c₀, hc₀⟩) 1 zero_lt_one
        exact ⟨d, hdD⟩
      have : Countable D := hD_count.to_subtype
      have : Nonempty D := hD_ne.to_subtype
      obtain ⟨enum, henum⟩ := exists_surjective_nat D
      let d : ℕ → H := fun n ↦ (enum n).1.1
      have hd_mem : ∀ n, d n ∈ C := fun n ↦ (enum n).1.2
      have hC_cl : C = closure (Set.range d) := by
        refine Subset.antisymm (fun c hcC ↦ ?_)
          (hC.2.2.1.closure_subset_iff.mpr (range_subset_iff.mpr hd_mem))
        rw [Metric.mem_closure_iff]
        intro ε hε
        obtain ⟨y, hyD, hy_dist⟩ := Metric.mem_closure_iff.mp (hD_dense ⟨c, hcC⟩) ε hε
        obtain ⟨n, hn⟩ := henum ⟨y, hyD⟩
        have hdn : d n = y := congrArg (fun z : D ↦ z.1.1) hn
        exact ⟨d n, ⟨n, rfl⟩, hdn ▸ hy_dist⟩
      refine ⟨fun n t ω ↦ d n + hB.multiHilbertIto hc g t ω, fun i j ↦ d i - d j,
        fun n ↦ (martingale_const ℱ P (d n)).add (hB.martingale_multiHilbertIto hc hg),
        fun n t ↦ (memLp_const (d n)).add (hB.memLp_multiHilbertIto hc hg t),
        fun t ↦ ?_, fun i j t ↦ Eventually.of_forall fun ω ↦ by dsimp only; abel_nf⟩
      filter_upwards [hM_eq t] with ω hω
      rw [hω, hC_cl]
      have htr : closure (Set.range d) + ({hB.multiHilbertIto hc g t ω} : Set H) =
          (fun y ↦ y + hB.multiHilbertIto hc g t ω) '' closure (Set.range d) := by
        ext z; simp [Set.add_singleton]
      rw [htr, ← h_img_cl]
      congr 1
      ext z
      simp only [Set.mem_image, Set.mem_range]
      exact ⟨fun ⟨_, ⟨n, rfl⟩, hz⟩ ↦ ⟨n, hz⟩,
             fun ⟨n, hn⟩ ↦ ⟨d n, ⟨n, rfl⟩, hn⟩⟩
    · rintro ⟨f, c, hf_mart, hf_lp, hM_cl, hf_diff⟩
      let C : Set H := closure (Set.range fun n ↦ c n 0)
      have hall_diff0 : ∀ᵐ ω ∂P, ∀ n, f n 0 ω - f 0 0 ω = c n 0 :=
        ae_all_iff.mpr fun n ↦ hf_diff n 0 0
      obtain ⟨_, ρ₀, _, _, hρ₀_bd⟩ := hM_ib 0
      obtain ⟨ω₀, hM0_ω₀, hdiff0_ω₀⟩ := (hM_cl 0).and hall_diff0 |>.exists
      have hM0_shift : M 0 ω₀ = (fun y ↦ y + f 0 0 ω₀) '' C := by
        rw [hM0_ω₀, ← h_img_cl]
        congr 1
        ext z
        simp only [Set.mem_image, Set.mem_range]
        exact ⟨fun ⟨n, hn⟩ ↦ ⟨c n 0, ⟨n, rfl⟩, by rw [← hdiff0_ω₀ n, sub_add_cancel, hn]⟩,
               fun ⟨_, ⟨n, rfl⟩, hz⟩ ↦ ⟨n, by rw [← hz, ← hdiff0_ω₀ n, sub_add_cancel]⟩⟩
      have hC_shift : C = (fun y ↦ y + (-f 0 0 ω₀)) '' M 0 ω₀ := by
        rw [hM0_shift]
        ext z
        simp only [Set.mem_image, exists_exists_and_eq_and, add_neg_cancel_right, exists_eq_right]
      have hM0_bcc := hM.2.1 0 ω₀
      have hC_bcc : SetValuedMap.IsBoundedClosedConvexNonempty C := by
        rw [hC_shift]
        refine ⟨hM0_bcc.1.image _, ?_,
          (Homeomorph.addRight (-f 0 0 ω₀)).isClosedMap _ hM0_bcc.2.1,
          by simpa only [add_comm] using hM0_bcc.2.2.translate (-f 0 0 ω₀)⟩
        rw [Metric.isBounded_iff_subset_closedBall (0 : H)]
        refine ⟨max (ρ₀ ω₀) 0 + ‖f 0 0 ω₀‖, ?_⟩
        rintro _ ⟨y, hyM, rfl⟩
        rw [Metric.mem_closedBall, dist_zero_right]
        calc
          ‖y + (-f 0 0 ω₀)‖ ≤ ‖y‖ + ‖-f 0 0 ω₀‖ := norm_add_le _ _
          _ ≤ max (ρ₀ ω₀) 0 + ‖f 0 0 ω₀‖ := by
              rw [norm_neg]
              exact add_le_add_left ((hρ₀_bd ω₀ y hyM).trans (le_max_left _ _)) _
      obtain ⟨g, hg_bi, hg_ae⟩ :=
        hB.exists_global_multiHilbertBrownianIntegrable_martingale_ae_eq
          hc hmeas hnat (hf_mart 0) (hf_lp 0)
      let m₀ : H := ∫ ω', f 0 0 ω' ∂P
      have hC_shift_bcc : SetValuedMap.IsBoundedClosedConvexNonempty (C + ({m₀} : Set H)) := by
        rcases (Metric.isBounded_iff_subset_closedBall (0 : H)).mp hC_bcc.2.1 with ⟨R, hR⟩
        refine ⟨hC_bcc.1.add (Set.singleton_nonempty m₀),
         by
           rw [Metric.isBounded_iff_subset_closedBall (0 : H)]
           refine ⟨max R 0 + ‖m₀‖, ?_⟩
           rintro _ ⟨y, hyC, w, hw, rfl⟩
           rw [mem_singleton_iff] at hw
           subst hw
           rw [Metric.mem_closedBall, dist_zero_right]
           calc
             ‖y + m₀‖ ≤ ‖y‖ + ‖m₀‖ := norm_add_le _ _
             _ ≤ max R 0 + ‖m₀‖ := add_le_add_left
                 ((by simpa [dist_zero_right] using hR hyC : ‖y‖ ≤ R).trans
                   (le_max_left _ _)) _,
         by simpa [Set.add_singleton] using
           (Homeomorph.addRight m₀).isClosedMap C hC_bcc.2.2.1,
         hC_bcc.2.2.2.add (convex_singleton m₀)⟩
      refine ⟨C + ({m₀} : Set H), g, hC_shift_bcc, hg_bi, fun t ↦ ?_⟩
      have hall_difft : ∀ᵐ ω ∂P, ∀ n, f n t ω - f 0 t ω = c n 0 :=
        ae_all_iff.mpr fun n ↦ hf_diff n 0 t
      filter_upwards [hM_cl t, hall_difft, hg_ae t] with ω hMt hdt hft
      have hrange_eq : (Set.range fun n ↦ c n 0) =
          Set.range fun n ↦ f n t ω - f 0 t ω := by
        ext z
        simp only [Set.mem_range]
        exact ⟨fun ⟨n, hn⟩ ↦ ⟨n, by rw [hdt n, hn]⟩,
               fun ⟨n, hn⟩ ↦ ⟨n, by rw [← hdt n, hn]⟩⟩
      ext z
      simp only [hMt, C, hrange_eq, Set.mem_add]
      constructor
      · intro hz
        have hz' : z ∈ (fun y ↦ y + f 0 t ω) ''
            closure (Set.range fun n ↦ f n t ω - f 0 t ω) := by
          rw [← h_img_cl]
          convert hz using 2
          ext w
          simp only [Set.mem_image, Set.mem_range]
          exact ⟨fun ⟨_, ⟨n, rfl⟩, hw⟩ ↦ ⟨n, by rw [← hw, sub_add_cancel]⟩,
                 fun ⟨n, hn⟩ ↦ ⟨f n t ω - f 0 t ω, ⟨n, rfl⟩, by rw [sub_add_cancel, hn]⟩⟩
        rcases hz' with ⟨y, hyC, rfl⟩
        refine ⟨y + m₀, ⟨y, hyC, m₀, mem_singleton m₀, rfl⟩, hB.multiHilbertIto hc g t ω,
          mem_singleton _, ?_⟩
        rw [hft]; dsimp only [m₀]; abel_nf
      · rintro ⟨_, ⟨y, hyC, _, hw1, rfl⟩, _, hw2, rfl⟩
        rw [mem_singleton_iff] at hw1 hw2
        subst hw1 hw2
        have hz' : y + f 0 t ω ∈ (fun y ↦ y + f 0 t ω) ''
            closure (Set.range fun n ↦ f n t ω - f 0 t ω) := ⟨y, hyC, rfl⟩
        rw [← h_img_cl] at hz'
        have hcl_eq : ((fun y ↦ y + f 0 t ω) ''
            Set.range fun n ↦ f n t ω - f 0 t ω) =
            Set.range fun n ↦ f n t ω := by
          ext w
          simp only [Set.mem_image, Set.mem_range]
          exact ⟨fun ⟨_, ⟨n, rfl⟩, hw⟩ ↦ ⟨n, by rw [← hw, sub_add_cancel]⟩,
                 fun ⟨n, hn⟩ ↦ ⟨f n t ω - f 0 t ω, ⟨n, rfl⟩, by rw [sub_add_cancel, hn]⟩⟩
        rw [hcl_eq] at hz'
        convert hz' using 1
        rw [hft]; dsimp only [m₀]; abel_nf
  have h12 :
      (∃ G : Set (ι → ℝ≥0 → Ω → H),
        G.Nonempty ∧ (∀ Z ∈ G, ∀ i, HilbertBrownianIntegrable ℱ P (Z i)) ∧
        ∀ t : ℝ≥0, M t =ᵐ[P] fun ω ↦ setExpectation P (M 0) + setValuedItoIntegral hB hc G t ω) ↔
      (∃ (C : Set H) (g : ι → ℝ≥0 → Ω → H),
        SetValuedMap.IsBoundedClosedConvexNonempty C ∧
        (∀ i, HilbertBrownianIntegrable ℱ P (g i)) ∧
        ∀ t : ℝ≥0, M t =ᵐ[P] fun ω ↦ C + {hB.multiHilbertIto hc g t ω}) := by
    constructor
    · rintro ⟨G, hG_ne, hG_int, hrep⟩
      obtain ⟨g, hg_bi, hg_ae⟩ :=
        setValuedItoIntegral_eq_singleton_of_const_add_ae_eq hB hc hM hM_ib hG_ne hG_int hrep
      refine ⟨setExpectation P (M 0), g,
        setExpectation_isBoundedClosedConvexNonempty (fun ω ↦ (hM.2.1 0 ω).2.2) hM0_ib1_mΩ,
        hg_bi, fun t ↦ ?_⟩
      filter_upwards [hrep t, hg_ae t] with ω h1 h2
      rw [h1, h2]
    · rintro ⟨C, g, hC, hg_bi, hrep⟩
      have hM0_eq : M 0 =ᵐ[P] fun _ ↦ C + ({0} : Set H) := by
        filter_upwards [hrep 0, multiHilbertIto_zero_time_ae_eq hB hc hg_bi] with ω h1 h2
        rw [h1, h2]
      have hEM0 : setExpectation P (M 0) = C := by
        calc
          setExpectation P (M 0) = setExpectation P (fun _ : Ω ↦ C + ({0} : Set H)) := by
            rw [setExpectation_def, setExpectation_def, lpAumannIntegral_def,
              lpAumannIntegral_def, lpSelections_congr_ae hM0_eq]
          _ = C + {0} := setExpectation_const_add_singleton hC 0
          _ = C := by simp
      refine ⟨{g}, Set.singleton_nonempty g, by rintro _ rfl; exact hg_bi, fun t ↦ ?_⟩
      filter_upwards [hrep t, setValuedItoIntegral_singleton_ae_eq hB hc hg_bi t] with ω h1 h2
      rw [h1, hEM0, h2]
  exact ⟨h12, h23⟩

/-- **Remark 2.2**: when a $\mathbf{K}_c(H)$-valued martingale $M = (M_t)_{t \ge 0}$ admits the
representation $M_t = E[M_0] + \int_0^t G_s\,dB_s$ $P$-a.s., the integrand family $G$ degenerates
$P$-a.s. to a single-valued process $\int_0^t g_s\,dB_s$. -/
theorem remark_2_2_special_case [IsProbabilityMeasure P]
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {M : ℝ≥0 → Ω → Set H} (hM : IsSetValuedMartingale M ℱ P)
    (hM_ib : ∀ t : ℝ≥0, IsIntegrablyBounded (ℱ t) P 2 (M t))
    {G : Set (ι → ℝ≥0 → Ω → H)}
    (hG_ne : G.Nonempty) (hG_int : ∀ Z ∈ G, ∀ i, HilbertBrownianIntegrable ℱ P (Z i))
    (hrep : ∀ t : ℝ≥0,
      M t =ᵐ[P] fun ω ↦ setExpectation P (M 0) + setValuedItoIntegral hB hc G t ω) :
    ∃ g : ι → ℝ≥0 → Ω → H,
      (∀ i, HilbertBrownianIntegrable ℱ P (g i)) ∧
      ∀ t : ℝ≥0, setValuedItoIntegral hB hc G t =ᵐ[P] fun ω ↦ {hB.multiHilbertIto hc g t ω} :=
  setValuedItoIntegral_eq_singleton_of_const_add_ae_eq hB hc hM hM_ib hG_ne hG_int hrep

end MartingalesAndStochasticIntegrals

section Counterexamples

private lemma real_norm_rpow_four (r : ℝ) : ‖r‖ ^ (4 : ℝ) = r ^ 4 := by
  norm_num [Real.norm_eq_abs, Even.pow_abs (by decide : Even 4)]

private lemma l4_norm_pow_four (z : lp (fun _ : ℕ ↦ ℝ) 4) :
    ‖z‖ ^ 4 = ∑' n : ℕ, (z n) ^ 4 := by
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  have hp_pos : (0 : ℝ) < ((4 : ℝ≥0∞)).toReal := by norm_num
  have h1 := lp.norm_rpow_eq_tsum hp_pos z
  have hp4 : ((4 : ℝ≥0∞)).toReal = (4 : ℝ) := by norm_num
  rw [hp4] at h1
  rw [← real_norm_rpow_four ‖z‖, Real.norm_of_nonneg (norm_nonneg z), h1]
  exact tsum_congr fun n ↦ real_norm_rpow_four (z n)

private lemma l4_summable_pow_four (z : lp (fun _ : ℕ ↦ ℝ) 4) :
    Summable (fun n : ℕ ↦ (z n) ^ 4) := by
  have hp_pos : (0 : ℝ) < ((4 : ℝ≥0∞)).toReal := by norm_num
  have hs := (memℓp_gen_iff (p := 4) hp_pos).mp z.2
  have hp4 : ((4 : ℝ≥0∞)).toReal = (4 : ℝ) := by norm_num
  rw [hp4] at hs
  exact hs.congr fun n ↦ real_norm_rpow_four (z n)

/-- **M-type 2 / 2-smoothness inequality on $\ell^4(\mathbb{N})$**:
the separable reflexive sequence space $\mathfrak{X} = \ell^4(\mathbb{N})$ satisfies the
2-smoothness inequality $\|x + y\|_{\ell^4}^2 + \|x - y\|_{\ell^4}^2 \le
2 \|x\|_{\ell^4}^2 + 6 \|y\|_{\ell^4}^2$ for all $x, y \in \ell^4(\mathbb{N})$ (and hence is a
separable reflexive M-type 2 Banach space). -/
theorem l4_mtype2_inequality (x y : lp (fun _ : ℕ ↦ ℝ) 4) :
    ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 6 * ‖y‖ ^ 2 := by
  have hx_sum : Summable (fun n : ℕ ↦ (x n) ^ 4) := l4_summable_pow_four x
  have hy_sum : Summable (fun n : ℕ ↦ (y n) ^ 4) := l4_summable_pow_four y
  have hxy_sum : Summable (fun n : ℕ ↦ (x n) ^ 2 * (y n) ^ 2) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
      ((hx_sum.add hy_sum).div_const 2)
    nlinarith [sq_nonneg ((x n) ^ 2 - (y n) ^ 2)]
  let u : ℝ := ‖x‖ ^ 2
  let v : ℝ := ‖y‖ ^ 2
  let a : ℝ := ‖x + y‖ ^ 2
  let b : ℝ := ‖x - y‖ ^ 2
  let S : ℝ := ∑' n : ℕ, (x n) ^ 2 * (y n) ^ 2
  have hu_nn : 0 ≤ u := sq_nonneg _
  have hv_nn : 0 ≤ v := sq_nonneg _
  have ha_nn : 0 ≤ a := sq_nonneg _
  have hb_nn : 0 ≤ b := sq_nonneg _
  have hS_nn : 0 ≤ S := tsum_nonneg fun _ ↦ by positivity
  have hu2 : u ^ 2 = ‖x‖ ^ 4 := by dsimp only [u]; ring
  have hv2 : v ^ 2 = ‖y‖ ^ 4 := by dsimp only [v]; ring
  have ha2 : a ^ 2 = ‖x + y‖ ^ 4 := by dsimp only [a]; ring
  have hb2 : b ^ 2 = ‖x - y‖ ^ 4 := by dsimp only [b]; ring
  have hcs_sq : S ^ 2 ≤ u ^ 2 * v ^ 2 := by
    rw [hu2, hv2]
    have hfin : ∀ s : Finset ℕ,
        (∑ n ∈ s, (x n) ^ 2 * (y n) ^ 2) ^ 2 ≤ ‖x‖ ^ 4 * ‖y‖ ^ 4 := fun s ↦ by
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq s (fun n ↦ (x n) ^ 2) (fun n ↦ (y n) ^ 2)
      have h2 : ∑ n ∈ s, ((x n) ^ 2) ^ 2 ≤ ‖x‖ ^ 4 := by
        rw [l4_norm_pow_four x]
        calc
          ∑ n ∈ s, ((x n) ^ 2) ^ 2 = ∑ n ∈ s, (x n) ^ 4 := by
            refine Finset.sum_congr rfl fun n _ ↦ by ring
          _ ≤ ∑' n : ℕ, (x n) ^ 4 := hx_sum.sum_le_tsum s (fun _ _ ↦ by positivity)
      have h3 : ∑ n ∈ s, ((y n) ^ 2) ^ 2 ≤ ‖y‖ ^ 4 := by
        rw [l4_norm_pow_four y]
        calc
          ∑ n ∈ s, ((y n) ^ 2) ^ 2 = ∑ n ∈ s, (y n) ^ 4 := by
            refine Finset.sum_congr rfl fun n _ ↦ by ring
          _ ≤ ∑' n : ℕ, (y n) ^ 4 := hy_sum.sum_le_tsum s (fun _ _ ↦ by positivity)
      exact h1.trans (mul_le_mul h2 h3 (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity))
    exact le_of_tendsto' (hxy_sum.hasSum.pow 2) hfin
  have hcs : S ≤ u * v := by
    have huv_nn : 0 ≤ u * v := mul_nonneg hu_nn hv_nn
    nlinarith
  have hfour_id : a ^ 2 + b ^ 2 = 2 * u ^ 2 + 12 * S + 2 * v ^ 2 := by
    rw [ha2, hb2, hu2, hv2,
      l4_norm_pow_four (x + y), l4_norm_pow_four (x - y),
      l4_norm_pow_four x, l4_norm_pow_four y]
    have hterm : ∀ n : ℕ,
        ((x + y) n) ^ 4 + ((x - y) n) ^ 4 =
          2 * (x n) ^ 4 + 12 * ((x n) ^ 2 * (y n) ^ 2) + 2 * (y n) ^ 4 := fun n ↦ by
      simp only [lp.coeFn_add, lp.coeFn_sub, Pi.add_apply, Pi.sub_apply]
      ring
    rw [← (l4_summable_pow_four (x + y)).tsum_add (l4_summable_pow_four (x - y))]
    simp_rw [hterm]
    rw [((hx_sum.mul_left 2).add (hxy_sum.mul_left 12)).tsum_add (hy_sum.mul_left 2),
      (hx_sum.mul_left 2).tsum_add (hxy_sum.mul_left 12),
      tsum_mul_left, tsum_mul_left, tsum_mul_left]
  change a + b ≤ 2 * u + 6 * v
  have hsq_le : (a + b) ^ 2 ≤ (2 * u + 6 * v) ^ 2 := by
    nlinarith [sq_nonneg (a - b), sq_nonneg v]
  nlinarith

/-- **M-type 2 Bochner-integrand counterexample on $\ell^4(\mathbb{N})$**:
on dyadic intervals $I_n = [1 - 2^{-n}, 1 - 2^{-(n+1)})$ of length $2^{-(n+1)}$, the
$\ell^4(\mathbb{N})$-valued step integrand $u_n = c_n 2^{(n+1)/2} e_n$ with $c_n = (n + 1)^{-1/3}$
produces orthogonal Gaussian increments $c_n \xi_n e_n$ whose terminal $\ell^4$-energy
$\sum_{n=0}^\infty \|c_n e_n\|_{\ell^4}^4 = \sum_{n=0}^\infty (n + 1)^{-4/3} < \infty$ is finite
(so $M_1 = \sum_{n=0}^\infty c_n \xi_n e_n \in L^4(\Omega; \ell^4(\mathbb{N})) \subseteq
L^2(\Omega; \ell^4(\mathbb{N}))$), whereas the Bochner $L^2((0, 1); \ell^4(\mathbb{N}))$-energy
$\sum_{n=0}^\infty 2^{-(n+1)} \|u_n\|_{\ell^4}^2 = \sum_{n=0}^\infty (n + 1)^{-2/3} = +\infty$
diverges. Thus the Hilbert-space martingale representation theorems (Theorems 2.3, 2.4, and 3.1)
do not extend verbatim to Bochner $L^2$ integrands in general separable reflexive M-type 2 Banach
spaces. -/
theorem l4_dyadic_step_energy_diverges :
    let c : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1) ^ (-(1 / 3 : ℝ))
    let u : ℕ → lp (fun _ : ℕ ↦ ℝ) 4 := fun n ↦
      (c n * (2 : ℝ) ^ (((n : ℝ) + 1) / 2)) • lp.single (E := fun _ : ℕ ↦ ℝ) 4 n (1 : ℝ)
    Summable (fun n : ℕ ↦ ‖c n • lp.single (E := fun _ : ℕ ↦ ℝ) 4 n (1 : ℝ)‖ ^ 4) ∧
      ¬ Summable (fun n : ℕ ↦ (2 : ℝ) ^ (-((n : ℝ) + 1)) * ‖u n‖ ^ 2) := by
  intro c u
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  have he_norm : ∀ n : ℕ, ‖lp.single (E := fun _ : ℕ ↦ ℝ) 4 n (1 : ℝ)‖ = 1 := fun n ↦ by
    simp [lp.norm_single (E := fun _ : ℕ ↦ ℝ) (by norm_num : (0 : ℝ≥0∞) < 4) n (1 : ℝ)]
  have hc_nonneg : ∀ n : ℕ, 0 ≤ c n := fun n ↦ Real.rpow_nonneg (by positivity) _
  refine ⟨?_, ?_⟩
  · have hterm4 : ∀ n : ℕ,
        ‖c n • lp.single (E := fun _ : ℕ ↦ ℝ) 4 n (1 : ℝ)‖ ^ 4 =
          ((n : ℝ) + 1) ^ (-(4 / 3 : ℝ)) := fun n ↦ by
      rw [norm_smul, he_norm n, mul_one, Real.norm_of_nonneg (hc_nonneg n),
        ← Real.rpow_natCast (c n) 4]
      dsimp only [c]
      rw [← Real.rpow_mul (by positivity)]
      norm_num
    simp_rw [hterm4]
    have hshift : Summable (fun k : ℕ ↦ (k : ℝ) ^ (-(4 / 3 : ℝ))) :=
      (Real.summable_nat_rpow (p := -(4 / 3 : ℝ))).mpr (by norm_num)
    simpa [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr hshift
  · have hterm2 : ∀ n : ℕ,
        (2 : ℝ) ^ (-((n : ℝ) + 1)) * ‖u n‖ ^ 2 = ((n : ℝ) + 1) ^ (-(2 / 3 : ℝ)) := fun n ↦ by
      dsimp only [u]
      rw [norm_smul, he_norm n, mul_one,
        Real.norm_of_nonneg (mul_nonneg (hc_nonneg n) (Real.rpow_nonneg (by norm_num) _))]
      have h2pow : (2 : ℝ) ^ (-((n : ℝ) + 1)) *
          ((2 : ℝ) ^ (((n : ℝ) + 1) / 2)) ^ 2 = 1 := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (((n : ℝ) + 1) / 2)) 2,
          ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
        have hexp : -((n : ℝ) + 1) + ((n : ℝ) + 1) / 2 * (2 : ℕ) = 0 := by push_cast; ring
        rw [hexp, Real.rpow_zero]
      calc
        (2 : ℝ) ^ (-((n : ℝ) + 1)) * (c n * (2 : ℝ) ^ (((n : ℝ) + 1) / 2)) ^ 2
          = ((2 : ℝ) ^ (-((n : ℝ) + 1)) * ((2 : ℝ) ^ (((n : ℝ) + 1) / 2)) ^ 2) *
              (c n) ^ 2 := by ring
        _ = (c n) ^ 2 := by rw [h2pow, one_mul]
        _ = ((n : ℝ) + 1) ^ (-(2 / 3 : ℝ)) := by
            rw [← Real.rpow_natCast (c n) 2]
            dsimp only [c]
            rw [← Real.rpow_mul (by positivity)]
            norm_num
    simp_rw [hterm2]
    intro hsum
    have hshift : Summable (fun k : ℕ ↦ (k : ℝ) ^ (-(2 / 3 : ℝ))) :=
      (summable_nat_add_iff 1).mp (by simpa [Nat.cast_add, Nat.cast_one] using hsum)
    have hlt : -(1 : ℝ) < -(2 / 3 : ℝ) := by norm_num
    exact absurd ((Real.summable_nat_rpow (p := -(2 / 3 : ℝ))).mp hshift) (not_lt.mpr hlt.le)

/-- **Failure of Bochner $L^2$ martingale representation in the separable reflexive M-type 2
Banach space $\ell^4(\mathbb{N})$**:
for the orthogonal dyadic-interval Gaussian martingale increments
$\varphi_n(s) = (n + 1)^{-1/3} 2^{(n+1)/2} \mathbf{1}_{(1 - 2^{-n},\, 1 - 2^{-(n+1)}]}(s)$
(whose terminal $\ell^4$-energy $\sum_{n=0}^\infty (n+1)^{-4/3} < \infty$ is finite by
`l4_dyadic_step_energy_diverges`), no process $Z : \mathbb{R}_{\ge 0} \to \Omega \to
\ell^4(\mathbb{N})$ whose coordinatewise Brownian Itô integrals reproduce
$\int_0^t \varphi_n(s)\,dB_s$ can lie in $\mathcal{L}_{\mathbb{F}}^2(\ell^4(\mathbb{N}))$
(`HilbertBrownianIntegrable ℱ P Z`). -/
theorem l4_mtype2_not_bochner_integrable_of_dyadic_increments
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ (fun _ : Unit ↦ B) P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ B t ω)) :
    let : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
    let a : ℕ → ℝ≥0 := fun n ↦ Real.toNNReal (1 - (2 : ℝ) ^ (-(n : ℤ)))
    let b : ℕ → ℝ≥0 := fun n ↦ Real.toNNReal (1 - (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)))
    let c : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1) ^ (-(1 / 3 : ℝ))
    let φ : ℕ → ℝ≥0 → ℝ := fun n s ↦
      (Set.Ioc (a n) (b n)).indicator (fun _ ↦ c n * (2 : ℝ) ^ (((n : ℝ) + 1) / 2)) s
    ∀ Z : ℝ≥0 → Ω → lp (fun _ : ℕ ↦ ℝ) 4,
      (∀ (n : ℕ) (t : ℝ≥0),
        hB.multiHilbertIto (fun _ ↦ hc) (fun _ s ω ↦ Z s ω n) t =ᵐ[P]
          hB.multiHilbertIto (fun _ ↦ hc) (fun _ s _ ↦ φ n s) t) →
      ¬ HilbertBrownianIntegrable ℱ P Z := by
  intro _ a b c φ Z hcoord hZ
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  let l4CoordCLM : ℕ → lp (fun _ : ℕ ↦ ℝ) 4 →L[ℝ] ℝ := fun n ↦
    LinearMap.mkContinuous
      { toFun := fun z ↦ z n
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      1
      (fun z ↦ by
        rw [one_mul]
        have hterm : (z n) ^ 4 ≤ ‖z‖ ^ 4 := by
          rw [l4_norm_pow_four z]
          exact Summable.le_tsum (l4_summable_pow_four z) n (fun _ _ ↦ by positivity)
        have h4 : |z n| ^ 4 ≤ ‖z‖ ^ 4 := by
          rwa [Even.pow_abs (by decide : Even 4)]
        exact le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (norm_nonneg z) h4)
  have h2pow_pos : ∀ k : ℕ, (0 : ℝ) < (2 : ℝ) ^ (-(k : ℤ)) := fun _ ↦ by positivity
  have h2pow_le1 : ∀ k : ℕ, (2 : ℝ) ^ (-(k : ℤ)) ≤ 1 := fun k ↦ by
    rw [zpow_neg, zpow_natCast]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have ha_val : ∀ n : ℕ, ((a n : ℝ)) = 1 - (2 : ℝ) ^ (-(n : ℤ)) := fun n ↦
    Real.coe_toNNReal _ (sub_nonneg.mpr (h2pow_le1 n))
  have hb_val : ∀ n : ℕ, ((b n : ℝ)) = 1 - (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) := fun n ↦
    Real.coe_toNNReal _ (sub_nonneg.mpr (h2pow_le1 (n + 1)))
  have hab : ∀ n : ℕ, a n ≤ b n := fun n ↦ by
    rw [← NNReal.coe_le_coe, ha_val n, hb_val n]
    have hstep : (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) ≤ (2 : ℝ) ^ (-(n : ℤ)) := by
      rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (Nat.le_succ n))
    linarith
  have hb_le1 : ∀ n : ℕ, b n ≤ 1 := fun n ↦ by
    rw [← NNReal.coe_le_coe, hb_val n, NNReal.coe_one]
    linarith [h2pow_pos (n + 1)]
  have hlen : ∀ n : ℕ, ((b n : ℝ)) - ((a n : ℝ)) = (2 : ℝ) ^ (-((n : ℝ) + 1)) := fun n ↦ by
    have h1 : (2 : ℝ) ^ ((-(n : ℤ) : ℝ)) = (2 : ℝ) ^ (-((n : ℝ) + 1)) * (2 : ℝ) ^ (1 : ℝ) := by
      rw [← Real.rpow_add (by norm_num)]
      congr 1; push_cast; ring
    have h2 : (2 : ℝ) ^ ((-((n + 1 : ℕ) : ℤ) : ℝ)) = (2 : ℝ) ^ (-((n : ℝ) + 1)) := by
      congr 1; push_cast; ring
    calc
      ((b n : ℝ)) - ((a n : ℝ))
        = (2 : ℝ) ^ ((-(n : ℤ) : ℝ)) - (2 : ℝ) ^ ((-((n + 1 : ℕ) : ℤ) : ℝ)) := by
            rw [hb_val n, ha_val n, ← Real.rpow_intCast, ← Real.rpow_intCast]; push_cast; ring
      _ = (2 : ℝ) ^ (-((n : ℝ) + 1)) * (2 : ℝ) ^ (1 : ℝ) - (2 : ℝ) ^ (-((n : ℝ) + 1)) := by
            rw [h1, h2]
      _ = (2 : ℝ) ^ (-((n : ℝ) + 1)) := by
            rw [Real.rpow_one]; ring
  have hφ_bi : ∀ n : ℕ, BrownianIntegrable ℱ P (fun s _ ↦ φ n s) := fun n ↦ by
    refine ⟨?_, fun T ↦ ?_⟩
    · let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
      exact stronglyMeasurable_const.indicator (ℱ.measurable_fst_predictable measurableSet_Ioc)
    · rw [Function.uncurry_def]
      refine (memLp_const (|c n * (2 : ℝ) ^ (((n : ℝ) + 1) / 2)|)).mono
        (((stronglyMeasurable_const.indicator measurableSet_Ioc).comp_measurable
          measurable_fst).aestronglyMeasurable)
        (.of_forall fun p ↦ ?_)
      rw [Real.norm_eq_abs, Real.norm_of_nonneg (abs_nonneg _)]
      dsimp only [φ]
      by_cases hp : p.1 ∈ Set.Ioc (a n) (b n)
      · simp only [Set.indicator_of_mem hp, le_rfl]
      · simp only [Set.indicator_of_notMem hp, abs_zero]; positivity
  have hZ_coord_bi : ∀ n : ℕ, BrownianIntegrable ℱ P (fun s ω ↦ Z s ω n) := fun n ↦
    hZ.comp_dual (l4CoordCLM n)
  have htm : ∀ T : ℝ≥0,
      (Measure.comap NNReal.toReal (volume.restrict (Set.Ioc 0 (T : ℝ)))).prod P =
        ((Measure.comap NNReal.toReal volume).restrict (Set.Ioc 0 T)).prod P := fun T ↦ by
    congr 1
    refine Measure.ext fun s hs ↦ ?_
    have hemb : MeasurableEmbedding NNReal.toReal :=
      (MeasurableEmbedding.subtype_coe measurableSet_Ici : MeasurableEmbedding Subtype.val)
    rw [hemb.comap_apply, Measure.restrict_apply hs, hemb.comap_apply,
      Measure.restrict_apply (hemb.measurableSet_image.mpr hs)]
    congr 1
    ext x
    simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_Ioc]
    constructor
    · rintro ⟨⟨y, hys, rfl⟩, hy0, hyT⟩
      exact ⟨y, ⟨hys, hy0, hyT⟩, rfl⟩
    · rintro ⟨y, ⟨hys, hy0, hyT⟩, rfl⟩
      exact ⟨⟨y, hys, rfl⟩, hy0, hyT⟩
  have hcoord_ae : ∀ n : ℕ,
      (fun p : ℝ≥0 × Ω ↦ Z p.1 p.2 n) =ᵐ[(timeMeasure 1).prod P] fun p ↦ φ n p.1 := by
    intro n
    have h0 : (fun ω ↦ (0 : ℝ) + hB.multiHilbertIto (fun _ ↦ hc) (fun _ s ω ↦ Z s ω n) 1 ω) =ᵐ[P]
        fun ω ↦ (0 : ℝ) + hB.multiHilbertIto (fun _ ↦ hc) (fun _ s _ ↦ φ n s) 1 ω := by
      filter_upwards [hcoord n 1] with ω hω
      simp [hω]
    have hZ_hbi : HilbertBrownianIntegrable ℱ P (fun s ω ↦ Z s ω n) :=
      ⟨(hZ_coord_bi n).1, fun T ↦ by rw [timeMeasure_def, ← htm T]; exact (hZ_coord_bi n).2 T⟩
    have hφ_hbi : HilbertBrownianIntegrable ℱ P (fun s _ ↦ φ n s) :=
      ⟨(hφ_bi n).1, fun T ↦ by rw [timeMeasure_def, ← htm T]; exact (hφ_bi n).2 T⟩
    exact (hB.eq_and_ae_eq_of_const_add_multiHilbertIto_ae_eq (fun _ ↦ hc)
      (fun _ ↦ hZ_hbi) (fun _ ↦ hφ_hbi) h0).2 ()
  have hall_ae : ∀ᵐ p ∂((timeMeasure 1).prod P), ∀ n : ℕ, Z p.1 p.2 n = φ n p.1 :=
    ae_all_iff.mpr hcoord_ae
  have hdisj : Pairwise fun m n : ℕ ↦ Disjoint (Set.Ioc (a m) (b m)) (Set.Ioc (a n) (b n)) := by
    intro m n hmn
    rw [Set.disjoint_left]
    intro s hsm hsn
    rcases lt_or_gt_of_ne hmn with hlt | hgt
    · have hbm_an : b m ≤ a n := by
        rw [← NNReal.coe_le_coe, hb_val m, ha_val n]
        have hpow : (2 : ℝ) ^ (-(n : ℤ)) ≤ (2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) := by
          rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
          exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hlt))
        linarith
      exact not_le.mpr (lt_of_le_of_lt hbm_an hsn.1) hsm.2
    · have hbn_am : b n ≤ a m := by
        rw [← NNReal.coe_le_coe, hb_val n, ha_val m]
        have hpow : (2 : ℝ) ^ (-(m : ℤ)) ≤ (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) := by
          rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
          exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hgt))
        linarith
      exact not_le.mpr (lt_of_le_of_lt hbn_am hsm.1) hsn.2
  have hpointwise : ∀ᵐ p ∂((timeMeasure 1).prod P), ∀ N : ℕ,
      ∑ n ∈ Finset.range N, (φ n p.1) ^ 2 ≤ ‖Z p.1 p.2‖ ^ 2 := by
    filter_upwards [hall_ae] with p hp N
    have hsq_eq : (∑ n ∈ Finset.range N, (φ n p.1) ^ 2) ^ 2 =
        ∑ n ∈ Finset.range N, (φ n p.1) ^ 4 := by
      induction (Finset.range N) using Finset.induction_on with
      | empty => simp
      | @insert k s hk ih =>
        rw [Finset.sum_insert hk, Finset.sum_insert hk]
        by_cases hm : p.1 ∈ Set.Ioc (a k) (b k)
        · have hs0_2 : ∑ n ∈ s, (φ n p.1) ^ 2 = 0 :=
            Finset.sum_eq_zero fun n hn ↦ by
              have hnot : p.1 ∉ Set.Ioc (a n) (b n) :=
                Set.disjoint_left.mp (hdisj (ne_of_mem_of_not_mem hn hk).symm) hm
              simp [φ, hnot]
          have hs0_4 : ∑ n ∈ s, (φ n p.1) ^ 4 = 0 :=
            Finset.sum_eq_zero fun n hn ↦ by
              have hnot : p.1 ∉ Set.Ioc (a n) (b n) :=
                Set.disjoint_left.mp (hdisj (ne_of_mem_of_not_mem hn hk).symm) hm
              simp [φ, hnot]
          rw [hs0_2, hs0_4]; ring
        · have hk0 : φ k p.1 = 0 := by simp [φ, hm]
          rw [hk0]; simp [ih]
    have hfour_le : ∑ n ∈ Finset.range N, (φ n p.1) ^ 4 ≤ ‖Z p.1 p.2‖ ^ 4 := by
      rw [l4_norm_pow_four (Z p.1 p.2)]
      calc
        ∑ n ∈ Finset.range N, (φ n p.1) ^ 4
          = ∑ n ∈ Finset.range N, (Z p.1 p.2 n) ^ 4 := by
              refine Finset.sum_congr rfl fun n _ ↦ by rw [hp n]
        _ ≤ ∑' n : ℕ, (Z p.1 p.2 n) ^ 4 :=
              (l4_summable_pow_four (Z p.1 p.2)).sum_le_tsum _ (fun _ _ ↦ by positivity)
    have hsq_le : (∑ n ∈ Finset.range N, (φ n p.1) ^ 2) ^ 2 ≤ (‖Z p.1 p.2‖ ^ 2) ^ 2 := by
      rw [hsq_eq]; nlinarith [show (‖Z p.1 p.2‖ ^ 2) ^ 2 = ‖Z p.1 p.2‖ ^ 4 by ring]
    exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (sq_nonneg _) hsq_le
  have hint_Z : Integrable (fun p : ℝ≥0 × Ω ↦ ‖Z p.1 p.2‖ ^ 2) ((timeMeasure 1).prod P) :=
    ((hZ.memLp 1).norm).integrable_sq
  have hterm_int : ∀ n : ℕ,
      ∫ p : ℝ≥0 × Ω, (φ n p.1) ^ 2 ∂((timeMeasure 1).prod P) = ((n : ℝ) + 1) ^ (-(2 / 3 : ℝ)) := by
    intro n
    have hsq_ind : (fun p : ℝ≥0 × Ω ↦ (φ n p.1) ^ 2) =
        ((Set.Ioc (a n) (b n) ×ˢ (Set.univ : Set Ω)).indicator
          (fun _ ↦ (c n * (2 : ℝ) ^ (((n : ℝ) + 1) / 2)) ^ 2)) := by
      ext ⟨s, ω⟩
      dsimp only [φ]
      by_cases hs : s ∈ Set.Ioc (a n) (b n)
      · simp [hs]
      · simp [hs]
    have hmeas_set : MeasurableSet (Set.Ioc (a n) (b n) ×ˢ (Set.univ : Set Ω)) :=
      measurableSet_Ioc.prod MeasurableSet.univ
    rw [hsq_ind, integral_indicator hmeas_set, setIntegral_const, Measure.real, Measure.prod_prod,
      ENNReal.toReal_mul, measure_univ, ENNReal.toReal_one, mul_one, timeMeasure_Ioc,
      min_eq_left (hb_le1 n),
      ENNReal.toReal_ofReal (sub_nonneg.mpr (NNReal.coe_le_coe.mpr (hab n)))]
    have h2pow : ((2 : ℝ) ^ (-((n : ℝ) + 1))) *
        ((2 : ℝ) ^ (((n : ℝ) + 1) / 2)) ^ 2 = 1 := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (((n : ℝ) + 1) / 2)) 2,
        ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
      have hexp : -((n : ℝ) + 1) + ((n : ℝ) + 1) / 2 * (2 : ℕ) = 0 := by push_cast; ring
      rw [hexp, Real.rpow_zero]
    rw [hlen n, smul_eq_mul]
    calc
      (2 : ℝ) ^ (-((n : ℝ) + 1)) * (c n * (2 : ℝ) ^ (((n : ℝ) + 1) / 2)) ^ 2
        = ((2 : ℝ) ^ (-((n : ℝ) + 1)) * ((2 : ℝ) ^ (((n : ℝ) + 1) / 2)) ^ 2) *
            (c n) ^ 2 := by ring
      _ = (c n) ^ 2 := by rw [h2pow, one_mul]
      _ = ((n : ℝ) + 1) ^ (-(2 / 3 : ℝ)) := by
          rw [← Real.rpow_natCast (c n) 2]
          dsimp only [c]
          rw [← Real.rpow_mul (by positivity)]
          norm_num
  have hsum_int_aux : ∀ s : Finset ℕ,
      Integrable (fun p : ℝ≥0 × Ω ↦ ∑ n ∈ s, (φ n p.1) ^ 2) ((timeMeasure 1).prod P) ∧
        ∫ p : ℝ≥0 × Ω, ∑ n ∈ s, (φ n p.1) ^ 2 ∂((timeMeasure 1).prod P) =
          ∑ n ∈ s, ∫ p : ℝ≥0 × Ω, (φ n p.1) ^ 2 ∂((timeMeasure 1).prod P) := by
    have hφ_int : ∀ n : ℕ,
        Integrable (fun p : ℝ≥0 × Ω ↦ (φ n p.1) ^ 2) ((timeMeasure 1).prod P) := fun n ↦ by
      have hmeas_p : AEStronglyMeasurable (fun p : ℝ≥0 × Ω ↦ (φ n p.1) ^ 2)
          ((timeMeasure 1).prod P) :=
        (((stronglyMeasurable_const.indicator measurableSet_Ioc).pow 2).comp_measurable
          measurable_fst).aestronglyMeasurable
      refine (integrable_const ((c n * (2 : ℝ) ^ (((n : ℝ) + 1) / 2)) ^ 2)).mono' hmeas_p
        (.of_forall fun p ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      dsimp only [φ]
      by_cases hp : p.1 ∈ Set.Ioc (a n) (b n)
      · simp [hp]
      · simp [hp, sq_nonneg]
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert k s hk ih =>
      simp_rw [Finset.sum_insert hk]
      refine ⟨(hφ_int k).add ih.1, ?_⟩
      rw [integral_add (hφ_int k) ih.1, ih.2]
  have hsum_le : ∀ N : ℕ,
      ∑ n ∈ Finset.range N, ((n : ℝ) + 1) ^ (-(2 / 3 : ℝ)) ≤
        ∫ p : ℝ≥0 × Ω, ‖Z p.1 p.2‖ ^ 2 ∂((timeMeasure 1).prod P) := by
    intro N
    calc
      ∑ n ∈ Finset.range N, ((n : ℝ) + 1) ^ (-(2 / 3 : ℝ))
        = ∑ n ∈ Finset.range N, ∫ p : ℝ≥0 × Ω, (φ n p.1) ^ 2 ∂((timeMeasure 1).prod P) := by
            refine Finset.sum_congr rfl fun n _ ↦ (hterm_int n).symm
      _ = ∫ p : ℝ≥0 × Ω, ∑ n ∈ Finset.range N, (φ n p.1) ^ 2 ∂((timeMeasure 1).prod P) :=
            (hsum_int_aux (Finset.range N)).2.symm
      _ ≤ ∫ p : ℝ≥0 × Ω, ‖Z p.1 p.2‖ ^ 2 ∂((timeMeasure 1).prod P) :=
            integral_mono_ae (hsum_int_aux (Finset.range N)).1 hint_Z
              (hpointwise.mono fun p hp ↦ hp N)
  have hsum : Summable (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-(2 / 3 : ℝ))) :=
    summable_of_sum_range_le (fun _ ↦ by positivity) hsum_le
  have hshift : Summable (fun k : ℕ ↦ (k : ℝ) ^ (-(2 / 3 : ℝ))) :=
    (summable_nat_add_iff 1).mp (by simpa [Nat.cast_add, Nat.cast_one] using hsum)
  have hlt : -(1 : ℝ) < -(2 / 3 : ℝ) := by norm_num
  exact absurd ((Real.summable_nat_rpow (p := -(2 / 3 : ℝ))).mp hshift) (not_lt.mpr hlt.le)

/-- **Necessity of $L^2$-integrable boundedness in Theorems 2.3 and 2.4**:
if $(M_t)_{t \ge 0}$ is a single-valued process in $H$ that fails to be square-integrable at some
time $t_0 \ge 0$ ($\neg \mathrm{MemLp}(M_{t_0}, 2, P)$), then the singleton set-valued process
$F_t(\omega) = \{M_t(\omega)\}$ cannot admit a representation $F_t = \int_0^t G\,dB_s$ $P$-a.s.
for any nonempty $G \subseteq \mathcal{L}_{\mathbb{F}}^2(H)$. -/
theorem non_l2_martingale_no_ito_integral
    {Ω H ι : Type*} [Fintype ι] [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [SeparableSpace H]
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {M : ℝ≥0 → Ω → H} {t₀ : ℝ≥0} (hnot_l2 : ¬ MemLp (M t₀) 2 P) :
    ¬ ∃ G : Set (ι → ℝ≥0 → Ω → H),
      G.Nonempty ∧ (∀ Z ∈ G, ∀ i, HilbertBrownianIntegrable ℱ P (Z i)) ∧
      ∀ t : ℝ≥0, (fun ω ↦ ({M t ω} : Set H)) =ᵐ[P] setValuedItoIntegral hB hc G t := by
  rintro ⟨G, ⟨Z, hZ⟩, hG_int, hrep⟩
  have hZ_lp : MemLp (hB.multiHilbertIto hc Z t₀) 2 P :=
    hB.memLp_multiHilbertIto hc (hG_int Z hZ) t₀
  have hmem_int : hZ_lp.toLp (hB.multiHilbertIto hc Z t₀) ∈
      lpSelections (ℱ t₀) P 2 (setValuedItoIntegral hB hc G t₀) := by
    rw [lpSelections_two_setValuedItoIntegral hB hc ⟨Z, hZ⟩ hG_int t₀]
    exact subset_decomposableClosure _ ⟨Z, hZ, hZ_lp.coeFn_toLp⟩
  have hmem_F : hZ_lp.toLp (hB.multiHilbertIto hc Z t₀) ∈
      lpSelections (ℱ t₀) P 2 (fun ω ↦ ({M t₀ ω} : Set H)) :=
    (lpSelections_congr_ae (hrep t₀)).symm ▸ hmem_int
  have hae_eq : hB.multiHilbertIto hc Z t₀ =ᵐ[P] M t₀ := by
    filter_upwards [hZ_lp.coeFn_toLp, hmem_F.2] with ω h1 h2
    rw [h1] at h2
    exact Set.mem_singleton_iff.mp h2
  exact hnot_l2 (hZ_lp.ae_eq hae_eq)

end Counterexamples

end Papers.arxiv_2312_04006
