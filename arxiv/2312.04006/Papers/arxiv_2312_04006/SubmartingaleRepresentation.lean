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

public import Papers.arxiv_2312_04006.Preliminaries

import PaperLib.Probability.SetValuedMartingale.Decomposable
import PaperLib.Probability.SetValuedMartingale.MartingaleSelection

/-!
# Section 3.1: Integral Representation for Trivial Initial Set-Valued Submartingales

This module formalizes Section 3.1 of Luc T. Tuyen and Vu T. Luan,
*"A representation theorem for set-valued submartingales"* (`arXiv:2312.04006v1`):

* **Lemma 3.1**: Castaing martingale family
  $\{f_{r, t}^k : t \ge 0, r \ge 0, k \in \mathbb{N}\}$ for an $L^p$-integrably bounded
  set-valued $\mathbb{F}$-submartingale in a separable reflexive Banach space.
* **Theorem 3.1**: generalized set-valued stochastic
  integral representation $F_t = \int_0^t \mathcal{G}\,dB_\tau$ $P$-a.s. for a zero-origin
  $L^2$-integrably bounded set-valued $\mathbb{F}$-submartingale in a separable Hilbert space.
* **Remark 3.1**:
  1. Recovery of Theorem 2.3 (Kisielewicz 2014) in the singleton-degenerated martingale case.
  2. Reduction of non-zero-origin submartingales via Hukuhara differences when they exist,
     together with a counterexample showing Hukuhara differences need not exist in general.
  3. Non-sufficiency of the Castaing conditional expectation condition for $F$ to be a
     set-valued martingale.
* **Example 3.1**: non-degenerate $1$-dimensional
  interval-valued submartingale $F_t = [\min(f_t, g_t), \max(f_t, g_t)]$ satisfying all
  assumptions of Theorem 3.1 without being a set-valued martingale.
* **Example 3.2**: non-degenerate $2$-dimensional
  set-valued submartingale $F_t = \mathrm{cl}(\eta_t \mathbf{B}) = \eta_t \overline{B(0, 1)}$ in
  $\mathbb{R}^2$ satisfying all assumptions of Theorem 3.1 without being a set-valued martingale.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TopologicalSpace
open TauCeti TauCeti.Finance TauCeti.Probability
open scoped NNReal ENNReal Topology InnerProductSpace Pointwise

namespace Papers.arxiv_2312_04006

section Lemma31AndTheorem31

/-- **Lemma 3.1**:
for an $L^p$-integrably bounded ($1 \le p < \infty$) set-valued $\mathbb{F}$-submartingale
$F = (F_t)_{t \ge 0}$ taking values in $\mathbf{K}_{bc}(\mathfrak{X})$ for a separable reflexive
Banach space $\mathfrak{X}$, there exists a system of $\mathfrak{X}$-valued random variables
$\{f_{r, t}^k : t \ge 0, r \ge 0, k \in \mathbb{N}\}$ such that:
* **(i)** for each $k \in \mathbb{N}$ and $r \ge 0$, $(f_{r, t}^k)_{t \ge 0}$ is an
  $\mathfrak{X}$-valued $\mathbb{F}$-martingale;
* **(ii)** for each $k \in \mathbb{N}$ and $0 \le r \le t$,
  $f_{r, t}^k \in S_{F_t}^p(\mathcal{F}_t)$ with $f_{r, t}^k(\omega) \in F_t(\omega)$ for all
  $\omega \in \Omega$;
* **(iii)** for each $t \ge 0$ and every $\omega \in \Omega$,
  $F_t(\omega) = \mathrm{cl}_{\mathfrak{X}}\{f_{r, t}^k(\omega) : 0 \le r \le t, k \in \mathbb{N}\}$
  and $S_{F_t}^p(\mathcal{F}_t) =
  \overline{\mathrm{dec}}\{f_{r, t}^k : 0 \le r \le t, k \in \mathbb{N}\}$. -/
theorem lemma_3_1_submartingale_castaing
    {Ω E : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [SeparableSpace E]
    (hE : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    {F : ℝ≥0 → Ω → Set E} (hF : IsSetValuedSubmartingale F ℱ P)
    (hF_ib : ∀ t : ℝ≥0, IsIntegrablyBounded (ℱ t) P p (F t)) :
    ∃ (f : ℝ≥0 → ℝ≥0 → ℕ → Ω → E) (hLp : ∀ r t k, MemLp (f r t k) p P),
      (∀ r k, Martingale (fun t ↦ f r t k) ℱ P) ∧
      (∀ r t k, r ≤ t → (hLp r t k).toLp (f r t k) ∈ lpSelections (ℱ t) P p (F t)) ∧
      (∀ r t k ω, r ≤ t → f r t k ω ∈ F t ω) ∧
      (∀ t ω, F t ω = closure (Set.range fun k ↦ f t t k ω)) ∧
      (∀ t ω, F t ω = closure {x : E | ∃ (r : ℝ≥0) (_ : r ≤ t) (k : ℕ), f r t k ω = x}) ∧
      (∀ t, lpSelections (ℱ t) P p (F t) =
        decomposableClosure (ℱ t)
          {u : Lp E p P | ∃ (r : ℝ≥0) (_ : r ≤ t) (k : ℕ), (hLp r t k).toLp (f r t k) = u}) ∧
      ∀ t, lpSelections (ℱ t) P 1 (F t) =
        decomposableClosure (ℱ t)
          {u : Lp E 1 P | ∃ (r : ℝ≥0) (_ : r ≤ t) (k : ℕ),
            ((hLp r t k).mono_exponent (Fact.out : 1 ≤ p)).toLp (f r t k) = u} :=
  hF.exists_castaing_martingale_family hE hp_top hF_ib

/-- **Theorem 3.1 (`\label{theo:submart_representation}`, Set-valued submartingale representation
theorem)**: let $H$ be a separable real Hilbert space and $F = (F_t)_{t \ge 0}$ be an
$L^2$-integrably bounded set-valued $\mathbb{F}$-submartingale on a filtered probability space
whose filtration $\mathbb{F} = (\mathcal{F}_t)_{t \ge 0}$ lies inside the $P$-completed natural
filtration of an $m$-dimensional Brownian motion $B = (B_t)_{t \ge 0}$. Suppose that
$F_0 = \{0\}$ $P$-a.s. and for each $t \ge 0$, the Castaing representation
$F_t(\omega) = \mathrm{cl}\{f_t^k(\omega) : k \in \mathbb{N}\}$ satisfies
$E[f_t^k \mid \mathcal{F}_s] \in S_{F_s}^2(\mathcal{F}_s)$ for all $k \in \mathbb{N}$ and $s < t$.
Then there exists a nonempty family $\mathcal{G} \subseteq \mathcal{L}_{\mathbb{F}}^2(H)$ such
that $F_t = \int_0^t \mathcal{G}\,dB_\tau$ $P$-a.s. for all $t \ge 0$. -/
theorem theorem_3_1_submartingale_representation
    {Ω H ι : Type*} [Fintype ι] [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [SeparableSpace H]
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (hmeas : ∀ t, StronglyMeasurable (fun ω (i : ι) ↦ B i t ω))
    (hnat : ∀ T : ℝ≥0,
      ℱ T ≤ (Filtration.natural (fun u ω (i : ι) ↦ B i u ω) hmeas).nullAugment P T)
    {F : ℝ≥0 → Ω → Set H} (hF : IsSetValuedSubmartingale F ℱ P)
    (hF_ib : ∀ t : ℝ≥0, IsIntegrablyBounded (ℱ t) P 2 (F t))
    (hF0 : F 0 =ᵐ[P] fun _ ↦ {(0 : H)})
    (f : ℝ≥0 → ℕ → Ω → H)
    (hf_lp : ∀ t k, MemLp (f t k) 2 P)
    (hf_sm : ∀ t k, StronglyMeasurable[ℱ t] (f t k))
    (hf_cl : ∀ t ω, F t ω = closure (Set.range fun k ↦ f t k ω))
    (hf_ce : ∀ s t : ℝ≥0, s < t → ∀ k : ℕ,
      ∃ g ∈ lpSelections (ℱ s) P 2 (F s), P[f t k | ℱ s] =ᵐ[P] g) :
    ∃ 𝒢 : Set (ι → ℝ≥0 → Ω → H),
      𝒢.Nonempty ∧ (∀ Z ∈ 𝒢, ∀ i, HilbertBrownianIntegrable ℱ P (Z i)) ∧
      ∀ t : ℝ≥0, F t =ᵐ[P] setValuedItoIntegral hB hc 𝒢 t := by
  refine hF.exists_setValuedItoIntegral_ae_eq hB hc hmeas hnat hF_ib hF0 fun t ↦
    ⟨f t, hf_lp t, hf_sm t, hf_cl t, fun s hst k ↦ ?_⟩
  obtain ⟨g, hg_sel, hce_ae⟩ := hf_ce s t hst k
  filter_upwards [hce_ae, hg_sel.2] with ω h1 h2
  rwa [h1]

/-- **Remark 3.1 (1)**: a zero-origin set-valued $\mathbb{F}$-martingale $F = (F_t)_{t \ge 0}$
($F_0 = \{0\}$ $P$-a.s.) is a set-valued submartingale degenerating $P$-a.s. to a single-valued
martingale $F_t = \{f_t\}$, whose constant Castaing sequence $f_t^k = f_t$ satisfies all
hypotheses of Theorem 3.1, thereby recovering Theorem 2.3 (Kisielewicz 2014). -/
theorem remark_3_1_recovers_kisielewicz
    {Ω H ι : Type*} [Fintype ι] [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [SeparableSpace H]
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (hmeas : ∀ t, StronglyMeasurable (fun ω (i : ι) ↦ B i t ω))
    (hnat : ∀ T : ℝ≥0,
      ℱ T ≤ (Filtration.natural (fun u ω (i : ι) ↦ B i u ω) hmeas).nullAugment P T)
    {F : ℝ≥0 → Ω → Set H} (hF : IsSetValuedMartingale F ℱ P)
    (hF_ib : ∀ t : ℝ≥0, IsIntegrablyBounded (ℱ t) P 2 (F t))
    (hF0 : F 0 =ᵐ[P] fun _ ↦ {(0 : H)}) :
    ∃ 𝒢 : Set (ι → ℝ≥0 → Ω → H),
      𝒢.Nonempty ∧ (∀ Z ∈ 𝒢, ∀ i, HilbertBrownianIntegrable ℱ P (Z i)) ∧
      ∀ t : ℝ≥0, F t =ᵐ[P] setValuedItoIntegral hB hc 𝒢 t := by
  obtain ⟨_, f, hf_mart, hf_eq⟩ := remark_2_1_singleton_degeneracy hF hF0
  have hf_lp : ∀ t, MemLp (f t) 2 P := fun t ↦ by
    obtain ⟨_, ρ, _, hρ_lp, hρ_bd⟩ := hF_ib t
    refine hρ_lp.of_le_mul (c := 1) ((hf_mart.1 t).mono (ℱ.le t)).aestronglyMeasurable ?_
    filter_upwards [hf_eq t] with ω hω
    rw [one_mul]
    have hmem : f t ω ∈ F t ω := by rw [hω]; exact Set.mem_singleton _
    exact (hρ_bd ω (f t ω) hmem).trans (le_abs_self _)
  have hex_g : ∀ t : ℝ≥0, ∃ (g : ℕ → Ω → H) (hg_lp : ∀ k, MemLp (g k) 2 P),
      (∀ k, StronglyMeasurable[ℱ t] (g k)) ∧
      (∀ k ω, g k ω ∈ F t ω) ∧
      (∀ ω, F t ω = closure (Set.range fun k ↦ g k ω)) ∧
      lpSelections (ℱ t) P 2 (F t) =
        decomposableClosure (ℱ t) (Set.range fun k ↦ (hg_lp k).toLp (g k)) :=
    fun t ↦ exists_lp_castaing_seq (ℱ.le t) ENNReal.ofNat_ne_top (hF.1 t)
      ((hF_ib t).lpSelections_nonempty (ℱ.le t))
  choose g hg_lp hg_sm hg_mem hg_cl _ using hex_g
  obtain ⟨𝒢, h𝒢_ne, h𝒢_int, hrep⟩ :=
    theorem_3_1_submartingale_representation hB hc hmeas hnat hF.isSetValuedSubmartingale
      hF_ib hF0 g hg_lp hg_sm hg_cl
      (fun s t hst k ↦ by
        have hgk_ae : g t k =ᵐ[P] f t := by
          filter_upwards [hf_eq t] with ω hω
          have hmem : g t k ω ∈ ({f t ω} : Set H) := by rw [← hω]; exact hg_mem t k ω
          exact Set.mem_singleton_iff.mp hmem
        refine ⟨(hf_lp s).toLp (f s), ?_,
          (condExp_congr_ae hgk_ae).trans
            ((hf_mart.2 s t hst.le).trans (hf_lp s).coeFn_toLp.symm)⟩
        refine ⟨(hf_mart.1 s).aestronglyMeasurable.congr (hf_lp s).coeFn_toLp.symm, ?_⟩
        filter_upwards [(hf_lp s).coeFn_toLp, hf_eq s] with ω h1 h2
        rw [h1, h2]; exact Set.mem_singleton _)
  exact ⟨𝒢, h𝒢_ne, h𝒢_int, hrep⟩

/-- **Remark 3.1 (2) (Hukuhara difference reduction and non-existence)**:
1. If a non-zero-origin set-valued submartingale $F = (F_t)_{t \ge 0}$ admits a Hukuhara
   difference $D_t = F_t \ominus_H F_0$ (meaning $F_t = F_0 + D_t$ $P$-a.s.) that is a
   zero-origin $L^2$-integrably bounded set-valued submartingale satisfying the Castaing
   conditional expectation condition of Theorem 3.1, then
   $F_t = F_0 + \int_0^t \mathcal{G}\,dB_\tau$ $P$-a.s.
2. However, the Hukuhara difference $A \ominus_H B$ does not exist for arbitrary compact convex
   sets: for $A = [0, 1] \subseteq \mathbb{R}$ and $B = [0, 2] \subseteq \mathbb{R}$, there is no
   set $C \subseteq \mathbb{R}$ with $B + C = A$. -/
theorem remark_3_1_hukuhara_difference
    {Ω H ι : Type*} [Fintype ι] [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [SeparableSpace H]
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (hmeas : ∀ t, StronglyMeasurable (fun ω (i : ι) ↦ B i t ω))
    (hnat : ∀ T : ℝ≥0,
      ℱ T ≤ (Filtration.natural (fun u ω (i : ι) ↦ B i u ω) hmeas).nullAugment P T)
    {F D : ℝ≥0 → Ω → Set H}
    (hFD : ∀ t : ℝ≥0, F t =ᵐ[P] fun ω ↦ F 0 ω + D t ω)
    (hD : IsSetValuedSubmartingale D ℱ P)
    (hD_ib : ∀ t : ℝ≥0, IsIntegrablyBounded (ℱ t) P 2 (D t))
    (hD0 : D 0 =ᵐ[P] fun _ ↦ {(0 : H)})
    (f : ℝ≥0 → ℕ → Ω → H)
    (hf_lp : ∀ t k, MemLp (f t k) 2 P)
    (hf_sm : ∀ t k, StronglyMeasurable[ℱ t] (f t k))
    (hf_cl : ∀ t ω, D t ω = closure (Set.range fun k ↦ f t k ω))
    (hf_ce : ∀ s t : ℝ≥0, s < t → ∀ k : ℕ,
      ∃ g ∈ lpSelections (ℱ s) P 2 (D s), P[f t k | ℱ s] =ᵐ[P] g) :
    (∃ 𝒢 : Set (ι → ℝ≥0 → Ω → H),
      𝒢.Nonempty ∧ (∀ Z ∈ 𝒢, ∀ i, HilbertBrownianIntegrable ℱ P (Z i)) ∧
      ∀ t : ℝ≥0, F t =ᵐ[P] fun ω ↦ F 0 ω + setValuedItoIntegral hB hc 𝒢 t ω) ∧
    (¬ ∃ C : Set ℝ, Set.Icc (0 : ℝ) 2 + C = Set.Icc (0 : ℝ) 1) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨𝒢, h𝒢_ne, h𝒢_int, hD_rep⟩ :=
      theorem_3_1_submartingale_representation hB hc hmeas hnat hD hD_ib hD0
        f hf_lp hf_sm hf_cl hf_ce
    refine ⟨𝒢, h𝒢_ne, h𝒢_int, fun t ↦ ?_⟩
    filter_upwards [hFD t, hD_rep t] with ω h1 h2
    rw [h1, h2]
  · rintro ⟨C, hC⟩
    have h1_mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    rw [← hC] at h1_mem
    rcases h1_mem with ⟨_, _, c, hcC, _⟩
    have h0_mem : (0 : ℝ) + c ∈ Set.Icc (0 : ℝ) 2 + C :=
      ⟨0, ⟨le_rfl, by norm_num⟩, c, hcC, rfl⟩
    have h2_mem : (2 : ℝ) + c ∈ Set.Icc (0 : ℝ) 2 + C :=
      ⟨2, ⟨by norm_num, le_rfl⟩, c, hcC, rfl⟩
    rw [hC, Set.mem_Icc] at h0_mem h2_mem
    linarith [h0_mem.1, h2_mem.2]

end Lemma31AndTheorem31

section Examples31And32

private lemma closure_rat_convex_comb_eq_Icc (x y : ℝ) :
    closure {z : ℝ | ∃ q : ℚ, (0 : ℝ) ≤ q ∧ (q : ℝ) ≤ 1 ∧ z = (q : ℝ) * x + (1 - q) * y} =
      Set.Icc (min x y) (max x y) := by
  have hsub : {z : ℝ | ∃ q : ℚ, (0 : ℝ) ≤ q ∧ (q : ℝ) ≤ 1 ∧ z = (q : ℝ) * x + (1 - q) * y} ⊆
      Set.Icc (min x y) (max x y) := by
    rintro z ⟨q, hq0, hq1, rfl⟩
    have h1q : 0 ≤ (1 - (q : ℝ)) := by linarith
    constructor
    · calc
        min x y = (q : ℝ) * min x y + (1 - q) * min x y := by ring
        _ ≤ (q : ℝ) * x + (1 - q) * y :=
            add_le_add (mul_le_mul_of_nonneg_left (min_le_left x y) hq0)
              (mul_le_mul_of_nonneg_left (min_le_right x y) h1q)
    · calc
        (q : ℝ) * x + (1 - q) * y ≤ (q : ℝ) * max x y + (1 - q) * max x y :=
            add_le_add (mul_le_mul_of_nonneg_left (le_max_left x y) hq0)
              (mul_le_mul_of_nonneg_left (le_max_right x y) h1q)
        _ = max x y := by ring
  refine Subset.antisymm (isClosed_Icc.closure_subset_iff.mpr hsub) ?_
  intro z hz
  rw [Metric.mem_closure_iff]
  intro ε hε
  by_cases hxy : x = y
  · subst hxy
    simp only [min_self, max_self, Set.mem_Icc] at hz
    have hzx : z = x := le_antisymm hz.2 hz.1
    refine ⟨x, ⟨0, by norm_num, by norm_num, by ring⟩, ?_⟩
    rw [hzx, dist_self]; exact hε
  · have hdiff_pos : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hxy)
    have h_exists_t : ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ z = t * x + (1 - t) * y := by
      rcases le_total x y with hle | hge
      · rw [min_eq_left hle, max_eq_right hle] at hz
        have hyx : 0 < y - x := sub_pos.mpr (lt_of_le_of_ne hle hxy)
        refine ⟨(y - z) / (y - x), div_nonneg (by linarith [hz.2]) (le_of_lt hyx),
          (div_le_one hyx).mpr (by linarith [hz.1]), ?_⟩
        field_simp [ne_of_gt hyx]; ring
      · rw [min_eq_right hge, max_eq_left hge] at hz
        have hxy' : 0 < x - y := sub_pos.mpr (lt_of_le_of_ne hge (Ne.symm hxy))
        refine ⟨(z - y) / (x - y), div_nonneg (by linarith [hz.1]) (le_of_lt hxy'),
          (div_le_one hxy').mpr (by linarith [hz.2]), ?_⟩
        field_simp [ne_of_gt hxy']; ring
    rcases h_exists_t with ⟨t, ht0, ht1, rfl⟩
    let δ : ℝ := min 1 (ε / (2 * |x - y|))
    have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hε (by positivity))
    have h_rat : ∃ q : ℚ, (0 : ℝ) ≤ q ∧ (q : ℝ) ≤ 1 ∧ |t - q| < δ := by
      by_cases ht_top : t = 1
      · subst ht_top
        exact ⟨1, by norm_num, by norm_num, by simpa using hδ_pos⟩
      · have ht_lt1 : t < 1 := lt_of_le_of_ne ht1 ht_top
        obtain ⟨q, hq_lo, hq_hi⟩ :=
          exists_rat_btwn (show t < min 1 (t + δ) from lt_min ht_lt1 (by linarith))
        have hq_le1 : (q : ℝ) ≤ 1 := le_of_lt (lt_of_lt_of_le hq_hi (min_le_left _ _))
        have hq_lt_d : (q : ℝ) < t + δ := lt_of_lt_of_le hq_hi (min_le_right _ _)
        refine ⟨q, ht0.trans (le_of_lt hq_lo), hq_le1, ?_⟩
        rw [abs_lt]; constructor <;> linarith
    rcases h_rat with ⟨q, hq0, hq1, hq_dist⟩
    refine ⟨(q : ℝ) * x + (1 - q) * y, ⟨q, hq0, hq1, rfl⟩, ?_⟩
    rw [Real.dist_eq]
    have hident :
        t * x + (1 - t) * y - ((q : ℝ) * x + (1 - q) * y) = (t - q) * (x - y) := by ring
    rw [hident, abs_mul]
    calc
      |t - q| * |x - y| ≤ δ * |x - y| :=
          mul_le_mul_of_nonneg_right (le_of_lt hq_dist) (abs_nonneg _)
      _ ≤ (ε / (2 * |x - y|)) * |x - y| :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _)
      _ = ε / 2 := by field_simp [ne_of_gt hdiff_pos]
      _ < ε := half_lt_self hε

private lemma countable_rat_unit_interval :
    ∃ lam : ℕ → ℚ,
      (∀ k, (0 : ℝ) ≤ lam k ∧ (lam k : ℝ) ≤ 1) ∧
      ∀ q : ℚ, (0 : ℝ) ≤ q → (q : ℝ) ≤ 1 → ∃ k, lam k = q := by
  let S : Set ℚ := {q : ℚ | (0 : ℝ) ≤ q ∧ (q : ℝ) ≤ 1}
  have hS_ne : S.Nonempty := ⟨0, by norm_num, by norm_num⟩
  have : Nonempty S := hS_ne.to_subtype
  obtain ⟨enum, henum⟩ := exists_surjective_nat S
  refine ⟨fun k ↦ (enum k).1, fun k ↦ (enum k).2, fun q hq0 hq1 ↦ ?_⟩
  obtain ⟨k, hk⟩ := henum ⟨q, hq0, hq1⟩
  exact ⟨k, congrArg Subtype.val hk⟩

private lemma isRandomSet_Icc_of_measurable
    {Ω : Type*} {𝒜 : MeasurableSpace Ω} {a b : Ω → ℝ}
    (ha : Measurable[𝒜] a) (hb : Measurable[𝒜] b) (hab : ∀ ω, a ω ≤ b ω) :
    IsRandomSet 𝒜 (fun ω ↦ Set.Icc (a ω) (b ω)) := by
  refine ⟨fun ω ↦ ⟨Set.nonempty_Icc.mpr (hab ω), isClosed_Icc⟩, ?_⟩
  let q2 : ℕ → ℚ := fun n ↦ (Encodable.decode (α := ℚ) n).getD 0
  have hq2_surj : Function.Surjective q2 := fun q ↦
    ⟨Encodable.encode q, by simp [q2, Encodable.encodek]⟩
  let f : ℕ → Ω → ℝ := fun n ω ↦ max (a ω) (min (b ω) (q2 n))
  refine (isEffrosMeasurable_iff_exists_castaing_seq
    (fun ω ↦ Set.nonempty_Icc.mpr (hab ω)) (fun _ ↦ isClosed_Icc)).mpr
    ⟨f, fun n ↦ ha.max (hb.min measurable_const), fun n ω ↦ ?_, fun ω ↦ ?_⟩
  · simp only [f, Set.mem_Icc, le_max_iff, max_le_iff, min_le_iff]
    exact ⟨Or.inl le_rfl, hab ω, Or.inl le_rfl⟩
  · refine Set.Subset.antisymm ?_ (isClosed_Icc.closure_subset_iff.mpr ?_)
    · intro z hz
      rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨q, hq_lo, hq_hi⟩ := exists_rat_btwn (show z - ε / 2 < z + ε / 2 by linarith)
      obtain ⟨n, rfl⟩ := hq2_surj q
      refine ⟨f n ω, ⟨n, rfl⟩, ?_⟩
      rw [Real.dist_eq]
      have hfn_lo : z - ε / 2 ≤ f n ω := by
        simp only [f, le_max_iff, le_min_iff]
        exact Or.inr ⟨by linarith [hz.2], le_of_lt hq_lo⟩
      have hfn_hi : f n ω ≤ z + ε / 2 := by
        simp only [f, max_le_iff, min_le_iff]
        exact ⟨by linarith [hz.1], Or.inr (le_of_lt hq_hi)⟩
      rw [abs_lt]; constructor <;> linarith
    · rintro _ ⟨n, rfl⟩
      simp only [f, Set.mem_Icc, le_max_iff, max_le_iff, min_le_iff]
      exact ⟨Or.inl le_rfl, hab ω, Or.inl le_rfl⟩

private lemma hilbertBrownianIntegrable_smul_const_vec
    {Ω E : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℝ≥0 → Ω → ℝ} (hu : HilbertBrownianIntegrable ℱ P u) (c : E) :
    HilbertBrownianIntegrable ℱ P (fun t ω ↦ u t ω • c) := by
  let L : ℝ →L[ℝ] E := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) c
  refine ⟨?_, fun T ↦ ?_⟩
  · let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact L.continuous.comp_stronglyMeasurable hu.isStronglyPredictable
  · exact (hu.memLp T).continuousLinearMap_comp L

private lemma multiHilbertIto_smul_const_vec_ae_eq
    {Ω E : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ (fun _ : Unit ↦ B) P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ B t ω))
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [SeparableSpace E]
    {u : ℝ≥0 → Ω → ℝ} (hu : HilbertBrownianIntegrable ℱ P u) (c : E) (t : ℝ≥0) :
    hB.multiHilbertIto (fun _ ↦ hc) (fun _ s ω ↦ u s ω • c) t =ᵐ[P]
      fun ω ↦ hB.multiHilbertIto (fun _ ↦ hc) (fun _ ↦ u) t ω • c := by
  let Z : Unit → ℝ≥0 → Ω → E := fun _ s ω ↦ u s ω • c
  have hZ : ∀ i, HilbertBrownianIntegrable ℱ P (Z i) :=
    fun _ ↦ hilbertBrownianIntegrable_smul_const_vec hu c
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
  have : Countable w := hinj.countable
  have hcoord (k : w) :
      (fun ω ↦ ⟪b k, hB.multiHilbertIto (fun _ ↦ hc) Z t ω⟫_ℝ) =ᵐ[P]
        fun ω ↦ ⟪b k, hB.multiHilbertIto (fun _ ↦ hc) (fun _ ↦ u) t ω • c⟫_ℝ := by
    have h1 := hB.inner_multiHilbertIto_ae_eq (fun _ ↦ hc) hZ (b k) t
    have h2 := hB.inner_multiHilbertIto_ae_eq (fun _ ↦ hc) (fun _ ↦ hu) (1 : ℝ) t
    have hlin : (fun ω ↦ indepMultiIto hB (fun _ s ω' ↦ ⟪u s ω' • c, b k⟫_ℝ) t ω) =ᵐ[P]
        fun ω ↦ ⟪c, b k⟫_ℝ * indepMultiIto hB (fun _ s ω' ↦ ⟪u s ω', (1 : ℝ)⟫_ℝ) t ω := by
      have hsc := hB.indepMultiIto_const_mul_indist (fun _ ↦ hc) (fun _ ↦ hu.coord 1) ⟪c, b k⟫_ℝ
      have hfun_eq : (fun (_ : Unit) s ω' ↦ ⟪u s ω' • c, b k⟫_ℝ) =
          (fun (_ : Unit) s ω' ↦ ⟪c, b k⟫_ℝ * ⟪u s ω', (1 : ℝ)⟫_ℝ) := by
        ext _ s ω'
        simp only [real_inner_smul_left, RCLike.inner_apply, conj_trivial, mul_comm]
        ring
      rw [hfun_eq]
      filter_upwards [hsc] with ω hω
      exact hω t
    filter_upwards [h1, h2, hlin] with ω ha hb hc'
    rw [real_inner_comm (hB.multiHilbertIto (fun _ ↦ hc) Z t ω) (b k), ha, hc']
    have hb' : hB.multiHilbertIto (fun _ ↦ hc) (fun _ ↦ u) t ω =
        indepMultiIto hB (fun _ s ω' ↦ ⟪u s ω', (1 : ℝ)⟫_ℝ) t ω := by
      simpa [RCLike.inner_apply] using hb
    rw [real_inner_smul_right, hb', real_inner_comm (b k) c, mul_comm]
  filter_upwards [ae_all_iff.mpr hcoord] with ω hω
  apply b.repr.injective
  ext k
  rw [b.repr_apply_apply, b.repr_apply_apply]
  exact hω k

/-- **Example 3.1 & Remark 3.1 (3)**:
given $u, v \in \mathcal{L}_{\mathbb{F}}^2(\mathbb{R})$ with $f_t = \int_0^t u_s\,dB_s$ and
$g_t = \int_0^t v_s\,dB_s$, define for $t \ge 0$
$$F_t(\omega) = \mathrm{cl}\bigl\{\lambda f_t(\omega) + (1 - \lambda) g_t(\omega) :
  \lambda \in [0, 1] \cap \mathbb{Q}\bigr\} =
  [\min(f_t(\omega), g_t(\omega)), \max(f_t(\omega), g_t(\omega))].$$
Then:
1. $(F_t)_{t \ge 0}$ is an $L^2$-integrably bounded set-valued $\mathbb{F}$-submartingale with
   $F_0 = \{0\}$ $P$-a.s., satisfying all conditions of Theorem 3.1, and
   $F_t = \int_0^t G\,dB_s$ $P$-a.s. where $G = \{\lambda u + (1 - \lambda) v :
   \lambda \in [0, 1] \cap \mathbb{Q}\}$;
2. Taking $u \equiv 1$ and $v \equiv 0$ (so $f_t = B_t$ and $g_t = 0$), for every $t > 0$,
   $F_t = [\min(B_t, 0), \max(B_t, 0)]$ is non-degenerate (not $P$-a.s. a singleton) and
   $(F_t)_{t \ge 0}$ is not a set-valued martingale, proving Remark 3.1 (3). -/
theorem example_3_1_interval_submartingale
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ (fun _ : Unit ↦ B) P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ B t ω))
    {u v : ℝ≥0 → Ω → ℝ}
    (hu : HilbertBrownianIntegrable ℱ P u) (hv : HilbertBrownianIntegrable ℱ P v) :
    let f : ℝ≥0 → Ω → ℝ := fun t ω ↦ hB.multiHilbertIto (fun _ ↦ hc) (fun _ ↦ u) t ω
    let g : ℝ≥0 → Ω → ℝ := fun t ω ↦ hB.multiHilbertIto (fun _ ↦ hc) (fun _ ↦ v) t ω
    let F : ℝ≥0 → Ω → Set ℝ := fun t ω ↦
      closure {z : ℝ | ∃ q : ℚ, (0 : ℝ) ≤ q ∧ (q : ℝ) ≤ 1 ∧ z = (q : ℝ) * f t ω + (1 - q) * g t ω}
    (∀ t ω, F t ω = Set.Icc (min (f t ω) (g t ω)) (max (f t ω) (g t ω))) ∧
    (F 0 =ᵐ[P] fun _ ↦ {(0 : ℝ)}) ∧
    IsSetValuedSubmartingale F ℱ P ∧
    (∀ t : ℝ≥0, IsIntegrablyBounded (ℱ t) P 2 (F t)) ∧
    (∃ G : Set (Unit → ℝ≥0 → Ω → ℝ),
      G.Nonempty ∧ (∀ Z ∈ G, ∀ i, HilbertBrownianIntegrable ℱ P (Z i)) ∧
      ∀ t : ℝ≥0, F t =ᵐ[P] setValuedItoIntegral hB (fun _ ↦ hc) G t) := by
  intro f g F
  have hF_Icc : ∀ t ω, F t ω = Set.Icc (min (f t ω) (g t ω)) (max (f t ω) (g t ω)) :=
    fun t ω ↦ closure_rat_convex_comb_eq_Icc (f t ω) (g t ω)
  have hf_mart : Martingale f ℱ P := hB.martingale_multiHilbertIto (fun _ ↦ hc) (fun _ ↦ hu)
  have hg_mart : Martingale g ℱ P := hB.martingale_multiHilbertIto (fun _ ↦ hc) (fun _ ↦ hv)
  have hf_lp : ∀ t, MemLp (f t) 2 P := hB.memLp_multiHilbertIto (fun _ ↦ hc) (fun _ ↦ hu)
  have hg_lp : ∀ t, MemLp (g t) 2 P := hB.memLp_multiHilbertIto (fun _ ↦ hc) (fun _ ↦ hv)
  have hF_rand : ∀ t, IsRandomSet (ℱ t) (F t) := fun t ↦ by
    have heq : F t = fun ω ↦ Set.Icc (min (f t ω) (g t ω)) (max (f t ω) (g t ω)) :=
      funext (hF_Icc t)
    rw [heq]
    exact isRandomSet_Icc_of_measurable ((hf_mart.1 t).measurable.min (hg_mart.1 t).measurable)
      ((hf_mart.1 t).measurable.max (hg_mart.1 t).measurable) (fun _ ↦ min_le_max)
  have hF_ib : ∀ t : ℝ≥0, IsIntegrablyBounded (ℱ t) P 2 (F t) := fun t ↦ by
    refine ⟨hF_rand t, fun ω ↦ ‖f t ω‖ + ‖g t ω‖,
      ((hf_mart.1 t).norm.add (hg_mart.1 t).norm).aestronglyMeasurable,
      (hf_lp t).norm.add (hg_lp t).norm, fun ω x hx ↦ ?_⟩
    rw [hF_Icc t ω, Set.mem_Icc] at hx
    rw [Real.norm_eq_abs, abs_le]
    have h1 : -(‖f t ω‖ + ‖g t ω‖) ≤ min (f t ω) (g t ω) := by
      rw [le_min_iff, Real.norm_eq_abs, Real.norm_eq_abs]
      exact ⟨by linarith [neg_abs_le (f t ω), abs_nonneg (g t ω)],
             by linarith [neg_abs_le (g t ω), abs_nonneg (f t ω)]⟩
    have h2 : max (f t ω) (g t ω) ≤ ‖f t ω‖ + ‖g t ω‖ := by
      rw [max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs]
      exact ⟨by linarith [le_abs_self (f t ω), abs_nonneg (g t ω)],
             by linarith [le_abs_self (g t ω), abs_nonneg (f t ω)]⟩
    exact ⟨h1.trans hx.1, hx.2.trans h2⟩
  obtain ⟨lam, hlam_bd, hlam_surj⟩ := countable_rat_unit_interval
  let Zlam : ℕ → Unit → ℝ≥0 → Ω → ℝ := fun k _ s ω ↦
    (lam k : ℝ) * u s ω + (1 - (lam k : ℝ)) * v s ω
  have hZlam_int : ∀ k, HilbertBrownianIntegrable ℱ P (Zlam k ()) := fun k ↦
    (hu.const_smul (lam k : ℝ)).add (hv.const_smul (1 - (lam k : ℝ)))
  let h : ℕ → ℝ≥0 → Ω → ℝ := fun k t ω ↦
    hB.multiHilbertIto (fun _ ↦ hc) (Zlam k) t ω
  have hh_ae_comb : ∀ k t,
      h k t =ᵐ[P] fun ω ↦ (lam k : ℝ) * f t ω + (1 - (lam k : ℝ)) * g t ω := by
    intro k t
    have hadd := (hB.multiHilbertIto_add_indist (fun _ ↦ hc)
      (fun _ ↦ hu.const_smul (lam k : ℝ))
      (fun _ ↦ hv.const_smul (1 - (lam k : ℝ)))).ae_eq_eval t
    have hsm1 := multiHilbertIto_smul_const_vec_ae_eq hB hc hu (lam k : ℝ) t
    have hsm2 := multiHilbertIto_smul_const_vec_ae_eq hB hc hv (1 - (lam k : ℝ)) t
    have hZ_eq : Zlam k =
        (fun _ s ω' ↦ (lam k : ℝ) • u s ω') + (fun _ s ω' ↦ (1 - (lam k : ℝ)) • v s ω') := by
      ext _ s ω'; rfl
    have hZ1_eq : (fun (_ : Unit) s ω' ↦ u s ω' • (lam k : ℝ)) =
        (fun _ s ω' ↦ (lam k : ℝ) • u s ω') := by
      ext _ s ω'; exact mul_comm _ _
    have hZ2_eq : (fun (_ : Unit) s ω' ↦ v s ω' • (1 - (lam k : ℝ))) =
        (fun _ s ω' ↦ (1 - (lam k : ℝ)) • v s ω') := by
      ext _ s ω'; exact mul_comm _ _
    rw [hZ1_eq] at hsm1
    rw [hZ2_eq] at hsm2
    filter_upwards [hadd, hsm1, hsm2] with ω ha hs1 hs2
    have h1 : hB.multiHilbertIto (fun _ ↦ hc) (fun _ s ω' ↦ (lam k : ℝ) • u s ω') t ω =
        f t ω * (lam k : ℝ) := hs1
    have h2 : hB.multiHilbertIto (fun _ ↦ hc) (fun _ s ω' ↦ (1 - (lam k : ℝ)) • v s ω') t ω =
        g t ω * (1 - (lam k : ℝ)) := hs2
    dsimp only [h]
    change hB.multiHilbertIto (fun _ ↦ hc) (Zlam k) t ω = _
    rw [hZ_eq, ha, Pi.add_apply]
    change hB.multiHilbertIto (fun _ ↦ hc) (fun _ s ω' ↦ (lam k : ℝ) • u s ω') t ω +
        hB.multiHilbertIto (fun _ ↦ hc) (fun _ s ω' ↦ (1 - (lam k : ℝ)) • v s ω') t ω = _
    rw [h1, h2]
    ring
  let G : Set (Unit → ℝ≥0 → Ω → ℝ) := Set.range Zlam
  have hG_ne : G.Nonempty := ⟨Zlam 0, ⟨0, rfl⟩⟩
  have hG_int : ∀ Z ∈ G, ∀ i, HilbertBrownianIntegrable ℱ P (Z i) := by
    rintro _ ⟨k, rfl⟩ _; exact hZlam_int k
  have hF_eq_int : ∀ t : ℝ≥0, F t =ᵐ[P] setValuedItoIntegral hB (fun _ ↦ hc) G t := by
    intro t
    have hcast_cl : ∀ᵐ ω ∂P, F t ω =
        closure (Set.range fun k ↦ (lam k : ℝ) * f t ω + (1 - (lam k : ℝ)) * g t ω) := by
      refine Eventually.of_forall fun ω ↦ ?_
      dsimp only [F]
      congr 1
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_range]
      constructor
      · rintro ⟨q, hq0, hq1, rfl⟩
        obtain ⟨k, rfl⟩ := hlam_surj q hq0 hq1
        exact ⟨k, rfl⟩
      · rintro ⟨k, rfl⟩
        exact ⟨lam k, (hlam_bd k).1, (hlam_bd k).2, rfl⟩
    let φ : ℕ → ℝ≥0 → Ω → ℝ := fun k t ω ↦ (lam k : ℝ) * f t ω + (1 - (lam k : ℝ)) * g t ω
    have hφ_lp : ∀ k, MemLp (φ k t) 2 P := fun k ↦
      ((hf_lp t).const_mul (lam k : ℝ)).add ((hg_lp t).const_mul (1 - (lam k : ℝ)))
    have hφ_sm : ∀ k, StronglyMeasurable[ℱ t] (φ k t) := fun k ↦
      ((hf_mart.1 t).const_mul (lam k : ℝ)).add ((hg_mart.1 t).const_mul (1 - (lam k : ℝ)))
    have hsel_F : lpSelections (ℱ t) P 2 (F t) =
        decomposableClosure (ℱ t) (Set.range fun k ↦ (hφ_lp k).toLp (φ k t)) :=
      lpSelections_eq_decomposableClosure_of_castaing (ℱ.le t) ENNReal.ofNat_ne_top
        (Eventually.of_forall fun ω ↦ (hF_rand t).1 ω |>.2) hφ_lp hφ_sm hcast_cl
    have hh_lp : ∀ k, MemLp (h k t) 2 P := fun k ↦
      hB.memLp_multiHilbertIto (fun _ ↦ hc) (fun _ ↦ hZlam_int k) t
    have hrange_eq : (Set.range fun k ↦ (hφ_lp k).toLp (φ k t)) =
        (Set.range fun k ↦ (hh_lp k).toLp (h k t)) := by
      ext u
      simp only [Set.mem_range]
      constructor
      · rintro ⟨k, rfl⟩
        refine ⟨k, ?_⟩
        ext1
        exact (hh_lp k).coeFn_toLp.trans ((hh_ae_comb k t).trans (hφ_lp k).coeFn_toLp.symm)
      · rintro ⟨k, rfl⟩
        refine ⟨k, ?_⟩
        ext1
        exact (hφ_lp k).coeFn_toLp.trans ((hh_ae_comb k t).symm.trans (hh_lp k).coeFn_toLp.symm)
    have hsel_I : lpSelections (ℱ t) P 2 (setValuedItoIntegral hB (fun _ ↦ hc) G t) =
        decomposableClosure (ℱ t) (Set.range fun k ↦ (hh_lp k).toLp (h k t)) := by
      rw [lpSelections_two_setValuedItoIntegral hB (fun _ ↦ hc) hG_ne hG_int t]
      refine Set.Subset.antisymm ?_ ?_
      · refine decomposableClosure_min ?_
          (isClosed_decomposableClosure (𝒜 := ℱ t) (P := P)
            (p := 2) (M := Set.range fun k ↦ (hh_lp k).toLp (h k t)))
          (isDecomposable_decomposableClosure (ℱ.le t) _)
        rintro u ⟨Z, ⟨k, rfl⟩, hu⟩
        have heq : u = (hh_lp k).toLp (h k t) := by
          ext1; exact hu.trans (hh_lp k).coeFn_toLp.symm
        rw [heq]
        exact subset_decomposableClosure _ ⟨k, rfl⟩
      · refine decomposableClosure_min ?_
          (isClosed_decomposableClosure (𝒜 := ℱ t) (P := P)
            (p := 2) (M := {u : Lp ℝ 2 P | ∃ Z ∈ G, (u : Ω → ℝ) =ᵐ[P]
              hB.multiHilbertIto (fun _ ↦ hc) Z t}))
          (isDecomposable_decomposableClosure (ℱ.le t) _)
        rintro _ ⟨k, rfl⟩
        exact subset_decomposableClosure _ ⟨Zlam k, ⟨k, rfl⟩, (hh_lp k).coeFn_toLp⟩
    have hsel_eq : lpSelections (ℱ t) P 2 (F t) =
        lpSelections (ℱ t) P 2 (setValuedItoIntegral hB (fun _ ↦ hc) G t) := by
      rw [hsel_F, hrange_eq, hsel_I]
    exact (lpSelections_eq_iff_ae_eq (ℱ.le t) ENNReal.ofNat_ne_top (hF_rand t)
      (isRandomSet_setValuedItoIntegral hB (fun _ ↦ hc) hG_ne hG_int t)
      ⟨(hφ_lp 0).toLp (φ 0 t), by rw [hsel_F]; exact subset_decomposableClosure _ ⟨0, rfl⟩⟩
      ⟨(hφ_lp 0).toLp (φ 0 t), by
        rw [← hsel_eq, hsel_F]; exact subset_decomposableClosure _ ⟨0, rfl⟩⟩).mp hsel_eq
  have hF_sub : IsSetValuedSubmartingale F ℱ P :=
    isSetValuedSubmartingale_setValuedItoIntegral hB (fun _ ↦ hc) hG_ne hG_int
      hF_rand (fun t ω ↦ by
        rw [hF_Icc t ω]
        exact ⟨Set.nonempty_Icc.mpr min_le_max, isClosed_Icc, convex_Icc _ _⟩)
      hF_ib hF_eq_int
  have hF0 : F 0 =ᵐ[P] fun _ ↦ {(0 : ℝ)} := by
    have hf0 : f 0 =ᵐ[P] fun _ ↦ (0 : ℝ) := by
      have hsq := hB.integral_sq_indepMultiIto_eq_sum (fun _ ↦ hc) (fun _ ↦ hu.coord 1) 0
      have htime0 : (timeMeasure (0 : ℝ≥0)).prod P = 0 := by
        rw [timeMeasure_def, Set.Ioc_self, Measure.restrict_empty, Measure.zero_prod]
      simp only [htime0, integral_zero_measure, Finset.sum_const_zero] at hsq
      have h1 := hB.inner_multiHilbertIto_ae_eq (fun _ ↦ hc) (fun _ ↦ hu) (1 : ℝ) 0
      have hsq_ae : (fun ω ↦ (indepMultiIto hB (fun _ s ω' ↦ ⟪u s ω', (1 : ℝ)⟫_ℝ) 0 ω) ^ 2) =ᵐ[P]
          fun _ ↦ (0 : ℝ) :=
        (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
          (hB.memLp_indepMultiIto (fun _ ↦ hc) (fun _ ↦ hu.coord 1) 0).integrable_sq).mp hsq
      filter_upwards [h1, hsq_ae] with ω ha hb
      have ha' : f 0 ω = indepMultiIto hB (fun _ s ω' ↦ ⟪u s ω', (1 : ℝ)⟫_ℝ) 0 ω := by
        simpa [f] using ha
      rw [ha']; exact sq_eq_zero_iff.mp hb
    have hg0 : g 0 =ᵐ[P] fun _ ↦ (0 : ℝ) := by
      have hsq := hB.integral_sq_indepMultiIto_eq_sum (fun _ ↦ hc) (fun _ ↦ hv.coord 1) 0
      have htime0 : (timeMeasure (0 : ℝ≥0)).prod P = 0 := by
        rw [timeMeasure_def, Set.Ioc_self, Measure.restrict_empty, Measure.zero_prod]
      simp only [htime0, integral_zero_measure, Finset.sum_const_zero] at hsq
      have h1 := hB.inner_multiHilbertIto_ae_eq (fun _ ↦ hc) (fun _ ↦ hv) (1 : ℝ) 0
      have hsq_ae : (fun ω ↦ (indepMultiIto hB (fun _ s ω' ↦ ⟪v s ω', (1 : ℝ)⟫_ℝ) 0 ω) ^ 2) =ᵐ[P]
          fun _ ↦ (0 : ℝ) :=
        (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
          (hB.memLp_indepMultiIto (fun _ ↦ hc) (fun _ ↦ hv.coord 1) 0).integrable_sq).mp hsq
      filter_upwards [h1, hsq_ae] with ω ha hb
      have ha' : g 0 ω = indepMultiIto hB (fun _ s ω' ↦ ⟪v s ω', (1 : ℝ)⟫_ℝ) 0 ω := by
        simpa [g] using ha
      rw [ha']; exact sq_eq_zero_iff.mp hb
    filter_upwards [hf0, hg0] with ω h1 h2
    rw [hF_Icc 0 ω, h1, h2]
    simp [Set.Icc_self]
  exact ⟨hF_Icc, hF0, hF_sub, hF_ib, G, hG_ne, hG_int, hF_eq_int⟩

/-- **Remark 3.1 (3) (Non-degeneracy of Example 3.1)**:
in Example 3.1 with $u \equiv 1$ and $v \equiv 0$, if $P(f_t \ne 0) > 0$ for some $t > 0$ (which
holds for every $t > 0$ for Brownian motion $f_t = B_t$), then $(F_t)_{t \ge 0}$ is non-degenerate
(not $P$-a.s. a singleton at time $t$) and is not a set-valued $\mathbb{F}$-martingale. -/
theorem remark_3_1_non_degenerate_submartingale
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ (fun _ : Unit ↦ B) P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ B t ω))
    {u : ℝ≥0 → Ω → ℝ} (hu : HilbertBrownianIntegrable ℱ P u)
    (t₀ : ℝ≥0)
    (hnondeg : ¬ ((fun ω ↦ hB.multiHilbertIto (fun _ ↦ hc) (fun _ ↦ u) t₀ ω) =ᵐ[P]
      fun _ ↦ (0 : ℝ))) :
    let f : ℝ≥0 → Ω → ℝ := fun t ω ↦ hB.multiHilbertIto (fun _ ↦ hc) (fun _ ↦ u) t ω
    let F : ℝ≥0 → Ω → Set ℝ := fun t ω ↦
      closure {z : ℝ | ∃ q : ℚ, (0 : ℝ) ≤ q ∧ (q : ℝ) ≤ 1 ∧ z = (q : ℝ) * f t ω}
    (¬ ∃ x : Ω → ℝ, F t₀ =ᵐ[P] fun ω ↦ {x ω}) ∧ ¬ IsSetValuedMartingale F ℱ P := by
  intro f F
  have hF_Icc : ∀ t ω, F t ω = Set.Icc (min (f t ω) 0) (max (f t ω) 0) := fun t ω ↦ by
    have hcl := closure_rat_convex_comb_eq_Icc (f t ω) 0
    convert hcl using 2
    ext z
    simp only [Set.mem_ofPred_eq, mul_zero, add_zero]
  have hf_mart : Martingale f ℱ P := hB.martingale_multiHilbertIto (fun _ ↦ hc) (fun _ ↦ hu)
  have hf_lp : ∀ t, MemLp (f t) 2 P := hB.memLp_multiHilbertIto (fun _ ↦ hc) (fun _ ↦ hu)
  have hF_rand : ∀ t, IsRandomSet (ℱ t) (F t) := fun t ↦ by
    have heq : F t = fun ω ↦ Set.Icc (min (f t ω) 0) (max (f t ω) 0) := funext (hF_Icc t)
    rw [heq]
    exact isRandomSet_Icc_of_measurable ((hf_mart.1 t).measurable.min measurable_const)
      ((hf_mart.1 t).measurable.max measurable_const) (fun _ ↦ min_le_max)
  have hv0 : HilbertBrownianIntegrable ℱ P (fun _ _ ↦ (0 : ℝ)) := by
    simpa using hu.const_smul (0 : ℝ)
  have hg0 : ∀ t : ℝ≥0, hB.multiHilbertIto (fun _ ↦ hc) (fun _ _ _ ↦ (0 : ℝ)) t =ᵐ[P]
      fun _ ↦ (0 : ℝ) := fun t ↦
    hB.multiHilbertIto_zero_ae_eq (fun _ ↦ hc) t
  obtain ⟨_, hF0_raw, _, _, _, _, _, _⟩ :=
    example_3_1_interval_submartingale hB hc hu hv0
  have hF_ae_raw : ∀ t : ℝ≥0,
      F t =ᵐ[P] fun ω ↦
        closure {z : ℝ | ∃ q : ℚ, (0 : ℝ) ≤ q ∧ (q : ℝ) ≤ 1 ∧
          z = (q : ℝ) * f t ω + (1 - q) *
            hB.multiHilbertIto (fun _ ↦ hc) (fun _ _ _ ↦ (0 : ℝ)) t ω} := by
    intro t
    filter_upwards [hg0 t] with ω hω
    dsimp only [F]
    congr 1
    ext z
    simp only [Set.mem_ofPred_eq, hω, mul_zero, add_zero]
  have hF0 : F 0 =ᵐ[P] fun _ ↦ {(0 : ℝ)} :=
    (hF_ae_raw 0).trans hF0_raw
  have h_not_singleton : ¬ ∃ x : Ω → ℝ, F t₀ =ᵐ[P] fun ω ↦ {x ω} := by
    rintro ⟨x, hx⟩
    apply hnondeg
    filter_upwards [hx] with ω hω
    rw [hF_Icc t₀ ω] at hω
    have hmin_mem : min (f t₀ ω) 0 ∈ ({x ω} : Set ℝ) := by
      rw [← hω]; exact Set.left_mem_Icc.mpr min_le_max
    have hmax_mem : max (f t₀ ω) 0 ∈ ({x ω} : Set ℝ) := by
      rw [← hω]; exact Set.right_mem_Icc.mpr min_le_max
    rw [mem_singleton_iff] at hmin_mem hmax_mem
    have hminmax : min (f t₀ ω) 0 = max (f t₀ ω) 0 := hmin_mem.trans hmax_mem.symm
    rcases le_total (f t₀ ω) 0 with hle | hge
    · rw [min_eq_left hle, max_eq_right hle] at hminmax; exact hminmax
    · rw [min_eq_right hge, max_eq_left hge] at hminmax; exact hminmax.symm
  refine ⟨h_not_singleton, fun hM ↦ ?_⟩
  obtain ⟨_, x, _, hx_eq⟩ := remark_2_1_singleton_degeneracy hM hF0
  exact h_not_singleton ⟨x t₀, hx_eq t₀⟩

/-- Rational unit disk $\mathbf{B} = \{(p, q) \in \mathbb{Q} \times \mathbb{Q} : p^2 + q^2 \le 1\}$
embedded in $\mathbb{R}^2$ (`EuclideanSpace ℝ (Fin 2)`). -/
def ratUnitDisk2D : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | ∃ p q : ℚ, x 0 = p ∧ x 1 = q ∧ (p : ℝ) ^ 2 + (q : ℝ) ^ 2 ≤ 1}

private lemma countable_ratUnitDisk2D : ratUnitDisk2D.Countable := by
  let φ : ℚ × ℚ → EuclideanSpace ℝ (Fin 2) := fun pq ↦ !₂[(pq.1 : ℝ), (pq.2 : ℝ)]
  refine (Set.countable_range φ).mono ?_
  rintro x ⟨p, q, hx0, hx1, _⟩
  refine ⟨(p, q), ?_⟩
  ext i
  fin_cases i
  · simpa [φ] using hx0.symm
  · simpa [φ] using hx1.symm

private lemma closure_ratUnitDisk2D_eq_closedBall :
    closure ratUnitDisk2D = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  have hnorm_sq : ∀ x : EuclideanSpace ℝ (Fin 2), ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := fun x ↦ by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  have hsub : ratUnitDisk2D ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rintro x ⟨p, q, hx0, hx1, hpq⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖x‖ ^ 2 ≤ 1 ^ 2 := by
      rw [hnorm_sq, hx0, hx1]; linarith
    nlinarith [norm_nonneg x]
  refine Set.Subset.antisymm (Metric.isClosed_closedBall.closure_subset_iff.mpr hsub) ?_
  intro y hy
  rw [Metric.mem_closedBall, dist_zero_right] at hy
  rw [Metric.mem_closure_iff]
  intro ε hε
  by_cases hy0 : y = 0
  · subst hy0
    refine ⟨0, ⟨0, 0, by simp, by simp, by norm_num⟩, ?_⟩
    simpa using hε
  · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    let α : ℝ := min (1 / 2) (ε / (4 * ‖y‖))
    have hα_pos : 0 < α := lt_min (by norm_num) (div_pos hε (by positivity))
    have hα_le_half : α ≤ 1 / 2 := min_le_left _ _
    let r : ℝ := 1 - α
    have hr_pos : 0 < r := by linarith
    have hr_lt1 : r < 1 := by linarith
    let δ : ℝ := min ((1 - r) / 4) (ε / 4)
    have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
    obtain ⟨p, hp_lo, hp_hi⟩ := exists_rat_btwn (show r * y 0 - δ < r * y 0 + δ by linarith)
    obtain ⟨q, hq_lo, hq_hi⟩ := exists_rat_btwn (show r * y 1 - δ < r * y 1 + δ by linarith)
    let x : EuclideanSpace ℝ (Fin 2) := !₂[(p : ℝ), (q : ℝ)]
    have hx0 : x 0 = p := by simp [x]
    have hx1 : x 1 = q := by simp [x]
    have hp_abs : |(p : ℝ)| ≤ |r * y 0| + δ := by
      rw [abs_le]; constructor <;> linarith [neg_abs_le (r * y 0), le_abs_self (r * y 0)]
    have hq_abs : |(q : ℝ)| ≤ |r * y 1| + δ := by
      rw [abs_le]; constructor <;> linarith [neg_abs_le (r * y 1), le_abs_self (r * y 1)]
    have hpq_le1 : (p : ℝ) ^ 2 + (q : ℝ) ^ 2 ≤ 1 := by
      have hp_sq : (p : ℝ) ^ 2 ≤ (|r * y 0| + δ) ^ 2 := by
        rw [← sq_abs (p : ℝ)]
        exact pow_le_pow_left₀ (abs_nonneg _) hp_abs 2
      have hq_sq : (q : ℝ) ^ 2 ≤ (|r * y 1| + δ) ^ 2 := by
        rw [← sq_abs (q : ℝ)]
        exact pow_le_pow_left₀ (abs_nonneg _) hq_abs 2
      have hsum_ry : |r * y 0| ^ 2 + |r * y 1| ^ 2 ≤ r ^ 2 := by
        rw [sq_abs, sq_abs]
        have hnorm_y_sq : ‖y‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg y]
        have hry_eq : (r * y 0) ^ 2 + (r * y 1) ^ 2 = r ^ 2 * ‖y‖ ^ 2 := by
          rw [hnorm_sq]; ring
        rw [hry_eq]
        exact mul_le_of_le_one_right (sq_nonneg r) hnorm_y_sq
      have hδ_le : δ ≤ (1 - r) / 4 := min_le_left _ _
      have h1 : |r * y 0| ≤ r := by
        have := sq_nonneg |r * y 1|
        nlinarith [sq_abs (r * y 0), abs_nonneg (r * y 0)]
      have h2 : |r * y 1| ≤ r := by
        have := sq_nonneg |r * y 0|
        nlinarith [sq_abs (r * y 1), abs_nonneg (r * y 1)]
      have hsum_abs : |r * y 0| + |r * y 1| ≤ 2 * r := by linarith
      have hδ2 : δ ^ 2 ≤ ((1 - r) / 4) ^ 2 :=
        pow_le_pow_left₀ hδ_pos.le hδ_le 2
      have hquad : r ^ 2 + 2 * δ * (2 * r) + 2 * δ ^ 2 ≤ 1 := by
        have hstep1 : r ^ 2 + 2 * δ * (2 * r) + 2 * δ ^ 2 ≤
            r ^ 2 + 2 * ((1 - r) / 4) * (2 * r) + 2 * ((1 - r) / 4) ^ 2 := by
          have h1' : 2 * δ * (2 * r) ≤ 2 * ((1 - r) / 4) * (2 * r) := by
            exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          linarith
        have hstep2 : r ^ 2 + 2 * ((1 - r) / 4) * (2 * r) + 2 * ((1 - r) / 4) ^ 2 ≤ 1 := by
          have hnn : 0 ≤ (1 - r) * (7 * r + 1) / 8 := by nlinarith [hr_pos, hr_lt1]
          linarith
        exact hstep1.trans hstep2
      have hmul_δ : 2 * δ * (|r * y 0| + |r * y 1|) ≤ 2 * δ * (2 * r) :=
        mul_le_mul_of_nonneg_left hsum_abs (by positivity)
      calc
        (p : ℝ) ^ 2 + (q : ℝ) ^ 2 ≤ (|r * y 0| + δ) ^ 2 + (|r * y 1| + δ) ^ 2 :=
            add_le_add hp_sq hq_sq
        _ = (|r * y 0| ^ 2 + |r * y 1| ^ 2) + 2 * δ * (|r * y 0| + |r * y 1|) + 2 * δ ^ 2 := by
            ring
        _ ≤ r ^ 2 + 2 * δ * (2 * r) + 2 * δ ^ 2 := by linarith
        _ ≤ 1 := hquad
    refine ⟨x, ⟨p, q, hx0, hx1, hpq_le1⟩, ?_⟩
    have hdist_x_ry : dist x (r • y) ≤ 2 * δ := by
      rw [dist_eq_norm]
      have hsq : ‖x - r • y‖ ^ 2 ≤ (2 * δ) ^ 2 := by
        rw [hnorm_sq]
        have hx0' : (x - r • y) 0 = (p : ℝ) - r * y 0 := by simp [x]
        have hx1' : (x - r • y) 1 = (q : ℝ) - r * y 1 := by simp [x]
        rw [hx0', hx1']
        have h0 : ((p : ℝ) - r * y 0) ^ 2 ≤ δ ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith, by linarith⟩) 2
        have h1 : ((q : ℝ) - r * y 1) ^ 2 ≤ δ ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith, by linarith⟩) 2
        nlinarith
      nlinarith [norm_nonneg (x - r • y)]
    have hdist_ry_y : dist (r • y) y ≤ ε / 4 := by
      rw [dist_eq_norm]
      have hsub_ry : r • y - y = (-α) • y := by
        dsimp only [r]
        rw [sub_smul, one_smul, neg_smul]
        abel
      rw [hsub_ry, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hα_pos]
      calc
        α * ‖y‖ ≤ (ε / (4 * ‖y‖)) * ‖y‖ :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg y)
        _ = ε / 4 := by field_simp [ne_of_gt hy_pos]
    have hle_tri : dist x y ≤ 2 * δ + ε / 4 :=
      (dist_triangle x (r • y) y).trans (add_le_add hdist_x_ry hdist_ry_y)
    have hδ_eps : δ ≤ ε / 4 := min_le_right _ _
    rw [dist_comm]
    linarith

/-- Counterexample for the overstatement in Example 3.2 (`Tuyen_2023_V6_final.tex:340`):
$\mathbf{B} = \{(i, j) \in \mathbb{Q} \times \mathbb{Q} : i^2 + j^2 \le 1\}$ has closure equal to
the unit ball $\overline{B(0, 1)}$, so $\mathbf{B}$ is dense in the closed unit ball rather than in
all of $\mathbb{R}^2$; for instance, $(2, 0) \notin \mathrm{cl}(\mathbf{B})$. -/
theorem ratUnitDisk2D_not_dense_in_R2 :
    !₂[(2 : ℝ), 0] ∉ closure ratUnitDisk2D := by
  rw [closure_ratUnitDisk2D_eq_closedBall, Metric.mem_closedBall, dist_zero_right]
  have hnorm_sq : ‖(!₂[(2 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 4 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Fin.isValue, Matrix.cons_val_zero, Real.norm_eq_abs, sq_abs, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    norm_num
  nlinarith [norm_nonneg (!₂[(2 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))]

/-- **Example 3.2**:
in $\mathfrak{X} = \mathbb{R}^2$ (`EuclideanSpace ℝ (Fin 2)`), let
$\mathbf{B} = \{(p, q) \in \mathbb{Q} \times \mathbb{Q} : p^2 + q^2 \le 1\}$ and
$\eta_t = \int_0^t u_s\,dB_s$ for $u \in \mathcal{L}_{\mathbb{F}}^2(\mathbb{R})$. Define
$$F_t(\omega) = \mathrm{cl}\{\eta_t(\omega) \cdot b : b \in \mathbf{B}\}.$$
Then:
1. $\mathrm{cl}(\mathbf{B})$ is the closed unit ball $\overline{B(0, 1)} \subseteq \mathbb{R}^2$
   (hence $\mathbf{B}$ is dense in the unit ball, not in all of $\mathbb{R}^2$);
2. $(F_t)_{t \ge 0}$ is an $L^2$-integrably bounded set-valued $\mathbb{F}$-submartingale with
   $F_0 = \{0\}$ $P$-a.s., satisfying all conditions of Theorem 3.1, and
   $F_t = \int_0^t G\,dB_s$ $P$-a.s. for $G = \{u \cdot b : b \in \mathbf{B}\}$;
3. Whenever $\eta_{t_0}$ is not $P$-a.s. zero (e.g. $u \equiv 1$, $\eta_t = B_t$, $t_0 > 0$),
   $F_{t_0}$ is non-degenerate (not $P$-a.s. a singleton) and $(F_t)_{t \ge 0}$ is not a
   set-valued $\mathbb{F}$-martingale. -/
theorem example_3_2_ball_submartingale
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ (fun _ : Unit ↦ B) P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ B t ω))
    {u : ℝ≥0 → Ω → ℝ} (hu : HilbertBrownianIntegrable ℱ P u) :
    let η : ℝ≥0 → Ω → ℝ := fun t ω ↦ hB.multiHilbertIto (fun _ ↦ hc) (fun _ ↦ u) t ω
    let F : ℝ≥0 → Ω → Set (EuclideanSpace ℝ (Fin 2)) := fun t ω ↦
      closure ((fun b : EuclideanSpace ℝ (Fin 2) ↦ η t ω • b) '' ratUnitDisk2D)
    closure ratUnitDisk2D = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧
    (F 0 =ᵐ[P] fun _ ↦ {(0 : EuclideanSpace ℝ (Fin 2))}) ∧
    IsSetValuedSubmartingale F ℱ P ∧
    (∀ t : ℝ≥0, IsIntegrablyBounded (ℱ t) P 2 (F t)) ∧
    (∃ G : Set (Unit → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)),
      G.Nonempty ∧ (∀ Z ∈ G, ∀ i, HilbertBrownianIntegrable ℱ P (Z i)) ∧
      ∀ t : ℝ≥0, F t =ᵐ[P] setValuedItoIntegral hB (fun _ ↦ hc) G t) ∧
    (∀ t₀ : ℝ≥0, ¬ (η t₀ =ᵐ[P] fun _ ↦ (0 : ℝ)) →
      (¬ ∃ x : Ω → EuclideanSpace ℝ (Fin 2), F t₀ =ᵐ[P] fun ω ↦ {x ω}) ∧
      ¬ IsSetValuedMartingale F ℱ P) := by
  intro η F
  have hB_cl : closure ratUnitDisk2D = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    closure_ratUnitDisk2D_eq_closedBall
  have hB_ne : ratUnitDisk2D.Nonempty := ⟨0, 0, 0, by simp, by simp, by norm_num⟩
  have : Countable ratUnitDisk2D := countable_ratUnitDisk2D.to_subtype
  have : Nonempty ratUnitDisk2D := hB_ne.to_subtype
  obtain ⟨enum, henum⟩ := exists_surjective_nat ratUnitDisk2D
  let b : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ (enum k).1
  have hb_mem : ∀ k, b k ∈ ratUnitDisk2D := fun k ↦ (enum k).2
  have hb_norm : ∀ k, ‖b k‖ ≤ 1 := fun k ↦ by
    have hmem : b k ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
      hB_cl ▸ subset_closure (hb_mem k)
    simpa [Metric.mem_closedBall, dist_zero_right] using hmem
  have hη_mart : Martingale η ℱ P := hB.martingale_multiHilbertIto (fun _ ↦ hc) (fun _ ↦ hu)
  have hη_lp : ∀ t, MemLp (η t) 2 P := hB.memLp_multiHilbertIto (fun _ ↦ hc) (fun _ ↦ hu)
  have hF_range : ∀ t ω, F t ω = closure (Set.range fun k ↦ η t ω • b k) := fun t ω ↦ by
    dsimp only [F]
    congr 1
    ext z
    simp only [Set.mem_image, Set.mem_range]
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨k, hk⟩ := henum ⟨y, hy⟩
      have hqk : b k = y := congrArg Subtype.val hk
      exact ⟨k, by rw [hqk]⟩
    · rintro ⟨k, rfl⟩
      exact ⟨b k, hb_mem k, rfl⟩
  have hF_rand : ∀ t, IsRandomSet (ℱ t) (F t) := fun t ↦ by
    have hne_pt : ∀ ω, (F t ω).Nonempty := fun ω ↦
      ⟨η t ω • b 0, subset_closure ⟨b 0, hb_mem 0, rfl⟩⟩
    have hcl_pt : ∀ ω, IsClosed (F t ω) := fun _ ↦ isClosed_closure
    refine ⟨fun ω ↦ ⟨hne_pt ω, hcl_pt ω⟩, ?_⟩
    let _ : MeasurableSpace Ω := ℱ t
    exact (isEffrosMeasurable_iff_exists_castaing_seq hne_pt hcl_pt).mpr
      ⟨fun k ω ↦ η t ω • b k,
       fun k ↦ ((hη_mart.1 t).smul_const (b k)).measurable,
       fun k ω ↦ subset_closure ⟨b k, hb_mem k, rfl⟩,
       hF_range t⟩
  have hF_ib : ∀ t : ℝ≥0, IsIntegrablyBounded (ℱ t) P 2 (F t) := fun t ↦ by
    refine ⟨hF_rand t, fun ω ↦ ‖η t ω‖, (hη_mart.1 t).norm.aestronglyMeasurable,
      (hη_lp t).norm, fun ω x hx ↦ ?_⟩
    have hsub_ball : F t ω ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) ‖η t ω‖ := by
      rw [hF_range t ω]
      refine Metric.isClosed_closedBall.closure_subset_iff.mpr ?_
      rintro _ ⟨k, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul]
      exact mul_le_of_le_one_right (norm_nonneg _) (hb_norm k)
    simpa [Metric.mem_closedBall, dist_zero_right] using hsub_ball hx
  let Zb : ℕ → Unit → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2) := fun k _ s ω ↦ u s ω • b k
  have hZb_int : ∀ k, HilbertBrownianIntegrable ℱ P (Zb k ()) := fun k ↦
    hilbertBrownianIntegrable_smul_const_vec hu (b k)
  let G : Set (Unit → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)) := Set.range Zb
  have hG_ne : G.Nonempty := ⟨Zb 0, ⟨0, rfl⟩⟩
  have hG_int : ∀ Z ∈ G, ∀ i, HilbertBrownianIntegrable ℱ P (Z i) := by
    rintro _ ⟨k, rfl⟩ _; exact hZb_int k
  have hZb_ito : ∀ k t,
      hB.multiHilbertIto (fun _ ↦ hc) (Zb k) t =ᵐ[P] fun ω ↦ η t ω • b k := fun k t ↦
    multiHilbertIto_smul_const_vec_ae_eq hB hc hu (b k) t
  have hF_eq_int : ∀ t : ℝ≥0, F t =ᵐ[P] setValuedItoIntegral hB (fun _ ↦ hc) G t := by
    intro t
    let φ : ℕ → Ω → EuclideanSpace ℝ (Fin 2) := fun k ω ↦ η t ω • b k
    have hφ_lp : ∀ k, MemLp (φ k) 2 P := fun k ↦
      (hη_lp t).continuousLinearMap_comp (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (b k))
    have hφ_sm : ∀ k, StronglyMeasurable[ℱ t] (φ k) := fun k ↦ (hη_mart.1 t).smul_const (b k)
    have hsel_F : lpSelections (ℱ t) P 2 (F t) =
        decomposableClosure (ℱ t) (Set.range fun k ↦ (hφ_lp k).toLp (φ k)) :=
      lpSelections_eq_decomposableClosure_of_castaing (ℱ.le t) ENNReal.ofNat_ne_top
        (Eventually.of_forall fun ω ↦ (hF_rand t).1 ω |>.2) hφ_lp hφ_sm
        (Eventually.of_forall (hF_range t))
    have hZb_lp : ∀ k, MemLp (hB.multiHilbertIto (fun _ ↦ hc) (Zb k) t) 2 P := fun k ↦
      hB.memLp_multiHilbertIto (fun _ ↦ hc) (fun _ ↦ hZb_int k) t
    have hrange_eq : (Set.range fun k ↦ (hφ_lp k).toLp (φ k)) =
        (Set.range fun k ↦ (hZb_lp k).toLp (hB.multiHilbertIto (fun _ ↦ hc) (Zb k) t)) := by
      ext w
      simp only [Set.mem_range]
      constructor
      · rintro ⟨k, rfl⟩
        refine ⟨k, ?_⟩
        ext1
        exact (hZb_lp k).coeFn_toLp.trans ((hZb_ito k t).trans (hφ_lp k).coeFn_toLp.symm)
      · rintro ⟨k, rfl⟩
        refine ⟨k, ?_⟩
        ext1
        exact (hφ_lp k).coeFn_toLp.trans ((hZb_ito k t).symm.trans (hZb_lp k).coeFn_toLp.symm)
    have hsel_I : lpSelections (ℱ t) P 2 (setValuedItoIntegral hB (fun _ ↦ hc) G t) =
        decomposableClosure (ℱ t)
          (Set.range fun k ↦ (hZb_lp k).toLp (hB.multiHilbertIto (fun _ ↦ hc) (Zb k) t)) := by
      rw [lpSelections_two_setValuedItoIntegral hB (fun _ ↦ hc) hG_ne hG_int t]
      refine Set.Subset.antisymm ?_ ?_
      · refine decomposableClosure_min ?_
          (isClosed_decomposableClosure (𝒜 := ℱ t) (P := P)
            (p := 2) (M := Set.range fun k ↦ (hZb_lp k).toLp
              (hB.multiHilbertIto (fun _ ↦ hc) (Zb k) t)))
          (isDecomposable_decomposableClosure (ℱ.le t) _)
        rintro w ⟨Z, ⟨k, rfl⟩, hw⟩
        have heq : w = (hZb_lp k).toLp (hB.multiHilbertIto (fun _ ↦ hc) (Zb k) t) := by
          ext1; exact hw.trans (hZb_lp k).coeFn_toLp.symm
        rw [heq]
        exact subset_decomposableClosure _ ⟨k, rfl⟩
      · refine decomposableClosure_min ?_
          (isClosed_decomposableClosure (𝒜 := ℱ t) (P := P)
            (p := 2) (M := {u : Lp (EuclideanSpace ℝ (Fin 2)) 2 P | ∃ Z ∈ G,
              (u : Ω → EuclideanSpace ℝ (Fin 2)) =ᵐ[P] hB.multiHilbertIto (fun _ ↦ hc) Z t}))
          (isDecomposable_decomposableClosure (ℱ.le t) _)
        rintro _ ⟨k, rfl⟩
        exact subset_decomposableClosure _ ⟨Zb k, ⟨k, rfl⟩, (hZb_lp k).coeFn_toLp⟩
    have hsel_eq : lpSelections (ℱ t) P 2 (F t) =
        lpSelections (ℱ t) P 2 (setValuedItoIntegral hB (fun _ ↦ hc) G t) := by
      rw [hsel_F, hrange_eq, hsel_I]
    exact (lpSelections_eq_iff_ae_eq (ℱ.le t) ENNReal.ofNat_ne_top (hF_rand t)
      (isRandomSet_setValuedItoIntegral hB (fun _ ↦ hc) hG_ne hG_int t)
      ⟨(hφ_lp 0).toLp (φ 0), by rw [hsel_F]; exact subset_decomposableClosure _ ⟨0, rfl⟩⟩
      ⟨(hφ_lp 0).toLp (φ 0), by
        rw [← hsel_eq, hsel_F]; exact subset_decomposableClosure _ ⟨0, rfl⟩⟩).mp hsel_eq
  have hF_ccn : ∀ t ω, SetValuedMap.IsClosedConvexNonempty (F t ω) := fun t ω ↦ by
    refine ⟨(hF_rand t).1 ω |>.1, (hF_rand t).1 ω |>.2, ?_⟩
    by_cases hη0 : η t ω = 0
    · have hsing : F t ω = {(0 : EuclideanSpace ℝ (Fin 2))} := by
        rw [hF_range t ω]
        simp [hη0, Set.range_const]
      rw [hsing]; exact convex_singleton _
    · have h_homeo : F t ω = (fun y : EuclideanSpace ℝ (Fin 2) ↦ η t ω • y) ''
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
        have h_eq : (fun b : EuclideanSpace ℝ (Fin 2) ↦ η t ω • b) =
            ⇑(Homeomorph.smulOfNeZero (η t ω) hη0) := rfl
        dsimp only [F]
        rw [h_eq, ← (Homeomorph.smulOfNeZero (η t ω) hη0).image_closure, hB_cl]
      rw [h_homeo]
      exact (convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).linear_image
        (LinearMap.lsmul ℝ (EuclideanSpace ℝ (Fin 2)) (η t ω))
  have hF_sub : IsSetValuedSubmartingale F ℱ P :=
    isSetValuedSubmartingale_setValuedItoIntegral hB (fun _ ↦ hc) hG_ne hG_int
      hF_rand hF_ccn hF_ib hF_eq_int
  have hF0 : F 0 =ᵐ[P] fun _ ↦ {(0 : EuclideanSpace ℝ (Fin 2))} := by
    have hη0 : η 0 =ᵐ[P] fun _ ↦ (0 : ℝ) := by
      have hsq := hB.integral_sq_indepMultiIto_eq_sum (fun _ ↦ hc) (fun _ ↦ hu.coord 1) 0
      have htime0 : (timeMeasure (0 : ℝ≥0)).prod P = 0 := by
        rw [timeMeasure_def, Set.Ioc_self, Measure.restrict_empty, Measure.zero_prod]
      simp only [htime0, integral_zero_measure, Finset.sum_const_zero] at hsq
      have h1 := hB.inner_multiHilbertIto_ae_eq (fun _ ↦ hc) (fun _ ↦ hu) (1 : ℝ) 0
      have hsq_ae : (fun ω ↦ (indepMultiIto hB (fun _ s ω' ↦ ⟪u s ω', (1 : ℝ)⟫_ℝ) 0 ω) ^ 2) =ᵐ[P]
          fun _ ↦ (0 : ℝ) :=
        (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
          (hB.memLp_indepMultiIto (fun _ ↦ hc) (fun _ ↦ hu.coord 1) 0).integrable_sq).mp hsq
      filter_upwards [h1, hsq_ae] with ω ha hb
      have ha' : η 0 ω = indepMultiIto hB (fun _ s ω' ↦ ⟪u s ω', (1 : ℝ)⟫_ℝ) 0 ω := by
        simpa [η] using ha
      rw [ha']; exact sq_eq_zero_iff.mp hb
    filter_upwards [hη0] with ω hω
    rw [hF_range 0 ω]
    simp [hω, Set.range_const]
  refine ⟨hB_cl, hF0, hF_sub, hF_ib, ⟨G, hG_ne, hG_int, hF_eq_int⟩, fun t₀ hnondeg ↦ ?_⟩
  have h_not_sing : ¬ ∃ x : Ω → EuclideanSpace ℝ (Fin 2), F t₀ =ᵐ[P] fun ω ↦ {x ω} := by
    rintro ⟨x, hx⟩
    apply hnondeg
    filter_upwards [hx] with ω hω
    have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ F t₀ ω :=
      subset_closure ⟨0, ⟨0, 0, by simp, by simp, by norm_num⟩, smul_zero _⟩
    have he1_mem : η t₀ ω • (!₂[(1 : ℝ), 0]) ∈ F t₀ ω :=
      subset_closure ⟨!₂[(1 : ℝ), 0], ⟨1, 0, by simp, by simp, by norm_num⟩, rfl⟩
    rw [hω, mem_singleton_iff] at h0_mem he1_mem
    have heq0 : η t₀ ω • (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) = 0 :=
      he1_mem.trans h0_mem.symm
    have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq0
    simpa using hcoord
  refine ⟨h_not_sing, fun hM ↦ ?_⟩
  obtain ⟨_, x, _, hx_eq⟩ := remark_2_1_singleton_degeneracy hM hF0
  exact h_not_sing ⟨x t₀, hx_eq t₀⟩

end Examples31And32

end Papers.arxiv_2312_04006
