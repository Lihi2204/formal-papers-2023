module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luc Tri Tuyen, Vu Thai Luan, "A
   representation theorem for set-valued submartingales", arXiv:2312.04006v2,
   https://arxiv.org/abs/2312.04006. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.SetValuedMartingale.MartingaleSelection
public import Papers.arxiv_2312_04006.Preliminaries

import PaperLib.Probability.SetValuedMartingale.Decomposable

/-!
# Section 3.2: Integral Representation for Non-Trivial Initial Set-Valued Martingales

This module formalizes Section 3.2 of Luc T. Tuyen and Vu T. Luan,
*"A representation theorem for set-valued submartingales"* (`arXiv:2312.04006v2`):

* **Definition 3.1**: the extended integrand space $\mathscr{L}_{\mathbb{F}}^2 = H \times
  \mathcal{L}_{\mathbb{F}}^2(H)$, the affine martingale operator
  $\mathcal{J}_B^t(x, \varphi) = x + \int_0^t \varphi_\tau\,dB_\tau$, and the generalized
  set-valued stochastic integral $\int_\Theta^t \mathcal{G}\,dB_s$ characterized by
  $S_{\int_\Theta^t \mathcal{G}\,dB_s}^2(\mathcal{F}_t) = \overline{\mathrm{dec}}\,
  \mathcal{J}_B^t(\mathcal{G})$.
* **Remark 3.2 (`\label{re:3.2}`, equations `\eqref{eq:3.3}`–`\eqref{eq:3.5}`)**:
  1. Product reduction $\int_\Theta^t (\{x\} \times G)\,dB_s = \{x\} + \int_0^t G\,dB_s$ $P$-a.s.,
     and exact equality $\int_\Theta^t (\{0\} \times G)\,dB_s = \int_0^t G\,dB_s$ when $x = 0$.
  2. $\mathcal{F}_s$-decomposability of $\{E[\psi \mid \mathcal{F}_s] : \psi \in
     \overline{\mathrm{dec}}\,\mathcal{J}_B^t(\mathcal{G})\}$, selection inclusion
     $S_{\int_\Theta^s \mathcal{G}\,dB}^2(\mathcal{F}_s) \subseteq
     S_{E[\int_\Theta^t \mathcal{G}\,dB \mid \mathcal{F}_s]}^2(\mathcal{F}_s)$, and the resulting
     set-valued $\mathbb{F}$-submartingale property.
* **Theorem 3.2**: integral representation $M_t = \int_\Theta^t \mathcal{G}^M\,dB_\tau$ $P$-a.s.
  for any convex $L^2$-integrably bounded set-valued $\mathbb{F}$-martingale $M = (M_t)_{t \ge 0}$.
* **Remark 3.3**: reduction to $\int_0^t G^M\,dB_\tau$ when $M_0 = \{0\}$ $P$-a.s.
* **Corollary 3.1**: integral representation
  $F_t = \int_\Theta^t \mathcal{G}\,dB_\tau$ $P$-a.s. for non-singleton initial set-valued
  $\mathbb{F}$-submartingales satisfying the Castaing conditional expectation condition.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TopologicalSpace
open TauCeti TauCeti.Finance TauCeti.Probability
open scoped NNReal ENNReal Topology InnerProductSpace Pointwise

namespace Papers.arxiv_2312_04006

section Section32NonTrivialInitial

variable {Ω H ι : Type*} [Fintype ι] [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [SeparableSpace H]

/-- Section 3.2: the expanded integrand space $\mathscr{L}_{\mathbb{F}}^2(H) = H \times
\mathcal{L}_{\mathbb{F}}^2(H)$ storing initial values $x \in H$ together with
$\mathbb{F}$-integrable integrands $\varphi \in \mathcal{L}_{\mathbb{F}}^2(H)$. -/
abbrev InExtendedIntegrandSpace
    (ℱ : Filtration ℝ≥0 mΩ) (p : H × (ι → ℝ≥0 → Ω → H)) : Prop :=
  ExtHilbertBrownianIntegrable ℱ P p

/-- Section 3.2: the affine martingale operator
$\mathcal{J}_B^t(x, \varphi) = x + \int_0^t \varphi_\tau\,dB_\tau$. -/
abbrev extendedItoMap [IsProbabilityMeasure P]
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (p : H × (ι → ℝ≥0 → Ω → H)) (t : ℝ≥0) (ω : Ω) : H :=
  extHilbertIto hB hc p t ω

/-- **Definition 3.1**: for any nonempty
$\mathcal{G} \subseteq \mathscr{L}_{\mathbb{F}}^2(H)$, $\int_\Theta^t \mathcal{G}\,dB_s$
(`extSetValuedItoIntegral hB hc 𝒢 t`) is the unique (up to $P$-a.e. equality)
$\mathcal{F}_t$-random closed set whose $L^2$-selections satisfy
$$S_{\int_\Theta^t \mathcal{G}\,dB_s}^2(\mathcal{F}_t) =
  \overline{\mathrm{dec}}\,\mathcal{J}_B^t(\mathcal{G}).$$ -/
theorem definition_3_1_ext_set_valued_ito_integral [IsProbabilityMeasure P]
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {𝒢 : Set (H × (ι → ℝ≥0 → Ω → H))}
    (h𝒢_ne : 𝒢.Nonempty) (h𝒢_int : ∀ p ∈ 𝒢, ExtHilbertBrownianIntegrable ℱ P p)
    (t : ℝ≥0) :
    IsRandomSet (ℱ t) (extSetValuedItoIntegral hB hc 𝒢 t) ∧
      lpSelections (ℱ t) P 2 (extSetValuedItoIntegral hB hc 𝒢 t) =
        decomposableClosure (ℱ t)
          {u : Lp H 2 P | ∃ p ∈ 𝒢, (u : Ω → H) =ᵐ[P] extHilbertIto hB hc p t} ∧
      ∀ F : Ω → Set H, IsRandomSet (ℱ t) F →
        lpSelections (ℱ t) P 2 F =
          decomposableClosure (ℱ t)
            {u : Lp H 2 P | ∃ p ∈ 𝒢, (u : Ω → H) =ᵐ[P] extHilbertIto hB hc p t} →
        F =ᵐ[P] extSetValuedItoIntegral hB hc 𝒢 t :=
  ⟨isRandomSet_extSetValuedItoIntegral hB hc h𝒢_ne h𝒢_int t,
   lpSelections_two_extSetValuedItoIntegral hB hc h𝒢_ne h𝒢_int t,
   fun _ hF_rand hF_sel ↦ extSetValuedItoIntegral_unique_ae hB hc h𝒢_ne h𝒢_int t hF_rand hF_sel⟩

/-- **Remark 3.2 (1)**: for $\mathcal{G} = \{x\} \times G$ with $x \in H$ and
$G \subseteq \mathcal{L}_{\mathbb{F}}^2(H)$, we have
$\int_\Theta^t (\{x\} \times G)\,dB_s = \{x\} + \int_0^t G\,dB_s$ $P$-a.s., and when $x = 0$,
$\int_\Theta^t (\{0\} \times G)\,dB_s = \int_0^t G\,dB_s$ everywhere. -/
theorem remark_3_2_singleton_prod [IsProbabilityMeasure P]
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (x : H) {G : Set (ι → ℝ≥0 → Ω → H)}
    (hG_ne : G.Nonempty) (hG_int : ∀ Z ∈ G, ∀ i, HilbertBrownianIntegrable ℱ P (Z i))
    (t : ℝ≥0) :
    (extSetValuedItoIntegral hB hc ({x} ×ˢ G) t =ᵐ[P]
      fun ω ↦ ({x} : Set H) + setValuedItoIntegral hB hc G t ω) ∧
    extSetValuedItoIntegral hB hc ({(0 : H)} ×ˢ G) t = setValuedItoIntegral hB hc G t :=
  ⟨extSetValuedItoIntegral_singleton_prod_ae_eq hB hc x hG_ne hG_int t,
   extSetValuedItoIntegral_zero_singleton_prod hB hc G t⟩

/-- **Remark 3.2 (2), equations `\eqref{eq:3.3}`–`\eqref{eq:3.5}`**:
for $0 \le s \le t$, the conditional expectation image
$\{E[\psi \mid \mathcal{F}_s] : \psi \in \overline{\mathrm{dec}}\,\mathcal{J}_B^t(\mathcal{G})\}$
is $\mathcal{F}_s$-decomposable in $L^1(\Omega, P; H)$, and
$S_{\int_\Theta^s \mathcal{G}\,dB}^2(\mathcal{F}_s) = \overline{\mathrm{dec}}\,
\mathcal{J}_B^s(\mathcal{G})$ lies in the $L^2$-closure of
$\{E[\psi \mid \mathcal{F}_s] : \psi \in S_{\int_\Theta^t \mathcal{G}\,dB}^2(\mathcal{F}_t)\}$. -/
theorem remark_3_2_decomposable_condExp [IsProbabilityMeasure P]
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {𝒢 : Set (H × (ι → ℝ≥0 → Ω → H))}
    (h𝒢_ne : 𝒢.Nonempty) (h𝒢_int : ∀ p ∈ 𝒢, ExtHilbertBrownianIntegrable ℱ P p)
    {s t : ℝ≥0} (hst : s ≤ t) :
    IsDecomposable (ℱ s)
      ((fun ψ : Lp H 2 P ↦
        condExpL1CLM H (ℱ.le s) P (((Lp.memLp ψ).mono_exponent (by norm_num)).toLp ψ)) ''
        lpSelections (ℱ t) P 2 (extSetValuedItoIntegral hB hc 𝒢 t)) ∧
      lpSelections (ℱ s) P 2 (extSetValuedItoIntegral hB hc 𝒢 s) ⊆
        closure {φ : Lp H 2 P |
          ∃ ψ ∈ lpSelections (ℱ t) P 2 (extSetValuedItoIntegral hB hc 𝒢 t),
            P[(ψ : Ω → H) | ℱ s] =ᵐ[P] (φ : Ω → H)} :=
  ⟨isDecomposable_condExp_image_extSetValuedItoIntegral hB hc h𝒢_ne h𝒢_int hst,
   lpSelections_two_extSetValuedItoIntegral_subset_condExp_image hB hc h𝒢_ne h𝒢_int hst⟩

/-- **Remark 3.2 (2) (Submartingale property of the extended set-valued stochastic integral)**:
any $\mathbb{F}$-adapted closed-convex-valued $L^2$-integrably bounded version
$F = (F_t)_{t \ge 0}$ of $F_t = \int_\Theta^t \mathcal{G}\,dB_\tau$ $P$-a.s. is a set-valued
$\mathbb{F}$-submartingale. -/
theorem remark_3_2_is_submartingale [IsProbabilityMeasure P]
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {𝒢 : Set (H × (ι → ℝ≥0 → Ω → H))}
    (h𝒢_ne : 𝒢.Nonempty) (h𝒢_int : ∀ p ∈ 𝒢, ExtHilbertBrownianIntegrable ℱ P p)
    {F : ℝ≥0 → Ω → Set H}
    (hF_rand : ∀ t, IsRandomSet (ℱ t) (F t))
    (hF_ccn : ∀ t ω, SetValuedMap.IsClosedConvexNonempty (F t ω))
    (hF_ib : ∀ t, IsIntegrablyBounded (ℱ t) P 2 (F t))
    (hF_ae : ∀ t, F t =ᵐ[P] extSetValuedItoIntegral hB hc 𝒢 t) :
    IsSetValuedSubmartingale F ℱ P :=
  isSetValuedSubmartingale_extSetValuedItoIntegral hB hc h𝒢_ne h𝒢_int hF_rand hF_ccn hF_ib hF_ae

private lemma surjective_inclusionInDoubleDual_non_trivial {E : Type*} [NormedAddCommGroup E]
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

private lemma countable_hilbertBasis_non_trivial {E : Type*} [NormedAddCommGroup E]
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

private lemma multiHilbertIto_zero_time_ae_eq_nt [IsProbabilityMeasure P]
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {g : ι → ℝ≥0 → Ω → H} (hg : ∀ i, HilbertBrownianIntegrable ℱ P (g i)) :
    hB.multiHilbertIto hc g 0 =ᵐ[P] fun _ ↦ (0 : H) := by
  obtain ⟨w, b, hw_count⟩ := countable_hilbertBasis_non_trivial (E := H)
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
        (hB.memLp_indepMultiIto hc (fun i ↦ (hg i).coord (b k)) 0).integrable_sq).mp hsq
    filter_upwards [h1, hsq_ae] with ω ha hb
    rw [real_inner_comm (hB.multiHilbertIto hc g 0 ω) (b k), ha]
    exact sq_eq_zero_iff.mp hb
  filter_upwards [ae_all_iff.mpr hk] with ω hω
  apply b.repr.injective
  ext k
  rw [b.repr_apply_apply, map_zero, lp.coeFn_zero, Pi.zero_apply]
  exact hω k

/-- **Theorem 3.2 (Integral representation for non-trivial initial set-valued martingales)**:
let $M = (M_t)_{t \ge 0}$ be a convex $L^2$-integrably bounded set-valued $\mathbb{F}$-martingale
in a separable real Hilbert space $H$, and let
$$\mathcal{G}^M = \Bigl\{(x, \varphi) \in \mathscr{L}_{\mathbb{F}}^2(H) \,\Big|\,
  \exists f \in MS_2(M),\ \forall t \ge 0,\
  f_t = x + \int_0^t \varphi_\tau\,dB_\tau\ P\text{-a.s.}\Bigr\}.$$
Then $\mathcal{G}^M$ is nonempty and for every $t \ge 0$,
$$M_t = \int_\Theta^t \mathcal{G}^M\,dB_\tau \quad P\text{-a.s.}$$ -/
theorem theorem_3_2_non_trivial_martingale_representation [IsProbabilityMeasure P]
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (hmeas : ∀ t, StronglyMeasurable (fun ω (i : ι) ↦ B i t ω))
    (hnat : ∀ T : ℝ≥0,
      ℱ T ≤ (Filtration.natural (fun u ω (i : ι) ↦ B i u ω) hmeas).nullAugment P T)
    {M : ℝ≥0 → Ω → Set H} (hM : IsSetValuedMartingale M ℱ P)
    (hM_ib : ∀ t : ℝ≥0, IsIntegrablyBounded (ℱ t) P 2 (M t)) :
    let 𝒢M : Set (H × (ι → ℝ≥0 → Ω → H)) :=
      {p | ExtHilbertBrownianIntegrable ℱ P p ∧
        ∃ f ∈ martingaleSelectionsL2 M ℱ P, ∀ t : ℝ≥0, f t =ᵐ[P] extHilbertIto hB hc p t}
    𝒢M.Nonempty ∧
      (∀ p ∈ 𝒢M, ExtHilbertBrownianIntegrable ℱ P p) ∧
      ∀ t : ℝ≥0, M t =ᵐ[P] extSetValuedItoIntegral hB hc 𝒢M t := by
  intro 𝒢M
  have hex_f : ∀ f : martingaleSelectionsL2 M ℱ P,
      ∃ Z : ι → ℝ≥0 → Ω → H, (∀ i, HilbertBrownianIntegrable ℱ P (Z i)) ∧
        ∀ t : ℝ≥0, f.1 t =ᵐ[P] fun ω ↦ (∫ ω', f.1 0 ω' ∂P) + hB.multiHilbertIto hc Z t ω :=
    fun f ↦ hB.exists_global_multiHilbertBrownianIntegrable_martingale_ae_eq
      hc hmeas hnat (mem_martingaleSelectionsL2_iff.mp f.2).1
      (mem_martingaleSelectionsL2_iff.mp f.2).2.1
  choose Zf hZf_bi hZf_ae using hex_f
  have hMS_ne : (martingaleSelectionsL2 M ℱ P).Nonempty := by
    obtain ⟨ξ₀, hξ₀⟩ := (hM_ib 0).lpSelections_nonempty (ℱ.le 0)
    obtain ⟨f₀, hf₀_mart, _, hf₀_lp, hf₀_mem⟩ :=
      hM.exists_martingale_selection_through surjective_inclusionInDoubleDual_non_trivial
        hM_ib 0 hξ₀
    exact ⟨f₀, mem_martingaleSelectionsL2_iff.mpr ⟨hf₀_mart, hf₀_lp, hf₀_mem⟩⟩
  have hmem_𝒢M : ∀ f : martingaleSelectionsL2 M ℱ P,
      (∫ ω', f.1 0 ω' ∂P, Zf f) ∈ 𝒢M := fun f ↦
    ⟨hZf_bi f, f.1, f.2, fun t ↦ (hZf_ae f t).trans (by
      refine Eventually.of_forall fun ω ↦ ?_
      exact (extHilbertIto_apply hB hc (∫ ω', f.1 0 ω' ∂P, Zf f) t ω).symm)⟩
  have h𝒢_ne : 𝒢M.Nonempty := by
    obtain ⟨f₀, hf₀⟩ := hMS_ne
    exact ⟨(∫ ω', f₀ 0 ω' ∂P, Zf ⟨f₀, hf₀⟩), hmem_𝒢M ⟨f₀, hf₀⟩⟩
  have h𝒢_int : ∀ p ∈ 𝒢M, ExtHilbertBrownianIntegrable ℱ P p := fun _ hp ↦ hp.1
  refine ⟨h𝒢_ne, h𝒢_int, fun t ↦ ?_⟩
  have himg_eq :
      {u : Lp H 2 P | ∃ p ∈ 𝒢M, (u : Ω → H) =ᵐ[P] extHilbertIto hB hc p t} =
        {g : Lp H 2 P | ∃ f ∈ martingaleSelectionsL2 M ℱ P, (g : Ω → H) =ᵐ[P] f t} := by
    ext u
    constructor
    · rintro ⟨p, ⟨_, f, hf_ms, hf_eq⟩, hu⟩
      exact ⟨f, hf_ms, hu.trans (hf_eq t).symm⟩
    · rintro ⟨f, hf_ms, hu⟩
      refine ⟨(∫ ω', f 0 ω' ∂P, Zf ⟨f, hf_ms⟩), hmem_𝒢M ⟨f, hf_ms⟩, hu.trans ?_⟩
      filter_upwards [hZf_ae ⟨f, hf_ms⟩ t] with ω hω
      rw [hω, extHilbertIto_apply]
  have hsel_eq : lpSelections (ℱ t) P 2 (M t) =
      lpSelections (ℱ t) P 2 (extSetValuedItoIntegral hB hc 𝒢M t) := by
    rw [hM.lpSelections_two_eq_decomposableClosure_martingaleSelectionsL2
      surjective_inclusionInDoubleDual_non_trivial hM_ib t,
      lpSelections_two_extSetValuedItoIntegral hB hc h𝒢_ne h𝒢_int t, himg_eq]
  exact (lpSelections_eq_iff_ae_eq (ℱ.le t) ENNReal.ofNat_ne_top (hM.1 t)
    (isRandomSet_extSetValuedItoIntegral hB hc h𝒢_ne h𝒢_int t)
    ((hM_ib t).lpSelections_nonempty (ℱ.le t))
    (hsel_eq ▸ (hM_ib t).lpSelections_nonempty (ℱ.le t))).mp hsel_eq

/-- **Remark 3.3 (Reduction to zero-origin representation when $M_0 = \{0\}$ $P$-a.s.)**:
when $M_0 = \{0\}$ $P$-a.s., every $(x, \varphi) \in \mathcal{G}^M$ satisfies $x = 0$, so
$\mathcal{G}^M = \{0\} \times G^M$ where $G^M = \{\varphi : (0, \varphi) \in \mathcal{G}^M\}$, and
$$\int_\Theta^t \mathcal{G}^M\,dB_\tau = \int_0^t G^M\,dB_\tau \quad P\text{-a.s.},$$
recovering Kisielewicz's representation (Theorem 2.3). -/
theorem remark_3_3_zero_origin_reduction [IsProbabilityMeasure P]
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (hmeas : ∀ t, StronglyMeasurable (fun ω (i : ι) ↦ B i t ω))
    (hnat : ∀ T : ℝ≥0,
      ℱ T ≤ (Filtration.natural (fun u ω (i : ι) ↦ B i u ω) hmeas).nullAugment P T)
    {M : ℝ≥0 → Ω → Set H} (hM : IsSetValuedMartingale M ℱ P)
    (hM_ib : ∀ t : ℝ≥0, IsIntegrablyBounded (ℱ t) P 2 (M t))
    (hM0 : M 0 =ᵐ[P] fun _ ↦ {(0 : H)}) :
    let 𝒢M : Set (H × (ι → ℝ≥0 → Ω → H)) :=
      {p | ExtHilbertBrownianIntegrable ℱ P p ∧
        ∃ f ∈ martingaleSelectionsL2 M ℱ P, ∀ t : ℝ≥0, f t =ᵐ[P] extHilbertIto hB hc p t}
    let GM : Set (ι → ℝ≥0 → Ω → H) := {φ | ((0 : H), φ) ∈ 𝒢M}
    (𝒢M = ({(0 : H)} : Set H) ×ˢ GM) ∧
      GM.Nonempty ∧
      (∀ Z ∈ GM, ∀ i, HilbertBrownianIntegrable ℱ P (Z i)) ∧
      (∀ t : ℝ≥0, extSetValuedItoIntegral hB hc 𝒢M t = setValuedItoIntegral hB hc GM t) ∧
      (∀ t : ℝ≥0, M t =ᵐ[P] setValuedItoIntegral hB hc GM t) := by
  intro 𝒢M GM
  obtain ⟨h𝒢_ne, h𝒢_int, hM_rep⟩ :=
    theorem_3_2_non_trivial_martingale_representation hB hc hmeas hnat hM hM_ib
  have hx_zero : ∀ p ∈ 𝒢M, p.1 = 0 := by
    rintro ⟨x, φ⟩ ⟨hφ_int, f, hf_ms, hf_eq⟩
    have hf0_M : f 0 =ᵐ[P] fun _ ↦ (0 : H) := by
      filter_upwards [(mem_martingaleSelectionsL2_iff.mp hf_ms).2.2 0, hM0] with ω h1 h2
      rw [h2, mem_singleton_iff] at h1; exact h1
    have hito0 : hB.multiHilbertIto hc φ 0 =ᵐ[P] fun _ ↦ (0 : H) :=
      multiHilbertIto_zero_time_ae_eq_nt hB hc hφ_int
    obtain ⟨ω₀, h1, h2, h3⟩ := ((hf_eq 0).and (hf0_M.and hito0)).exists
    rw [extHilbertIto_apply] at h1
    dsimp only at h1 h2 h3
    rw [h2, h3, add_zero] at h1
    exact h1.symm
  have hprod : 𝒢M = ({(0 : H)} : Set H) ×ˢ GM := by
    ext ⟨x, φ⟩
    simp only [Set.mem_prod, mem_singleton_iff, GM]
    constructor
    · intro hp
      have hx0 : x = 0 := hx_zero (x, φ) hp
      subst hx0
      exact ⟨rfl, hp⟩
    · rintro ⟨rfl, hp⟩
      exact hp
  have hGM_ne : GM.Nonempty := by
    rcases h𝒢_ne with ⟨⟨x, φ⟩, hp⟩
    have hx0 : x = 0 := hx_zero (x, φ) hp
    subst hx0
    exact ⟨φ, hp⟩
  have hGM_int : ∀ Z ∈ GM, ∀ i, HilbertBrownianIntegrable ℱ P (Z i) := fun Z hZ i ↦
    (h𝒢_int (0, Z) hZ) i
  have hint_eq : ∀ t : ℝ≥0,
      extSetValuedItoIntegral hB hc 𝒢M t = setValuedItoIntegral hB hc GM t := fun t ↦ by
    rw [hprod]
    exact extSetValuedItoIntegral_zero_singleton_prod hB hc GM t
  refine ⟨hprod, hGM_ne, hGM_int, hint_eq, fun t ↦ ?_⟩
  rw [← hint_eq t]
  exact hM_rep t

/-- **Corollary 3.1 (`\label{eq:3.6}`, Non-singleton initial set-valued submartingale
representation)**: let $F = (F_t)_{t \ge 0}$ satisfy all assumptions of Theorem 3.1 except that
$F_0$ is allowed to be non-singleton (i.e., $F$ is an $L^2$-integrably bounded set-valued
$\mathbb{F}$-submartingale admitting a Castaing representation
$F_t(\omega) = \mathrm{cl}\{f_t^k(\omega) : k \in \mathbb{N}\}$ with
$E[f_t^k \mid \mathcal{F}_s] \in S_{F_s}^2(\mathcal{F}_s)$ for all $s < t$ and $k \in \mathbb{N}$).
Then there exists a nonempty family $\mathcal{G} \subseteq \mathscr{L}_{\mathbb{F}}^2(H)$ such
that for every $t \ge 0$,
$$F_t = \int_\Theta^t \mathcal{G}\,dB_\tau \quad P\text{-a.s.}$$ -/
theorem corollary_3_1_non_singleton_submartingale_representation [IsProbabilityMeasure P]
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (hmeas : ∀ t, StronglyMeasurable (fun ω (i : ι) ↦ B i t ω))
    (hnat : ∀ T : ℝ≥0,
      ℱ T ≤ (Filtration.natural (fun u ω (i : ι) ↦ B i u ω) hmeas).nullAugment P T)
    {F : ℝ≥0 → Ω → Set H} (hF : IsSetValuedSubmartingale F ℱ P)
    (hF_ib : ∀ t : ℝ≥0, IsIntegrablyBounded (ℱ t) P 2 (F t))
    (f : ℝ≥0 → ℕ → Ω → H)
    (hf_lp : ∀ t k, MemLp (f t k) 2 P)
    (hf_sm : ∀ t k, StronglyMeasurable[ℱ t] (f t k))
    (hf_cl : ∀ t ω, F t ω = closure (Set.range fun k ↦ f t k ω))
    (hf_ce : ∀ s t : ℝ≥0, s < t → ∀ k : ℕ,
      ∃ g ∈ lpSelections (ℱ s) P 2 (F s), P[f t k | ℱ s] =ᵐ[P] g) :
    ∃ 𝒢 : Set (H × (ι → ℝ≥0 → Ω → H)),
      𝒢.Nonempty ∧ (∀ p ∈ 𝒢, ExtHilbertBrownianIntegrable ℱ P p) ∧
      ∀ t : ℝ≥0, F t =ᵐ[P] extSetValuedItoIntegral hB hc 𝒢 t := by
  refine hF.exists_extSetValuedItoIntegral_ae_eq hB hc hmeas hnat hF_ib fun t ↦
    ⟨f t, hf_lp t, hf_sm t, hf_cl t, fun s hst k ↦ ?_⟩
  obtain ⟨g, hg_sel, hce_ae⟩ := hf_ce s t hst k
  filter_upwards [hce_ae, hg_sel.2] with ω h1 h2
  rwa [h1]

end Section32NonTrivialInitial

end Papers.arxiv_2312_04006
