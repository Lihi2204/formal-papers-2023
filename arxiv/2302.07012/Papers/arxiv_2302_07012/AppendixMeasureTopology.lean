module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jasper M Everink, Yiqiu Dong, Martin S
   Andersen, "Sparse Bayesian inference with regularized Gaussian distributions *",
   arXiv:2302.07012, https://arxiv.org/abs/2302.07012, DOI:
   https://doi.org/10.1088/1361-6420/acf9c5. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Support

import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain
import TauCeti.MeasureTheory.Measure.Haar.Lipschitz

/-!
# Measure-Theoretic and Topological Lemmas for Regularized Distributions

This module formalizes Appendix B (*Miscellaneous lemmas and proofs*) together with the product
invariance-of-domain step used in Section 2 of Jasper M. Everink, Yiqiu Dong, and Martin S.
Andersen, *Sparse Bayesian Inference with Regularized Gaussian Distributions*
(`arXiv:2302.07012v1`), under standard Lean axioms.

Specifically, we establish:
1. Topological support formulas for pushforward measures along domain-restricted and globally
   continuous maps on second-countable spaces.
2. Preservation of Lebesgue-null subsets of open Euclidean domains under locally Lipschitz maps
   $\Omega \subseteq \mathbb{R}^n \to \mathbb{R}^n$, together with absolute continuity of
   pushforward measures whose preimages on $\Omega$ are contained in locally Lipschitz images.
3. The compact-to-Hausdorff homeomorphism onto the image of a continuous injective sum map
   $(u, v) \mapsto \varphi(u, v) + \psi(u, v)$ on $U \times V$, its identification with the
   Minkowski sum $\varphi_1(U) + \psi_2(V)$ when the summands depend on separate coordinates, and
   concrete counterexamples when variables are shared.
4. Openness and nonemptiness of the image of $\mathrm{int}(U) \times \mathrm{int}(V)$ under a map
   $U \times V \to \mathbb{R}^n$ that is continuous and injective on $U \times V \subseteq
   \mathbb{R}^k \times \mathbb{R}^{n - k}$, proved via Brouwer's invariance of domain.

## Main declarations

- `Papers.arxiv_2302_07012.support_map_eq_closure_image_of_continuousOn`: pushforward support
  identity
  $(\mu.\mathrm{map}\,g).\mathrm{support} = \mathrm{cl}(g(\mu.\mathrm{support}))$ for an
  a.e.-measurable map $g : X \to Y$ continuous on a conull domain
  $D \supseteq \mu.\mathrm{support}$.
- `Papers.arxiv_2302_07012.support_map_eq_closure_image`: global continuous specialization
  $(\mu.\mathrm{map}\,g).\mathrm{support} = \mathrm{cl}(g(\mu.\mathrm{support}))$ on a
  second-countable Borel space.
- `Papers.arxiv_2302_07012.volume_image_eq_zero_of_locallyLipschitzOn`: locally Lipschitz maps
  $f : \mathbb{R}^\iota \to \mathbb{R}^\iota$ on an open set $\Omega$ map Lebesgue-null subsets
  $U \subseteq \Omega$ to Lebesgue-null sets.
- `Papers.arxiv_2302_07012.exists_lipschitz_real_codomain_volume_image_pos`: concrete `Fin 2`
  witness
  showing a $1$-Lipschitz scalar map $\mathbb{R}^2 \to \mathbb{R}$ sends a planar null segment to a
  unit-length interval of positive one-dimensional Lebesgue measure.
- `Papers.arxiv_2302_07012.measure_image_eq_zero_of_locallyLipschitzOn`: any measure
  $\mu \ll \mathrm{Leb}$ assigns zero mass to locally Lipschitz images of Lebesgue-null subsets of
  an open domain $\Omega$.
- `Papers.arxiv_2302_07012.absolutelyContinuous_map_of_preimage_subset_locallyLipschitzOn` and
  `Papers.arxiv_2302_07012.absolutelyContinuous_map_of_range_subset_locallyLipschitzOn`: if
  $p^{-1}(U) \subseteq g(U)$ for all $U \subseteq \Omega$ with $g$ locally Lipschitz on $\Omega$ and
  $\mu \ll \mathrm{Leb}$, then $(\mu.\mathrm{map}\,p)|_\Omega \ll \mathrm{Leb}|_\Omega$ (and
  $\mu.\mathrm{map}\,p \ll \mathrm{Leb}$ when $\mathrm{range}(p) \subseteq \Omega$).
- `Papers.arxiv_2302_07012.sweepingHomeomorph` (with
  `Papers.arxiv_2302_07012.sweepingHomeomorph_def`,
  `Papers.arxiv_2302_07012.sweepingHomeomorph_apply`,
  `Papers.arxiv_2302_07012.coe_sweepingHomeomorph_apply`,
  `Papers.arxiv_2302_07012.sweepingHomeomorph_symm_apply_image`, and
  `Papers.arxiv_2302_07012.add_sweepingHomeomorph_symm_apply`): homeomorphism from a compact
  product
  $U \times V$ onto the image of an injective continuous sum $p \mapsto \varphi(p) + \psi(p)$.
- `Papers.arxiv_2302_07012.image_sweeping_eq_minkowskiSum_of_split`: equality between the image of
  $(u, v) \mapsto \varphi(u, v) + \psi(u, v)$ on $U \times V$ and the Minkowski sum
  $\varphi_1(U) + \psi_2(V)$ when $\varphi(u, v) = \varphi_1(u)$ and $\psi(u, v) = \psi_2(v)$.
- `Papers.arxiv_2302_07012.sweeping_image_ssubset_minkowskiSum_fin_two` and
  `Papers.arxiv_2302_07012.isEmpty_homeomorph_sweeping_minkowskiSum`: counterexamples to the
  literal
  Minkowski-sum codomain $\varphi(U \times V) + \psi(U \times V)$ when $\varphi, \psi$ share
  coordinates.
- `Papers.arxiv_2302_07012.isOpen_and_nonempty_image_interior_prod`: openness, nonemptiness, and
  image
  inclusion for $h(\mathrm{int}(U) \times \mathrm{int}(V))$ in $\mathbb{R}^n$ when $h$ is
  continuous and injective on $U \times V \subseteq \mathbb{R}^k \times \mathbb{R}^{n - k}$.

## Source correspondence

- Lemma B.1 (`\label{lemma:pushforward_support}`, `arXiv:2302.07012v1`, `main.tex:1056–1071`):
  `Papers.arxiv_2302_07012.support_map_eq_closure_image_of_continuousOn` and
  `Papers.arxiv_2302_07012.support_map_eq_closure_image`.
- Lemma B.2 (`\label{lemma:locally_Lipschitz_null_sets}`, `arXiv:2302.07012v1`,
  `main.tex:1073–1087`): `Papers.arxiv_2302_07012.volume_image_eq_zero_of_locallyLipschitzOn`
  (with
  codomain necessity documented by
  `Papers.arxiv_2302_07012.exists_lipschitz_real_codomain_volume_image_pos`).
- Corollary B.3 (`\label{lemma:locally_Lipschitz_density}`, `arXiv:2302.07012v1`,
  `main.tex:1089–1091`): `Papers.arxiv_2302_07012.measure_image_eq_zero_of_locallyLipschitzOn`,
  `Papers.arxiv_2302_07012.absolutelyContinuous_map_of_preimage_subset_locallyLipschitzOn`, and
  `Papers.arxiv_2302_07012.absolutelyContinuous_map_of_range_subset_locallyLipschitzOn`.
- Lemma B.4 (`\label{lemma:sweeping}`, `arXiv:2302.07012v1`, `main.tex:1093–1098`):
  `Papers.arxiv_2302_07012.sweepingHomeomorph`,
  `Papers.arxiv_2302_07012.image_sweeping_eq_minkowskiSum_of_split`,
  `Papers.arxiv_2302_07012.sweeping_image_ssubset_minkowskiSum_fin_two`, and
  `Papers.arxiv_2302_07012.isEmpty_homeomorph_sweeping_minkowskiSum`.
- Open-image step in the proof of Theorem 2.4 (`\label{thm:low_dimensional}`, `arXiv:2302.07012v1`,
  `main.tex:255–281`): `Papers.arxiv_2302_07012.isOpen_and_nonempty_image_interior_prod`.

## Formalization Notes

1. **Domain-restricted continuity in Lemma B.1 (`arXiv:2302.07012v1`, `main.tex:1057`)**: Lemma B.1
   writes $g : D \subset \mathbb{R}^n \to \mathbb{R}^n$ while pushing forward $\mu$ on
   $\mathbb{R}^n$. For an extension of $g$ to the ambient space, the support identity requires $D$
   to be $\mu$-conull, $\mathrm{supp}(\mu) \subseteq D$, and $g$ to be $\mu$-a.e. measurable, all of
   which are made explicit in
   `Papers.arxiv_2302_07012.support_map_eq_closure_image_of_continuousOn`.
2. **Vector codomain and pushforward direction in Lemma B.2 and Corollary B.3 (`arXiv:2302.07012v1`,
   `main.tex:1074, 1090`)**: Both statements write
   $f : \mathbb{R}^n \to \mathbb{R} \cup \{\infty\}$, whereas the application in Proposition 2.3
   (`main.tex:250`) applies them to the single-valued optimality map
   $z \mapsto z + \Sigma \nabla f(z) : \mathrm{dom}(f) \to \mathbb{R}^n$. A scalar-valued Lipschitz
   map $\mathbb{R}^n \to \mathbb{R}$ for $n \ge 2$ need not map $n$-dimensional null sets to
   $1$-dimensional null sets, as shown by
   `Papers.arxiv_2302_07012.exists_lipschitz_real_codomain_volume_image_pos`. Moreover, Corollary
   B.3
   writes $\mu \circ f \ll \mathrm{Leb}$ (`U \mapsto \mu(f(U))`), which is captured both directly as
   null-image preservation (`Papers.arxiv_2302_07012.measure_image_eq_zero_of_locallyLipschitzOn`)
   and in
   the pushforward form $(\mu.\mathrm{map}\,p)|_\Omega \ll \mathrm{Leb}|_\Omega$ needed when
   $p^{-1}(U) \subseteq g(U)$
   (`Papers.arxiv_2302_07012.absolutelyContinuous_map_of_preimage_subset_locallyLipschitzOn`).
3. **Image vs. Minkowski sum in Lemma B.4 (`arXiv:2302.07012v1`, `main.tex:1094`)**: Lemma B.4
   asserts that an injective map $h(u, v) = \varphi(u, v) + \psi(u, v)$ on compact $U \times V$ is a
   homeomorphism onto the Minkowski sum $\varphi(U, V) + \psi(U, V)$. That codomain equals the image
   $h(U \times V)$ when $\varphi$ depends only on $u$ and $\psi$ only on $v$
   (`Papers.arxiv_2302_07012.image_sweeping_eq_minkowskiSum_of_split`), while in general $h$ is a
   homeomorphism onto its actual image $h(U \times V)$
   (`Papers.arxiv_2302_07012.sweepingHomeomorph`);
   when $\varphi$ and $\psi$ share coordinates, $h(U \times V)$ can be a strict subset of
   $\varphi(U \times V) + \psi(U \times V)$ even when $\mathrm{int}(U)$ and $\mathrm{int}(V)$ are
   nonempty (`Papers.arxiv_2302_07012.sweeping_image_ssubset_minkowskiSum_fin_two`), and no
   homeomorphism
   between $U \times V$ and $\varphi(U \times V) + \psi(U \times V)$ need exist at all
   (`Papers.arxiv_2302_07012.isEmpty_homeomorph_sweeping_minkowskiSum`).
-/

public section

open Filter Function MeasureTheory Metric Module Set
open scoped ENNReal NNReal Pointwise Topology

namespace Papers.arxiv_2302_07012

open ProbabilityTheory

/-! ### Support of pushforward measures -/

section PushforwardSupport

/-- If a measure `μ` on a second-countable topological space `X` vanishes outside `D`, has
topological support contained in `D`, and `g : X → Y` into an opens-measurable space `Y` is
continuous on `D` and `μ`-a.e. measurable, then the topological support of `μ.map g` is the closure
of `g '' μ.support`. -/
theorem support_map_eq_closure_image_of_continuousOn {X Y : Type*}
    [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {μ : Measure X} {D : Set X} {g : X → Y}
    (hD : μ Dᶜ = 0) (hsupp : μ.support ⊆ D) (hg : ContinuousOn g D) (hgm : AEMeasurable g μ) :
    (μ.map g).support = closure (g '' μ.support) := by
  apply Subset.antisymm
  · apply Measure.support_subset_of_isClosed isClosed_closure
    exact (ae_map_iff hgm isClosed_closure.measurableSet).2 <|
      (eventually_mem_set.mpr μ.support_mem_ae).mono fun x hx ↦
        subset_closure (mem_image_of_mem g hx)
  · refine closure_minimal ?_ Measure.isClosed_support
    rintro _ ⟨x, hx, rfl⟩
    rw [Measure.support_eq_forall_isOpen]
    intro U hxU hU
    rw [Measure.map_apply_of_aemeasurable hgm hU.measurableSet]
    obtain ⟨V, hVopen, hxV, hVD⟩ :=
      mem_nhdsWithin.mp (hg x (hsupp hx) (hU.mem_nhds hxU))
    have hVpos : 0 < μ V := (Measure.mem_support_iff_forall x).mp hx V (hVopen.mem_nhds hxV)
    have hVsub : V ⊆ V ∩ D ∪ Dᶜ := fun z hz ↦ by
      by_cases hzD : z ∈ D
      · exact Or.inl ⟨hz, hzD⟩
      · exact Or.inr hzD
    have hVle : μ V ≤ μ (V ∩ D) := by
      calc
        μ V ≤ μ (V ∩ D ∪ Dᶜ) := measure_mono hVsub
        _ ≤ μ (V ∩ D) + μ Dᶜ := measure_union_le (V ∩ D) Dᶜ
        _ = μ (V ∩ D) := by simp [hD]
    exact hVpos.trans_le (hVle.trans (measure_mono hVD))

/-- For a Borel measure `μ` on a second-countable space `X` with measurable open sets and any
continuous map `g : X → Y` into a Borel space `Y`, the topological support of `μ.map g` is the
closure of `g '' μ.support`. -/
theorem support_map_eq_closure_image {X Y : Type*}
    [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (μ : Measure X) {g : X → Y} (hg : Continuous g) :
    (μ.map g).support = closure (g '' μ.support) :=
  support_map_eq_closure_image_of_continuousOn (D := univ) (by simp) (subset_univ _)
    hg.continuousOn hg.measurable.aemeasurable

end PushforwardSupport

/-! ### Locally Lipschitz maps and Lebesgue-null sets -/

section LocallyLipschitzNull

/-- A map `f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι` that is locally Lipschitz on an open set
`Ω` sends every Lebesgue-null subset `U ⊆ Ω` to a Lebesgue-null set. -/
theorem volume_image_eq_zero_of_locallyLipschitzOn {ι : Type*} [Fintype ι]
    {Ω U : Set (EuclideanSpace ℝ ι)} {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hΩ : IsOpen Ω) (hf : LocallyLipschitzOn Ω f) (hUΩ : U ⊆ Ω) (hU : volume U = 0) :
    volume (f '' U) = 0 := by
  have hball : ∀ x ∈ Ω, ∃ r > (0 : ℝ), ball x r ⊆ Ω ∧ ∃ K, LipschitzOnWith K f (ball x r) := by
    intro x hx
    obtain ⟨K, t, ht, hKt⟩ := hf hx
    rw [hΩ.nhdsWithin_eq hx] at ht
    obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem ht (hΩ.mem_nhds hx))
    exact ⟨r, hr, fun y hy ↦ (hrsub hy).2, K, hKt.mono fun y hy ↦ (hrsub hy).1⟩
  choose r hr_pos hr_sub K hK using hball
  obtain ⟨S, hScount, hScover⟩ :=
    (HereditarilyLindelofSpace.isLindelof Ω).elim_nhds_subcover'
      (fun x hx ↦ ball x (r x hx)) (fun x hx ↦ ball_mem_nhds x (hr_pos x hx))
  have hΩeq : (⋃ x ∈ S, ball (x : Ω).1 (r x.1 x.2)) = Ω :=
    Subset.antisymm (iUnion₂_subset fun x _ ↦ hr_sub x.1 x.2) hScover
  have hUcover : f '' U ⊆ ⋃ x : S, f '' (U ∩ ball x.1.1 (r x.1.1 x.1.2)) := by
    rintro _ ⟨u, hu, rfl⟩
    have hu_mem : u ∈ ⋃ x ∈ S, ball (x : Ω).1 (r x.1 x.2) := hΩeq.symm ▸ hUΩ hu
    obtain ⟨x, hxS, hux⟩ := mem_iUnion₂.mp hu_mem
    exact mem_iUnion.mpr ⟨⟨x, hxS⟩, ⟨u, ⟨hu, hux⟩, rfl⟩⟩
  have : Countable S := hScount.to_subtype
  refine measure_mono_null hUcover (measure_iUnion_null fun x ↦ ?_)
  exact (hK x.1.1 x.1.2).mono inter_subset_right |>.addHaar_image_eq_zero volume volume le_rfl
    (measure_mono_null inter_subset_left hU)

/-- On `EuclideanSpace ℝ (Fin 2)`, the coordinate projection `x ↦ x 1` is `1`-Lipschitz (hence
locally Lipschitz) on `univ` and the vertical unit segment `{x | x 0 = 0 ∧ x 1 ∈ [0, 1]}` has
two-dimensional Lebesgue measure `0`, whereas its image `[0, 1]` has one-dimensional Lebesgue
measure `1 > 0`. -/
theorem exists_lipschitz_real_codomain_volume_image_pos :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (U : Set (EuclideanSpace ℝ (Fin 2))),
      (∀ x, f x = x 1) ∧
      U = {x | x 0 = 0 ∧ x 1 ∈ Icc (0 : ℝ) 1} ∧
      LipschitzOnWith 1 f univ ∧
      LocallyLipschitzOn univ f ∧
      volume U = 0 ∧
      volume (f '' U) = 1 ∧
      0 < volume (f '' U) := by
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 1
  let U : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 = 0 ∧ x 1 ∈ Icc (0 : ℝ) 1}
  have hf_lip : LipschitzWith 1 f := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    simpa [f, Real.dist_eq, dist_eq_norm] using PiLp.norm_apply_le (x - y) 1
  let H : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) :=
    LinearMap.ker (EuclideanSpace.proj (0 : Fin 2)).toLinearMap
  have hH_ne : H ≠ ⊤ := by
    intro htop
    have hmem : WithLp.toLp 2 ![(1 : ℝ), 0] ∈ H := htop ▸ Submodule.mem_top
    simp [H, EuclideanSpace.proj] at hmem
  have hU_null : volume U = 0 := by
    refine measure_mono_null ?_ (Measure.addHaar_submodule volume H hH_ne)
    intro x hx
    simpa [H, EuclideanSpace.proj] using hx.1
  have himg : f '' U = Icc (0 : ℝ) 1 := by
    ext t
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx.2
    · intro ht
      exact ⟨WithLp.toLp 2 ![0, t], ⟨rfl, ht⟩, rfl⟩
  have hvol_img : volume (f '' U) = 1 := by
    rw [himg, Real.volume_Icc]
    norm_num
  exact ⟨f, U, fun _ ↦ rfl, rfl, lipschitzOnWith_univ.mpr hf_lip,
    hf_lip.locallyLipschitz.locallyLipschitzOn, hU_null, hvol_img, by simp [hvol_img]⟩

/-- If `μ` is absolutely continuous with respect to Lebesgue measure on `EuclideanSpace ℝ ι` and
`g` is locally Lipschitz on an open set `Ω`, then `μ (g '' U) = 0` for every Lebesgue-null subset
`U ⊆ Ω`. -/
theorem measure_image_eq_zero_of_locallyLipschitzOn {ι : Type*} [Fintype ι]
    {Ω U : Set (EuclideanSpace ℝ ι)} {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {μ : Measure (EuclideanSpace ℝ ι)}
    (hΩ : IsOpen Ω) (hg : LocallyLipschitzOn Ω g) (hμ : μ ≪ volume)
    (hUΩ : U ⊆ Ω) (hU : volume U = 0) :
    μ (g '' U) = 0 :=
  hμ (volume_image_eq_zero_of_locallyLipschitzOn hΩ hg hUΩ hU)

/-- Let `Ω` be an open subset of `EuclideanSpace ℝ ι`, `p` a measurable map, and `g` a map locally
Lipschitz on `Ω` such that `p ⁻¹' U ⊆ g '' U` for every `U ⊆ Ω`. If `μ ≪ volume`, then the
pushforward `μ.map p` restricted to `Ω` is absolutely continuous with respect to `volume`
restricted to `Ω`. -/
theorem absolutelyContinuous_map_of_preimage_subset_locallyLipschitzOn {ι : Type*} [Fintype ι]
    {Ω : Set (EuclideanSpace ℝ ι)} {p g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {μ : Measure (EuclideanSpace ℝ ι)}
    (hΩ : IsOpen Ω) (hp : Measurable p) (hg : LocallyLipschitzOn Ω g)
    (hsub : ∀ U ⊆ Ω, p ⁻¹' U ⊆ g '' U) (hμ : μ ≪ volume) :
    (μ.map p).restrict Ω ≪ volume.restrict Ω := by
  refine Measure.AbsolutelyContinuous.mk fun s hs hvol ↦ ?_
  rw [Measure.restrict_apply hs] at hvol ⊢
  rw [Measure.map_apply hp (hs.inter hΩ.measurableSet)]
  exact measure_mono_null (hsub (s ∩ Ω) inter_subset_right)
    (measure_image_eq_zero_of_locallyLipschitzOn hΩ hg hμ inter_subset_right hvol)

/-- Under the hypotheses of `absolutelyContinuous_map_of_preimage_subset_locallyLipschitzOn`, if in
addition `range p ⊆ Ω`, then `μ.map p` is absolutely continuous with respect to both
`volume.restrict Ω` and `volume`. -/
theorem absolutelyContinuous_map_of_range_subset_locallyLipschitzOn {ι : Type*} [Fintype ι]
    {Ω : Set (EuclideanSpace ℝ ι)} {p g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {μ : Measure (EuclideanSpace ℝ ι)}
    (hΩ : IsOpen Ω) (hp : Measurable p) (hg : LocallyLipschitzOn Ω g)
    (hsub : ∀ U ⊆ Ω, p ⁻¹' U ⊆ g '' U) (hrange : range p ⊆ Ω) (hμ : μ ≪ volume) :
    μ.map p ≪ volume.restrict Ω ∧ μ.map p ≪ volume := by
  have hrest : (μ.map p).restrict Ω = μ.map p := by
    ext s hs
    rw [Measure.restrict_apply hs, Measure.map_apply hp (hs.inter hΩ.measurableSet),
      Measure.map_apply hp hs]
    congr 1
    ext x
    exact ⟨fun hx ↦ hx.1, fun hx ↦ ⟨hx, hrange (mem_range_self x)⟩⟩
  have hac_rest : μ.map p ≪ volume.restrict Ω :=
    hrest ▸ absolutelyContinuous_map_of_preimage_subset_locallyLipschitzOn hΩ hp hg hsub hμ
  exact ⟨hac_rest, hac_rest.trans (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)⟩

end LocallyLipschitzNull

/-! ### Sweeping homeomorphism and Minkowski-sum analysis -/

section Sweeping

/-- Given compact sets `U ⊆ E₁` and `V ⊆ E₂` and maps `φ, ψ : E₁ × E₂ → F` into a Hausdorff space
`F` equipped with addition such that `p ↦ φ p + ψ p` is continuous and injective on `U ×ˢ V`, the
induced bijection from `↥(U ×ˢ V)` onto its image `↥((fun p ↦ φ p + ψ p) '' (U ×ˢ V))` is a
homeomorphism. -/
noncomputable def sweepingHomeomorph {E₁ E₂ F : Type*}
    [TopologicalSpace E₁] [TopologicalSpace E₂] [TopologicalSpace F] [T2Space F] [Add F]
    {U : Set E₁} {V : Set E₂} {φ ψ : E₁ × E₂ → F}
    (hU : IsCompact U) (hV : IsCompact V)
    (hcont : ContinuousOn (fun p ↦ φ p + ψ p) (U ×ˢ V))
    (hinj : InjOn (fun p ↦ φ p + ψ p) (U ×ˢ V)) :
    ↥(U ×ˢ V) ≃ₜ ↥((fun p ↦ φ p + ψ p) '' (U ×ˢ V)) :=
  have : CompactSpace ↥(U ×ˢ V) := isCompact_iff_compactSpace.mp (hU.prod hV)
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.Set.imageOfInjOn (fun p ↦ φ p + ψ p) (U ×ˢ V) hinj)
    (continuousOn_iff_continuous_domRestrict.mp hcont |> continuous_induced_rng.mpr)

theorem sweepingHomeomorph_def {E₁ E₂ F : Type*}
    [TopologicalSpace E₁] [TopologicalSpace E₂] [TopologicalSpace F] [T2Space F] [Add F]
    {U : Set E₁} {V : Set E₂} {φ ψ : E₁ × E₂ → F}
    (hU : IsCompact U) (hV : IsCompact V)
    (hcont : ContinuousOn (fun p ↦ φ p + ψ p) (U ×ˢ V))
    (hinj : InjOn (fun p ↦ φ p + ψ p) (U ×ˢ V)) :
    (sweepingHomeomorph hU hV hcont hinj).toEquiv =
      Equiv.Set.imageOfInjOn (fun p ↦ φ p + ψ p) (U ×ˢ V) hinj := by
  simp [sweepingHomeomorph]

@[simp, grind =]
theorem sweepingHomeomorph_apply {E₁ E₂ F : Type*}
    [TopologicalSpace E₁] [TopologicalSpace E₂] [TopologicalSpace F] [T2Space F] [Add F]
    {U : Set E₁} {V : Set E₂} {φ ψ : E₁ × E₂ → F}
    (hU : IsCompact U) (hV : IsCompact V)
    (hcont : ContinuousOn (fun p ↦ φ p + ψ p) (U ×ˢ V))
    (hinj : InjOn (fun p ↦ φ p + ψ p) (U ×ˢ V))
    (x : ↥(U ×ˢ V)) :
    sweepingHomeomorph hU hV hcont hinj x = ⟨φ x.1 + ψ x.1, mem_image_of_mem _ x.2⟩ :=
  DFunLike.congr_fun (sweepingHomeomorph_def hU hV hcont hinj) x

theorem coe_sweepingHomeomorph_apply {E₁ E₂ F : Type*}
    [TopologicalSpace E₁] [TopologicalSpace E₂] [TopologicalSpace F] [T2Space F] [Add F]
    {U : Set E₁} {V : Set E₂} {φ ψ : E₁ × E₂ → F}
    (hU : IsCompact U) (hV : IsCompact V)
    (hcont : ContinuousOn (fun p ↦ φ p + ψ p) (U ×ˢ V))
    (hinj : InjOn (fun p ↦ φ p + ψ p) (U ×ˢ V))
    (x : ↥(U ×ˢ V)) :
    ((sweepingHomeomorph hU hV hcont hinj x : ↥((fun p ↦ φ p + ψ p) '' (U ×ˢ V))) : F) =
      φ x.1 + ψ x.1 := by
  simp [sweepingHomeomorph_apply]

@[simp]
theorem sweepingHomeomorph_symm_apply_image {E₁ E₂ F : Type*}
    [TopologicalSpace E₁] [TopologicalSpace E₂] [TopologicalSpace F] [T2Space F] [Add F]
    {U : Set E₁} {V : Set E₂} {φ ψ : E₁ × E₂ → F}
    (hU : IsCompact U) (hV : IsCompact V)
    (hcont : ContinuousOn (fun p ↦ φ p + ψ p) (U ×ˢ V))
    (hinj : InjOn (fun p ↦ φ p + ψ p) (U ×ˢ V))
    (x : ↥(U ×ˢ V)) :
    (sweepingHomeomorph hU hV hcont hinj).symm ⟨φ x.1 + ψ x.1, mem_image_of_mem _ x.2⟩ = x := by
  rw [← sweepingHomeomorph_apply hU hV hcont hinj x]
  exact (sweepingHomeomorph hU hV hcont hinj).symm_apply_apply x

@[simp]
theorem add_sweepingHomeomorph_symm_apply {E₁ E₂ F : Type*}
    [TopologicalSpace E₁] [TopologicalSpace E₂] [TopologicalSpace F] [T2Space F] [Add F]
    {U : Set E₁} {V : Set E₂} {φ ψ : E₁ × E₂ → F}
    (hU : IsCompact U) (hV : IsCompact V)
    (hcont : ContinuousOn (fun p ↦ φ p + ψ p) (U ×ˢ V))
    (hinj : InjOn (fun p ↦ φ p + ψ p) (U ×ˢ V))
    (y : ↥((fun p ↦ φ p + ψ p) '' (U ×ˢ V))) :
    φ ((sweepingHomeomorph hU hV hcont hinj).symm y).1 +
        ψ ((sweepingHomeomorph hU hV hcont hinj).symm y).1 = y.1 := by
  rw [← coe_sweepingHomeomorph_apply hU hV hcont hinj]
  exact congrArg Subtype.val ((sweepingHomeomorph hU hV hcont hinj).apply_symm_apply y)

/-- When `φ (u, v) = φ₁ u` depends only on the first coordinate and `ψ (u, v) = ψ₂ v` depends only
on the second coordinate, the image of `p ↦ φ p + ψ p` on `U ×ˢ V` coincides with the Minkowski sum
`(φ₁ '' U) + (ψ₂ '' V)`. -/
theorem image_sweeping_eq_minkowskiSum_of_split {E₁ E₂ F : Type*} [Add F]
    {U : Set E₁} {V : Set E₂} {φ ψ : E₁ × E₂ → F} {φ₁ : E₁ → F} {ψ₂ : E₂ → F}
    (hφ : ∀ u v, φ (u, v) = φ₁ u) (hψ : ∀ u v, ψ (u, v) = ψ₂ v) :
    (fun p ↦ φ p + ψ p) '' (U ×ˢ V) = (φ₁ '' U) + (ψ₂ '' V) := by
  ext z
  simp only [mem_image, mem_prod, Prod.exists, Set.mem_add]
  constructor
  · rintro ⟨u, v, ⟨hu, hv⟩, rfl⟩
    rw [hφ, hψ]
    exact ⟨φ₁ u, ⟨u, hu, rfl⟩, ψ₂ v, ⟨v, hv, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩
    refine ⟨u, v, ⟨hu, hv⟩, ?_⟩
    rw [hφ, hψ]

/-- On compact intervals `U = V = [0, 1]` with nonempty interiors, the maps
`φ (u, v) = (u, 0)` and `ψ (u, v) = (0, u + v)` into `EuclideanSpace ℝ (Fin 2)` are continuous and
their sum `(u, v) ↦ (u, u + v)` is injective on `U ×ˢ V`, yet the image of `φ + ψ` is a strict
proper subset of the Minkowski sum `(φ '' (U ×ˢ V)) + (ψ '' (U ×ˢ V))`. -/
theorem sweeping_image_ssubset_minkowskiSum_fin_two :
    let U : Set ℝ := Icc 0 1
    let V : Set ℝ := Icc 0 1
    let φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun p ↦ WithLp.toLp 2 ![p.1, 0]
    let ψ : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun p ↦ WithLp.toLp 2 ![0, p.1 + p.2]
    IsCompact U ∧ IsCompact V ∧ (interior U).Nonempty ∧ (interior V).Nonempty ∧
      Continuous φ ∧ Continuous ψ ∧ InjOn (fun p ↦ φ p + ψ p) (U ×ˢ V) ∧
      (fun p ↦ φ p + ψ p) '' (U ×ˢ V) ⊂ (φ '' (U ×ˢ V)) + (ψ '' (U ×ˢ V)) := by
  intro U V φ ψ
  have hint : (interior (Icc (0 : ℝ) 1)).Nonempty := by
    rw [interior_Icc]
    exact ⟨1 / 2, by norm_num, by norm_num⟩
  have hφ_cont : Continuous φ := by
    refine PiLp.continuous_toLp _ _ |>.comp (continuous_pi fun i ↦ ?_)
    fin_cases i
    · exact continuous_fst
    · exact continuous_const
  have hψ_cont : Continuous ψ := by
    refine PiLp.continuous_toLp _ _ |>.comp (continuous_pi fun i ↦ ?_)
    fin_cases i
    · exact continuous_const
    · exact continuous_fst.add continuous_snd
  have hinj : InjOn (fun p ↦ φ p + ψ p) (U ×ˢ V) := by
    intro p _ q _ hpq
    have h0 : (φ p + ψ p) 0 = (φ q + ψ q) 0 := congrArg (fun x ↦ x 0) hpq
    have h1 : (φ p + ψ p) 1 = (φ q + ψ q) 1 := congrArg (fun x ↦ x 1) hpq
    simp only [φ, ψ, PiLp.add_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, add_zero, zero_add] at h0 h1
    exact Prod.ext h0 (by linarith)
  have hssub : (fun p ↦ φ p + ψ p) '' (U ×ˢ V) ⊂ (φ '' (U ×ˢ V)) + (ψ '' (U ×ˢ V)) := by
    refine ssubset_iff_subset_not_subset.mpr ⟨?_, ?_⟩
    · rintro _ ⟨p, hp, rfl⟩
      exact Set.add_mem_add (mem_image_of_mem φ hp) (mem_image_of_mem ψ hp)
    · intro hsub
      let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
      have hw_mem : w ∈ (φ '' (U ×ˢ V)) + (ψ '' (U ×ˢ V)) := by
        refine ⟨φ (1, 0), ⟨(1, 0), ⟨by norm_num [U], by norm_num [V]⟩, rfl⟩,
          ψ (0, 0), ⟨(0, 0), ⟨by norm_num [U], by norm_num [V]⟩, rfl⟩, ?_⟩
        ext i
        fin_cases i <;> simp [w, φ, ψ]
      obtain ⟨⟨u, v⟩, ⟨_, hv⟩, huv⟩ := hsub hw_mem
      have hu1 : u = 1 := by
        simpa [w, φ, ψ] using congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) huv
      have huv0 : u + v = 0 := by
        simpa [w, φ, ψ] using congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) huv
      have hv_nonneg : 0 ≤ v := hv.1
      linarith
  exact ⟨isCompact_Icc, isCompact_Icc, hint, hint, hφ_cont, hψ_cont, hinj, hssub⟩

/-- On the compact sets `U = {0, 1}` and `V = {0}` in `ℝ`, the maps `φ (u, v) = u` and
`ψ (u, v) = 2 * u` are continuous and `φ + ψ` is injective on `U ×ˢ V`, yet there is no
homeomorphism between `↥(U ×ˢ V)` and the Minkowski sum `↥((φ '' (U ×ˢ V)) + (ψ '' (U ×ˢ V)))`. -/
theorem isEmpty_homeomorph_sweeping_minkowskiSum :
    let U : Set ℝ := {0, 1}
    let V : Set ℝ := {0}
    let φ : ℝ × ℝ → ℝ := fun p ↦ p.1
    let ψ : ℝ × ℝ → ℝ := fun p ↦ 2 * p.1
    IsCompact U ∧ IsCompact V ∧ Continuous φ ∧ Continuous ψ ∧
      InjOn (fun p ↦ φ p + ψ p) (U ×ˢ V) ∧
      IsEmpty (↥(U ×ˢ V) ≃ₜ ↥((φ '' (U ×ˢ V)) + (ψ '' (U ×ˢ V)))) := by
  intro U V φ ψ
  have hU : IsCompact U := (finite_singleton (1 : ℝ) |>.insert 0).isCompact
  have hV : IsCompact V := isCompact_singleton
  have hφ : Continuous φ := continuous_fst
  have hψ : Continuous ψ := continuous_const.mul continuous_fst
  have hinj : InjOn (fun p ↦ φ p + ψ p) (U ×ˢ V) := by
    rintro ⟨u₁, v₁⟩ ⟨_, hv₁⟩ ⟨u₂, v₂⟩ ⟨_, hv₂⟩ heq
    simp only [φ, ψ] at heq
    have hu : u₁ = u₂ := by linarith
    have hv : v₁ = v₂ := by
      simp only [V, mem_singleton_iff] at hv₁ hv₂
      exact hv₁.trans hv₂.symm
    exact Prod.ext hu hv
  refine ⟨hU, hV, hφ, hψ, hinj, ⟨fun e ↦ ?_⟩⟩
  let S : Set ℝ := (φ '' (U ×ˢ V)) + (ψ '' (U ×ˢ V))
  have h00 : ((0 : ℝ), (0 : ℝ)) ∈ U ×ˢ V := ⟨by simp [U], by simp [V]⟩
  have h10 : ((1 : ℝ), (0 : ℝ)) ∈ U ×ˢ V := ⟨by simp [U], by simp [V]⟩
  have hb0 : (0 : ℝ) ∈ S := ⟨φ (0, 0), mem_image_of_mem φ h00, ψ (0, 0), mem_image_of_mem ψ h00,
    by norm_num [φ, ψ]⟩
  have hb1 : (1 : ℝ) ∈ S := ⟨φ (1, 0), mem_image_of_mem φ h10, ψ (0, 0), mem_image_of_mem ψ h00,
    by norm_num [φ, ψ]⟩
  have hb2 : (2 : ℝ) ∈ S := ⟨φ (0, 0), mem_image_of_mem φ h00, ψ (1, 0), mem_image_of_mem ψ h10,
    by norm_num [φ, ψ]⟩
  let y0 : ↥S := ⟨0, hb0⟩
  let y1 : ↥S := ⟨1, hb1⟩
  let y2 : ↥S := ⟨2, hb2⟩
  have hcase (y : ↥S) : ((e.symm y).1 = (0, 0)) ∨ ((e.symm y).1 = (1, 0)) := by
    rcases (e.symm y).2 with ⟨hu, hv⟩
    simp only [U, V, mem_insert_iff, mem_singleton_iff] at hu hv
    rcases hu with hu | hu <;> [left; right] <;> exact Prod.ext hu hv
  have hne01 : y0 ≠ y1 := fun h ↦ by
    have hv : (0 : ℝ) = 1 := congrArg Subtype.val h
    norm_num at hv
  have hne02 : y0 ≠ y2 := fun h ↦ by
    have hv : (0 : ℝ) = 2 := congrArg Subtype.val h
    norm_num at hv
  have hne12 : y1 ≠ y2 := fun h ↦ by
    have hv : (1 : ℝ) = 2 := congrArg Subtype.val h
    norm_num at hv
  rcases hcase y0 with h0 | h0 <;> rcases hcase y1 with h1 | h1 <;> rcases hcase y2 with h2 | h2
  · exact hne01 (e.symm.injective (Subtype.ext (h0.trans h1.symm)))
  · exact hne01 (e.symm.injective (Subtype.ext (h0.trans h1.symm)))
  · exact hne02 (e.symm.injective (Subtype.ext (h0.trans h2.symm)))
  · exact hne12 (e.symm.injective (Subtype.ext (h1.trans h2.symm)))
  · exact hne12 (e.symm.injective (Subtype.ext (h1.trans h2.symm)))
  · exact hne02 (e.symm.injective (Subtype.ext (h0.trans h2.symm)))
  · exact hne01 (e.symm.injective (Subtype.ext (h0.trans h1.symm)))
  · exact hne01 (e.symm.injective (Subtype.ext (h0.trans h1.symm)))

end Sweeping

/-! ### Product invariance of domain for low-dimensional subdifferential parametrizations -/

section ProductInvarianceOfDomain

/-- Let `k ≤ n`, `U ⊆ EuclideanSpace ℝ (Fin k)`, and `V ⊆ EuclideanSpace ℝ (Fin (n - k))` have
nonempty interiors. If `h : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k)) →
EuclideanSpace ℝ (Fin n)` is continuous and injective on `U ×ˢ V`, then the image
`h '' (interior U ×ˢ interior V)` is open, nonempty, and contained in `h '' (U ×ˢ V)`. -/
theorem isOpen_and_nonempty_image_interior_prod {k n : ℕ} (hk : k ≤ n)
    {U : Set (EuclideanSpace ℝ (Fin k))} {V : Set (EuclideanSpace ℝ (Fin (n - k)))}
    {h : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k)) → EuclideanSpace ℝ (Fin n)}
    (hU : (interior U).Nonempty) (hV : (interior V).Nonempty)
    (hcont : ContinuousOn h (U ×ˢ V)) (hinj : InjOn h (U ×ˢ V)) :
    IsOpen (h '' (interior U ×ˢ interior V)) ∧
      (h '' (interior U ×ˢ interior V)).Nonempty ∧
      h '' (interior U ×ˢ interior V) ⊆ h '' (U ×ˢ V) := by
  have hsub : interior U ×ˢ interior V ⊆ U ×ˢ V := prod_mono interior_subset interior_subset
  have hdim :
      finrank ℝ (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k))) =
        finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    simp only [finrank_prod, finrank_euclideanSpace, Fintype.card_fin]
    omega
  exact ⟨(isOpen_interior.prod isOpen_interior).image_of_continuousOn_of_injOn
      (hcont.mono hsub) (hinj.mono hsub) hdim,
    (hU.prod hV).image h, image_mono hsub⟩

end ProductInvarianceOfDomain

end Papers.arxiv_2302_07012
