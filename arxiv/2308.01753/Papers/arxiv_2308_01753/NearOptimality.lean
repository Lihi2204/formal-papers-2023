module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Åsmund Hausken Sande, Johan S. Wind,
   "Minimal Convex Environmental Contours", arXiv:2308.01753, https://arxiv.org/abs/2308.01753.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_01753.Setup

import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Uniform.Sphere.Norm
import TauCeti.Probability.Distributions.Uniform.Sphere.OneDimensional

/-!
# Near-Optimality and Convergence of Optimal Values

Formalization of Section 4.3 of Sande and Wind, *"Minimal Convex Environmental Contours"*
(`arXiv:2308.01753`):

- **Discrete-to-continuous constraint violation bound**: for Lipschitz $C$, any
  $(\mathcal{S}, C)$-valid convex body satisfies $H_K(v) \ge C(v) - \delta (L_C + R(K))$ on all
  of $S^{N-1}$ (`innerSupportFun_ge_sub_dispersion_of_mem_discFeasible`).
- **Contour inflation**: half-space inflation `inflateSet` and its `ConvexBody` packaging
  `inflateBody` under positive spanning, with support-function growth and exact attainment on the
  constraint directions (`innerSupportFun_inflateBody_ge`,
  `innerSupportFun_inflateBody_eq_of_mem`, `meanRadius_inflateBody_univ`), plus positive-spanning
  criteria (`positiveSpan_of_dispersion_lt_sqrt_two`, `positiveSpan_univ`).
- **Spherical positive-projection lower bound and diameter–mean-radius inequality**:
  $\int_{S^{N-1}} \max(\langle v, u \rangle, 0)\,d\sigma(u) \ge \frac{1}{3\sqrt{N}}$
  (`integral_pos_inner_uniformSphereMeasure_ge`) and $L(K) \ge \frac{R_d}{3\sqrt{N}}$ whenever
  $\mathrm{diam}(K) \ge R_d$ (`meanRadius_ge_of_diam_ge`).
- **Universal circumradius bounds on near-optimal sets**: uniform upper bounds on
  $K.\mathrm{circumradius}$ for $K \in \mathcal{D}^\gamma$ (`circumradius_le_of_mem_discNearOpt`)
  and $K \in \mathcal{C}^\gamma$ (`circumradius_le_of_mem_contNearOpt`).
- **Optimal value convergence and near-optimality of inflated discrete contours**:
  two-sided bounds comparing `contOptVal C` and `discOptVal C u w`
  (`contOptVal_sub_discOptVal_le`, `discOptVal_sub_contOptVal_le`), and membership of the
  inflated discrete contour in `contNearOpt C (γ + β)`
  (`inflateBody_mem_contNearOpt_of_mem_discNearOpt`).

## Main declarations

- `innerSupportFun_ge_sub_dispersion_of_mem_discFeasible`
- `inflateSet`, `inflateBody`, `positiveSpan_of_dispersion_lt_sqrt_two`, `positiveSpan_univ`,
  `innerSupportFun_inflateBody_ge`, `innerSupportFun_inflateBody_eq_of_mem`,
  `meanRadius_inflateBody_univ`
- `integral_pos_inner_uniformSphereMeasure_ge`, `meanRadius_ge_of_diam_ge`
- `circumradius_le_of_mem_discNearOpt`, `circumradius_le_of_mem_contNearOpt`
- `contOptVal_sub_discOptVal_le`, `discOptVal_sub_contOptVal_le`,
  `inflateBody_mem_contNearOpt_of_mem_discNearOpt`
  (all in `Papers.arxiv_2308_01753`).

## Source correspondence

Compiled source `main.tex` (`arXiv:2308.01753`):

- Lemma 4.6: `innerSupportFun_ge_sub_dispersion_of_mem_discFeasible`.
- Lemma 4.7: `inflateSet`, `inflateBody`, `coe_subset_inflateSet`,
  `innerSupportFun_inflateBody_ge`, `innerSupportFun_inflateBody_eq_of_mem`,
  `innerSupportFun_inflateBody_univ`, `meanRadius_inflateBody_univ`.
- Lemma 4.8: `integral_pos_inner_uniformSphereMeasure_ge`.
- Lemma 4.9: `meanRadius_ge_of_diam_ge`.
- Lemma 4.10: `circumradius_le_of_mem_discNearOpt`.
- Corollary 4.11: `circumradius_le_of_mem_contNearOpt`.
- Theorem 4.12: `contOptVal_sub_discOptVal_le`,
  `discOptVal_sub_contOptVal_le`.
- Theorem 4.13: `inflateBody_mem_contNearOpt_of_mem_discNearOpt`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric ProbabilityTheory Set
open scoped InnerProductSpace NNReal Pointwise

namespace Papers.arxiv_2308_01753

section ConstraintViolationAndInflation

variable {N m : ℕ}

/-- Every $(\mathrm{range}(u), C)$-valid convex body satisfies
$C(v) - \mathrm{disp}(\mathrm{range}(u))(L_C + R(K)) \le H_K(v)$ for all $v \in S^{N-1}$ when
$C$ is $L_C$-Lipschitz ($L_C \ge 0$). -/
theorem innerSupportFun_ge_sub_dispersion_of_mem_discFeasible [NeZero m]
    {C : sphere (0 : EuclideanSpace ℝ (Fin N)) 1 → ℝ} {L_C : ℝ} (hLC : 0 ≤ L_C)
    (hlip : ∀ x y : sphere (0 : EuclideanSpace ℝ (Fin N)) 1, |C x - C y| ≤ L_C * ‖x.1 - y.1‖)
    {u : Fin m → sphere (0 : EuclideanSpace ℝ (Fin N)) 1}
    {K : ConvexBody (EuclideanSpace ℝ (Fin N))} (hK : K ∈ discFeasible C (Set.range u))
    (v : sphere (0 : EuclideanSpace ℝ (Fin N)) 1) :
    C v - dispersion (Set.range u) * (L_C + K.circumradius) ≤ K.innerSupportFun v.1 := by
  obtain ⟨i, hi⟩ := exists_norm_sub_le_dispersion u v
  have hCu : C v - C (u i) ≤ L_C * dispersion (Set.range u) :=
    (le_abs_self _).trans ((hlip v (u i)).trans (mul_le_mul_of_nonneg_left hi hLC))
  obtain ⟨p, hpK, hp_eq⟩ := K.exists_mem_inner_eq_innerSupportFun (u i).1
  have hdisc : C (u i) ≤ ⟪p, (u i).1⟫_ℝ := (hK (u i) ⟨i, rfl⟩).trans_eq hp_eq.symm
  have hpv : ⟪p, v.1⟫_ℝ ≤ K.innerSupportFun v.1 := K.inner_le_innerSupportFun v.1 hpK
  have hdiff : ⟪p, (u i).1⟫_ℝ - ⟪p, v.1⟫_ℝ ≤ dispersion (Set.range u) * K.circumradius := by
    rw [← inner_sub_right]
    calc ⟪p, (u i).1 - v.1⟫_ℝ
        ≤ ‖p‖ * ‖(u i).1 - v.1‖ := real_inner_le_norm p _
      _ = ‖p‖ * ‖v.1 - (u i).1‖ := by rw [norm_sub_rev]
      _ ≤ K.circumradius * dispersion (Set.range u) :=
        mul_le_mul (K.norm_le_circumradius hpK) hi (norm_nonneg _) K.circumradius_nonneg
      _ = dispersion (Set.range u) * K.circumradius := mul_comm _ _
  linarith

/-- The inflated half-space intersection $\bigcap_{v \in S} \Pi^-(v, H_K(v) + e)$ of a convex
body $K$ with respect to directions $S \subseteq S^{N-1}$ and offset $e \in \mathbb{R}$. -/
def inflateSet (K : ConvexBody (EuclideanSpace ℝ (Fin N)))
    (S : Set (sphere (0 : EuclideanSpace ℝ (Fin N)) 1)) (e : ℝ) :
    Set (EuclideanSpace ℝ (Fin N)) :=
  ⋂ v ∈ S, halfspaceLe v.1 (K.innerSupportFun v.1 + e)

/-- Definitional unfolding of `inflateSet`. -/
theorem inflateSet_def (K : ConvexBody (EuclideanSpace ℝ (Fin N)))
    (S : Set (sphere (0 : EuclideanSpace ℝ (Fin N)) 1)) (e : ℝ) :
    inflateSet K S e = ⋂ v ∈ S, halfspaceLe v.1 (K.innerSupportFun v.1 + e) := rfl

/-- Membership criterion for `inflateSet`. -/
@[simp, grind =]
theorem mem_inflateSet {K : ConvexBody (EuclideanSpace ℝ (Fin N))}
    {S : Set (sphere (0 : EuclideanSpace ℝ (Fin N)) 1)} {e : ℝ}
    {x : EuclideanSpace ℝ (Fin N)} :
    x ∈ inflateSet K S e ↔ ∀ v ∈ S, ⟪v.1, x⟫_ℝ ≤ K.innerSupportFun v.1 + e := by
  simp [inflateSet_def]

/-- For a finite direction family $u$, `inflateSet K (Set.range u) e` coincides with
`BPrime u (fun i ↦ K.innerSupportFun (u i).1 + e)`. -/
theorem inflateSet_range_eq_BPrime (K : ConvexBody (EuclideanSpace ℝ (Fin N)))
    (u : Fin m → sphere (0 : EuclideanSpace ℝ (Fin N)) 1) (e : ℝ) :
    inflateSet K (Set.range u) e = BPrime u (fun i ↦ K.innerSupportFun (u i).1 + e) := by
  ext x
  simp only [mem_inflateSet, mem_BPrime, Set.mem_range, forall_exists_index,
    forall_apply_eq_imp_iff]

/-- Every `inflateSet K S e` is convex. -/
theorem convex_inflateSet (K : ConvexBody (EuclideanSpace ℝ (Fin N)))
    (S : Set (sphere (0 : EuclideanSpace ℝ (Fin N)) 1)) (e : ℝ) :
    Convex ℝ (inflateSet K S e) :=
  convex_iInter fun v ↦ convex_iInter fun _ ↦ convex_halfspaceLe v.1 (K.innerSupportFun v.1 + e)

/-- Every `inflateSet K S e` is closed. -/
theorem isClosed_inflateSet (K : ConvexBody (EuclideanSpace ℝ (Fin N)))
    (S : Set (sphere (0 : EuclideanSpace ℝ (Fin N)) 1)) (e : ℝ) :
    IsClosed (inflateSet K S e) :=
  isClosed_iInter fun v ↦
    isClosed_iInter fun _ ↦ isClosed_halfspaceLe v.1 (K.innerSupportFun v.1 + e)

/-- When $e \ge 0$, the convex body $K$ is contained in `inflateSet K S e`. -/
theorem coe_subset_inflateSet (K : ConvexBody (EuclideanSpace ℝ (Fin N)))
    (S : Set (sphere (0 : EuclideanSpace ℝ (Fin N)) 1)) (e : ℝ) (he : 0 ≤ e) :
    (K : Set (EuclideanSpace ℝ (Fin N))) ⊆ inflateSet K S e := fun x hx ↦
  mem_inflateSet.mpr fun v _ ↦ by
    rw [real_inner_comm]
    exact (K.inner_le_innerSupportFun v.1 hx).trans (le_add_of_nonneg_right he)

/-- When $e \ge 0$, `inflateSet K S e` is nonempty. -/
theorem nonempty_inflateSet (K : ConvexBody (EuclideanSpace ℝ (Fin N)))
    (S : Set (sphere (0 : EuclideanSpace ℝ (Fin N)) 1)) (e : ℝ) (he : 0 ≤ e) :
    (inflateSet K S e).Nonempty :=
  K.nonempty.mono (coe_subset_inflateSet K S e he)

/-- Any point $p \in K$ shifted by $e w$ ($e \ge 0$, $w \in S^{N-1}$) belongs to
`inflateSet K S e`. -/
theorem add_smul_mem_inflateSet (K : ConvexBody (EuclideanSpace ℝ (Fin N)))
    (S : Set (sphere (0 : EuclideanSpace ℝ (Fin N)) 1)) {e : ℝ} (he : 0 ≤ e)
    (w : sphere (0 : EuclideanSpace ℝ (Fin N)) 1) {p : EuclideanSpace ℝ (Fin N)} (hp : p ∈ K) :
    p + e • w.1 ∈ inflateSet K S e := by
  refine mem_inflateSet.mpr fun v _ ↦ ?_
  rw [inner_add_right, real_inner_smul_right]
  have hpv : ⟪v.1, p⟫_ℝ ≤ K.innerSupportFun v.1 := by
    rw [real_inner_comm]; exact K.inner_le_innerSupportFun v.1 hp
  have hvw : ⟪v.1, w.1⟫_ℝ ≤ 1 := by
    simpa [norm_eq_of_mem_sphere v, norm_eq_of_mem_sphere w] using real_inner_le_norm v.1 w.1
  exact add_le_add hpv (mul_le_of_le_one_right he hvw)

/-- When $S \subseteq S^{N-1}$ positively spans $\mathbb{R}^N$, `inflateSet K S e` is compact. -/
theorem isCompact_inflateSet (K : ConvexBody (EuclideanSpace ℝ (Fin N)))
    (S : Set (sphere (0 : EuclideanSpace ℝ (Fin N)) 1)) (e : ℝ)
    (hspan : ∀ w : sphere (0 : EuclideanSpace ℝ (Fin N)) 1, ∃ v ∈ S, 0 < ⟪w.1, v.1⟫_ℝ) :
    IsCompact (inflateSet K S e) := by
  rcases subsingleton_or_nontrivial (EuclideanSpace ℝ (Fin N)) with hsub | hnt
  · exact (Set.toFinite (inflateSet K S e)).isCompact
  · have : CompactSpace (sphere (0 : EuclideanSpace ℝ (Fin N)) 1) :=
      isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
    let U : S → Set (sphere (0 : EuclideanSpace ℝ (Fin N)) 1) := fun v ↦ {w | 0 < ⟪w.1, v.1.1⟫_ℝ}
    have hU_open : ∀ v : S, IsOpen (U v) := fun v ↦
      isOpen_lt continuous_const (continuous_subtype_val.inner continuous_const)
    have hcov : Set.univ ⊆ ⋃ v : S, U v := fun w _ ↦ by
      obtain ⟨v, hv, hwv⟩ := hspan w
      exact Set.mem_iUnion.mpr ⟨⟨v, hv⟩, hwv⟩
    obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hU_open hcov
    obtain ⟨w₀, hw₀⟩ :=
      (NormedSpace.sphere_nonempty (E := EuclideanSpace ℝ (Fin N))).mpr (zero_le_one : (0 : ℝ) ≤ 1)
    have ht_ne : t.Nonempty := by
      have hw₀_mem := ht (Set.mem_univ ⟨w₀, hw₀⟩)
      simp only [Set.mem_iUnion] at hw₀_mem
      obtain ⟨v, hv, _⟩ := hw₀_mem
      exact ⟨v, hv⟩
    let eqv := t.equivFin
    let u' : Fin t.card → sphere (0 : EuclideanSpace ℝ (Fin N)) 1 := fun i ↦ (eqv.symm i).1.1
    have hu'_mem : ∀ i, u' i ∈ S := fun i ↦ (eqv.symm i).1.2
    have hspan' : ∀ w : sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
        ∃ i : Fin t.card, 0 < ⟪w.1, (u' i).1⟫_ℝ := fun w ↦ by
      have hw_mem := ht (Set.mem_univ w)
      simp only [Set.mem_iUnion] at hw_mem
      obtain ⟨v, hv, hwv⟩ := hw_mem
      refine ⟨eqv ⟨v, hv⟩, ?_⟩
      simpa [u', U] using hwv
    have hsub_B : inflateSet K S e ⊆ BPrime u' (fun i ↦ K.innerSupportFun (u' i).1 + e) := by
      intro x hx
      rw [mem_BPrime]
      intro i
      exact (mem_inflateSet.mp hx) (u' i) (hu'_mem i)
    have hB_cpt : IsCompact (BPrime u' (fun i ↦ K.innerSupportFun (u' i).1 + e)) :=
      isCompact_BPrime u' _ hspan'
    exact Metric.isCompact_of_isClosed_isBounded (isClosed_inflateSet K S e)
      (hB_cpt.isBounded.subset hsub_B)

/-- Every finite direction grid with $\mathrm{disp}(\mathrm{range}(u)) < \sqrt{2}$ positively
spans $\mathbb{R}^N$. -/
theorem positiveSpan_of_dispersion_lt_sqrt_two [NeZero m]
    {u : Fin m → sphere (0 : EuclideanSpace ℝ (Fin N)) 1}
    (hδ : dispersion (Set.range u) < Real.sqrt 2)
    (w : sphere (0 : EuclideanSpace ℝ (Fin N)) 1) :
    ∃ i : Fin m, 0 < ⟪w.1, (u i).1⟫_ℝ := by
  obtain ⟨i, hi⟩ := exists_norm_sub_le_dispersion u w
  have hlt : ‖w.1 - (u i).1‖ < Real.sqrt 2 := hi.trans_lt hδ
  have hsq : ‖w.1 - (u i).1‖ ^ 2 < 2 := by
    have h1 := sq_lt_sq' (by linarith [norm_nonneg (w.1 - (u i).1)]) hlt
    rwa [Real.sq_sqrt (by norm_num)] at h1
  rw [norm_sub_sq_real, norm_eq_of_mem_sphere w, norm_eq_of_mem_sphere (u i)] at hsq
  simp only [one_pow] at hsq
  exact ⟨i, by linarith⟩

/-- Range-membership form of `positiveSpan_of_dispersion_lt_sqrt_two`. -/
theorem positiveSpan_range_of_dispersion_lt_sqrt_two [NeZero m]
    {u : Fin m → sphere (0 : EuclideanSpace ℝ (Fin N)) 1}
    (hδ : dispersion (Set.range u) < Real.sqrt 2)
    (w : sphere (0 : EuclideanSpace ℝ (Fin N)) 1) :
    ∃ v ∈ Set.range u, 0 < ⟪w.1, v.1⟫_ℝ := by
  obtain ⟨i, hi⟩ := positiveSpan_of_dispersion_lt_sqrt_two hδ w
  exact ⟨u i, ⟨i, rfl⟩, hi⟩

/-- Any finite direction grid in positive dimension satisfying
$\mathrm{disp}(\mathrm{range}(u)) \le \frac{1}{10\sqrt{N}}$ positively spans $\mathbb{R}^N$. -/
theorem positiveSpan_range_of_dispersion_le [NeZero N] [NeZero m]
    {u : Fin m → sphere (0 : EuclideanSpace ℝ (Fin N)) 1}
    (hδ : dispersion (Set.range u) ≤ 1 / (10 * Real.sqrt N))
    (w : sphere (0 : EuclideanSpace ℝ (Fin N)) 1) :
    ∃ v ∈ Set.range u, 0 < ⟪w.1, v.1⟫_ℝ := by
  have h1 : (1 : ℝ) ≤ Real.sqrt N :=
    Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (NeZero.ne N)))
  have hle : 1 / (10 * Real.sqrt N) ≤ 1 / 10 :=
    div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
  have hlt : (1 : ℝ) / 10 < Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  exact positiveSpan_range_of_dispersion_lt_sqrt_two ((hδ.trans hle).trans_lt hlt) w

/-- The entire unit sphere positively spans $\mathbb{R}^N$. -/
theorem positiveSpan_univ (w : sphere (0 : EuclideanSpace ℝ (Fin N)) 1) :
    ∃ v ∈ (Set.univ : Set (sphere (0 : EuclideanSpace ℝ (Fin N)) 1)), 0 < ⟪w.1, v.1⟫_ℝ :=
  ⟨w, Set.mem_univ w, by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere w, one_pow]
    exact zero_lt_one⟩

/-- The inflated convex body `inflateBody K S e he hspan` corresponding to `inflateSet K S e`. -/
def inflateBody (K : ConvexBody (EuclideanSpace ℝ (Fin N)))
    (S : Set (sphere (0 : EuclideanSpace ℝ (Fin N)) 1)) (e : ℝ) (he : 0 ≤ e)
    (hspan : ∀ w : sphere (0 : EuclideanSpace ℝ (Fin N)) 1, ∃ v ∈ S, 0 < ⟪w.1, v.1⟫_ℝ) :
    ConvexBody (EuclideanSpace ℝ (Fin N)) where
  carrier := inflateSet K S e
  convex' := convex_inflateSet K S e
  isCompact' := isCompact_inflateSet K S e hspan
  nonempty' := nonempty_inflateSet K S e he

section InflateBodyProps

variable {K : ConvexBody (EuclideanSpace ℝ (Fin N))}
variable {S : Set (sphere (0 : EuclideanSpace ℝ (Fin N)) 1)} {e : ℝ} {he : 0 ≤ e}
variable {hspan : ∀ w : sphere (0 : EuclideanSpace ℝ (Fin N)) 1, ∃ v ∈ S, 0 < ⟪w.1, v.1⟫_ℝ}

/-- Definitional unfolding of `inflateBody`. -/
theorem inflateBody_def :
    (inflateBody K S e he hspan : Set (EuclideanSpace ℝ (Fin N))) = inflateSet K S e := rfl

/-- Underlying set of `inflateBody`. -/
@[simp, grind =]
theorem coe_inflateBody :
    (inflateBody K S e he hspan : Set (EuclideanSpace ℝ (Fin N))) = inflateSet K S e := rfl

/-- Membership criterion for `inflateBody`. -/
@[simp, grind =]
theorem mem_inflateBody {x : EuclideanSpace ℝ (Fin N)} :
    x ∈ inflateBody K S e he hspan ↔ ∀ v ∈ S, ⟪v.1, x⟫_ℝ ≤ K.innerSupportFun v.1 + e :=
  mem_inflateSet

/-- `K ≤ inflateBody K S e he hspan` whenever $e \ge 0$. -/
theorem le_inflateBody : K ≤ inflateBody K S e he hspan := coe_subset_inflateSet K S e he

/-- Lower bound $H_K(w) + e \le H_{K^e}(w)$ for every unit direction $w \in S^{N-1}$. -/
theorem innerSupportFun_inflateBody_ge (w : sphere (0 : EuclideanSpace ℝ (Fin N)) 1) :
    K.innerSupportFun w.1 + e ≤ (inflateBody K S e he hspan).innerSupportFun w.1 := by
  obtain ⟨p, hpK, hp_eq⟩ := K.exists_mem_inner_eq_innerSupportFun w.1
  have hmem : p + e • w.1 ∈ inflateBody K S e he hspan := add_smul_mem_inflateSet K S he w hpK
  have hle := (inflateBody K S e he hspan).inner_le_innerSupportFun w.1 hmem
  rwa [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    norm_eq_of_mem_sphere w, one_pow, mul_one, hp_eq] at hle

/-- Upper bound $H_{K^e}(v) \le H_K(v) + e$ for every constraint direction $v \in S$. -/
theorem innerSupportFun_inflateBody_le_of_mem {v : sphere (0 : EuclideanSpace ℝ (Fin N)) 1}
    (hv : v ∈ S) :
    (inflateBody K S e he hspan).innerSupportFun v.1 ≤ K.innerSupportFun v.1 + e :=
  ConvexBody.innerSupportFun_le_iff.mpr fun x hx ↦ by
    rw [real_inner_comm]; exact (mem_inflateBody.mp hx) v hv

/-- Exact equality $H_{K^e}(v) = H_K(v) + e$ for every constraint direction $v \in S$. -/
theorem innerSupportFun_inflateBody_eq_of_mem {v : sphere (0 : EuclideanSpace ℝ (Fin N)) 1}
    (hv : v ∈ S) :
    (inflateBody K S e he hspan).innerSupportFun v.1 = K.innerSupportFun v.1 + e :=
  le_antisymm (innerSupportFun_inflateBody_le_of_mem hv) (innerSupportFun_inflateBody_ge v)

/-- When $S = S^{N-1}$, the inflated body has support function $H_K(w) + e$ in all directions
$w \in S^{N-1}$. -/
theorem innerSupportFun_inflateBody_univ (w : sphere (0 : EuclideanSpace ℝ (Fin N)) 1) :
    (inflateBody K Set.univ e he positiveSpan_univ).innerSupportFun w.1 =
      K.innerSupportFun w.1 + e :=
  innerSupportFun_inflateBody_eq_of_mem (Set.mem_univ w)

/-- When $S = S^{N-1}$ in positive dimension, inflating by $e \ge 0$ increases mean radius by
exactly $e$. -/
theorem meanRadius_inflateBody_univ [NeZero N] :
    (inflateBody K Set.univ e he positiveSpan_univ).meanRadius = K.meanRadius + e := by
  rw [ConvexBody.meanRadius_def]
  have hfun : (fun w : sphere (0 : EuclideanSpace ℝ (Fin N)) 1 ↦
      (inflateBody K Set.univ e he positiveSpan_univ).innerSupportFun w.1) =
      fun w ↦ K.innerSupportFun w.1 + e :=
    funext fun w ↦ innerSupportFun_inflateBody_univ w
  rw [hfun, integral_add K.integrable_innerSupportFun_uniformSphereMeasure (integrable_const e),
    ← ConvexBody.meanRadius_def, integral_const, probReal_univ, one_smul]

end InflateBodyProps

end ConstraintViolationAndInflation

section SphereProjectionAndMeanRadius

variable {N : ℕ}

private lemma integral_sphere_antipodal_eq
    {φ : sphere (0 : EuclideanSpace ℝ (Fin N)) 1 → ℝ} (hφ : Continuous φ) :
    ∫ u : sphere (0 : EuclideanSpace ℝ (Fin N)) 1, φ ⟨-u.1, by simp⟩
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin N)) =
      ∫ u : sphere (0 : EuclideanSpace ℝ (Fin N)) 1, φ u
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin N)) := by
  let f : EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N) := LinearIsometryEquiv.neg ℝ
  have hf_mem : ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
      f x ∈ sphere (0 : EuclideanSpace ℝ (Fin N)) 1 := fun x hx ↦ by simpa [f] using hx
  let g : sphere (0 : EuclideanSpace ℝ (Fin N)) 1 →
      sphere (0 : EuclideanSpace ℝ (Fin N)) 1 := Subtype.map f hf_mem
  have hg : Measurable g := f.continuous.measurable.subtype_map hf_mem
  have hmap := MeasureTheory.integral_map
    (μ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin N)))
    hg.aemeasurable hφ.aestronglyMeasurable
  rw [f.map_uniformSphereMeasure] at hmap
  calc ∫ u : sphere (0 : EuclideanSpace ℝ (Fin N)) 1, φ ⟨-u.1, by simp⟩
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin N))
      = ∫ u : sphere (0 : EuclideanSpace ℝ (Fin N)) 1, φ (g u)
          ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin N)) :=
        integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ rfl)
    _ = ∫ u : sphere (0 : EuclideanSpace ℝ (Fin N)) 1, φ u
          ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin N)) := hmap.symm

/-- For every unit vector $v \in S^{N-1}$ in positive dimension,
$\int_{S^{N-1}} \max(\langle v, u \rangle, 0)\,d\sigma(u) \ge \frac{1}{3\sqrt{N}}$. -/
theorem integral_pos_inner_uniformSphereMeasure_ge [NeZero N]
    (v : sphere (0 : EuclideanSpace ℝ (Fin N)) 1) :
    1 / (3 * Real.sqrt N) ≤
      ∫ u : sphere (0 : EuclideanSpace ℝ (Fin N)) 1, max ⟪v.1, u.1⟫_ℝ 0
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin N)) := by
  let E := EuclideanSpace ℝ (Fin N)
  have hpos_int : Integrable (fun u : sphere (0 : E) 1 ↦ max ⟪v.1, u.1⟫_ℝ 0)
      (TauCeti.Probability.uniformSphereMeasure E) :=
    (by fun_prop : Continuous fun u : sphere (0 : E) 1 ↦
      max ⟪v.1, u.1⟫_ℝ 0).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hneg_int : Integrable (fun u : sphere (0 : E) 1 ↦ max (-⟪v.1, u.1⟫_ℝ) 0)
      (TauCeti.Probability.uniformSphereMeasure E) :=
    (by fun_prop : Continuous fun u : sphere (0 : E) 1 ↦
      max (-⟪v.1, u.1⟫_ℝ) 0).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hanti : ∫ u : sphere (0 : E) 1, max (-⟪v.1, u.1⟫_ℝ) 0
      ∂TauCeti.Probability.uniformSphereMeasure E =
      ∫ u : sphere (0 : E) 1, max ⟪v.1, u.1⟫_ℝ 0
        ∂TauCeti.Probability.uniformSphereMeasure E := by
    have heq : (fun u : sphere (0 : E) 1 ↦ max (-⟪v.1, u.1⟫_ℝ) 0) =
        fun u : sphere (0 : E) 1 ↦ max ⟪v.1, (⟨-u.1, by simp⟩ : sphere (0 : E) 1).1⟫_ℝ 0 := by
      ext u; simp [inner_neg_right]
    rw [heq]
    exact integral_sphere_antipodal_eq (φ := fun u : sphere (0 : E) 1 ↦ max ⟪v.1, u.1⟫_ℝ 0)
      (by fun_prop)
  have habs_split : ∀ a : ℝ, max a 0 + max (-a) 0 = |a| := fun a ↦ by
    rcases le_total 0 a with ha | ha
    · rw [max_eq_left ha, max_eq_right (neg_nonpos.mpr ha), add_zero, abs_of_nonneg ha]
    · rw [max_eq_right ha, max_eq_left (neg_nonneg.mpr ha), zero_add, abs_of_nonpos ha]
  have hhalf : ∫ u : sphere (0 : E) 1, max ⟪v.1, u.1⟫_ℝ 0
      ∂TauCeti.Probability.uniformSphereMeasure E =
      (1 / 2) * ∫ u : sphere (0 : E) 1, |⟪v.1, u.1⟫_ℝ|
        ∂TauCeti.Probability.uniformSphereMeasure E := by
    have hsum : ∫ u : sphere (0 : E) 1, |⟪v.1, u.1⟫_ℝ|
        ∂TauCeti.Probability.uniformSphereMeasure E =
        2 * ∫ u : sphere (0 : E) 1, max ⟪v.1, u.1⟫_ℝ 0
          ∂TauCeti.Probability.uniformSphereMeasure E := by
      simp_rw [← habs_split ⟪v.1, _⟫_ℝ]
      rw [integral_add hpos_int hneg_int, hanti, two_mul]
    linarith
  have hgauss_sph : (∫ x : E, |⟪v.1, x⟫_ℝ| ∂stdGaussian E) / Real.sqrt N ≤
      ∫ u : sphere (0 : E) 1, |⟪v.1, u.1⟫_ℝ| ∂TauCeti.Probability.uniformSphereMeasure E := by
    have h := TauCeti.Probability.div_sqrt_finrank_le_integral_uniformSphereMeasure_of_posHomog
      (E := EuclideanSpace ℝ (Fin N)) (f := fun x : E ↦ |⟪v.1, x⟫_ℝ|)
      (by fun_prop : Continuous fun u : sphere (0 : E) 1 ↦ |⟪v.1, u.1⟫_ℝ|).aestronglyMeasurable
      (fun hr x ↦ by rw [real_inner_smul_right, abs_mul, abs_of_pos hr])
      (fun _ ↦ abs_nonneg _)
    rwa [finrank_euclideanSpace_fin] at h
  let L : StrongDual ℝ E := InnerProductSpace.toDual ℝ E v.1
  have hL_norm : ‖L‖ = 1 := by simp [L, norm_eq_of_mem_sphere v]
  have hL_map : (stdGaussian E).map L = gaussianReal 0 1 := by
    rw [IsGaussian.map_eq_gaussianReal L, integral_strongDual_stdGaussian L,
      variance_dual_stdGaussian L, hL_norm, one_pow, Real.toNNReal_one]
  have hgauss_eval : ∫ x : E, |⟪v.1, x⟫_ℝ| ∂stdGaussian E = Real.sqrt (2 / Real.pi) := by
    have hinner : (fun x : E ↦ |⟪v.1, x⟫_ℝ|) = fun x : E ↦ |L x| := by
      ext x; simp [L]
    rw [hinner, ← integral_map (L.continuous.measurable.aemeasurable) (by fun_prop),
      hL_map, TauCeti.Probability.integral_abs_gaussianReal (1 : ℝ≥0)]
    simp
  have hpi : 2 / 3 ≤ Real.sqrt (2 / Real.pi) := by
    have hsq : (2 / 3 : ℝ) ^ 2 ≤ 2 / Real.pi := by
      rw [show (2 / 3 : ℝ) ^ 2 = 4 / 9 by norm_num, div_le_div_iff₀ (by norm_num) Real.pi_pos]
      linarith [Real.pi_lt_four]
    calc (2 / 3 : ℝ) = Real.sqrt ((2 / 3 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt (2 / Real.pi) := Real.sqrt_le_sqrt hsq
  have hsqrtN_pos : 0 < Real.sqrt N :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos N))
  rw [hhalf]
  calc 1 / (3 * Real.sqrt N)
      = (1 / 2) * ((2 / 3) / Real.sqrt N) := by ring
    _ ≤ (1 / 2) * (Real.sqrt (2 / Real.pi) / Real.sqrt N) := by gcongr
    _ = (1 / 2) * ((∫ x : E, |⟪v.1, x⟫_ℝ| ∂stdGaussian E) / Real.sqrt N) := by rw [hgauss_eval]
    _ ≤ (1 / 2) * ∫ u : sphere (0 : E) 1, |⟪v.1, u.1⟫_ℝ|
        ∂TauCeti.Probability.uniformSphereMeasure E := by gcongr

private lemma integral_pos_inner_uniformSphereMeasure_finOne
    (v : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) :
    ∫ u : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1, max ⟪v.1, u.1⟫_ℝ 0
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 1)) = 1 / 2 := by
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := by simp
  have hneg : ((-v : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) : EuclideanSpace ℝ (Fin 1)) =
      -v.1 := rfl
  rw [TauCeti.Probability.uniformSphereMeasure_eq_of_finrank_eq_one hdim v,
    integral_add_measure
      ((integrable_dirac (by finiteness)).smul_measure (by finiteness))
      ((integrable_dirac (by finiteness)).smul_measure (by finiteness)),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat, smul_eq_mul,
    hneg, inner_neg_right, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere v, one_pow]
  norm_num

private lemma integral_inner_uniformSphereMeasure_eq_zero (q : EuclideanSpace ℝ (Fin N)) :
    ∫ u : sphere (0 : EuclideanSpace ℝ (Fin N)) 1, ⟪q, u.1⟫_ℝ
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin N)) = 0 := by
  have hint : Integrable (fun u : sphere (0 : EuclideanSpace ℝ (Fin N)) 1 ↦ u.1)
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin N))) :=
    continuous_subtype_val.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hmap := ContinuousLinearMap.integral_comp_comm
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N)) q) hint
  rw [TauCeti.Probability.integral_coe_uniformSphereMeasure, map_zero] at hmap
  simp only [InnerProductSpace.toDual_apply_apply] at hmap
  exact hmap

private lemma norm_sub_mul_integral_pos_inner_le_meanRadius
    (K : ConvexBody (EuclideanSpace ℝ (Fin N))) {p q : EuclideanSpace ℝ (Fin N)}
    (hp : p ∈ K) (hq : q ∈ K) (hpq : 0 < ‖p - q‖) :
    ∃ v : sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
      ‖p - q‖ * ∫ u : sphere (0 : EuclideanSpace ℝ (Fin N)) 1, max ⟪v.1, u.1⟫_ℝ 0
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin N)) ≤ K.meanRadius := by
  let v : sphere (0 : EuclideanSpace ℝ (Fin N)) 1 :=
    ⟨‖p - q‖⁻¹ • (p - q), by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpq.le),
        inv_mul_cancel₀ hpq.ne']⟩
  have hpqv : p - q = ‖p - q‖ • v.1 := by
    simp [v, smul_smul, mul_inv_cancel₀ hpq.ne']
  have hint_pos : Integrable
      (fun u : sphere (0 : EuclideanSpace ℝ (Fin N)) 1 ↦ ‖p - q‖ * max ⟪v.1, u.1⟫_ℝ 0)
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin N))) :=
    (by fun_prop : Continuous _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_q : Integrable
      (fun u : sphere (0 : EuclideanSpace ℝ (Fin N)) 1 ↦ ⟪q, u.1⟫_ℝ)
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin N))) :=
    (by fun_prop : Continuous _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hle : ∫ u : sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
        (‖p - q‖ * max ⟪v.1, u.1⟫_ℝ 0 + ⟪q, u.1⟫_ℝ)
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin N)) ≤
      K.meanRadius := by
    rw [ConvexBody.meanRadius_def]
    refine integral_mono (hint_pos.add hint_q)
      K.integrable_innerSupportFun_uniformSphereMeasure fun u ↦ ?_
    have hmax : max ⟪p, u.1⟫_ℝ ⟪q, u.1⟫_ℝ ≤ K.innerSupportFun u.1 :=
      max_le (K.inner_le_innerSupportFun u.1 hp) (K.inner_le_innerSupportFun u.1 hq)
    have heq : max ⟪p, u.1⟫_ℝ ⟪q, u.1⟫_ℝ = ‖p - q‖ * max ⟪v.1, u.1⟫_ℝ 0 + ⟪q, u.1⟫_ℝ := by
      calc max ⟪p, u.1⟫_ℝ ⟪q, u.1⟫_ℝ
          = max (⟪p, u.1⟫_ℝ - ⟪q, u.1⟫_ℝ + ⟪q, u.1⟫_ℝ) (0 + ⟪q, u.1⟫_ℝ) := by
            rw [sub_add_cancel, zero_add]
        _ = max (⟪p - q, u.1⟫_ℝ) 0 + ⟪q, u.1⟫_ℝ := by rw [max_add_add_right, inner_sub_left]
        _ = max (‖p - q‖ * ⟪v.1, u.1⟫_ℝ) 0 + ⟪q, u.1⟫_ℝ := by
            conv_lhs => rw [hpqv, real_inner_smul_left]
        _ = ‖p - q‖ * max ⟪v.1, u.1⟫_ℝ 0 + ⟪q, u.1⟫_ℝ := by
            rw [mul_max_of_nonneg _ _ hpq.le, mul_zero]
    exact heq.symm.le.trans hmax
  rw [integral_add hint_pos hint_q, integral_const_mul,
    integral_inner_uniformSphereMeasure_eq_zero q, add_zero] at hle
  exact ⟨v, hle⟩

private lemma meanRadius_ge_of_diam_ge_finOne
    (K : ConvexBody (EuclideanSpace ℝ (Fin 1))) {R_d : ℝ} (hRd : 0 ≤ R_d)
    (hdiam : ∃ p q, p ∈ K ∧ q ∈ K ∧ R_d ≤ ‖p - q‖) :
    R_d / 2 ≤ K.meanRadius := by
  rcases hRd.eq_or_lt with rfl | hpos
  · simpa using meanRadius_nonneg K
  · obtain ⟨p, q, hp, hq, hpq⟩ := hdiam
    obtain ⟨v, hle⟩ := norm_sub_mul_integral_pos_inner_le_meanRadius K hp hq (hpos.trans_le hpq)
    rw [integral_pos_inner_uniformSphereMeasure_finOne v] at hle
    linarith

/-- If a convex body $K$ in $\mathbb{R}^N$ ($N \ge 1$) contains points $p, q \in K$ with
$\|p - q\| \ge R_d \ge 0$, then its mean radius satisfies $L(K) \ge \frac{R_d}{3\sqrt{N}}$. -/
theorem meanRadius_ge_of_diam_ge [NeZero N]
    (K : ConvexBody (EuclideanSpace ℝ (Fin N))) {R_d : ℝ} (hRd : 0 ≤ R_d)
    (hdiam : ∃ p q, p ∈ K ∧ q ∈ K ∧ R_d ≤ ‖p - q‖) :
    R_d / (3 * Real.sqrt N) ≤ K.meanRadius := by
  rcases hRd.eq_or_lt with rfl | hpos
  · simpa using meanRadius_nonneg K
  · obtain ⟨p, q, hp, hq, hpq⟩ := hdiam
    have hnorm_pos : 0 < ‖p - q‖ := hpos.trans_le hpq
    obtain ⟨v, hle⟩ := norm_sub_mul_integral_pos_inner_le_meanRadius K hp hq hnorm_pos
    have hproj := integral_pos_inner_uniformSphereMeasure_ge v
    calc R_d / (3 * Real.sqrt N)
        = R_d * (1 / (3 * Real.sqrt N)) := by ring
      _ ≤ ‖p - q‖ * ∫ u : sphere (0 : EuclideanSpace ℝ (Fin N)) 1, max ⟪v.1, u.1⟫_ℝ 0
          ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin N)) :=
          mul_le_mul hpq hproj (by positivity) hnorm_pos.le
      _ ≤ K.meanRadius := hle

end SphereProjectionAndMeanRadius

section CircumradiusBounds

variable {N m : ℕ}

private lemma exists_mem_norm_eq_circumradius
    (K : ConvexBody (EuclideanSpace ℝ (Fin N))) :
    ∃ p ∈ K, ‖p‖ = K.circumradius := by
  have himg_cpt : IsCompact ((‖·‖) '' (K : Set (EuclideanSpace ℝ (Fin N)))) :=
    K.isCompact.image continuous_norm
  obtain ⟨_, ⟨p, hp, rfl⟩, hpmax⟩ :=
    himg_cpt.exists_isMaxOn (K.nonempty.image _) continuousOn_id
  refine ⟨p, hp, le_antisymm (K.norm_le_circumradius hp) ?_⟩
  rw [ConvexBody.circumradius_def]
  exact csSup_le (K.nonempty.image _) fun _ hz ↦ hpmax hz

/-- Universal circumradius bound $R(K) \le 12\sqrt{N}(\|C\|_\infty + \gamma)$ for every
$\gamma$-near-optimal discrete contour $K \in \mathcal{D}^\gamma$ under an $\varepsilon$-accurate
quadrature with $\varepsilon, \delta \le \frac{1}{10\sqrt{N}}$. -/
theorem circumradius_le_of_mem_discNearOpt [NeZero N] [NeZero m]
    {C : sphere (0 : EuclideanSpace ℝ (Fin N)) 1 → ℝ} (hC : Continuous C)
    {u : Fin m → sphere (0 : EuclideanSpace ℝ (Fin N)) 1} {w : Fin m → ℝ} {ε γ : ℝ}
    (hq : IsEpsilonAccurate u w ε)
    (hε : ε ≤ 1 / (10 * Real.sqrt N))
    (hδ : dispersion (Set.range u) ≤ 1 / (10 * Real.sqrt N))
    (hγ : 0 ≤ γ) {K : ConvexBody (EuclideanSpace ℝ (Fin N))}
    (hK : K ∈ discNearOpt C u w γ) :
    K.circumradius ≤ 12 * Real.sqrt N * (sphereSupNorm C + γ) := by
  set R := K.circumradius
  set δ := dispersion (Set.range u)
  set M := sphereSupNorm C
  have hM : 0 ≤ M := sphereSupNorm_nonneg C
  have hε0 : 0 ≤ ε := hq.nonneg
  have hδ0 : 0 ≤ δ := dispersion_nonneg (Set.range_nonempty u)
  have hsqrtN_ge : 1 ≤ Real.sqrt N :=
    Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr (NeZero.pos N))
  have hsqrtN_pos : 0 < Real.sqrt N := by linarith
  rcases K.circumradius_nonneg.eq_or_lt with hR0 | hR_pos
  · have hR_eq : R = 0 := hR0.symm
    rw [hR_eq]
    exact mul_nonneg (by positivity) (add_nonneg hM hγ)
  · obtain ⟨pmax, hpmax_mem, hpmax_norm⟩ := exists_mem_norm_eq_circumradius K
    let w₀ : sphere (0 : EuclideanSpace ℝ (Fin N)) 1 :=
      ⟨R⁻¹ • pmax, by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR_pos.le),
          hpmax_norm, inv_mul_cancel₀ hR_pos.ne']⟩
    obtain ⟨i, hi⟩ := exists_norm_sub_le_dispersion u ⟨-w₀.1, by simp⟩
    obtain ⟨p₀, hp₀_mem, hp₀_eq⟩ := K.exists_mem_inner_eq_innerSupportFun (u i).1
    have hp₀_lb : -M ≤ ⟪p₀, (u i).1⟫_ℝ := by
      have hCi : -M ≤ C (u i) :=
        neg_le_of_abs_le (abs_apply_le_sphereSupNorm_of_continuous hC (u i))
      exact hCi.trans ((hK.1 (u i) ⟨i, rfl⟩).trans_eq hp₀_eq.symm)
    have hp₀_ub : ⟪p₀, w₀.1⟫_ℝ ≤ δ * R + M := by
      have hnorm_sum : ‖w₀.1 + (u i).1‖ ≤ δ := by
        have hneg_eq : w₀.1 + (u i).1 = -((-w₀.1) - (u i).1) := by abel
        rw [hneg_eq, norm_neg]
        exact hi
      have hp₀_norm : ‖p₀‖ ≤ R := K.norm_le_circumradius hp₀_mem
      have h1 : ⟪p₀, w₀.1 + (u i).1⟫_ℝ ≤ δ * R := by
        calc ⟪p₀, w₀.1 + (u i).1⟫_ℝ
            ≤ ‖p₀‖ * ‖w₀.1 + (u i).1‖ := real_inner_le_norm p₀ _
          _ ≤ R * δ := mul_le_mul hp₀_norm hnorm_sum (norm_nonneg _) hR_pos.le
          _ = δ * R := mul_comm _ _
      have h2 : ⟪p₀, w₀.1⟫_ℝ = ⟪p₀, w₀.1 + (u i).1⟫_ℝ - ⟪p₀, (u i).1⟫_ℝ := by
        rw [inner_add_right, add_sub_cancel_right]
      linarith
    have hpmax_inner : ⟪pmax, w₀.1⟫_ℝ = R := by
      dsimp only [w₀]
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hpmax_norm]
      change R⁻¹ * R ^ 2 = R
      field_simp [hR_pos.ne']
    have hdiam : R * (1 - δ) - M ≤ ‖pmax - p₀‖ := by
      have h1 : ⟪pmax - p₀, w₀.1⟫_ℝ ≤ ‖pmax - p₀‖ := by
        simpa [norm_eq_of_mem_sphere w₀] using real_inner_le_norm (pmax - p₀) w₀.1
      rw [inner_sub_left, hpmax_inner] at h1
      linarith
    have hmr_ub : K.meanRadius ≤ (1 + ε) * M + γ + 2 * ε * R := by
      have hobj : discObj u w K ≤ (1 + ε) * M + γ := by
        have h1 : discObj u w K ≤ discOptVal C u w + γ := by linarith [hK.2]
        have h2 := discOptVal_le_sum_mul_supNorm hC u hq.weight_nonneg
        have h3 := mul_le_mul_of_nonneg_right hq.sum_weights_le hM
        linarith
      have hquad := hq.abs_meanRadius_sub_sum_le K
      rw [← discObj_def] at hquad
      linarith [(le_abs_self _).trans hquad]
    have hδ_le_tenth : δ ≤ 1 / 10 :=
      hδ.trans (div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith))
    have hε_le_tenth : ε ≤ 1 / 10 :=
      hε.trans (div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith))
    rcases le_or_gt (R * (1 - δ) - M) 0 with hneg | hpos_d
    · have h1 : R * (9 / 10) ≤ M := by nlinarith
      nlinarith
    · rcases eq_or_ne N 1 with rfl | hN1
      · have hK_mr := meanRadius_ge_of_diam_ge_finOne K hpos_d.le
          ⟨pmax, p₀, hpmax_mem, hp₀_mem, hdiam⟩
        simp only [Nat.cast_one, Real.sqrt_one, mul_one] at hε hδ ⊢
        nlinarith
      · have hN2 : (2 : ℝ) ≤ N := by
          have hge2 : 2 ≤ N := by have := NeZero.pos N; omega
          exact_mod_cast hge2
        have h75 : (7 / 5 : ℝ) ≤ Real.sqrt N := by
          calc (7 / 5 : ℝ) = Real.sqrt ((7 / 5 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
            _ ≤ Real.sqrt N := Real.sqrt_le_sqrt (by linarith)
        have hδ_le14 : δ ≤ 1 / 14 :=
          hδ.trans (div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith))
        have hε_le14 : ε ≤ 1 / 14 :=
          hε.trans (div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith))
        have h6eps : 6 * Real.sqrt N * ε ≤ 3 / 5 := by
          have h := mul_le_mul_of_nonneg_left hε (by positivity : 0 ≤ 6 * Real.sqrt N)
          have hcancel : 6 * Real.sqrt N * (1 / (10 * Real.sqrt N)) = 3 / 5 := by
            field_simp [hsqrtN_pos.ne']
            norm_num
          exact h.trans_eq hcancel
        have hK_mr := meanRadius_ge_of_diam_ge K hpos_d.le
          ⟨pmax, p₀, hpmax_mem, hp₀_mem, hdiam⟩
        have hcomb : R * (1 - δ) - M ≤ 3 * Real.sqrt N * ((1 + ε) * M + γ + 2 * ε * R) := by
          have := mul_le_mul_of_nonneg_left (hK_mr.trans hmr_ub)
            (by positivity : 0 ≤ 3 * Real.sqrt N)
          have hcancel : 3 * Real.sqrt N * ((R * (1 - δ) - M) / (3 * Real.sqrt N)) =
              R * (1 - δ) - M := by
            field_simp [hsqrtN_pos.ne']
          linarith
        have hrearr : R * (1 - δ - 6 * Real.sqrt N * ε) ≤
            3 * Real.sqrt N * ((1 + ε) * M + γ) + M := by linarith
        have hden : (23 / 70 : ℝ) * R ≤ R * (1 - δ - 6 * Real.sqrt N * ε) := by
          nlinarith
        have hnum : 3 * Real.sqrt N * ((1 + ε) * M + γ) + M ≤
            (55 / 14 : ℝ) * Real.sqrt N * (M + γ) := by
          have h1 : (1 + ε) * M ≤ (15 / 14 : ℝ) * M := by nlinarith
          have h2 : M ≤ (5 / 7 : ℝ) * Real.sqrt N * M := by nlinarith
          nlinarith
        nlinarith

/-- Universal circumradius bound $R(K) \le 4\sqrt{N}(\|C\|_\infty + \gamma)$ for every
$\gamma$-near-optimal continuous contour $K \in \mathcal{C}^\gamma$ ($\gamma \ge 0$). -/
theorem circumradius_le_of_mem_contNearOpt [NeZero N]
    {C : sphere (0 : EuclideanSpace ℝ (Fin N)) 1 → ℝ} (hC : Continuous C)
    {γ : ℝ} (hγ : 0 ≤ γ) {K : ConvexBody (EuclideanSpace ℝ (Fin N))}
    (hK : K ∈ contNearOpt C γ) :
    K.circumradius ≤ 4 * Real.sqrt N * (sphereSupNorm C + γ) := by
  set R := K.circumradius
  set M := sphereSupNorm C
  have hM : 0 ≤ M := sphereSupNorm_nonneg C
  have hsqrtN_ge : 1 ≤ Real.sqrt N :=
    Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr (NeZero.pos N))
  have hsqrtN_pos : 0 < Real.sqrt N := by linarith
  rcases K.circumradius_nonneg.eq_or_lt with hR0 | hR_pos
  · have hR_eq : R = 0 := hR0.symm
    rw [hR_eq]
    exact mul_nonneg (by positivity) (add_nonneg hM hγ)
  · obtain ⟨pmax, hpmax_mem, hpmax_norm⟩ := exists_mem_norm_eq_circumradius K
    let v : sphere (0 : EuclideanSpace ℝ (Fin N)) 1 :=
      ⟨R⁻¹ • pmax, by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR_pos.le),
          hpmax_norm, inv_mul_cancel₀ hR_pos.ne']⟩
    obtain ⟨p₀, hp₀_mem, hp₀_eq⟩ := K.exists_mem_inner_eq_innerSupportFun (-v.1)
    have hp₀_lb : -M ≤ ⟪p₀, -v.1⟫_ℝ := by
      have hCv : -M ≤ C ⟨-v.1, by simp⟩ :=
        neg_le_of_abs_le (abs_apply_le_sphereSupNorm_of_continuous hC ⟨-v.1, by simp⟩)
      exact hCv.trans ((hK.1 ⟨-v.1, by simp⟩).trans_eq hp₀_eq.symm)
    have hpmax_inner : ⟪pmax, v.1⟫_ℝ = R := by
      dsimp only [v]
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hpmax_norm]
      change R⁻¹ * R ^ 2 = R
      field_simp [hR_pos.ne']
    have hdiam : R - M ≤ ‖pmax - p₀‖ := by
      have h1 : ⟪pmax - p₀, v.1⟫_ℝ ≤ ‖pmax - p₀‖ := by
        simpa [norm_eq_of_mem_sphere v] using real_inner_le_norm (pmax - p₀) v.1
      rw [inner_sub_left, hpmax_inner, show ⟪p₀, v.1⟫_ℝ = -⟪p₀, -v.1⟫_ℝ by simp [inner_neg_right]]
        at h1
      linarith
    rcases le_or_gt (R - M) 0 with hneg | hpos_d
    · nlinarith
    · have hK_mr := meanRadius_ge_of_diam_ge K hpos_d.le ⟨pmax, p₀, hpmax_mem, hp₀_mem, hdiam⟩
      have hmr_ub : K.meanRadius ≤ M + γ := by
        linarith [hK.2, contOptVal_le_supNorm (N := N) hC]
      have h1 := mul_le_mul_of_nonneg_left (hK_mr.trans hmr_ub)
        (by positivity : 0 ≤ 3 * Real.sqrt N)
      have hcancel : 3 * Real.sqrt N * ((R - M) / (3 * Real.sqrt N)) = R - M := by
        field_simp [hsqrtN_pos.ne']
      rw [hcancel] at h1
      nlinarith

end CircumradiusBounds

section ConvergenceAndNearOptimality

variable {N m : ℕ}

/-- Upper bound on $V^{\mathrm{CP}} - V^{\mathrm{DP}}$ in terms of the quadrature accuracy
$\varepsilon$, the grid dispersion $\delta$, $\|C\|_\infty$, and the Lipschitz constant $L_C$. -/
theorem contOptVal_sub_discOptVal_le [NeZero N] [NeZero m]
    {C : sphere (0 : EuclideanSpace ℝ (Fin N)) 1 → ℝ} {L_C : ℝ} (hLC : 0 ≤ L_C)
    (hlip : ∀ x y : sphere (0 : EuclideanSpace ℝ (Fin N)) 1, |C x - C y| ≤ L_C * ‖x.1 - y.1‖)
    {u : Fin m → sphere (0 : EuclideanSpace ℝ (Fin N)) 1} {w : Fin m → ℝ} {ε : ℝ}
    (hq : IsEpsilonAccurate u w ε)
    (hε : ε ≤ 1 / (10 * Real.sqrt N))
    (hδ : dispersion (Set.range u) ≤ 1 / (10 * Real.sqrt N)) :
    contOptVal C - discOptVal C u w ≤
      12 * Real.sqrt N * sphereSupNorm C * (2 * ε + dispersion (Set.range u)) +
        L_C * dispersion (Set.range u) := by
  have hC : Continuous C := continuous_of_sphere_lipschitz hLC hlip
  obtain ⟨p, B, hopt⟩ := exists_isLPOptimal C u hq.weight_nonneg
  let K_DP := BStar p
  have hK_DP : K_DP ∈ discNearOpt C u w 0 := BStar_mem_discNearOpt_zero hopt
  have hobj_eq : discObj u w K_DP = discOptVal C u w :=
    (discOptVal_eq_discObj_BStar hopt).symm
  have hquad := hq.abs_meanRadius_sub_sum_le K_DP
  rw [← discObj_def, hobj_eq] at hquad
  have hmr_DP : K_DP.meanRadius ≤ discOptVal C u w + 2 * ε * K_DP.circumradius := by
    linarith [(le_abs_self _).trans hquad]
  set δ := dispersion (Set.range u)
  have hδ0 : 0 ≤ δ := dispersion_nonneg (Set.range_nonempty u)
  have he : 0 ≤ δ * (L_C + K_DP.circumradius) :=
    mul_nonneg hδ0 (add_nonneg hLC K_DP.circumradius_nonneg)
  let K_e := inflateBody K_DP Set.univ (δ * (L_C + K_DP.circumradius)) he positiveSpan_univ
  have hKe_feas : K_e ∈ contFeasible C := by
    intro v
    rw [innerSupportFun_inflateBody_univ]
    linarith [innerSupportFun_ge_sub_dispersion_of_mem_discFeasible hLC hlip hK_DP.1 v]
  have hVCP_le : contOptVal C ≤ K_DP.meanRadius + δ * (L_C + K_DP.circumradius) := by
    calc contOptVal C ≤ K_e.meanRadius := contOptVal_le_meanRadius hKe_feas
      _ = K_DP.meanRadius + δ * (L_C + K_DP.circumradius) := meanRadius_inflateBody_univ
  have hR_DP : K_DP.circumradius ≤ 12 * Real.sqrt N * sphereSupNorm C := by
    simpa only [add_zero] using circumradius_le_of_mem_discNearOpt hC hq hε hδ le_rfl hK_DP
  have hcomb : contOptVal C - discOptVal C u w ≤
      (2 * ε + δ) * K_DP.circumradius + L_C * δ := by linarith
  have h2eps_δ : 0 ≤ 2 * ε + δ := add_nonneg (mul_nonneg zero_le_two hq.nonneg) hδ0
  calc contOptVal C - discOptVal C u w
      ≤ (2 * ε + δ) * K_DP.circumradius + L_C * δ := hcomb
    _ ≤ (2 * ε + δ) * (12 * Real.sqrt N * sphereSupNorm C) + L_C * δ := by gcongr
    _ = 12 * Real.sqrt N * sphereSupNorm C * (2 * ε + δ) + L_C * δ := by ring

/-- Upper bound on $V^{\mathrm{DP}} - V^{\mathrm{CP}}$ in terms of the quadrature accuracy
$\varepsilon$ and $\|C\|_\infty$. -/
theorem discOptVal_sub_contOptVal_le [NeZero N]
    {C : sphere (0 : EuclideanSpace ℝ (Fin N)) 1 → ℝ} (hC : Continuous C)
    {u : Fin m → sphere (0 : EuclideanSpace ℝ (Fin N)) 1} {w : Fin m → ℝ} {ε : ℝ}
    (hq : IsEpsilonAccurate u w ε) :
    discOptVal C u w - contOptVal C ≤ 8 * Real.sqrt N * sphereSupNorm C * ε := by
  refine le_of_forall_pos_le_add fun r hr ↦ ?_
  have hc_pos : 0 < 1 + 8 * Real.sqrt N * ε :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (by positivity) hq.nonneg)
  set η : ℝ := r / (1 + 8 * Real.sqrt N * ε)
  have hη : 0 < η := div_pos hr hc_pos
  have hne : (ConvexBody.meanRadius '' contFeasible C).Nonempty :=
    (contFeasible_nonempty_of_continuous hC).image _
  obtain ⟨_, ⟨K, hK_feas, rfl⟩, hK_lt⟩ :=
    exists_lt_of_csInf_lt hne (lt_add_of_pos_right (contOptVal C) hη)
  have hK_near : K ∈ contNearOpt C η := mem_contNearOpt.mpr ⟨hK_feas, by linarith⟩
  have hR := circumradius_le_of_mem_contNearOpt hC hη.le hK_near
  have hVDP_le : discOptVal C u w ≤ discObj u w K :=
    discOptVal_le_discObj hq.weight_nonneg
      (contFeasible_subset_discFeasible C (Set.range u) hK_feas)
  have hquad := hq.abs_meanRadius_sub_sum_le K
  rw [← discObj_def] at hquad
  have hdiff : discObj u w K - K.meanRadius ≤ 2 * ε * K.circumradius := by
    linarith [(neg_le_abs _).trans hquad]
  have h2eps : 2 * ε * K.circumradius ≤ 8 * Real.sqrt N * (sphereSupNorm C + η) * ε := by
    calc 2 * ε * K.circumradius
        ≤ 2 * ε * (4 * Real.sqrt N * (sphereSupNorm C + η)) :=
          mul_le_mul_of_nonneg_left hR (mul_nonneg zero_le_two hq.nonneg)
      _ = 8 * Real.sqrt N * (sphereSupNorm C + η) * ε := by ring
  have hη_eq : η * (1 + 8 * Real.sqrt N * ε) = r := div_mul_cancel₀ r hc_pos.ne'
  calc discOptVal C u w - contOptVal C
      ≤ (discObj u w K - K.meanRadius) + (K.meanRadius - contOptVal C) := by linarith
    _ ≤ 8 * Real.sqrt N * (sphereSupNorm C + η) * ε + η := by linarith
    _ = 8 * Real.sqrt N * sphereSupNorm C * ε + η * (1 + 8 * Real.sqrt N * ε) := by ring
    _ = 8 * Real.sqrt N * sphereSupNorm C * ε + r := by rw [hη_eq]

/-- Inflating any $\gamma$-near-optimal discrete solution $K \in \mathcal{D}^\gamma$ along
$\mathrm{range}(u)$ by $e = \delta (L_C + 12\sqrt{N}(\|C\|_\infty + \gamma))$ produces a
continuously feasible $(\gamma + \beta)$-near-optimal contour in $\mathcal{C}^{\gamma + \beta}$
with $\beta = 4e + 32\sqrt{N}(\|C\|_\infty + \gamma)\varepsilon$. -/
theorem inflateBody_mem_contNearOpt_of_mem_discNearOpt [NeZero N] [NeZero m]
    {C : sphere (0 : EuclideanSpace ℝ (Fin N)) 1 → ℝ} {L_C : ℝ} (hLC : 0 ≤ L_C)
    (hlip : ∀ x y : sphere (0 : EuclideanSpace ℝ (Fin N)) 1, |C x - C y| ≤ L_C * ‖x.1 - y.1‖)
    {u : Fin m → sphere (0 : EuclideanSpace ℝ (Fin N)) 1} {w : Fin m → ℝ} {ε γ : ℝ}
    (hq : IsEpsilonAccurate u w ε)
    (hε : ε ≤ 1 / (10 * Real.sqrt N))
    (hδ : dispersion (Set.range u) ≤ 1 / (10 * Real.sqrt N))
    (hγ : 0 ≤ γ) {K : ConvexBody (EuclideanSpace ℝ (Fin N))}
    (hK : K ∈ discNearOpt C u w γ) :
    let e := dispersion (Set.range u) * (L_C + 12 * Real.sqrt N * (sphereSupNorm C + γ))
    let β := 4 * e + 32 * Real.sqrt N * (sphereSupNorm C + γ) * ε
    inflateBody K (Set.range u) e
      (mul_nonneg (dispersion_nonneg (Set.range_nonempty u))
        (add_nonneg hLC (mul_nonneg (by positivity) (add_nonneg (sphereSupNorm_nonneg C) hγ))))
      (positiveSpan_range_of_dispersion_le hδ) ∈ contNearOpt C (γ + β) := by
  intro e β
  set δ := dispersion (Set.range u)
  set M := sphereSupNorm C
  have hC : Continuous C := continuous_of_sphere_lipschitz hLC hlip
  have hM : 0 ≤ M := sphereSupNorm_nonneg C
  have hδ0 : 0 ≤ δ := dispersion_nonneg (Set.range_nonempty u)
  have hε0 : 0 ≤ ε := hq.nonneg
  have he : 0 ≤ e := mul_nonneg hδ0 (add_nonneg hLC (mul_nonneg (by positivity) (add_nonneg hM hγ)))
  set K_e := inflateBody K (Set.range u) e he (positiveSpan_range_of_dispersion_le hδ)
  have hR_K : K.circumradius ≤ 12 * Real.sqrt N * (M + γ) :=
    circumradius_le_of_mem_discNearOpt hC hq hε hδ hγ hK
  have hKe_cont : K_e ∈ contFeasible C := by
    intro v
    have h1 := innerSupportFun_ge_sub_dispersion_of_mem_discFeasible hLC hlip hK.1 v
    have h2 : δ * (L_C + K.circumradius) ≤ e :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl hR_K) hδ0
    exact (by linarith : C v ≤ K.innerSupportFun v.1 + e).trans (innerSupportFun_inflateBody_ge v)
  have hKe_obj : discObj u w K_e ≤ discOptVal C u w + γ + (1 + ε) * e := by
    have hsum_eq : discObj u w K_e = discObj u w K + (∑ i, w i) * e := by
      simp only [discObj_def]
      have hterm : ∀ i : Fin m,
          w i * K_e.innerSupportFun (u i).1 = w i * K.innerSupportFun (u i).1 + w i * e := by
        intro i
        rw [innerSupportFun_inflateBody_eq_of_mem (Set.mem_range_self i), mul_add]
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_mul]
    have hw_mul : (∑ i, w i) * e ≤ (1 + ε) * e := mul_le_mul_of_nonneg_right hq.sum_weights_le he
    linarith [hK.2]
  have hKe_dnear : K_e ∈ discNearOpt C u w (γ + (1 + ε) * e) :=
    mem_discNearOpt.mpr ⟨contFeasible_subset_discFeasible C (Set.range u) hKe_cont, by linarith⟩
  have hγ'_nonneg : 0 ≤ γ + (1 + ε) * e :=
    add_nonneg hγ (mul_nonneg (add_nonneg zero_le_one hε0) he)
  have hR_Ke : K_e.circumradius ≤ 12 * Real.sqrt N * (M + γ + (1 + ε) * e) := by
    simpa only [add_assoc] using
      circumradius_le_of_mem_discNearOpt hC hq hε hδ hγ'_nonneg hKe_dnear
  have hquad := hq.abs_meanRadius_sub_sum_le K_e
  rw [← discObj_def] at hquad
  have hα : K_e.meanRadius - discObj u w K_e ≤ 24 * Real.sqrt N * (M + γ + (1 + ε) * e) * ε :=
    calc K_e.meanRadius - discObj u w K_e
        ≤ 2 * ε * K_e.circumradius := (le_abs_self _).trans hquad
      _ ≤ 2 * ε * (12 * Real.sqrt N * (M + γ + (1 + ε) * e)) :=
          mul_le_mul_of_nonneg_left hR_Ke (mul_nonneg zero_le_two hε0)
      _ = 24 * Real.sqrt N * (M + γ + (1 + ε) * e) * ε := by ring
  have hopt_diff := discOptVal_sub_contOptVal_le hC hq
  have hsqrtN_ge : 1 ≤ Real.sqrt N :=
    Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr (NeZero.pos N))
  have hsqrtN_pos : 0 < Real.sqrt N := by linarith
  have hε_tenth : ε ≤ 1 / 10 :=
    hε.trans (div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith))
  have h24 : 24 * Real.sqrt N * ε ≤ 24 / 10 := by
    have h := mul_le_mul_of_nonneg_left hε (by positivity : 0 ≤ 24 * Real.sqrt N)
    have hcancel : 24 * Real.sqrt N * (1 / (10 * Real.sqrt N)) = 24 / 10 := by
      field_simp [hsqrtN_pos.ne']
    exact h.trans_eq hcancel
  have he_coeff : (1 + ε + 24 * Real.sqrt N * ε * (1 + ε)) * e ≤ 4 * e := by
    have h1eps : 1 + ε ≤ 11 / 10 := by linarith
    have hc : 1 + ε + 24 * Real.sqrt N * ε * (1 + ε) ≤ 4 := by nlinarith
    exact mul_le_mul_of_nonneg_right hc he
  have hM_le : 8 * Real.sqrt N * M * ε ≤ 8 * Real.sqrt N * (M + γ) * ε := by
    gcongr; linarith
  refine mem_contNearOpt.mpr ⟨hKe_cont, ?_⟩
  calc K_e.meanRadius - contOptVal C
      = (K_e.meanRadius - discObj u w K_e) + (discObj u w K_e - discOptVal C u w) +
          (discOptVal C u w - contOptVal C) := by ring
    _ ≤ 24 * Real.sqrt N * (M + γ + (1 + ε) * e) * ε + (γ + (1 + ε) * e) +
          8 * Real.sqrt N * M * ε := by linarith
    _ = γ + (1 + ε + 24 * Real.sqrt N * ε * (1 + ε)) * e +
          (24 * Real.sqrt N * (M + γ) * ε + 8 * Real.sqrt N * M * ε) := by ring
    _ ≤ γ + 4 * e + (24 * Real.sqrt N * (M + γ) * ε + 8 * Real.sqrt N * (M + γ) * ε) := by
          linarith [he_coeff, hM_le]
    _ = γ + β := by dsimp only [β]; ring

end ConvergenceAndNearOptimality

end Papers.arxiv_2308_01753

end
