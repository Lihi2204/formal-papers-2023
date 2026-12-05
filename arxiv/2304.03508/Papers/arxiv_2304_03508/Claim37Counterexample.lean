module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: JuAe Song, "$\boldsymbol{T}$-algebra
   homomorphisms between rational function semifields of tropical curves", arXiv:2304.03508,
   https://arxiv.org/abs/2304.03508. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_03508.FiberConstruction

/-!
# Counterexample to the Literal Metric Neighborhood in Claim 3.7

In Claim 3.7 of JuAe Song, *$\boldsymbol{T}$-algebra homomorphisms between
rational function semifields of tropical curves* (`arXiv:2304.03508`), it is stated that for any
$x \in \Gamma_1 \setminus \Gamma_{1\infty}$, there exists $\varepsilon > 0$ such that
$\psi(\mathrm{CF}(\{x\}, \varepsilon))$ has constant slope on each connected component of
$U' \setminus \mathrm{Max}'_x$ and is constant $-\varepsilon$ on $\Gamma_2 \setminus U'$,
where $U'$ is the $\varepsilon$-neighborhood of $\mathrm{Max}'_x$.

Taking $U'$ to be the literal metric $\varepsilon$-neighborhood
$\{z' \in \Gamma_2 \mid \mathrm{dist}(z', \mathrm{Max}'_x) < \varepsilon\}$ makes this statement
false whenever the morphism $\varphi : \Gamma_2 \to \Gamma_1$ has expansion degree $d \ge 2$ along
an edge or ray incident to $\mathrm{Max}'_x$: the pulled-back chip-firing function already saturates
at $-\varepsilon$ at distance $\varepsilon / d < \varepsilon$ from $\mathrm{Max}'_x$, creating a
bend inside the connected component of $U' \setminus \mathrm{Max}'_x$. The intended neighborhood
is instead the sublevel set $\{z' \in \Gamma_2 \mid \psi(\mathrm{CF}(\{x\}, \varepsilon))(z') >
-\varepsilon\}$, whose connected components have metric radius $\varepsilon / d$ along each branch
of degree $d$ (as formalized in `exists_cfPoint_affine_level`).

We construct the half-line tropical curve $\Gamma = [0, \infty]$ (`rayCurve`) and the surjective
degree-$2$ scaling morphism $\varphi : [0, \infty] \to [0, \infty]$, $t \mapsto 2t$ (`rayScaleTwo`),
and prove under standard Lean axioms that for every $\varepsilon > 0$:
1. $\psi = \varphi^*$ is injective and $\mathrm{Max}'_0 = \{0\}$.
2. The punctured metric $\varepsilon$-neighborhood $U' \setminus \mathrm{Max}'_0$ is connected
   and equals $(0, \varepsilon)$.
3. $\psi(\mathrm{CF}(\{0\}, \varepsilon))$ is not affine on $U' \setminus \mathrm{Max}'_0$.

## Main declarations

- `rayGraph`, `rayCurve`, `rayScaleTwo`
- `surjective_rayScaleTwo`, `injective_pullback_rayScaleTwo`
- `maxPrimeFinite_rayScaleTwo_zero`, `eval_pullback_rayScaleTwo_cfPoint_zero`
- `rayScaleTwo_not_affine_on_metric_eps_nbhd`
- `claim37_literal_metric_nbhd_counterexample`

## Source correspondence

- `main.tex` (`arXiv:2304.03508`):
  - `\label{cl3}` (Claim 3.7): counterexample to the literal metric $\varepsilon$-neighborhood
    interpretation (`rayScaleTwo_not_affine_on_metric_eps_nbhd`,
    `claim37_literal_metric_nbhd_counterexample`).

## Formalization Notes

- Claim 3.7: the neighborhood $U'$ of $\mathrm{Max}'_x$ must be taken as the
  sublevel region $\{\psi(\mathrm{CF}(\{x\}, \varepsilon)) > -\varepsilon\}$ rather than the
  literal metric $\varepsilon$-neighborhood of $\mathrm{Max}'_x$.
-/

public section

namespace Papers.arxiv_2304_03508

open MetricGraph TropicalCurve Topology Filter

/-! ### 1. The Half-Line Tropical Curve $[0, \infty]$ -/

/-- The single-ray metric graph $[0, \infty)$: one vertex `()`, no bounded edges, and one ray `()`
emanating from `()`. -/
@[expose] def rayGraph : MetricGraph Unit Empty Unit :=
  MetricGraph.ofEdgeLen Empty.elim Empty.elim Empty.elim (fun e ↦ e.elim) (fun _ ↦ ())

/-- `rayGraph` is walk-preconnected. -/
theorem isPreconnected_rayGraph : rayGraph.IsPreconnected := fun u v ↦ by
  cases u; cases v; exact ⟨.nil ()⟩

/-- `rayGraph` is connected. -/
theorem isConnected_rayGraph : rayGraph.IsConnected :=
  ⟨⟨()⟩, isPreconnected_rayGraph⟩

/-- `Fact` instance witnessing connectedness of `rayGraph`. -/
instance instFactIsConnectedRayGraph : Fact rayGraph.IsConnected := ⟨isConnected_rayGraph⟩

/-- The half-line tropical curve $\Gamma = [0, \infty]$ with a single vertex at $0$ and a single
unbounded ray compactified at $\infty$. -/
abbrev rayCurve : TropicalCurve.{0} where
  V := Unit
  BEdge := Empty
  Ray := Unit
  graph := rayGraph
  connected := isConnected_rayGraph

private def rayCoord : rayCurve.graph.Point → ℝ
  | .vertex _ => 0
  | .edge e _ => e.elim
  | .ray _ t => t.1

private lemma rayCoord_nonneg (p : rayCurve.graph.Point) : 0 ≤ rayCoord p := by
  cases p with
  | vertex _ => exact le_rfl
  | edge e _ => exact e.elim
  | ray _ t => exact t.2.le

private lemma rayMap_rayCoord (p : rayCurve.graph.Point) :
    rayCurve.graph.rayMap () (rayCoord p) = p := by
  cases p with
  | vertex u => cases u; exact rayCurve.graph.rayMap_zero ()
  | edge e _ => exact e.elim
  | ray r t => cases r; exact rayCurve.graph.rayMap_coe_Ioi () t

private lemma rayCoord_rayMap {t : ℝ} (ht : 0 ≤ t) :
    rayCoord (rayCurve.graph.rayMap () t) = t := by
  rcases eq_or_lt_of_le ht with rfl | htpos
  · rw [rayCurve.graph.rayMap_zero]; rfl
  · rw [rayCurve.graph.rayMap_of_pos () htpos]; rfl

private lemma rayCurve_dist_eq (p q : rayCurve.graph.Point) :
    dist p q = |rayCoord q - rayCoord p| := by
  conv_lhs => rw [← rayMap_rayCoord p, ← rayMap_rayCoord q]
  exact rayCurve.graph.dist_rayMap_eq_abs_sub () (rayCoord_nonneg p) (rayCoord_nonneg q)

private lemma rayCurve_dist_vertex (p : rayCurve.graph.Point) :
    dist p (.vertex ()) = rayCoord p := by
  rw [rayCurve_dist_eq]
  change |0 - rayCoord p| = rayCoord p
  rw [zero_sub, abs_neg, abs_of_nonneg (rayCoord_nonneg p)]

private lemma rayCurve_dist_rayMap_vertex {t : ℝ} (ht : 0 ≤ t) :
    dist (rayCurve.graph.rayMap () t) (.vertex ()) = t := by
  rw [rayCurve_dist_vertex, rayCoord_rayMap ht]

/-! ### 2. The Surjective Degree-2 Scaling Morphism $t \mapsto 2t$ -/

private noncomputable def rayScaleTwoFinite (p : rayCurve.graph.Point) : rayCurve.graph.Point :=
  rayCurve.graph.rayMap () (2 * rayCoord p)

private lemma rayScaleTwoFinite_rayMap {t : ℝ} (ht : 0 ≤ t) :
    rayScaleTwoFinite (rayCurve.graph.rayMap () t) = rayCurve.graph.rayMap () (2 * t) := by
  dsimp only [rayScaleTwoFinite]
  rw [rayCoord_rayMap ht]

private lemma dist_rayScaleTwoFinite (p q : rayCurve.graph.Point) :
    dist (rayScaleTwoFinite p) (rayScaleTwoFinite q) = 2 * dist p q := by
  dsimp only [rayScaleTwoFinite]
  rw [rayCurve.graph.dist_rayMap_eq_abs_sub () (by linarith [rayCoord_nonneg p])
      (by linarith [rayCoord_nonneg q]), rayCurve_dist_eq]
  have h : 2 * rayCoord q - 2 * rayCoord p = 2 * (rayCoord q - rayCoord p) := by ring
  rw [h, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

private lemma continuous_rayScaleTwoFinite : Continuous rayScaleTwoFinite := by
  rw [Metric.continuous_iff]
  intro p ε hε
  refine ⟨ε / 2, half_pos hε, fun q hq ↦ ?_⟩
  rw [dist_rayScaleTwoFinite]
  linarith

private noncomputable def rayScaleTwoFun : rayCurve.ExtPoint → rayCurve.ExtPoint
  | .finite p => .finite (rayScaleTwoFinite p)
  | .infty r => .infty r

private lemma continuous_rayScaleTwoFun : Continuous rayScaleTwoFun := by
  rw [rayCurve.continuous_extPoint_iff_finite_and_ray]
  refine ⟨rayCurve.continuous_finitePoint.comp continuous_rayScaleTwoFinite, fun () ↦ ?_⟩
  have hscale : Tendsto
      (fun t : ℝ ↦ (ExtPoint.finite (rayCurve.graph.rayMap () (2 * t)) : rayCurve.ExtPoint))
      atTop (𝓝 (.infty () : rayCurve.ExtPoint)) :=
    (rayCurve.tendsto_rayMap_inftyPoint ()).comp
      (Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b / 2, fun t ht ↦ by linarith⟩)
  refine hscale.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  dsimp only [rayScaleTwoFun]
  rw [rayScaleTwoFinite_rayMap ht]

/-- The surjective degree-$2$ scaling morphism $\varphi : [0, \infty] \to [0, \infty]$ sending
$t \mapsto 2t$ on $[0, \infty)$ and $\infty \mapsto \infty$. -/
noncomputable def rayScaleTwo : Morphism rayCurve rayCurve where
  toFun := rayScaleTwoFun
  continuous_toFun := continuous_rayScaleTwoFun
  isMorphism_toFun := by
    refine ⟨continuous_rayScaleTwoFun, ?_⟩
    let raySub : rayCurve.Subdivision :=
      { model := rayCurve
        loopless := fun e ↦ e.elim
        pointIso := IsometryEquiv.refl _
        rayEquiv := Equiv.refl _
        rayTail_compat := fun () ↦ ⟨0, 0, le_rfl, le_rfl, fun _ _ ↦ rfl⟩ }
    refine ⟨raySub, raySub, fun () ↦ ?_, fun e ↦ e.elim, fun () ↦ ?_⟩
    · refine ⟨(), ?_⟩
      dsimp only [Function.comp_apply]
      rw [Subdivision.extPointEquiv_finite]
      change raySub.extPointEquiv.symm (.finite (rayScaleTwoFinite (.vertex ()))) =
        .finite (.vertex ())
      rw [Subdivision.extPointEquiv_symm_finite]
      refine congrArg ExtPoint.finite ?_
      change rayCurve.graph.rayMap () (2 * 0) = .vertex ()
      rw [mul_zero, rayCurve.graph.rayMap_zero]
    · refine Or.inr ⟨(), 2, by norm_num, ?_, fun t ht ↦ ?_⟩
      · dsimp only [Function.comp_apply]
        rw [Subdivision.extPointEquiv_infty]
        change raySub.extPointEquiv.symm (.infty ()) = .infty ()
        rw [Subdivision.extPointEquiv_symm_infty]
      · dsimp only [Function.comp_apply]
        rw [Subdivision.extPointEquiv_finite]
        change raySub.extPointEquiv.symm
            (.finite (rayScaleTwoFinite (rayCurve.graph.rayMap () t))) =
          .finite (rayCurve.graph.rayMap () ((2 : ℕ) * t))
        rw [Subdivision.extPointEquiv_symm_finite, rayScaleTwoFinite_rayMap ht]
        norm_num
        rfl

/-- `rayScaleTwo` is surjective onto $[0, \infty]$. -/
theorem surjective_rayScaleTwo : Function.Surjective rayScaleTwo := by
  intro y
  cases y with
  | infty r => exact ⟨.infty r, rfl⟩
  | finite p =>
    refine ⟨.finite (rayCurve.graph.rayMap () (rayCoord p / 2)), ?_⟩
    change ExtPoint.finite (rayScaleTwoFinite (rayCurve.graph.rayMap () (rayCoord p / 2))) =
      .finite p
    rw [rayScaleTwoFinite_rayMap (by linarith [rayCoord_nonneg p])]
    have hmul : 2 * (rayCoord p / 2) = rayCoord p := by ring
    rw [hmul, rayMap_rayCoord]

/-- By Proposition 3.1, the pullback `rayScaleTwo.pullback` is an injective
$\boldsymbol{T}$-algebra homomorphism. -/
theorem injective_pullback_rayScaleTwo : Function.Injective rayScaleTwo.pullback :=
  pullback_injective_of_surjective rayScaleTwo surjective_rayScaleTwo

/-! ### 3. Fiber Locus and Pulled-Back Chip-Firing Values -/

/-- The fiber locus $\mathrm{Max}'_0$ for `rayScaleTwo.pullback` is the singleton $\{0\}$. -/
theorem maxPrimeFinite_rayScaleTwo_zero :
    maxPrimeFinite rayScaleTwo.pullback (.vertex ()) = {.finite (.vertex ())} := by
  ext z'
  rw [mem_maxPrimeFinite_iff, Morphism.eval_pullback, Set.mem_singleton_iff]
  cases z' with
  | infty r =>
    change (cfPointInf rayCurve (.vertex ())).eval (.infty r) = 0 ↔
      (ExtPoint.infty r : rayCurve.ExtPoint) = .finite (.vertex ())
    rw [eval_cfPointInf_infty]
    simp
  | finite p =>
    change (cfPointInf rayCurve (.vertex ())).eval (.finite (rayScaleTwoFinite p)) = 0 ↔
      (ExtPoint.finite p : rayCurve.ExtPoint) = .finite (.vertex ())
    rw [eval_cfPointInf_finite, ← EReal.coe_zero, EReal.coe_eq_coe_iff,
      dist_comm, rayCurve_dist_vertex]
    have hcoord : rayCoord (rayScaleTwoFinite p) = 2 * rayCoord p :=
      rayCoord_rayMap (by linarith [rayCoord_nonneg p])
    rw [hcoord]
    constructor
    · intro h0
      have hp0 : rayCoord p = 0 := by linarith
      refine congrArg ExtPoint.finite ?_
      rw [← rayMap_rayCoord p, hp0, rayCurve.graph.rayMap_zero]
    · intro hp
      have hp' : p = .vertex () := ExtPoint.finite.inj hp
      subst hp'
      change -(2 * (0 : ℝ)) = 0
      ring

/-- Pointwise formula for $\varphi^*(\mathrm{CF}(\{0\}, \varepsilon))$ along the ray:
$\varphi^*(\mathrm{CF}(\{0\}, \varepsilon))(t) = -\min(2t, \varepsilon)$ for all $t \ge 0$. -/
theorem eval_pullback_rayScaleTwo_cfPoint_zero (ε : ℝ) (hε : 0 < ε) (t : ℝ) (ht : 0 ≤ t) :
    (rayScaleTwo.pullback (cfPoint rayCurve (.vertex ()) ε hε)).eval
        (.finite (rayCurve.graph.rayMap () t)) =
      ((-min (2 * t) ε : ℝ) : EReal) := by
  rw [Morphism.eval_pullback]
  change (cfPoint rayCurve (.vertex ()) ε hε).eval
      (.finite (rayScaleTwoFinite (rayCurve.graph.rayMap () t))) =
    ((-min (2 * t) ε : ℝ) : EReal)
  rw [rayScaleTwoFinite_rayMap ht, eval_cfPoint_finite, dist_comm,
    rayCurve_dist_rayMap_vertex (by linarith)]

/-! ### 4. Counterexample to the Literal Metric Neighborhood in Claim 3.7 -/

/-- On `rayCurve` with the surjective degree-$2$ morphism `rayScaleTwo`, for **every**
$\varepsilon > 0$ the punctured metric $\varepsilon$-neighborhood
$U' \setminus \mathrm{Max}'_0$ is connected (equal to $(0, \varepsilon)$), yet
`rayScaleTwo.pullback (cfPoint rayCurve (.vertex ()) ε hε)` is not affine on $(0, \varepsilon)$. -/
theorem rayScaleTwo_not_affine_on_metric_eps_nbhd (ε : ℝ) (hε : 0 < ε) :
    let U' : Set rayCurve.ExtPoint :=
      {z' | ∃ p', z' = .finite p' ∧ dist p' (.vertex ()) < ε}
    (U' \ maxPrimeFinite rayScaleTwo.pullback (.vertex ()) =
        {z' | ∃ t : Set.Ioi (0 : ℝ), t.1 < ε ∧ z' = .finite (.ray () t)}) ∧
      IsConnected (U' \ maxPrimeFinite rayScaleTwo.pullback (.vertex ())) ∧
      ¬ ∃ (m c : ℝ), ∀ (t : ℝ), 0 < t → t < ε →
        (rayScaleTwo.pullback (cfPoint rayCurve (.vertex ()) ε hε)).eval
            (.finite (rayCurve.graph.rayMap () t)) =
          ((m * t + c : ℝ) : EReal) := by
  intro U'
  have hset : U' \ maxPrimeFinite rayScaleTwo.pullback (.vertex ()) =
      {z' | ∃ t : Set.Ioi (0 : ℝ), t.1 < ε ∧ z' = .finite (.ray () t)} := by
    rw [maxPrimeFinite_rayScaleTwo_zero]
    ext z'
    simp only [U', Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨p', rfl, hdist⟩, hne⟩
      cases p' with
      | vertex u => cases u; exact absurd rfl hne
      | edge e _ => exact e.elim
      | ray r t =>
        cases r
        refine ⟨t, ?_, rfl⟩
        rwa [rayCurve_dist_vertex] at hdist
    · rintro ⟨t, htε, rfl⟩
      refine ⟨⟨.ray () t, rfl, ?_⟩, ?_⟩
      · rwa [rayCurve_dist_vertex]
      · intro h
        exact nomatch ExtPoint.finite.inj h
  have himg : U' \ maxPrimeFinite rayScaleTwo.pullback (.vertex ()) =
      (fun t : ℝ ↦ (ExtPoint.finite (rayCurve.graph.rayMap () t) : rayCurve.ExtPoint)) ''
        Set.Ioo 0 ε := by
    rw [hset]
    ext z'
    simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_Ioo]
    constructor
    · rintro ⟨t, htε, rfl⟩
      refine ⟨t.1, ⟨t.2, htε⟩, ?_⟩
      rw [rayCurve.graph.rayMap_coe_Ioi]
    · rintro ⟨t, ⟨ht0, htε⟩, rfl⟩
      refine ⟨⟨t, ht0⟩, htε, ?_⟩
      rw [rayCurve.graph.rayMap_of_pos () ht0]
  have hconn : IsConnected (U' \ maxPrimeFinite rayScaleTwo.pullback (.vertex ())) := by
    rw [himg]
    exact (isConnected_Ioo hε).image _
      (rayCurve.continuous_finitePoint.comp (rayCurve.graph.continuous_rayMap ())).continuousOn
  refine ⟨hset, hconn, ?_⟩
  rintro ⟨m, c, hmc⟩
  have h1 := hmc (ε / 4) (by linarith) (by linarith)
  have h2 := hmc (ε / 2) (by linarith) (by linarith)
  have h3 := hmc (3 * ε / 4) (by linarith) (by linarith)
  rw [eval_pullback_rayScaleTwo_cfPoint_zero ε hε (ε / 4) (by linarith),
    EReal.coe_eq_coe_iff, min_eq_left (by linarith)] at h1
  rw [eval_pullback_rayScaleTwo_cfPoint_zero ε hε (ε / 2) (by linarith),
    EReal.coe_eq_coe_iff, min_eq_right (by linarith)] at h2
  rw [eval_pullback_rayScaleTwo_cfPoint_zero ε hε (3 * ε / 4) (by linarith),
    EReal.coe_eq_coe_iff, min_eq_right (by linarith)] at h3
  linarith

/-- Disproof of the literal metric-$\varepsilon$-neighborhood reading of Claim 3.7:
there exist tropical curves $\Gamma_1, \Gamma_2$, an injective $\boldsymbol{T}$-algebra
homomorphism $\psi : \mathrm{Rat}(\Gamma_1) \to \mathrm{Rat}(\Gamma_2)$, and a finite point
$x \in \Gamma_1 \setminus \Gamma_{1\infty}$ with singleton fiber $\mathrm{Max}'_x = \{q_0\}$ such
that for every $\varepsilon > 0$, the punctured metric $\varepsilon$-neighborhood
$U' \setminus \mathrm{Max}'_x$ is connected while $\psi(\mathrm{CF}(\{x\}, \varepsilon))$ fails to
be affine as a function of $\mathrm{dist}(\cdot, q_0)$ on $U' \setminus \mathrm{Max}'_x$. -/
theorem claim37_literal_metric_nbhd_counterexample :
    ∃ (Γ₁ Γ₂ : TropicalCurve.{0}) (ψ : Rat Γ₁ →ₐ[TropicalSemifield] Rat Γ₂)
      (q₀ : Γ₂.graph.Point) (x : Γ₁.graph.Point),
      Function.Injective ψ ∧
      maxPrimeFinite ψ x = {.finite q₀} ∧
      ∀ (ε : ℝ) (hε : 0 < ε),
        let U' : Set Γ₂.ExtPoint :=
          {z' | ∃ p' : Γ₂.graph.Point, z' = .finite p' ∧ dist p' q₀ < ε}
        IsConnected (U' \ maxPrimeFinite ψ x) ∧
        ¬ ∃ (m c : ℝ), ∀ (p' : Γ₂.graph.Point),
          (.finite p' : Γ₂.ExtPoint) ∈ U' \ maxPrimeFinite ψ x →
            (ψ (cfPoint Γ₁ x ε hε)).eval (.finite p') =
              ((m * dist p' q₀ + c : ℝ) : EReal) := by
  refine ⟨rayCurve, rayCurve, rayScaleTwo.pullback, .vertex (), .vertex (),
    injective_pullback_rayScaleTwo, maxPrimeFinite_rayScaleTwo_zero, fun ε hε ↦ ?_⟩
  obtain ⟨hset, hconn, hnotaff⟩ := rayScaleTwo_not_affine_on_metric_eps_nbhd ε hε
  refine ⟨hconn, ?_⟩
  rintro ⟨m, c, hmc⟩
  apply hnotaff
  refine ⟨m, c, fun t ht0 htε ↦ ?_⟩
  have hmem : (ExtPoint.finite (rayCurve.graph.rayMap () t) : rayCurve.ExtPoint) ∈
      {z' : rayCurve.ExtPoint | ∃ p' : rayCurve.graph.Point,
          z' = .finite p' ∧ dist p' (.vertex ()) < ε} \
        maxPrimeFinite rayScaleTwo.pullback (.vertex ()) := by
    rw [hset]
    exact ⟨⟨t, ht0⟩, htε, by rw [rayCurve.graph.rayMap_of_pos () ht0]⟩
  have hval := hmc (rayCurve.graph.rayMap () t) hmem
  rwa [rayCurve_dist_rayMap_vertex ht0.le] at hval

end Papers.arxiv_2304_03508
