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

public import Papers.arxiv_2304_03508.TropicalCurve
public import PaperLib.Analysis.MetricGraph.PiecewiseAffine
public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Rational Function Semifields, Zeros/Poles, and Chip Firing Moves

Formalization of Section 2.3 of JuAe Song, *$\boldsymbol{T}$-algebra homomorphisms between
rational function semifields of tropical curves* (`arXiv:2304.03508`):

1. **Rational function semifield $\mathrm{Rat}(\Gamma)$** (`NonzeroRat`, `Rat`):
   A rational function $f \in \mathrm{Rat}(\Gamma)$ is either the constant $-\infty$ function
   (`none`) or a continuous function $\Gamma \to \mathbb{R} \cup \{\pm \infty\}$ (`some f`)
   finite on $\Gamma \setminus \Gamma_\infty$ whose finite restriction is piecewise affine with
   integer slopes and finitely many pieces (`MetricGraph.IsPiecewiseIntegralAffine`).
   We equip `Rat Γ` with its max-plus `Semifield (Rat Γ)` and `Algebra TropicalSemifield (Rat Γ)`
   structures, where operations are defined pointwise on finite points and extended continuously
   to $\Gamma_\infty$.
2. **Zeros and poles** (`NonzeroRat.outgoingSlopeInfty`, `NonzeroRat.IsZeroAt`,
   `NonzeroRat.IsPoleAt`):
   At a point at infinity $x \in \Gamma_\infty$, the outgoing slope is minus the terminal slope
   along the incident ray; zeros (resp. poles) occur where the sum of outgoing slopes is
   strictly positive (resp. strictly negative).
3. **Chip firing moves** (`cfPoint`, `cfPointInf`, `cfRayComplement`):
   Construction and tropical algebraic identities for $\mathrm{CF}(\{x\}, l)$,
   $\mathrm{CF}(\{x\}, \infty)$, and $\mathrm{CF}(\Gamma \setminus (y, x], \infty)$.

## Main declarations

- `TropicalCurve.continuous_extPoint_iff_finite_and_ray`, `TropicalCurve.dense_finitePoints`,
  `TropicalCurve.ext_of_finite_of_continuous`
- `NonzeroRat`, `NonzeroRat.eval`, `NonzeroRat.continuous_eval`,
  `NonzeroRat.rayTerminalSlope`, `NonzeroRat.rayTerminalIntercept`
- `Rat`, `Rat.eval`, `Rat.ext_of_finite_eval`, `Rat.ext_of_eval`,
  `instSemifieldRat`, `instAlgebraTropicalSemifieldRat`
- `NonzeroRat.outgoingSlopeInfty`, `NonzeroRat.IsZeroAt`, `NonzeroRat.IsPoleAt`
- `cfPoint`, `cfPointInf`, `cfRayComplement`

## Source correspondence

- `main.tex` (`arXiv:2304.03508`):
  - Rational functions, semifield structure, and $\boldsymbol{T}$-algebra structure:
    `NonzeroRat`, `Rat`, `instSemifieldRat`, `instAlgebraTropicalSemifieldRat`.
  - Zeros and poles: `NonzeroRat.outgoingSlopeInfty`, `NonzeroRat.IsZeroAt`,
    `NonzeroRat.IsPoleAt`.
  - Chip firing moves: `cfPoint`, `cfPointInf`, `cfRayComplement`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2304_03508

open MaxTropical MetricGraph Topology Filter

universe u

/-! ### 1. Continuity & Density Criteria on `TropicalCurve.ExtPoint` -/

namespace TropicalCurve

/-- A map `g : Γ.ExtPoint → β` is continuous iff its restriction to `Γ.graph.Point` is continuous
and for every ray `r : Γ.Ray`, `g (.finite (Γ.graph.rayMap r t))` tends to `g (.infty r)` as
`t → +∞`. -/
theorem continuous_extPoint_iff_finite_and_ray {β : Type*} [TopologicalSpace β]
    (Γ : TropicalCurve.{u}) (g : Γ.ExtPoint → β) :
    Continuous g ↔
      Continuous (fun p : Γ.graph.Point ↦ g (.finite p)) ∧
        ∀ r : Γ.Ray, Tendsto (fun t : ℝ ↦ g (.finite (Γ.graph.rayMap r t)))
          atTop (𝓝 (g (.infty r))) := by
  refine ⟨fun hg ↦ ⟨hg.comp Γ.continuous_finitePoint, fun r ↦
    (hg.tendsto (.infty r)).comp (Γ.tendsto_rayMap_inftyPoint r)⟩, ?_⟩
  rintro ⟨hfin, hray⟩
  rw [continuous_def]
  intro U hU
  refine ⟨hU.preimage hfin, fun r hrU ↦ ?_⟩
  obtain ⟨R₀, hR₀⟩ := Filter.eventually_atTop.mp (hray r (hU.mem_nhds hrU))
  exact ⟨max 0 R₀, le_max_left 0 R₀, fun t ht ↦ hR₀ t ((le_max_right 0 R₀).trans ht.le)⟩

/-- The finite locus `Γ.finitePoints` is dense in `Γ.ExtPoint`. -/
theorem dense_finitePoints (Γ : TropicalCurve.{u}) : Dense Γ.finitePoints := by
  intro x
  cases x with
  | finite p => exact subset_closure ⟨p, rfl⟩
  | infty r =>
    exact mem_closure_of_tendsto (Γ.tendsto_rayMap_inftyPoint r)
      (Filter.Eventually.of_forall fun t ↦ ⟨Γ.graph.rayMap r t, rfl⟩)

/-- Two continuous maps from `Γ.ExtPoint` to a Hausdorff space `β` that agree on all finite
points are equal everywhere. -/
theorem ext_of_finite_of_continuous {β : Type*} [TopologicalSpace β] [T2Space β]
    (Γ : TropicalCurve.{u}) {f g : Γ.ExtPoint → β} (hf : Continuous f) (hg : Continuous g)
    (hfin : ∀ p : Γ.graph.Point, f (.finite p) = g (.finite p)) : f = g :=
  hf.ext_on Γ.dense_finitePoints hg (by
    rintro _ ⟨p, rfl⟩
    exact hfin p)

end TropicalCurve

/-! ### 2. Lattice Closure of Piecewise Integral-Affine Functions -/

section LatticePIA

private lemma min_eq_neg_max_neg (x y : ℝ) : min x y = -max (-x) (-y) := by
  rcases le_total x y with h | h
  · rw [min_eq_left h, max_eq_left (neg_le_neg h), neg_neg]
  · rw [min_eq_right h, max_eq_right (neg_le_neg h), neg_neg]

private lemma rightSlopeOnIcc_max_int {a b t : ℝ} {f g : ℝ → ℝ}
    (hf : IsPiecewiseAffineOnIcc a b f) (hg : IsPiecewiseAffineOnIcc a b g)
    (hat : a ≤ t) (htb : t < b)
    (hmf : rightSlopeOnIcc a b f t ∈ Set.range ((↑) : ℤ → ℝ))
    (hmg : rightSlopeOnIcc a b g t ∈ Set.range ((↑) : ℤ → ℝ)) :
    rightSlopeOnIcc a b (fun s ↦ max (f s) (g s)) t ∈ Set.range ((↑) : ℤ → ℝ) := by
  obtain ⟨ε₁, hε₁, hspec₁⟩ := hf.exists_right_affine hat htb
  obtain ⟨ε₂, hε₂, hspec₂⟩ := hg.exists_right_affine hat htb
  obtain ⟨kf, hkf⟩ := hmf
  obtain ⟨kg, hkg⟩ := hmg
  let m₁ := rightSlopeOnIcc a b f t
  let m₂ := rightSlopeOnIcc a b g t
  rcases lt_trichotomy (f t) (g t) with hlt | heq | hgt
  · let D := |m₁| + |m₂| + 1
    have hD : 0 < D := by linarith [abs_nonneg m₁, abs_nonneg m₂]
    let δ := min (min ε₁ ε₂) ((g t - f t) / (2 * D))
    have hδ : 0 < δ := lt_min (lt_min hε₁ hε₂) (div_pos (sub_pos.mpr hlt) (by linarith))
    have hδ₁ : δ ≤ ε₁ :=
      (min_le_left (min ε₁ ε₂) ((g t - f t) / (2 * D))).trans (min_le_left ε₁ ε₂)
    have hδ₂ : δ ≤ ε₂ :=
      (min_le_left (min ε₁ ε₂) ((g t - f t) / (2 * D))).trans (min_le_right ε₁ ε₂)
    have hδ₃ : δ ≤ (g t - f t) / (2 * D) := min_le_right (min ε₁ ε₂) ((g t - f t) / (2 * D))
    refine ⟨kg, ?_⟩
    rw [hkg, eq_comm]
    refine rightSlopeOnIcc_eq_of_affine hat htb hδ fun s hs ↦ ?_
    have hs1 : s ∈ Set.Icc t (min b (t + ε₁)) :=
      ⟨hs.1, hs.2.trans (min_le_min le_rfl (by linarith))⟩
    have hs2 : s ∈ Set.Icc t (min b (t + ε₂)) :=
      ⟨hs.1, hs.2.trans (min_le_min le_rfl (by linarith))⟩
    have hst0 : 0 ≤ s - t := sub_nonneg.mpr hs.1
    have hstδ : s - t ≤ (g t - f t) / (2 * D) := by
      have h1 := hs.2.trans (min_le_right b (t + δ))
      linarith
    have hmul : (m₁ - m₂) * (s - t) < g t - f t := by
      have hle1 : m₁ - m₂ ≤ D := by linarith [le_abs_self m₁, neg_abs_le m₂]
      have h1 : (m₁ - m₂) * (s - t) ≤ D * (s - t) :=
        mul_le_mul_of_nonneg_right hle1 hst0
      have h2 : D * (s - t) ≤ (g t - f t) / 2 := by
        calc D * (s - t) ≤ D * ((g t - f t) / (2 * D)) :=
              mul_le_mul_of_nonneg_left hstδ hD.le
          _ = (g t - f t) / 2 := by field_simp [hD.ne']
      linarith [sub_pos.mpr hlt]
    have hle : f s ≤ g s := by
      rw [hspec₁ s hs1, hspec₂ s hs2]
      linarith [show m₁ * (s - t) - m₂ * (s - t) = (m₁ - m₂) * (s - t) by ring]
    rw [max_eq_right hle, max_eq_right hlt.le, hspec₂ s hs2]
  · let δ := min ε₁ ε₂
    have hδ : 0 < δ := lt_min hε₁ hε₂
    have hδ₁ : δ ≤ ε₁ := min_le_left ε₁ ε₂
    have hδ₂ : δ ≤ ε₂ := min_le_right ε₁ ε₂
    refine ⟨max kf kg, ?_⟩
    rw [Int.cast_max, hkf, hkg, eq_comm]
    refine rightSlopeOnIcc_eq_of_affine hat htb hδ fun s hs ↦ ?_
    have hs1 : s ∈ Set.Icc t (min b (t + ε₁)) :=
      ⟨hs.1, hs.2.trans (min_le_min le_rfl (by linarith))⟩
    have hs2 : s ∈ Set.Icc t (min b (t + ε₂)) :=
      ⟨hs.1, hs.2.trans (min_le_min le_rfl (by linarith))⟩
    have hst0 : 0 ≤ s - t := sub_nonneg.mpr hs.1
    rw [hspec₁ s hs1, hspec₂ s hs2, heq]
    rcases le_total m₁ m₂ with hm | hm
    · rw [max_eq_right hm, max_eq_right (add_le_add_right
        (mul_le_mul_of_nonneg_right hm hst0) _), max_self]
    · rw [max_eq_left hm, max_eq_left (add_le_add_right
        (mul_le_mul_of_nonneg_right hm hst0) _), max_self]
  · let D := |m₁| + |m₂| + 1
    have hD : 0 < D := by linarith [abs_nonneg m₁, abs_nonneg m₂]
    let δ := min (min ε₁ ε₂) ((f t - g t) / (2 * D))
    have hδ : 0 < δ := lt_min (lt_min hε₁ hε₂) (div_pos (sub_pos.mpr hgt) (by linarith))
    have hδ₁ : δ ≤ ε₁ :=
      (min_le_left (min ε₁ ε₂) ((f t - g t) / (2 * D))).trans (min_le_left ε₁ ε₂)
    have hδ₂ : δ ≤ ε₂ :=
      (min_le_left (min ε₁ ε₂) ((f t - g t) / (2 * D))).trans (min_le_right ε₁ ε₂)
    have hδ₃ : δ ≤ (f t - g t) / (2 * D) := min_le_right (min ε₁ ε₂) ((f t - g t) / (2 * D))
    refine ⟨kf, ?_⟩
    rw [hkf, eq_comm]
    refine rightSlopeOnIcc_eq_of_affine hat htb hδ fun s hs ↦ ?_
    have hs1 : s ∈ Set.Icc t (min b (t + ε₁)) :=
      ⟨hs.1, hs.2.trans (min_le_min le_rfl (by linarith))⟩
    have hs2 : s ∈ Set.Icc t (min b (t + ε₂)) :=
      ⟨hs.1, hs.2.trans (min_le_min le_rfl (by linarith))⟩
    have hst0 : 0 ≤ s - t := sub_nonneg.mpr hs.1
    have hstδ : s - t ≤ (f t - g t) / (2 * D) := by
      have h1 := hs.2.trans (min_le_right b (t + δ))
      linarith
    have hmul : (m₂ - m₁) * (s - t) < f t - g t := by
      have hle1 : m₂ - m₁ ≤ D := by linarith [le_abs_self m₂, neg_abs_le m₁]
      have h1 : (m₂ - m₁) * (s - t) ≤ D * (s - t) :=
        mul_le_mul_of_nonneg_right hle1 hst0
      have h2 : D * (s - t) ≤ (f t - g t) / 2 := by
        calc D * (s - t) ≤ D * ((f t - g t) / (2 * D)) :=
              mul_le_mul_of_nonneg_left hstδ hD.le
          _ = (f t - g t) / 2 := by field_simp [hD.ne']
      linarith [sub_pos.mpr hgt]
    have hle : g s ≤ f s := by
      rw [hspec₁ s hs1, hspec₂ s hs2]
      linarith [show m₂ * (s - t) - m₁ * (s - t) = (m₂ - m₁) * (s - t) by ring]
    rw [max_eq_left hle, max_eq_left hgt.le, hspec₁ s hs1]

lemma isPiecewiseIntegralAffine_max {V BEdge Ray : Type*} {G : MetricGraph V BEdge Ray}
    {F H : G.Point → ℝ} (hF : G.IsPiecewiseIntegralAffine F)
    (hH : G.IsPiecewiseIntegralAffine H) :
    G.IsPiecewiseIntegralAffine (fun x ↦ max (F x) (H x)) := by
  refine ⟨hF.1.max hH.1, fun e t ht ↦ ?_, fun r t ht ↦ ?_⟩
  · exact rightSlopeOnIcc_max_int (hF.1.1 e) (hH.1.1 e) ht.1 ht.2
      (hF.2.1 e t ht) (hH.2.1 e t ht)
  · exact rightSlopeOnIcc_max_int ((hF.1.2 r).toIcc _) ((hH.1.2 r).toIcc _) ht
      ((by linarith : t < t + 1).trans_le (le_max_right 1 _))
      (hF.2.2 r t ht) (hH.2.2 r t ht)

lemma isPiecewiseIntegralAffine_min {V BEdge Ray : Type*} {G : MetricGraph V BEdge Ray}
    {F H : G.Point → ℝ} (hF : G.IsPiecewiseIntegralAffine F)
    (hH : G.IsPiecewiseIntegralAffine H) :
    G.IsPiecewiseIntegralAffine (fun x ↦ min (F x) (H x)) := by
  have h := (isPiecewiseIntegralAffine_max hF.neg hH.neg).neg
  refine ⟨⟨fun e ↦ (h.1.1 e).congr fun s _ ↦ min_eq_neg_max_neg _ _,
    fun r ↦ (h.1.2 r).congr fun s _ ↦ min_eq_neg_max_neg _ _⟩,
    fun e t ht ↦ ?_, fun r t ht ↦ ?_⟩
  · have hcongr : (fun s ↦ -max (-F (G.edgeMap e s)) (-H (G.edgeMap e s))) =
        (fun s ↦ min (F (G.edgeMap e s)) (H (G.edgeMap e s))) :=
      funext fun s ↦ (min_eq_neg_max_neg _ _).symm
    simpa [hcongr] using h.2.1 e t ht
  · have hcongr : (fun s ↦ -max (-F (G.rayMap r s)) (-H (G.rayMap r s))) =
        (fun s ↦ min (F (G.rayMap r s)) (H (G.rayMap r s))) :=
      funext fun s ↦ (min_eq_neg_max_neg _ _).symm
    simpa [hcongr] using h.2.2 r t ht

lemma isPiecewiseIntegralAffine_const {V BEdge Ray : Type*} (G : MetricGraph V BEdge Ray)
    (c : ℝ) : G.IsPiecewiseIntegralAffine (fun _ ↦ c) :=
  ⟨MetricGraph.isPiecewiseAffine_const G c,
    fun e t ht ↦ ⟨0, by simp [rightSlopeOnIcc_const c ht.1 ht.2]⟩,
    fun r t ht ↦ ⟨0, by simp [rightSlopeOnIci_const c ht]⟩⟩

end LatticePIA

/-! ### 3. Rational Function Semifield `Rat Γ` and `TropicalSemifield`-Algebra Structure -/

/-- A nonzero rational function on a tropical curve $\Gamma$, represented by its finite real-valued
piecewise integral-affine function on `Γ.graph.Point` (which extends uniquely by continuity to
`Γ.ExtPoint`). -/
structure NonzeroRat (Γ : TropicalCurve.{u}) : Type u where
  /-- Values on the finite locus $\Gamma \setminus \Gamma_\infty$. -/
  toFun : Γ.graph.Point → ℝ
  /-- Piecewise affine with integer slopes and finitely many pieces on every bounded edge and
  ray. -/
  piecewiseIntegralAffine : Γ.graph.IsPiecewiseIntegralAffine toFun

@[ext] lemma NonzeroRat.ext {Γ : TropicalCurve.{u}} {f g : NonzeroRat Γ}
    (h : ∀ p : Γ.graph.Point, f.toFun p = g.toFun p) : f = g := by
  cases f; cases g; congr 1; exact funext h

namespace NonzeroRat

variable {Γ : TropicalCurve.{u}}

/-- Continuity of `f.toFun` on the finite metric graph `Γ.graph.Point`. -/
theorem continuous (f : NonzeroRat Γ) : Continuous f.toFun :=
  f.piecewiseIntegralAffine.isPiecewiseAffine.continuous

lemma exists_ray_terminal_affine (f : NonzeroRat Γ) (r : Γ.Ray) :
    ∃ (R : ℝ) (k : ℤ) (b : ℝ), 0 ≤ R ∧
      ∀ t ≥ R, f.toFun (Γ.graph.rayMap r t) = (k : ℝ) * t + b := by
  obtain ⟨R, hR, _, m, b, htail⟩ := f.piecewiseIntegralAffine.isPiecewiseAffine.2 r
  obtain ⟨k, hk⟩ := f.piecewiseIntegralAffine.2.2 r R hR
  have hslope : rightSlopeOnIci (fun s ↦ f.toFun (Γ.graph.rayMap r s)) R = m := by
    rw [rightSlopeOnIci_def]
    exact rightSlopeOnIcc_eq_of_eq_mul_add (u := R) (v := R + 1)
      hR (le_max_right 1 (R + 1)) le_rfl (by linarith) (fun s hs ↦ htail s hs.1)
  have hkm : (k : ℝ) = m := hk.trans hslope
  refine ⟨R, k, b, hR, fun t ht ↦ ?_⟩
  have ht' := htail t ht
  dsimp only at ht'
  rw [ht', hkm]

/-- Terminal integral slope of `f` along ray `r` near infinity. -/
noncomputable def rayTerminalSlope (f : NonzeroRat Γ) (r : Γ.Ray) : ℤ :=
  Classical.choose (Classical.choose_spec (exists_ray_terminal_affine f r))

/-- Terminal affine intercept of `f` along ray `r` near infinity. -/
noncomputable def rayTerminalIntercept (f : NonzeroRat Γ) (r : Γ.Ray) : ℝ :=
  Classical.choose
    (Classical.choose_spec (Classical.choose_spec (exists_ray_terminal_affine f r)))

lemma eventually_eq_rayTerminal (f : NonzeroRat Γ) (r : Γ.Ray) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ t ≥ R,
      f.toFun (Γ.graph.rayMap r t) =
        (f.rayTerminalSlope r : ℝ) * t + f.rayTerminalIntercept r := by
  let R := Classical.choose (exists_ray_terminal_affine f r)
  have h1 := Classical.choose_spec (exists_ray_terminal_affine f r)
  have h2 := Classical.choose_spec h1
  have h3 := Classical.choose_spec h2
  exact ⟨R, h3.1, h3.2⟩

lemma rayTerminalSlope_eq_of_eventually_eq (f : NonzeroRat Γ) (r : Γ.Ray) {R₀ : ℝ} {k : ℤ}
    {b : ℝ} (h : ∀ t ≥ R₀, f.toFun (Γ.graph.rayMap r t) = (k : ℝ) * t + b) :
    f.rayTerminalSlope r = k := by
  obtain ⟨R, _, hR⟩ := f.eventually_eq_rayTerminal r
  let T := max (max R R₀) 0
  have h1 := hR T ((le_max_left R R₀).trans (le_max_left _ 0))
  have h2 := h T ((le_max_right R R₀).trans (le_max_left _ 0))
  have h3 := hR (T + 1) (by linarith [le_max_left R R₀, le_max_left (max R R₀) 0])
  have h4 := h (T + 1) (by linarith [le_max_right R R₀, le_max_left (max R R₀) 0])
  have hreal : (f.rayTerminalSlope r : ℝ) = (k : ℝ) := by linarith
  exact Int.cast_injective hreal

lemma rayTerminalIntercept_eq_of_eventually_eq (f : NonzeroRat Γ) (r : Γ.Ray) {R₀ : ℝ} {k : ℤ}
    {b : ℝ} (h : ∀ t ≥ R₀, f.toFun (Γ.graph.rayMap r t) = (k : ℝ) * t + b) :
    f.rayTerminalIntercept r = b := by
  have hk := f.rayTerminalSlope_eq_of_eventually_eq r h
  obtain ⟨R, _, hR⟩ := f.eventually_eq_rayTerminal r
  let T := max R R₀
  have h1 := hR T (le_max_left R R₀)
  have h2 := h T (le_max_right R R₀)
  rw [hk] at h1
  linarith

/-- Continuous evaluation of a nonzero rational function `f` on `Γ.ExtPoint` taking values in
`EReal = ℝ ∪ {±∞}`, finite on `Γ.graph.Point` and taking values `⊥, ⊤, (b : EReal)` at `.infty r`
according to the sign of `f.rayTerminalSlope r`. -/
noncomputable def eval (f : NonzeroRat Γ) : Γ.ExtPoint → EReal
  | .finite p => (f.toFun p : EReal)
  | .infty r =>
    if 0 < f.rayTerminalSlope r then ⊤
    else if f.rayTerminalSlope r < 0 then ⊥
    else (f.rayTerminalIntercept r : EReal)

@[simp] lemma eval_finite (f : NonzeroRat Γ) (p : Γ.graph.Point) :
    f.eval (.finite p) = (f.toFun p : EReal) := rfl

lemma eval_infty (f : NonzeroRat Γ) (r : Γ.Ray) :
    f.eval (.infty r) =
      if 0 < f.rayTerminalSlope r then ⊤
      else if f.rayTerminalSlope r < 0 then ⊥
      else (f.rayTerminalIntercept r : EReal) := rfl

/-- Evaluation `f.eval : Γ.ExtPoint → EReal` is globally continuous on the compactified curve. -/
theorem continuous_eval (f : NonzeroRat Γ) : Continuous f.eval := by
  rw [Γ.continuous_extPoint_iff_finite_and_ray]
  refine ⟨continuous_coe_real_ereal.comp f.continuous, fun r ↦ ?_⟩
  obtain ⟨R, _, htail⟩ := f.eventually_eq_rayTerminal r
  rw [eval_infty]
  split_ifs with hpos hneg
  · have hkpos : (0 : ℝ) < (f.rayTerminalSlope r : ℝ) := Int.cast_pos.mpr hpos
    have hlim : Tendsto (fun t : ℝ ↦ (f.rayTerminalSlope r : ℝ) * t + f.rayTerminalIntercept r)
        atTop atTop :=
      Tendsto.atTop_add (tendsto_id.const_mul_atTop hkpos) tendsto_const_nhds
    rw [tendsto_order]
    refine ⟨fun a ha ↦ ?_, fun a ha ↦ absurd ha (not_lt_of_ge le_top)⟩
    cases a with
    | bot => exact Filter.Eventually.of_forall fun _ ↦ EReal.bot_lt_coe _
    | top => exact absurd ha (lt_irrefl _)
    | coe c =>
      obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp (tendsto_atTop.mp hlim (c + 1))
      refine Filter.eventually_atTop.mpr ⟨max R T₀, fun t ht ↦ ?_⟩
      simp only [eval_finite, htail t ((le_max_left R T₀).trans ht), EReal.coe_lt_coe_iff]
      linarith [hT₀ t ((le_max_right R T₀).trans ht)]
  · have hkneg : (f.rayTerminalSlope r : ℝ) < 0 := Int.cast_lt_zero.mpr hneg
    have hlim : Tendsto (fun t : ℝ ↦ (f.rayTerminalSlope r : ℝ) * t + f.rayTerminalIntercept r)
        atTop atBot := by
      have h1 : Tendsto (fun t : ℝ ↦ -((-(f.rayTerminalSlope r : ℝ)) * t)) atTop atBot :=
        tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop (by linarith))
      exact (Tendsto.atBot_add h1 (tendsto_const_nhds (x := f.rayTerminalIntercept r))).congr
        fun t ↦ by ring
    rw [tendsto_order]
    refine ⟨fun a ha ↦ absurd ha (not_lt_of_ge bot_le), fun a ha ↦ ?_⟩
    cases a with
    | bot => exact absurd ha (lt_irrefl _)
    | top => exact Filter.Eventually.of_forall fun _ ↦ EReal.coe_lt_top _
    | coe c =>
      obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp (tendsto_atBot.mp hlim (c - 1))
      refine Filter.eventually_atTop.mpr ⟨max R T₀, fun t ht ↦ ?_⟩
      simp only [eval_finite, htail t ((le_max_left R T₀).trans ht), EReal.coe_lt_coe_iff]
      linarith [hT₀ t ((le_max_right R T₀).trans ht)]
  · have hk0 : f.rayTerminalSlope r = 0 := by omega
    exact tendsto_const_nhds.congr'
      (Filter.eventually_atTop.mpr ⟨R, fun t ht ↦ by simp [eval_finite, htail t ht, hk0]⟩)

lemma ext_of_finite_eval {f g : NonzeroRat Γ}
    (h : ∀ p : Γ.graph.Point, f.eval (.finite p) = g.eval (.finite p)) : f = g := by
  ext p
  exact EReal.coe_injective (h p)

/-! #### Zeros and Poles (Section 2.3) -/

/-- Outgoing slope of `f` at a point at infinity `x = .infty r`, defined in Section 2.3 as
minus the slope of `f` from `y` to `x` along the unique incident ray. -/
noncomputable def outgoingSlopeInfty (f : NonzeroRat Γ) (r : Γ.Ray) : ℤ :=
  -f.rayTerminalSlope r

/-- Sum of outgoing slopes of `f` at a finite point `p ∈ Γ \ Γ_∞` computed in a subdivision
realizing `p` as a vertex. -/
noncomputable def sumOutgoingSlopesFinite (f : NonzeroRat Γ) (p : Γ.graph.Point) : ℤ := by
  classical
  let S := Classical.choose (Γ.exists_loopless_subdivision_containing {p})
  let hS := Classical.choose_spec (Γ.exists_loopless_subdivision_containing {p})
  let v : S.model.V := Classical.choose (hS p (Finset.mem_singleton_self p))
  let f' : S.model.graph.Point → ℝ := fun q ↦ f.toFun (S.pointIso q)
  exact
    (∑ e ∈ Finset.univ.filter (fun e : S.model.BEdge ↦ S.model.graph.src e = v),
        Int.floor (rightSlopeOnIcc 0 (S.model.graph.edgeLen e)
          (fun t ↦ f' (S.model.graph.edgeMap e t)) 0)) +
      (∑ e ∈ Finset.univ.filter (fun e : S.model.BEdge ↦ S.model.graph.tgt e = v),
        Int.floor (-leftSlopeOnIcc 0 (S.model.graph.edgeLen e)
          (fun t ↦ f' (S.model.graph.edgeMap e t)) (S.model.graph.edgeLen e))) +
      (∑ r ∈ Finset.univ.filter (fun r : S.model.Ray ↦ S.model.graph.rayOrigin r = v),
        Int.floor (rightSlopeOnIci (fun t ↦ f' (S.model.graph.rayMap r t)) 0))

/-- Sum of outgoing slopes of `f ∈ Rat(Γ) \ {-∞}` at any point `x : Γ.ExtPoint`. -/
noncomputable def sumOutgoingSlopes (f : NonzeroRat Γ) : Γ.ExtPoint → ℤ
  | .finite p => f.sumOutgoingSlopesFinite p
  | .infty r => f.outgoingSlopeInfty r

/-- `x` is a *zero* of `f ∈ Rat(Γ) \ {-∞}` if the sum of outgoing slopes of `f` at `x` is
strictly positive. -/
def IsZeroAt (f : NonzeroRat Γ) (x : Γ.ExtPoint) : Prop :=
  0 < f.sumOutgoingSlopes x

/-- `x` is a *pole* of `f ∈ Rat(Γ) \ {-∞}` if the sum of outgoing slopes of `f` at `x` is
strictly negative. -/
def IsPoleAt (f : NonzeroRat Γ) (x : Γ.ExtPoint) : Prop :=
  f.sumOutgoingSlopes x < 0

end NonzeroRat

/-! ### 4. The Semifield `Rat Γ` and $\boldsymbol{T}$-Algebra Structure -/

/-- The rational function semifield $\mathrm{Rat}(\Gamma)$, consisting of the constant
$-\infty$ function (`none`) and nonzero rational functions (`some f`). -/
structure Rat (Γ : TropicalCurve.{u}) : Type u where
  /-- Underlying `Option (NonzeroRat Γ)` (`none` represents the constant $-\infty$ function). -/
  toOption : Option (NonzeroRat Γ)

@[ext] lemma Rat.ext {Γ : TropicalCurve.{u}} {f g : Rat Γ}
    (h : f.toOption = g.toOption) : f = g := by
  cases f; cases g; congr 1

namespace Rat

variable {Γ : TropicalCurve.{u}}

/-- Evaluation of `f : Rat Γ` on the compactified tropical curve `Γ.ExtPoint`. -/
noncomputable def eval (f : Rat Γ) (x : Γ.ExtPoint) : EReal :=
  match f.toOption with
  | none => ⊥
  | some g => g.eval x

@[simp] lemma eval_none (x : Γ.ExtPoint) : (⟨none⟩ : Rat Γ).eval x = ⊥ := rfl

@[simp] lemma eval_some (f : NonzeroRat Γ) (x : Γ.ExtPoint) :
    (⟨some f⟩ : Rat Γ).eval x = f.eval x := rfl

lemma continuous_eval (f : Rat Γ) : Continuous f.eval := by
  rcases f with ⟨_ | f⟩
  · exact continuous_const
  · exact f.continuous_eval

/-- Two rational functions are equal iff they agree at all finite points. -/
theorem ext_of_finite_eval {f g : Rat Γ}
    (h : ∀ p : Γ.graph.Point, f.eval (.finite p) = g.eval (.finite p)) : f = g := by
  rcases f with ⟨_ | f⟩ <;> rcases g with ⟨_ | g⟩
  · rfl
  · obtain ⟨v⟩ := Γ.connected.nonempty
    have h0 := h (.vertex v)
    simp [eval_none, eval_some] at h0
  · obtain ⟨v⟩ := Γ.connected.nonempty
    have h0 := h (.vertex v)
    simp [eval_none, eval_some] at h0
  · congr 2
    exact NonzeroRat.ext_of_finite_eval h

/-- Two rational functions are equal iff they agree at all points of $\Gamma$. -/
theorem ext_of_eval {f g : Rat Γ} (h : ∀ x : Γ.ExtPoint, f.eval x = g.eval x) : f = g :=
  ext_of_finite_eval fun p ↦ h (.finite p)

instance : Zero (Rat Γ) where zero := ⟨none⟩

instance : One (Rat Γ) where
  one := ⟨some ⟨fun _ ↦ 0, isPiecewiseIntegralAffine_const Γ.graph 0⟩⟩

instance : Add (Rat Γ) where
  add f g :=
    match f.toOption, g.toOption with
    | none, _ => g
    | _, none => f
    | some f', some g' => ⟨some
        ⟨fun p ↦ max (f'.toFun p) (g'.toFun p),
          isPiecewiseIntegralAffine_max f'.piecewiseIntegralAffine g'.piecewiseIntegralAffine⟩⟩

instance : Mul (Rat Γ) where
  mul f g :=
    match f.toOption, g.toOption with
    | none, _ => ⟨none⟩
    | _, none => ⟨none⟩
    | some f', some g' => ⟨some
        ⟨fun p ↦ f'.toFun p + g'.toFun p,
          f'.piecewiseIntegralAffine.add g'.piecewiseIntegralAffine⟩⟩

instance : Inv (Rat Γ) where
  inv f :=
    match f.toOption with
    | none => ⟨none⟩
    | some f' => ⟨some ⟨fun p ↦ -f'.toFun p, f'.piecewiseIntegralAffine.neg⟩⟩

@[simp] lemma eval_zero (x : Γ.ExtPoint) : (0 : Rat Γ).eval x = ⊥ := rfl

@[simp] lemma eval_one (x : Γ.ExtPoint) : (1 : Rat Γ).eval x = 0 := by
  cases x with
  | finite p => rfl
  | infty r =>
    have h0 : ∀ t ≥ (0 : ℝ), (0 : ℝ) = (0 : ℤ) * t + 0 := fun _ _ ↦ by simp
    have hk := NonzeroRat.rayTerminalSlope_eq_of_eventually_eq
      ⟨fun _ ↦ 0, isPiecewiseIntegralAffine_const Γ.graph 0⟩ r h0
    have hb := NonzeroRat.rayTerminalIntercept_eq_of_eventually_eq
      ⟨fun _ ↦ 0, isPiecewiseIntegralAffine_const Γ.graph 0⟩ r h0
    change (⟨some ⟨fun _ ↦ 0, isPiecewiseIntegralAffine_const Γ.graph 0⟩⟩ : Rat Γ).eval
      (.infty r) = 0
    simp [eval_some, NonzeroRat.eval_infty, hk, hb]

lemma eval_add_finite (f g : Rat Γ) (p : Γ.graph.Point) :
    (f + g).eval (.finite p) = max (f.eval (.finite p)) (g.eval (.finite p)) := by
  rcases f with ⟨_ | f⟩ <;> rcases g with ⟨_ | g⟩ <;> rfl

@[simp] lemma eval_mul_finite (f g : Rat Γ) (p : Γ.graph.Point) :
    (f * g).eval (.finite p) = f.eval (.finite p) + g.eval (.finite p) := by
  rcases f with ⟨_ | f⟩
  · rfl
  · rcases g with ⟨_ | g⟩
    · rfl
    · rfl

lemma eval_inv_finite (f : Rat Γ) (p : Γ.graph.Point) (hf : f ≠ 0) :
    f⁻¹.eval (.finite p) = -f.eval (.finite p) := by
  rcases f with ⟨_ | f⟩
  · exact absurd rfl hf
  · rfl

/-- Max-plus semifield structure on $\mathrm{Rat}(\Gamma)$. -/
instance instSemifieldRat : Semifield (Rat Γ) where
  zero_add f := by rcases f with ⟨_ | f⟩ <;> rfl
  add_zero f := by rcases f with ⟨_ | f⟩ <;> rfl
  add_assoc f g h := ext_of_finite_eval fun p ↦ by
    simp only [eval_add_finite, max_assoc]
  add_comm f g := ext_of_finite_eval fun p ↦ by
    simp only [eval_add_finite, max_comm]
  nsmul := nsmulRec
  one_mul f := ext_of_finite_eval fun p ↦ by
    simp only [eval_mul_finite, eval_one, zero_add]
  mul_one f := ext_of_finite_eval fun p ↦ by
    simp only [eval_mul_finite, eval_one, add_zero]
  mul_assoc f g h := ext_of_finite_eval fun p ↦ by
    simp only [eval_mul_finite, add_assoc]
  mul_comm f g := ext_of_finite_eval fun p ↦ by
    simp only [eval_mul_finite, add_comm]
  zero_mul f := rfl
  mul_zero f := by rcases f with ⟨_ | f⟩ <;> rfl
  left_distrib f g h := ext_of_finite_eval fun p ↦ by
    rcases f with ⟨_ | f⟩ <;> rcases g with ⟨_ | g⟩ <;> rcases h with ⟨_ | h⟩ <;>
      simp [eval_mul_finite, eval_add_finite, eval_some, NonzeroRat.eval_finite, add_max]
  right_distrib f g h := ext_of_finite_eval fun p ↦ by
    rcases f with ⟨_ | f⟩ <;> rcases g with ⟨_ | g⟩ <;> rcases h with ⟨_ | h⟩ <;>
      simp [eval_mul_finite, eval_add_finite, eval_some, NonzeroRat.eval_finite, max_add]
  inv_zero := rfl
  mul_inv_cancel f hf := ext_of_finite_eval fun p ↦ by
    rw [eval_mul_finite, eval_inv_finite f p hf, eval_one]
    rcases f with ⟨_ | f⟩
    · exact absurd rfl hf
    · simp only [eval_some, NonzeroRat.eval_finite, ← EReal.coe_neg, ← EReal.coe_add,
        add_neg_cancel, EReal.coe_zero]
  nnqsmul := _
  nnqsmul_def := fun _ _ ↦ rfl
  exists_pair_ne := ⟨0, 1, by intro h; cases h⟩

/-- Tropical addition $f \oplus g$ evaluates pointwise to $\max\{f(x), g(x)\}$ on all of $\Gamma$,
including at points at infinity $\Gamma_\infty$. -/
@[simp] theorem eval_add (f g : Rat Γ) (x : Γ.ExtPoint) :
    (f + g).eval x = max (f.eval x) (g.eval x) := by
  have h := Γ.ext_of_finite_of_continuous (f + g).continuous_eval
    (f.continuous_eval.max g.continuous_eval) (fun p ↦ eval_add_finite f g p)
  exact congrFun h x

/-- Tropical multiplicative inverse $f^{\odot(-1)}$ evaluates to $-f(x)$ at every point
$x \in \Gamma$ (with $-\infty \leftrightarrow +\infty$ at $\Gamma_\infty$) whenever $f \neq 0$. -/
@[simp] theorem eval_inv (f : Rat Γ) (x : Γ.ExtPoint) (hf : f ≠ 0) :
    f⁻¹.eval x = -f.eval x := by
  rcases f with ⟨_ | f⟩
  · exact absurd rfl hf
  · cases x with
    | finite p => rfl
    | infty r =>
      have htail : ∀ t ≥ (f.eventually_eq_rayTerminal r).choose,
          -f.toFun (Γ.graph.rayMap r t) =
            (-f.rayTerminalSlope r : ℤ) * t + (-f.rayTerminalIntercept r) := by
        intro t ht
        rw [(f.eventually_eq_rayTerminal r).choose_spec.2 t ht]
        push_cast; ring
      have hk := NonzeroRat.rayTerminalSlope_eq_of_eventually_eq
        ⟨fun p ↦ -f.toFun p, f.piecewiseIntegralAffine.neg⟩ r htail
      have hb := NonzeroRat.rayTerminalIntercept_eq_of_eventually_eq
        ⟨fun p ↦ -f.toFun p, f.piecewiseIntegralAffine.neg⟩ r htail
      change (⟨some ⟨fun p ↦ -f.toFun p, f.piecewiseIntegralAffine.neg⟩⟩ : Rat Γ).eval (.infty r) =
        -f.eval (.infty r)
      simp only [eval_some, NonzeroRat.eval_infty, hk, hb]
      rcases lt_trichotomy (f.rayTerminalSlope r) 0 with hneg | hzero | hpos
      · simp [hneg, not_lt_of_gt hneg]
      · simp [hzero]
      · simp [hpos, le_of_lt hpos]

/-- Underlying function embedding tropical scalars `c : TropicalSemifield` into `Rat Γ` as
constant rational functions. -/
noncomputable def algebraMapFun (Γ : TropicalCurve.{u}) (c : TropicalSemifield) : Rat Γ :=
  match untrop c with
  | ⊥ => 0
  | (r : ℝ) => ⟨some ⟨fun _ ↦ r, isPiecewiseIntegralAffine_const Γ.graph r⟩⟩

/-- Semiring homomorphism embedding `TropicalSemifield` into `Rat Γ`. -/
noncomputable def algebraMapAux : TropicalSemifield →+* Rat Γ where
  toFun := algebraMapFun Γ
  map_zero' := rfl
  map_one' := rfl
  map_add' a b := by
    apply ext_of_finite_eval
    intro p
    simp only [algebraMapFun]
    cases ha : untrop a <;> cases hb : untrop b
    · simp [untrop_add, ha, hb, eval_zero]
    · simp [untrop_add, ha, hb, eval_some, NonzeroRat.eval_finite]
    · simp [untrop_add, ha, hb, eval_some, NonzeroRat.eval_finite]
    · rename_i ra rb
      rw [untrop_add, ha, hb]
      rfl
  map_mul' a b := by
    apply ext_of_finite_eval
    intro p
    simp only [algebraMapFun]
    cases ha : untrop a <;> cases hb : untrop b
    · simp [untrop_mul, ha, hb, eval_zero]
    · simp [untrop_mul, ha, hb, eval_zero]
    · simp [untrop_mul, ha, hb, eval_zero]
    · rename_i ra rb
      rw [untrop_mul, ha, hb, ← WithBot.coe_add]
      rfl

/-- Canonical $\boldsymbol{T}$-algebra structure on $\mathrm{Rat}(\Gamma)$ embedding
constants $c \in \boldsymbol{T}$ as constant functions on $\Gamma$. -/
noncomputable instance instAlgebraTropicalSemifieldRat : Algebra TropicalSemifield (Rat Γ) where
  algebraMap := algebraMapAux
  smul c f := algebraMapAux c * f
  commutes' _ _ := mul_comm _ _
  smul_def' _ _ := rfl

@[simp] lemma algebraMap_zero_eq : algebraMap TropicalSemifield (Rat Γ) 0 = 0 := rfl

lemma algebraMap_ofReal_ne_zero (r : ℝ) : algebraMap TropicalSemifield (Rat Γ) (ofReal r) ≠ 0 := by
  intro h; cases h

@[simp] lemma eval_algebraMap_ofReal (r : ℝ) (x : Γ.ExtPoint) :
    (algebraMap TropicalSemifield (Rat Γ) (ofReal r)).eval x = (r : EReal) := by
  cases x with
  | finite p => rfl
  | infty r₀ =>
    have h0 : ∀ t ≥ (0 : ℝ), r = (0 : ℤ) * t + r := fun _ _ ↦ by simp
    have hk := NonzeroRat.rayTerminalSlope_eq_of_eventually_eq
      ⟨fun _ ↦ r, isPiecewiseIntegralAffine_const Γ.graph r⟩ r₀ h0
    have hb := NonzeroRat.rayTerminalIntercept_eq_of_eventually_eq
      ⟨fun _ ↦ r, isPiecewiseIntegralAffine_const Γ.graph r⟩ r₀ h0
    change (⟨some ⟨fun _ ↦ r, isPiecewiseIntegralAffine_const Γ.graph r⟩⟩ : Rat Γ).eval
      (.infty r₀) = (r : EReal)
    simp [eval_some, NonzeroRat.eval_infty, hk, hb]

lemma eval_smul_ofReal_finite (r : ℝ) (f : Rat Γ) (p : Γ.graph.Point) :
    (ofReal r • f).eval (.finite p) = (r : EReal) + f.eval (.finite p) := by
  change (algebraMap TropicalSemifield (Rat Γ) (ofReal r) * f).eval (.finite p) = _
  rw [eval_mul_finite, eval_algebraMap_ofReal]

/-- Tropical scalar multiplication $r \odot f$ evaluates to $r + f(x)$ at every point
$x \in \Gamma$, including $\Gamma_\infty$. -/
@[simp] theorem eval_smul_ofReal (r : ℝ) (f : Rat Γ) (x : Γ.ExtPoint) :
    (ofReal r • f).eval x = (r : EReal) + f.eval x := by
  cases x with
  | finite p => exact eval_smul_ofReal_finite r f p
  | infty r₀ =>
    rcases f with ⟨_ | f⟩
    · rfl
    · have htail : ∀ t ≥ (f.eventually_eq_rayTerminal r₀).choose,
          r + f.toFun (Γ.graph.rayMap r₀ t) =
            (f.rayTerminalSlope r₀ : ℤ) * t + (r + f.rayTerminalIntercept r₀) := by
        intro t ht
        rw [(f.eventually_eq_rayTerminal r₀).choose_spec.2 t ht]
        ring
      have hk := NonzeroRat.rayTerminalSlope_eq_of_eventually_eq
        ⟨fun p ↦ r + f.toFun p,
          (isPiecewiseIntegralAffine_const Γ.graph r).add f.piecewiseIntegralAffine⟩ r₀ htail
      have hb := NonzeroRat.rayTerminalIntercept_eq_of_eventually_eq
        ⟨fun p ↦ r + f.toFun p,
          (isPiecewiseIntegralAffine_const Γ.graph r).add f.piecewiseIntegralAffine⟩ r₀ htail
      change (⟨some ⟨fun p ↦ r + f.toFun p,
        (isPiecewiseIntegralAffine_const Γ.graph r).add f.piecewiseIntegralAffine⟩⟩ :
        Rat Γ).eval (.infty r₀) = (r : EReal) + f.eval (.infty r₀)
      simp only [eval_some, NonzeroRat.eval_infty, hk, hb]
      split_ifs with h1 h2
      · simp
      · simp
      · simp [EReal.coe_add]

end Rat

/-! ### 5. Chip Firing Moves (Section 2.3) -/

section ChipFiring

private lemma segWalk_length_cast {V BEdge Ray : Type*} {G : MetricGraph V BEdge Ray}
    {x₁ x₂ y : G.Point} (hx : x₁ = x₂) (γ : G.SegWalk x₁ y) :
    (hx ▸ γ : G.SegWalk x₂ y).length = γ.length := by
  subst hx; rfl

private lemma segWalk_length_cast_right {V BEdge Ray : Type*} {G : MetricGraph V BEdge Ray}
    {x y₁ y₂ : G.Point} (hy : y₁ = y₂) (γ : G.SegWalk x y₁) :
    (hy ▸ γ : G.SegWalk x y₂).length = γ.length := by
  subst hy; rfl

private lemma segWalk_visits_rayOrigin {V BEdge Ray : Type*} {G : MetricGraph V BEdge Ray}
    {r : Ray} {s : Set.Ioi (0 : ℝ)} {x : G.Point} (hx : x ∉ G.openRaySet r)
    (γ : G.SegWalk x (.ray r s)) :
    ∃ (γ₁ : G.SegWalk x (.vertex (G.rayOrigin r)))
      (γ₂ : G.SegWalk (.vertex (G.rayOrigin r)) (.ray r s)),
      γ₁.length + γ₂.length ≤ γ.length := by
  generalize hy : (Point.ray r s : G.Point) = y at γ
  induction γ with
  | nil => subst hy; exact absurd (G.ray_mem_openRaySet r s) hx
  | edgeSeg e a b ha hb rest ih =>
    have hyb : G.edgeMap e b ∉ G.openRaySet r := by
      intro hmem
      rcases eq_or_ne b 0 with rfl | hb0
      · rw [G.edgeMap_zero] at hmem; rcases hmem with ⟨_, h⟩; cases h
      · rcases eq_or_ne b (G.edgeLen e) with rfl | hbl
        · rw [G.edgeMap_edgeLen] at hmem; rcases hmem with ⟨_, h⟩; cases h
        · rw [G.edgeMap_of_mem_Ioo e ⟨lt_of_le_of_ne hb.1 (Ne.symm hb0),
            lt_of_le_of_ne hb.2 hbl⟩] at hmem
          rcases hmem with ⟨_, h⟩; cases h
    obtain ⟨γ₁, γ₂, hlen⟩ := ih hyb hy
    exact ⟨.edgeSeg e a b ha hb γ₁, γ₂, by simp [SegWalk.length_edgeSeg]; linarith⟩
  | raySeg r' a b ha hb rest ih =>
    by_cases hr : r' = r
    · subst hr
      rcases eq_or_ne a 0 with rfl | ha0
      · refine ⟨G.rayMap_zero r' ▸ SegWalk.nil (x := G.rayMap r' 0),
          G.rayMap_zero r' ▸ (.raySeg r' 0 b ha hb rest), ?_⟩
        rw [segWalk_length_cast_right (G.rayMap_zero r'), segWalk_length_cast (G.rayMap_zero r')]
        simp [SegWalk.length_nil, SegWalk.length_raySeg]
      · exfalso
        rw [G.rayMap_of_pos r' (lt_of_le_of_ne ha (Ne.symm ha0))] at hx
        exact hx (G.ray_mem_openRaySet r' ⟨a, lt_of_le_of_ne ha (Ne.symm ha0)⟩)
    · have hyb : G.rayMap r' b ∉ G.openRaySet r := by
        rcases eq_or_ne b 0 with rfl | hb0
        · rw [G.rayMap_zero]; rintro ⟨_, h⟩; cases h
        · rw [G.rayMap_of_pos r' (lt_of_le_of_ne hb (Ne.symm hb0))]
          rintro ⟨_, h⟩; cases h; exact hr rfl
      obtain ⟨γ₁, γ₂, hlen⟩ := ih hyb hy
      exact ⟨.raySeg r' a b ha hb γ₁, γ₂, by simp [SegWalk.length_raySeg]; linarith⟩

private lemma segWalk_visits_edgeEndpoints {V BEdge Ray : Type*} {G : MetricGraph V BEdge Ray}
    {e : BEdge} {s : Set.Ioo (0 : ℝ) (G.edgeLen e)} {x : G.Point} (hx : x ∉ G.openEdgeSet e)
    (γ : G.SegWalk x (.edge e s)) :
    (∃ (γ₁ : G.SegWalk x (.vertex (G.src e)))
      (γ₂ : G.SegWalk (.vertex (G.src e)) (.edge e s)),
      γ₁.length + γ₂.length ≤ γ.length) ∨
    (∃ (γ₁ : G.SegWalk x (.vertex (G.tgt e)))
      (γ₂ : G.SegWalk (.vertex (G.tgt e)) (.edge e s)),
      γ₁.length + γ₂.length ≤ γ.length) := by
  generalize hy : (Point.edge e s : G.Point) = y at γ
  induction γ with
  | nil => subst hy; exact absurd (G.edge_mem_openEdgeSet e s) hx
  | edgeSeg e' a b ha hb rest ih =>
    by_cases he : e' = e
    · subst he
      rcases eq_or_ne a 0 with rfl | ha0
      · refine Or.inl ⟨G.edgeMap_zero e' ▸ SegWalk.nil (x := G.edgeMap e' 0),
          G.edgeMap_zero e' ▸ (.edgeSeg e' 0 b ha hb rest), ?_⟩
        rw [segWalk_length_cast_right (G.edgeMap_zero e'), segWalk_length_cast (G.edgeMap_zero e')]
        simp [SegWalk.length_nil, SegWalk.length_edgeSeg]
      · rcases eq_or_ne a (G.edgeLen e') with rfl | hal
        · refine Or.inr ⟨G.edgeMap_edgeLen e' ▸ SegWalk.nil (x := G.edgeMap e' (G.edgeLen e')),
            G.edgeMap_edgeLen e' ▸ (.edgeSeg e' (G.edgeLen e') b ha hb rest), ?_⟩
          rw [segWalk_length_cast_right (G.edgeMap_edgeLen e'),
            segWalk_length_cast (G.edgeMap_edgeLen e')]
          simp [SegWalk.length_nil, SegWalk.length_edgeSeg]
        · exfalso
          rw [G.edgeMap_of_mem_Ioo e' ⟨lt_of_le_of_ne ha.1 (Ne.symm ha0),
              lt_of_le_of_ne ha.2 hal⟩] at hx
          exact hx (G.edge_mem_openEdgeSet e' ⟨a, lt_of_le_of_ne ha.1 (Ne.symm ha0),
            lt_of_le_of_ne ha.2 hal⟩)
    · have hyb : G.edgeMap e' b ∉ G.openEdgeSet e := by
        rcases eq_or_ne b 0 with rfl | hb0
        · rw [G.edgeMap_zero]; rintro ⟨_, h⟩; cases h
        · rcases eq_or_ne b (G.edgeLen e') with rfl | hbl
          · rw [G.edgeMap_edgeLen]; rintro ⟨_, h⟩; cases h
          · rw [G.edgeMap_of_mem_Ioo e' ⟨lt_of_le_of_ne hb.1 (Ne.symm hb0),
              lt_of_le_of_ne hb.2 hbl⟩]
            rintro ⟨_, h⟩; cases h; exact he rfl
      rcases ih hyb hy with ⟨γ₁, γ₂, hlen⟩ | ⟨γ₁, γ₂, hlen⟩
      · exact Or.inl ⟨.edgeSeg e' a b ha hb γ₁, γ₂, by simp [SegWalk.length_edgeSeg]; linarith⟩
      · exact Or.inr ⟨.edgeSeg e' a b ha hb γ₁, γ₂, by simp [SegWalk.length_edgeSeg]; linarith⟩
  | raySeg r a b ha hb rest ih =>
    have hyb : G.rayMap r b ∉ G.openEdgeSet e := by
      rcases eq_or_ne b 0 with rfl | hb0
      · rw [G.rayMap_zero]; rintro ⟨_, h⟩; cases h
      · rw [G.rayMap_of_pos r (lt_of_le_of_ne hb (Ne.symm hb0))]; rintro ⟨_, h⟩; cases h
    rcases ih hyb hy with ⟨γ₁, γ₂, hlen⟩ | ⟨γ₁, γ₂, hlen⟩
    · exact Or.inl ⟨.raySeg r a b ha hb γ₁, γ₂, by simp [SegWalk.length_raySeg]; linarith⟩
    · exact Or.inr ⟨.raySeg r a b ha hb γ₁, γ₂, by simp [SegWalk.length_raySeg]; linarith⟩

private lemma dist_rayMap_of_notMem_openRaySet {V BEdge Ray : Type*} {G : MetricGraph V BEdge Ray}
    [Fact G.IsPreconnected] {r : Ray} {x : G.Point} (hx : x ∉ G.openRaySet r)
    {t : ℝ} (ht : 0 ≤ t) :
    dist x (G.rayMap r t) = dist x (.vertex (G.rayOrigin r)) + t := by
  refine le_antisymm ?_ ?_
  · calc dist x (G.rayMap r t)
        ≤ dist x (.vertex (G.rayOrigin r)) + dist (.vertex (G.rayOrigin r)) (G.rayMap r t) :=
          dist_triangle _ _ _
      _ = dist x (.vertex (G.rayOrigin r)) + t := by
          rw [← G.rayMap_zero r, G.dist_rayMap_eq_abs_sub r le_rfl ht, sub_zero, abs_of_nonneg ht]
  · rcases eq_or_lt_of_le ht with rfl | htpos
    · rw [G.rayMap_zero, add_zero]
    · rw [G.rayMap_of_pos r htpos, G.le_dist_iff_segWalk]
      intro γ
      obtain ⟨γ₁, γ₂, hlen⟩ := segWalk_visits_rayOrigin hx γ
      have hd1 : dist x (.vertex (G.rayOrigin r)) ≤ γ₁.length := G.dist_le_segWalk_length γ₁
      have hd2 : t ≤ γ₂.length := by
        have h := G.dist_le_segWalk_length γ₂
        have h0 : dist (Point.vertex (G.rayOrigin r) : G.Point) (.ray r ⟨t, htpos⟩) = t := by
          rw [← G.rayMap_zero r, ← G.rayMap_of_pos r htpos,
            G.dist_rayMap_eq_abs_sub r le_rfl htpos.le, sub_zero, abs_of_pos htpos]
        linarith
      linarith

private lemma dist_edgeMap_of_notMem_openEdgeSet {V BEdge Ray : Type*} {G : MetricGraph V BEdge Ray}
    [Fact G.IsPreconnected] {e : BEdge} {x : G.Point} (hx : x ∉ G.openEdgeSet e)
    {t : ℝ} (ht : t ∈ Set.Icc 0 (G.edgeLen e)) :
    dist x (G.edgeMap e t) =
      min (dist x (.vertex (G.src e)) + t) (dist x (.vertex (G.tgt e)) + (G.edgeLen e - t)) := by
  refine le_antisymm (le_min ?_ ?_) ?_
  · calc dist x (G.edgeMap e t)
        ≤ dist x (.vertex (G.src e)) + dist (.vertex (G.src e)) (G.edgeMap e t) :=
          dist_triangle _ _ _
      _ ≤ dist x (.vertex (G.src e)) + t := by
          have h := G.dist_edgeMap_le e 0 t
          rw [G.edgeMap_zero, sub_zero, abs_of_nonneg ht.1] at h
          linarith
  · calc dist x (G.edgeMap e t)
        ≤ dist x (.vertex (G.tgt e)) + dist (.vertex (G.tgt e)) (G.edgeMap e t) :=
          dist_triangle _ _ _
      _ ≤ dist x (.vertex (G.tgt e)) + (G.edgeLen e - t) := by
          have h := G.dist_edgeMap_le e (G.edgeLen e) t
          rw [G.edgeMap_edgeLen, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht.2)] at h
          linarith
  · rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · rw [G.edgeMap_zero, add_zero]
      exact min_le_left _ _
    · rcases eq_or_lt_of_le ht.2 with htl | htl
      · rw [htl, G.edgeMap_edgeLen, sub_self, add_zero]
        exact min_le_right _ _
      · rw [G.edgeMap_of_mem_Ioo e ⟨ht0, htl⟩, G.le_dist_iff_segWalk]
        intro γ
        rcases segWalk_visits_edgeEndpoints hx γ with ⟨γ₁, γ₂, hlen⟩ | ⟨γ₁, γ₂, hlen⟩
        · have hd1 : dist x (.vertex (G.src e)) ≤ γ₁.length := G.dist_le_segWalk_length γ₁
          have hd2 : dist (Point.vertex (G.src e) : G.Point) (.edge e ⟨t, ht0, htl⟩) ≤ γ₂.length :=
            G.dist_le_segWalk_length γ₂
          have h' : dist (Point.vertex (G.src e) : G.Point) (.edge e ⟨t, ht0, htl⟩) =
              min t (G.edgeLen e - t +
                dist (Point.vertex (G.src e) : G.Point) (.vertex (G.tgt e))) := by
            rw [← G.edgeMap_zero e, ← G.edgeMap_of_mem_Ioo e ⟨ht0, htl⟩,
              G.dist_edgeMap_eq_min e ⟨le_rfl, G.edgeLen_nonneg e⟩ ht,
              sub_zero, abs_of_nonneg ht.1, G.edgeMap_zero]
          rw [h'] at hd2
          rcases le_total t (G.edgeLen e - t +
              dist (Point.vertex (G.src e) : G.Point) (.vertex (G.tgt e))) with hmin | hmin
          · rw [min_eq_left hmin] at hd2
            exact (min_le_left _ _).trans (by linarith)
          · rw [min_eq_right hmin] at hd2
            have htri := dist_triangle x (.vertex (G.src e)) (.vertex (G.tgt e))
            exact (min_le_right _ _).trans (by linarith)
        · have hd1 : dist x (.vertex (G.tgt e)) ≤ γ₁.length := G.dist_le_segWalk_length γ₁
          have hd2 : dist (Point.vertex (G.tgt e) : G.Point) (.edge e ⟨t, ht0, htl⟩) ≤ γ₂.length :=
            G.dist_le_segWalk_length γ₂
          have h' : dist (Point.vertex (G.tgt e) : G.Point) (.edge e ⟨t, ht0, htl⟩) =
              min (G.edgeLen e - t)
                (t + dist (Point.vertex (G.src e) : G.Point) (.vertex (G.tgt e))) := by
            rw [← G.edgeMap_edgeLen e, ← G.edgeMap_of_mem_Ioo e ⟨ht0, htl⟩,
              G.dist_edgeMap_eq_min e ⟨G.edgeLen_nonneg e, le_rfl⟩ ht,
              abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht.2), G.edgeMap_edgeLen,
              show G.edgeLen e - (G.edgeLen e - t) = t by ring]
          rw [h'] at hd2
          rcases le_total (G.edgeLen e - t)
              (t + dist (Point.vertex (G.src e) : G.Point) (.vertex (G.tgt e))) with hmin | hmin
          · rw [min_eq_left hmin] at hd2
            exact (min_le_right _ _).trans (by linarith)
          · rw [min_eq_right hmin] at hd2
            have htri := dist_triangle x (.vertex (G.tgt e)) (.vertex (G.src e))
            rw [dist_comm (Point.vertex (G.tgt e) : G.Point) (.vertex (G.src e))] at htri
            exact (min_le_left _ _).trans (by linarith)

private lemma isPiecewiseIntegralAffineOnIcc_id_sub (a b s : ℝ) :
    IsPiecewiseAffineOnIcc a b (fun t ↦ t - s) ∧
      ∀ t ∈ Set.Ico a b, rightSlopeOnIcc a b (fun u ↦ u - s) t ∈ Set.range ((↑) : ℤ → ℝ) := by
  refine ⟨(isPiecewiseAffineOnIcc_affine a b 1 (-s)).congr fun t _ ↦ by ring, fun t ht ↦ ⟨1, ?_⟩⟩
  have h1 : rightSlopeOnIcc a b (fun u ↦ u - s) t = 1 :=
    rightSlopeOnIcc_eq_of_eq_mul_add (a := a) (b := b) (u := a) (v := b) (t := t)
      (m := 1) (c := -s) le_rfl le_rfl ht.1 ht.2 (fun u _ ↦ by ring)
  simpa using h1.symm

private lemma isPiecewiseIntegralAffineOnIcc_sub_id (a b s : ℝ) :
    IsPiecewiseAffineOnIcc a b (fun t ↦ s - t) ∧
      ∀ t ∈ Set.Ico a b, rightSlopeOnIcc a b (fun u ↦ s - u) t ∈ Set.range ((↑) : ℤ → ℝ) := by
  refine ⟨(isPiecewiseAffineOnIcc_affine a b (-1) s).congr fun t _ ↦ by ring, fun t ht ↦ ⟨-1, ?_⟩⟩
  have h1 : rightSlopeOnIcc a b (fun u ↦ s - u) t = -1 :=
    rightSlopeOnIcc_eq_of_eq_mul_add (a := a) (b := b) (u := a) (v := b) (t := t)
      (m := -1) (c := s) le_rfl le_rfl ht.1 ht.2 (fun u _ ↦ by ring)
  simpa using h1.symm

private lemma isPiecewiseIntegralAffineOnIcc_abs_sub (a b s : ℝ) :
    IsPiecewiseAffineOnIcc a b (fun t ↦ |t - s|) ∧
      ∀ t ∈ Set.Ico a b, rightSlopeOnIcc a b (fun u ↦ |u - s|) t ∈ Set.range ((↑) : ℤ → ℝ) := by
  obtain ⟨h1, hs1⟩ := isPiecewiseIntegralAffineOnIcc_id_sub a b s
  obtain ⟨h2, hs2⟩ := isPiecewiseIntegralAffineOnIcc_sub_id a b s
  have habs : (fun t ↦ |t - s|) = (fun t ↦ max (t - s) (s - t)) := funext fun t ↦ by
    rw [abs_eq_max_neg, neg_sub]
  rw [habs]
  exact ⟨h1.max h2, fun t ht ↦ rightSlopeOnIcc_max_int h1 h2 ht.1 ht.2 (hs1 t ht) (hs2 t ht)⟩

private lemma rightSlopeOnIcc_congr {a b t : ℝ} {f g : ℝ → ℝ} (hat : a ≤ t) (htb : t < b)
    (h : ∀ u ∈ Set.Icc a b, f u = g u) :
    rightSlopeOnIcc a b f t = rightSlopeOnIcc a b g t := by
  by_cases hex : ∃ m : ℝ, ∃ ε > 0, ∀ s ∈ Set.Icc t (min b (t + ε)), f s = f t + m * (s - t)
  · obtain ⟨m, ε, hε, hspec⟩ := hex
    have hspec' : ∀ s ∈ Set.Icc t (min b (t + ε)), g s = g t + m * (s - t) := fun s hs ↦ by
      rw [← h s ⟨hat.trans hs.1, hs.2.trans (min_le_left _ _)⟩,
        ← h t ⟨hat, htb.le⟩, hspec s hs]
    rw [rightSlopeOnIcc_eq_of_affine hat htb hε hspec,
      rightSlopeOnIcc_eq_of_affine hat htb hε hspec']
  · have hex' : ¬ ∃ m : ℝ, ∃ ε > 0, ∀ s ∈ Set.Icc t (min b (t + ε)), g s = g t + m * (s - t) := by
      rintro ⟨m, ε, hε, hspec'⟩
      refine hex ⟨m, ε, hε, fun s hs ↦ ?_⟩
      rw [h s ⟨hat.trans hs.1, hs.2.trans (min_le_left _ _)⟩,
        h t ⟨hat, htb.le⟩, hspec' s hs]
    rw [rightSlopeOnIcc_def, rightSlopeOnIcc_def]
    simp only [hex, hex', ↓reduceDIte]

private lemma rightSlopeOnIcc_min_int {a b t : ℝ} {f g : ℝ → ℝ}
    (hf : IsPiecewiseAffineOnIcc a b f) (hg : IsPiecewiseAffineOnIcc a b g)
    (hat : a ≤ t) (htb : t < b)
    (hmf : rightSlopeOnIcc a b f t ∈ Set.range ((↑) : ℤ → ℝ))
    (hmg : rightSlopeOnIcc a b g t ∈ Set.range ((↑) : ℤ → ℝ)) :
    rightSlopeOnIcc a b (fun s ↦ min (f s) (g s)) t ∈ Set.range ((↑) : ℤ → ℝ) := by
  obtain ⟨kf, hkf⟩ := hmf
  obtain ⟨kg, hkg⟩ := hmg
  have hmf' : rightSlopeOnIcc a b (fun s ↦ (-1 : ℝ) * f s) t ∈ Set.range ((↑) : ℤ → ℝ) :=
    ⟨-kf, by rw [rightSlopeOnIcc_smul (-1) hf hat htb, ← hkf]; push_cast; ring⟩
  have hmg' : rightSlopeOnIcc a b (fun s ↦ (-1 : ℝ) * g s) t ∈ Set.range ((↑) : ℤ → ℝ) :=
    ⟨-kg, by rw [rightSlopeOnIcc_smul (-1) hg hat htb, ← hkg]; push_cast; ring⟩
  obtain ⟨k, hk⟩ := rightSlopeOnIcc_max_int (hf.smul (-1)) (hg.smul (-1)) hat htb hmf' hmg'
  refine ⟨-k, ?_⟩
  have hcongr : ∀ u ∈ Set.Icc a b,
      min (f u) (g u) = (-1 : ℝ) * max ((-1 : ℝ) * f u) ((-1 : ℝ) * g u) :=
    fun u _ ↦ by simp [min_eq_neg_max_neg]
  rw [rightSlopeOnIcc_congr hat htb hcongr,
    rightSlopeOnIcc_smul (-1) ((hf.smul (-1)).max (hg.smul (-1))) hat htb, ← hk]
  push_cast; ring

lemma isPiecewiseIntegralAffine_dist (Γ : TropicalCurve.{u}) (x : Γ.graph.Point) :
    Γ.graph.IsPiecewiseIntegralAffine (fun p ↦ dist x p) := by
  classical
  refine ⟨⟨fun e ↦ ?_, fun r ↦ ?_⟩, fun e t ht ↦ ?_, fun r t ht ↦ ?_⟩
  · by_cases hx : x ∈ Γ.graph.openEdgeSet e
    · obtain ⟨s, rfl⟩ := hx
      let d := dist (Point.vertex (Γ.graph.src e) : Γ.graph.Point) (.vertex (Γ.graph.tgt e))
      let L := Γ.graph.edgeLen e
      have hcongr : ∀ t ∈ Set.Icc 0 L, dist (Point.edge e s : Γ.graph.Point) (Γ.graph.edgeMap e t) =
          min |t - s| (L + d - |t - s|) := fun t ht ↦ by
        rw [← Γ.graph.edgeMap_coe_Ioo e s, Γ.graph.dist_edgeMap_eq_min e ⟨s.2.1.le, s.2.2.le⟩ ht]
        congr 1; ring
      obtain ⟨ha1, _⟩ := isPiecewiseIntegralAffineOnIcc_abs_sub 0 L s.1
      have ha2 : IsPiecewiseAffineOnIcc 0 L (fun t ↦ L + d - |t - s|) :=
        (isPiecewiseAffineOnIcc_const 0 L (L + d)).sub ha1
      exact (ha1.min ha2).congr hcongr
    · let d₀ := dist x (.vertex (Γ.graph.src e))
      let d₁ := dist x (.vertex (Γ.graph.tgt e))
      let L := Γ.graph.edgeLen e
      have ha1 : IsPiecewiseAffineOnIcc 0 L (fun t ↦ d₀ + t) :=
        (isPiecewiseAffineOnIcc_const 0 L d₀).add
          ((isPiecewiseIntegralAffineOnIcc_id_sub 0 L 0).1.congr fun t _ ↦ by ring)
      have ha2 : IsPiecewiseAffineOnIcc 0 L (fun t ↦ d₁ + (L - t)) :=
        (isPiecewiseAffineOnIcc_const 0 L d₁).add (isPiecewiseIntegralAffineOnIcc_sub_id 0 L L).1
      exact (ha1.min ha2).congr fun t ht ↦ dist_edgeMap_of_notMem_openEdgeSet hx ht
  · by_cases hx : x ∈ Γ.graph.openRaySet r
    · obtain ⟨s, rfl⟩ := hx
      refine ⟨s.1, s.2.le, ?_, 1, -s.1, fun t ht ↦ ?_⟩
      · obtain ⟨ha, _⟩ := isPiecewiseIntegralAffineOnIcc_abs_sub 0 s.1 s.1
        exact ha.congr fun t ht ↦ by
          dsimp only
          rw [← Γ.graph.rayMap_coe_Ioi r s, Γ.graph.dist_rayMap_eq_abs_sub r s.2.le ht.1]
      · dsimp only
        rw [← Γ.graph.rayMap_coe_Ioi r s,
          Γ.graph.dist_rayMap_eq_abs_sub r s.2.le (s.2.le.trans ht),
          abs_of_nonneg (sub_nonneg.mpr ht)]
        ring
    · let d₀ := dist x (.vertex (Γ.graph.rayOrigin r))
      refine ⟨0, le_rfl, (isPiecewiseAffineOnIcc_const 0 0 d₀).congr fun t ht ↦ ?_,
        1, d₀, fun t ht ↦ ?_⟩
      · dsimp only
        rw [dist_rayMap_of_notMem_openRaySet hx ht.1]
        have ht0 : t = 0 := le_antisymm ht.2 ht.1
        rw [ht0, add_zero]
      · dsimp only
        rw [dist_rayMap_of_notMem_openRaySet hx ht]; ring
  · by_cases hx : x ∈ Γ.graph.openEdgeSet e
    · obtain ⟨s, rfl⟩ := hx
      let d := dist (Point.vertex (Γ.graph.src e) : Γ.graph.Point) (.vertex (Γ.graph.tgt e))
      let L := Γ.graph.edgeLen e
      have hcongr : ∀ u ∈ Set.Icc 0 L, dist (Point.edge e s : Γ.graph.Point) (Γ.graph.edgeMap e u) =
          min |u - s| (L + d - |u - s|) := fun u hu ↦ by
        rw [← Γ.graph.edgeMap_coe_Ioo e s, Γ.graph.dist_edgeMap_eq_min e ⟨s.2.1.le, s.2.2.le⟩ hu]
        congr 1; ring
      obtain ⟨ha1, hs1⟩ := isPiecewiseIntegralAffineOnIcc_abs_sub 0 L s.1
      have ha2 : IsPiecewiseAffineOnIcc 0 L (fun u ↦ L + d - |u - s|) :=
        (isPiecewiseAffineOnIcc_const 0 L (L + d)).sub ha1
      have hs2 : rightSlopeOnIcc 0 L (fun u ↦ L + d - |u - s|) t ∈ Set.range ((↑) : ℤ → ℝ) := by
        obtain ⟨k, hk⟩ := hs1 t ht
        refine ⟨-k, ?_⟩
        have hsub : ∀ u ∈ Set.Icc 0 L, L + d - |u - s| = (L + d) + (-1 : ℝ) * |u - s| :=
          fun u _ ↦ by ring
        rw [rightSlopeOnIcc_congr ht.1 ht.2 hsub,
          rightSlopeOnIcc_add (isPiecewiseAffineOnIcc_const 0 L (L + d)) (ha1.smul (-1)) ht.1 ht.2,
          rightSlopeOnIcc_const (L + d) ht.1 ht.2,
          rightSlopeOnIcc_smul (-1) ha1 ht.1 ht.2, ← hk]
        push_cast; ring
      rw [rightSlopeOnIcc_congr ht.1 ht.2 hcongr]
      exact rightSlopeOnIcc_min_int ha1 ha2 ht.1 ht.2 (hs1 t ht) hs2
    · let d₀ := dist x (.vertex (Γ.graph.src e))
      let d₁ := dist x (.vertex (Γ.graph.tgt e))
      let L := Γ.graph.edgeLen e
      have ha1 : IsPiecewiseAffineOnIcc 0 L (fun u ↦ d₀ + u) :=
        isPiecewiseAffineOnIcc_affine 0 L 1 d₀ |>.congr fun u _ ↦ by ring
      have ha2 : IsPiecewiseAffineOnIcc 0 L (fun u ↦ d₁ + (L - u)) :=
        isPiecewiseAffineOnIcc_affine 0 L (-1) (d₁ + L) |>.congr fun u _ ↦ by ring
      have h1 : rightSlopeOnIcc 0 L (fun u ↦ d₀ + u) t = 1 :=
        rightSlopeOnIcc_eq_of_eq_mul_add le_rfl le_rfl ht.1 ht.2 (m := 1) (c := d₀)
          (fun u _ ↦ by ring)
      have h2 : rightSlopeOnIcc 0 L (fun u ↦ d₁ + (L - u)) t = -1 :=
        rightSlopeOnIcc_eq_of_eq_mul_add le_rfl le_rfl ht.1 ht.2 (m := -1) (c := d₁ + L)
          (fun u _ ↦ by ring)
      have hs1 : rightSlopeOnIcc 0 L (fun u ↦ d₀ + u) t ∈ Set.range ((↑) : ℤ → ℝ) :=
        ⟨1, by simpa using h1.symm⟩
      have hs2 : rightSlopeOnIcc 0 L (fun u ↦ d₁ + (L - u)) t ∈ Set.range ((↑) : ℤ → ℝ) :=
        ⟨-1, by simpa using h2.symm⟩
      rw [rightSlopeOnIcc_congr ht.1 ht.2 (fun u hu ↦ dist_edgeMap_of_notMem_openEdgeSet hx hu)]
      exact rightSlopeOnIcc_min_int ha1 ha2 ht.1 ht.2 hs1 hs2
  · rw [rightSlopeOnIci_def]
    let B := max 1 (t + 1)
    have htB : t < B := (by linarith : t < t + 1).trans_le (le_max_right 1 _)
    by_cases hx : x ∈ Γ.graph.openRaySet r
    · obtain ⟨s, rfl⟩ := hx
      obtain ⟨ha, hs⟩ := isPiecewiseIntegralAffineOnIcc_abs_sub 0 B s.1
      have hcongr : ∀ u ∈ Set.Icc 0 B, dist (Point.ray r s : Γ.graph.Point) (Γ.graph.rayMap r u) =
          |u - s| := fun u hu ↦ by
        rw [← Γ.graph.rayMap_coe_Ioi r s, Γ.graph.dist_rayMap_eq_abs_sub r s.2.le hu.1]
      rw [rightSlopeOnIcc_congr ht htB hcongr]
      exact hs t ⟨ht, htB⟩
    · let d₀ := dist x (.vertex (Γ.graph.rayOrigin r))
      refine ⟨1, ?_⟩
      have h1 : rightSlopeOnIcc 0 B (fun u ↦ dist x (Γ.graph.rayMap r u)) t = 1 :=
        rightSlopeOnIcc_eq_of_eq_mul_add (a := 0) (b := B) (u := 0) (v := B) (t := t)
          (m := 1) (c := d₀) le_rfl le_rfl ht htB
          (fun u hu ↦ by rw [dist_rayMap_of_notMem_openRaySet hx hu.1]; ring)
      simpa using h1.symm

lemma isPiecewiseIntegralAffine_neg_dist (Γ : TropicalCurve.{u}) (x : Γ.graph.Point) :
    Γ.graph.IsPiecewiseIntegralAffine (fun p ↦ -dist x p) :=
  (isPiecewiseIntegralAffine_dist Γ x).neg

/-- Chip firing move $\mathrm{CF}(\{x\}, \infty)(z) = -\mathrm{dist}(x, z)$ for a
finite point $x \in \Gamma \setminus \Gamma_\infty$. -/
noncomputable def cfPointInf (Γ : TropicalCurve.{u}) (x : Γ.graph.Point) : Rat Γ :=
  ⟨some ⟨fun p ↦ -dist x p, isPiecewiseIntegralAffine_neg_dist Γ x⟩⟩

/-- Chip firing move $\mathrm{CF}(\{x\}, l)(z) = -\min\{\mathrm{dist}(x, z), l\}$ for
a finite point $x \in \Gamma \setminus \Gamma_\infty$ and $l \in \mathbb{R}_{>0}$. -/
noncomputable def cfPoint (Γ : TropicalCurve.{u}) (x : Γ.graph.Point) (l : ℝ)
    (_hl : 0 < l) : Rat Γ :=
  ⟨some ⟨fun p ↦ -min (dist x p) l,
    (isPiecewiseIntegralAffine_min (isPiecewiseIntegralAffine_dist Γ x)
      (isPiecewiseIntegralAffine_const Γ.graph l)).neg⟩⟩

lemma cfPointInf_ne_zero (Γ : TropicalCurve.{u}) (x : Γ.graph.Point) :
    cfPointInf Γ x ≠ 0 := by intro h; cases h

lemma cfPoint_ne_zero (Γ : TropicalCurve.{u}) (x : Γ.graph.Point) (l : ℝ) (hl : 0 < l) :
    cfPoint Γ x l hl ≠ 0 := by intro h; cases h

@[simp] lemma eval_cfPointInf_finite (Γ : TropicalCurve.{u}) (x p : Γ.graph.Point) :
    (cfPointInf Γ x).eval (.finite p) = ((-dist x p : ℝ) : EReal) := rfl

@[simp] lemma eval_cfPoint_finite (Γ : TropicalCurve.{u}) (x p : Γ.graph.Point) (l : ℝ)
    (hl : 0 < l) :
    (cfPoint Γ x l hl).eval (.finite p) = ((-min (dist x p) l : ℝ) : EReal) := rfl

@[simp] lemma eval_cfPointInf_infty (Γ : TropicalCurve.{u}) (x : Γ.graph.Point) (r : Γ.Ray) :
    (cfPointInf Γ x).eval (.infty r) = ⊥ := by
  classical
  let d₀ := dist x (.vertex (Γ.graph.rayOrigin r))
  have htail : ∀ t ≥ dist x (.vertex (Γ.graph.rayOrigin r)) + 1,
      -dist x (Γ.graph.rayMap r t) =
        (-1 : ℤ) * t + (if x ∈ Γ.graph.openRaySet r then d₀ else -d₀) := by
    intro t ht
    split_ifs with hx
    · rcases hx with ⟨s, hs⟩
      have hd0 : d₀ = s.1 := by
        dsimp only [d₀]
        rw [← hs, ← Γ.graph.rayMap_coe_Ioi r s, ← Γ.graph.rayMap_zero r,
          Γ.graph.dist_rayMap_eq_abs_sub r s.2.le le_rfl, zero_sub, abs_neg, abs_of_pos s.2]
      have hst : s.1 ≤ t := by linarith [hd0]
      rw [← hs, ← Γ.graph.rayMap_coe_Ioi r s,
        Γ.graph.dist_rayMap_eq_abs_sub r s.2.le (s.2.le.trans hst),
        abs_of_nonneg (sub_nonneg.mpr hst), hd0]
      push_cast; ring
    · rw [dist_rayMap_of_notMem_openRaySet hx
        (by linarith [dist_nonneg (x := x) (y := .vertex (Γ.graph.rayOrigin r))])]
      push_cast; ring
  have hk := NonzeroRat.rayTerminalSlope_eq_of_eventually_eq
    ⟨fun p ↦ -dist x p, isPiecewiseIntegralAffine_neg_dist Γ x⟩ r htail
  change ({ toOption := some ⟨fun p ↦ -dist x p, isPiecewiseIntegralAffine_neg_dist Γ x⟩ } :
    Rat Γ).eval (.infty r) = ⊥
  simp [Rat.eval_some, NonzeroRat.eval_infty, hk]

@[simp] lemma eval_cfPoint_infty (Γ : TropicalCurve.{u}) (x : Γ.graph.Point) (l : ℝ)
    (hl : 0 < l) (r : Γ.Ray) :
    (cfPoint Γ x l hl).eval (.infty r) = ((-l : ℝ) : EReal) := by
  let R := dist x (.vertex (Γ.graph.rayOrigin r)) + l + 1
  have htail : ∀ t ≥ R, -min (dist x (Γ.graph.rayMap r t)) l = (0 : ℤ) * t + (-l) := by
    intro t ht
    have hge : l ≤ dist x (Γ.graph.rayMap r t) := by
      by_cases hx : x ∈ Γ.graph.openRaySet r
      · obtain ⟨s, rfl⟩ := hx
        have hs0 : dist (Point.ray r s : Γ.graph.Point) (.vertex (Γ.graph.rayOrigin r)) = s.1 := by
          rw [← Γ.graph.rayMap_coe_Ioi r s, ← Γ.graph.rayMap_zero r,
            Γ.graph.dist_rayMap_eq_abs_sub r s.2.le le_rfl, zero_sub, abs_neg, abs_of_pos s.2]
        have hspos : 0 < s.1 := s.2
        have hst : s.1 + l ≤ t := by linarith
        have ht0 : 0 ≤ t := by linarith
        rw [← Γ.graph.rayMap_coe_Ioi r s,
          Γ.graph.dist_rayMap_eq_abs_sub r s.2.le ht0,
          abs_of_nonneg (by linarith)]
        linarith
      · have hdist0 := dist_nonneg (x := x) (y := .vertex (Γ.graph.rayOrigin r))
        rw [dist_rayMap_of_notMem_openRaySet hx (by linarith)]
        linarith
    rw [min_eq_right hge]
    simp
  have hk := NonzeroRat.rayTerminalSlope_eq_of_eventually_eq
    ⟨fun p ↦ -min (dist x p) l,
      (isPiecewiseIntegralAffine_min (isPiecewiseIntegralAffine_dist Γ x)
        (isPiecewiseIntegralAffine_const Γ.graph l)).neg⟩ r htail
  have hb := NonzeroRat.rayTerminalIntercept_eq_of_eventually_eq
    ⟨fun p ↦ -min (dist x p) l,
      (isPiecewiseIntegralAffine_min (isPiecewiseIntegralAffine_dist Γ x)
        (isPiecewiseIntegralAffine_const Γ.graph l)).neg⟩ r htail
  change ({ toOption := some ⟨fun p ↦ -min (dist x p) l,
    (isPiecewiseIntegralAffine_min (isPiecewiseIntegralAffine_dist Γ x)
      (isPiecewiseIntegralAffine_const Γ.graph l)).neg⟩ } : Rat Γ).eval (.infty r) =
    ((-l : ℝ) : EReal)
  simp [Rat.eval_some, NonzeroRat.eval_infty, hk, hb]

/-- Equation `(1)` of `main.tex`:
$\mathrm{CF}(\{x\}, l) = \mathrm{CF}(\{x\}, \infty) \oplus (-l)$. -/
theorem cfPoint_eq_cfPointInf_add_ofReal (Γ : TropicalCurve.{u}) (x : Γ.graph.Point) (l : ℝ)
    (hl : 0 < l) :
    cfPoint Γ x l hl = cfPointInf Γ x + algebraMap TropicalSemifield (Rat Γ) (ofReal (-l)) := by
  apply Rat.ext_of_finite_eval
  intro p
  rw [Rat.eval_add_finite, Rat.eval_algebraMap_ofReal, eval_cfPoint_finite, eval_cfPointInf_finite]
  rw [min_eq_neg_max_neg, neg_neg]
  rcases le_total (-dist x p) (-l) with h | h
  · rw [max_eq_right h, max_eq_right (EReal.coe_le_coe_iff.mpr h), EReal.coe_neg]
  · rw [max_eq_left h, max_eq_left (EReal.coe_le_coe_iff.mpr h)]

/-- Auxiliary piecewise affine distance along ray `r₀` past `t₀` for `cfRayComplement`. -/
noncomputable def rayComplementDist (Γ : TropicalCurve.{u}) (r₀ : Γ.Ray) (t₀ : ℝ) :
    Γ.graph.Point → ℝ
  | .vertex _ => 0
  | .edge _ _ => 0
  | .ray r t => by classical exact if r = r₀ then max 0 (t.1 - t₀) else 0

lemma isPiecewiseIntegralAffine_neg_rayComplementDist (Γ : TropicalCurve.{u})
    (r₀ : Γ.Ray) (t₀ : ℝ) (ht₀ : 0 < t₀) :
    Γ.graph.IsPiecewiseIntegralAffine (fun p ↦ -rayComplementDist Γ r₀ t₀ p) := by
  classical
  suffices hpos : Γ.graph.IsPiecewiseIntegralAffine (rayComplementDist Γ r₀ t₀) by
    simpa using hpos.neg
  refine ⟨⟨fun e ↦ ?_, fun r ↦ ?_⟩, fun e t ht ↦ ?_, fun r t ht ↦ ?_⟩
  · refine (isPiecewiseAffineOnIcc_const 0 (Γ.graph.edgeLen e) 0).congr fun t ht ↦ ?_
    rcases eq_or_ne t 0 with rfl | ht0
    · rw [Γ.graph.edgeMap_zero]; rfl
    · rcases eq_or_ne t (Γ.graph.edgeLen e) with rfl | htl
      · rw [Γ.graph.edgeMap_edgeLen]; rfl
      · rw [Γ.graph.edgeMap_of_mem_Ioo e ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0),
          lt_of_le_of_ne ht.2 htl⟩]; rfl
  · by_cases hr : r = r₀
    · subst hr
      refine ⟨t₀, ht₀.le, ?_, 1, -t₀, fun t ht ↦ ?_⟩
      · obtain ⟨ha1, _⟩ := isPiecewiseIntegralAffineOnIcc_id_sub 0 t₀ t₀
        refine ((isPiecewiseAffineOnIcc_const 0 t₀ 0).max ha1).congr fun t ht ↦ ?_
        rcases eq_or_ne t 0 with rfl | ht0
        · rw [Γ.graph.rayMap_zero, rayComplementDist, max_eq_left (by linarith)]
        · rw [Γ.graph.rayMap_of_pos r (lt_of_le_of_ne ht.1 (Ne.symm ht0)), rayComplementDist]
          simp
      · change rayComplementDist Γ r t₀ (Γ.graph.rayMap r t) = 1 * t + -t₀
        rw [Γ.graph.rayMap_of_pos r (ht₀.trans_le ht), rayComplementDist]
        simp [max_eq_right (sub_nonneg.mpr ht)]
        ring
    · refine ⟨0, le_rfl, (isPiecewiseAffineOnIcc_const 0 0 0).congr fun t ht ↦ ?_,
        0, 0, fun t ht ↦ ?_⟩
      · have ht0 : t = 0 := le_antisymm ht.2 ht.1
        rw [ht0, Γ.graph.rayMap_zero, rayComplementDist]
      · change rayComplementDist Γ r₀ t₀ (Γ.graph.rayMap r t) = 0 * t + 0
        rcases eq_or_lt_of_le ht with rfl | htpos
        · rw [Γ.graph.rayMap_zero, rayComplementDist]; ring
        · rw [Γ.graph.rayMap_of_pos r htpos, rayComplementDist]; simp [hr]
  · refine ⟨0, ?_⟩
    have hcongr : ∀ u ∈ Set.Icc 0 (Γ.graph.edgeLen e),
        rayComplementDist Γ r₀ t₀ (Γ.graph.edgeMap e u) = 0 := fun u hu ↦ by
      rcases eq_or_ne u 0 with rfl | hu0
      · rw [Γ.graph.edgeMap_zero]; rfl
      · rcases eq_or_ne u (Γ.graph.edgeLen e) with rfl | hul
        · rw [Γ.graph.edgeMap_edgeLen]; rfl
        · rw [Γ.graph.edgeMap_of_mem_Ioo e ⟨lt_of_le_of_ne hu.1 (Ne.symm hu0),
            lt_of_le_of_ne hu.2 hul⟩]; rfl
    rw [rightSlopeOnIcc_congr ht.1 ht.2 hcongr, rightSlopeOnIcc_const 0 ht.1 ht.2, Int.cast_zero]
  · rw [rightSlopeOnIci_def]
    let B := max 1 (t + 1)
    have htB : t < B := (by linarith : t < t + 1).trans_le (le_max_right 1 _)
    by_cases hr : r = r₀
    · subst hr
      obtain ⟨ha1, hs1⟩ := isPiecewiseIntegralAffineOnIcc_id_sub 0 B t₀
      have hcongr : ∀ u ∈ Set.Icc 0 B,
          rayComplementDist Γ r t₀ (Γ.graph.rayMap r u) = max 0 (u - t₀) := fun u hu ↦ by
        rcases eq_or_ne u 0 with rfl | hu0
        · rw [Γ.graph.rayMap_zero, rayComplementDist, max_eq_left (by linarith)]
        · rw [Γ.graph.rayMap_of_pos r (lt_of_le_of_ne hu.1 (Ne.symm hu0)), rayComplementDist]
          simp
      rw [rightSlopeOnIcc_congr ht htB hcongr]
      exact rightSlopeOnIcc_max_int (isPiecewiseAffineOnIcc_const 0 B 0) ha1 ht htB
        ⟨0, by simp [rightSlopeOnIcc_const 0 ht htB]⟩ (hs1 t ⟨ht, htB⟩)
    · refine ⟨0, ?_⟩
      have hcongr : ∀ u ∈ Set.Icc 0 B,
          rayComplementDist Γ r₀ t₀ (Γ.graph.rayMap r u) = 0 := fun u hu ↦ by
        rcases eq_or_ne u 0 with rfl | hu0
        · rw [Γ.graph.rayMap_zero]; rfl
        · rw [Γ.graph.rayMap_of_pos r (lt_of_le_of_ne hu.1 (Ne.symm hu0)), rayComplementDist]
          simp [hr]
      rw [rightSlopeOnIcc_congr ht htB hcongr, rightSlopeOnIcc_const 0 ht htB, Int.cast_zero]

/-- Chip firing move $\mathrm{CF}(\Gamma \setminus (y, x], \infty)$ for a point at infinity
$x = \infty_{r_0}$ and $y = \mathrm{rayMap}(r_0, t_0)$ ($t_0 > 0$). -/
noncomputable def cfRayComplement (Γ : TropicalCurve.{u}) (r₀ : Γ.Ray) (t₀ : ℝ)
    (ht₀ : 0 < t₀) : Rat Γ :=
  ⟨some ⟨fun p ↦ -rayComplementDist Γ r₀ t₀ p,
    isPiecewiseIntegralAffine_neg_rayComplementDist Γ r₀ t₀ ht₀⟩⟩

lemma cfRayComplement_ne_zero (Γ : TropicalCurve.{u}) (r₀ : Γ.Ray) (t₀ : ℝ) (ht₀ : 0 < t₀) :
    cfRayComplement Γ r₀ t₀ ht₀ ≠ 0 := by intro h; cases h

@[simp] lemma eval_cfRayComplement_vertex (Γ : TropicalCurve.{u}) (r₀ : Γ.Ray) (t₀ : ℝ)
    (ht₀ : 0 < t₀) (v : Γ.V) :
    (cfRayComplement Γ r₀ t₀ ht₀).eval (.finite (.vertex v)) = 0 := by
  simp [cfRayComplement, Rat.eval_some, NonzeroRat.eval_finite, rayComplementDist]

@[simp] lemma eval_cfRayComplement_edge (Γ : TropicalCurve.{u}) (r₀ : Γ.Ray) (t₀ : ℝ)
    (ht₀ : 0 < t₀) (e : Γ.BEdge) (s : Set.Ioo (0 : ℝ) (Γ.graph.edgeLen e)) :
    (cfRayComplement Γ r₀ t₀ ht₀).eval (.finite (.edge e s)) = 0 := by
  simp [cfRayComplement, Rat.eval_some, NonzeroRat.eval_finite, rayComplementDist]

@[simp] lemma eval_cfRayComplement_ray_self (Γ : TropicalCurve.{u}) (r₀ : Γ.Ray) (t₀ : ℝ)
    (ht₀ : 0 < t₀) (t : Set.Ioi (0 : ℝ)) :
    (cfRayComplement Γ r₀ t₀ ht₀).eval (.finite (.ray r₀ t)) =
      ((-max 0 (t.1 - t₀) : ℝ) : EReal) := by
  simp [cfRayComplement, Rat.eval_some, NonzeroRat.eval_finite, rayComplementDist]

@[simp] lemma eval_cfRayComplement_ray_of_ne (Γ : TropicalCurve.{u}) {r₀ r : Γ.Ray}
    (hr : r ≠ r₀) (t₀ : ℝ) (ht₀ : 0 < t₀) (t : Set.Ioi (0 : ℝ)) :
    (cfRayComplement Γ r₀ t₀ ht₀).eval (.finite (.ray r t)) = 0 := by
  simp [cfRayComplement, Rat.eval_some, NonzeroRat.eval_finite, rayComplementDist, hr]

@[simp] lemma eval_cfRayComplement_rayMap_self (Γ : TropicalCurve.{u}) (r₀ : Γ.Ray) (t₀ : ℝ)
    (ht₀ : 0 < t₀) {t : ℝ} (ht : 0 ≤ t) :
    (cfRayComplement Γ r₀ t₀ ht₀).eval (.finite (Γ.graph.rayMap r₀ t)) =
      ((-max 0 (t - t₀) : ℝ) : EReal) := by
  rcases eq_or_lt_of_le ht with rfl | htpos
  · simp [cfRayComplement, Γ.graph.rayMap_zero, rayComplementDist,
      max_eq_left (by linarith : -t₀ ≤ 0), neg_zero, EReal.coe_zero]
  · simp [cfRayComplement, Γ.graph.rayMap_of_pos r₀ htpos, rayComplementDist]

@[simp] lemma eval_cfRayComplement_infty_self (Γ : TropicalCurve.{u}) (r₀ : Γ.Ray) (t₀ : ℝ)
    (ht₀ : 0 < t₀) :
    (cfRayComplement Γ r₀ t₀ ht₀).eval (.infty r₀) = ⊥ := by
  have htail : ∀ t ≥ t₀, -rayComplementDist Γ r₀ t₀ (Γ.graph.rayMap r₀ t) = (-1 : ℤ) * t + t₀ := by
    intro t ht
    rw [Γ.graph.rayMap_of_pos r₀ (ht₀.trans_le ht), rayComplementDist]
    simp [max_eq_right (sub_nonneg.mpr ht)]
    ring
  have hk := NonzeroRat.rayTerminalSlope_eq_of_eventually_eq
    ⟨fun p ↦ -rayComplementDist Γ r₀ t₀ p,
      isPiecewiseIntegralAffine_neg_rayComplementDist Γ r₀ t₀ ht₀⟩ r₀ htail
  change ({ toOption := some ⟨fun p ↦ -rayComplementDist Γ r₀ t₀ p,
    isPiecewiseIntegralAffine_neg_rayComplementDist Γ r₀ t₀ ht₀⟩ } : Rat Γ).eval (.infty r₀) = ⊥
  simp [Rat.eval_some, NonzeroRat.eval_infty, hk]

@[simp] lemma eval_cfRayComplement_infty_of_ne (Γ : TropicalCurve.{u}) {r₀ r : Γ.Ray}
    (hr : r ≠ r₀) (t₀ : ℝ) (ht₀ : 0 < t₀) :
    (cfRayComplement Γ r₀ t₀ ht₀).eval (.infty r) = 0 := by
  have htail : ∀ t ≥ (0 : ℝ),
      -rayComplementDist Γ r₀ t₀ (Γ.graph.rayMap r t) = (0 : ℤ) * t + 0 := by
    intro t ht
    rcases eq_or_lt_of_le ht with rfl | htpos
    · simp [Γ.graph.rayMap_zero, rayComplementDist]
    · simp [Γ.graph.rayMap_of_pos r htpos, rayComplementDist, hr]
  have hk := NonzeroRat.rayTerminalSlope_eq_of_eventually_eq
    ⟨fun p ↦ -rayComplementDist Γ r₀ t₀ p,
      isPiecewiseIntegralAffine_neg_rayComplementDist Γ r₀ t₀ ht₀⟩ r htail
  have hb := NonzeroRat.rayTerminalIntercept_eq_of_eventually_eq
    ⟨fun p ↦ -rayComplementDist Γ r₀ t₀ p,
      isPiecewiseIntegralAffine_neg_rayComplementDist Γ r₀ t₀ ht₀⟩ r htail
  change ({ toOption := some ⟨fun p ↦ -rayComplementDist Γ r₀ t₀ p,
    isPiecewiseIntegralAffine_neg_rayComplementDist Γ r₀ t₀ ht₀⟩ } : Rat Γ).eval (.infty r) = 0
  simp [Rat.eval_some, NonzeroRat.eval_infty, hk, hb]

/-- Equation `(2)` of `main.tex`: for $0 < t_3 \le t_1$ and $a = -(t_1 - t_3) \le 0$,
$a \odot \mathrm{CF}(\Gamma \setminus (y_3, x], \infty)^{\odot(-1)} \oplus 0 =
\mathrm{CF}(\Gamma \setminus (y_1, x], \infty)^{\odot(-1)}$. -/
theorem cfRayComplement_inv_relation (Γ : TropicalCurve.{u}) (r₀ : Γ.Ray) {t₁ t₃ : ℝ}
    (ht₃ : 0 < t₃) (hle : t₃ ≤ t₁) :
    ofReal (-(t₁ - t₃)) • (cfRayComplement Γ r₀ t₃ ht₃)⁻¹ + 1 =
      (cfRayComplement Γ r₀ t₁ (ht₃.trans_le hle))⁻¹ := by
  have coe_max : ∀ a b : ℝ, ((max a b : ℝ) : EReal) = max (a : EReal) (b : EReal) := fun a b ↦ by
    rcases le_total a b with h | h
    · rw [max_eq_right h, max_eq_right (EReal.coe_le_coe_iff.mpr h)]
    · rw [max_eq_left h, max_eq_left (EReal.coe_le_coe_iff.mpr h)]
  apply Rat.ext_of_finite_eval
  intro p
  rw [Rat.eval_add_finite, Rat.eval_smul_ofReal_finite, Rat.eval_one,
    Rat.eval_inv_finite _ _ (cfRayComplement_ne_zero Γ r₀ t₃ ht₃),
    Rat.eval_inv_finite _ _ (cfRayComplement_ne_zero Γ r₀ t₁ (ht₃.trans_le hle))]
  cases p with
  | vertex _ | edge _ _ =>
    simp only [cfRayComplement, Rat.eval_some, NonzeroRat.eval_finite, rayComplementDist,
      neg_zero, EReal.coe_zero, add_zero]
    rw [← EReal.coe_zero]
    exact max_eq_right (EReal.coe_le_coe_iff.mpr (by linarith))
  | ray r t =>
    by_cases hr : r = r₀
    · subst hr
      simp only [cfRayComplement, Rat.eval_some, NonzeroRat.eval_finite, rayComplementDist,
        ↓reduceIte, ← EReal.coe_neg, neg_neg]
      rw [max_comm]
      by_cases h1 : t.1 ≤ t₃
      · rw [max_eq_left (sub_nonpos.mpr h1), max_eq_left (sub_nonpos.mpr (h1.trans hle)),
          EReal.coe_zero, add_zero, ← EReal.coe_zero]
        exact max_eq_left (EReal.coe_le_coe_iff.mpr (by linarith))
      · rw [max_eq_right (sub_nonneg.mpr (not_le.mp h1).le)]
        by_cases h2 : t.1 ≤ t₁
        · rw [max_eq_left (sub_nonpos.mpr h2), EReal.coe_zero, ← EReal.coe_add, ← EReal.coe_zero,
            ← coe_max, EReal.coe_eq_coe_iff]
          exact max_eq_left (by linarith)
        · rw [max_eq_right (sub_nonneg.mpr (not_le.mp h2).le), ← EReal.coe_add, ← EReal.coe_zero,
            ← coe_max, EReal.coe_eq_coe_iff, max_eq_right (by linarith)]
          ring
    · simp only [cfRayComplement, Rat.eval_some, NonzeroRat.eval_finite, rayComplementDist,
        hr, ↓reduceIte, neg_zero, EReal.coe_zero, add_zero]
      rw [← EReal.coe_zero]
      exact max_eq_right (EReal.coe_le_coe_iff.mpr (by linarith))

end ChipFiring

end Papers.arxiv_2304_03508
