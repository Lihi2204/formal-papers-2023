module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giorgia Bellomonte, Camillo Trapani,
   "Topological aspects of quasi *-algebras with sufficiently many *-representations",
   arXiv:2304.05725, https://arxiv.org/abs/2304.05725. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Regular
public import Papers.arxiv_2304_05725.FormCompleteness

/-!
# Section 6, Example 6.4 (Part I): Banach Quasi \*-Algebra Structure of `L^p(K, m)`

This module establishes the foundational structures for Example 6.4 (`ex_ellepi`,
`main.tex:956-968`) of Bellomonte and Trapani, *Topological aspects of quasi \*-algebras with
sufficiently many \*-representations* (`arXiv:2304.05725`), together with the counterexample for
the swapped `(lc2)` condition at `main.tex:237-238`:
- Conjugate exponent `lpConjExp` (`s = p / (p - 2)`, `s = ∞` when `p = 2`) and Hölder triples.
- Pointwise complex conjugation (`Star`, `StarAddMonoid`, `StarModule ℂ`) on `Lp ℂ q μ`, the
  subalgebras `CKSubmodule K p` (`C(K)`) and `LinftySubmodule K p` (`L^∞(K, m)`), and the
  `UnitalQuasiStarAlgebra` / `IsBanachQuasiStarAlgebra` structures on `(L^p(K, m), C(K))` and
  `(L^p(K, m), L^∞(K, m))`.
- Weighted ips-forms `weightedForm` induced by non-negative `w ∈ L^s(K, m)`, equality
  `PA_CK_eq_PA_Linfty` of the jointly continuous ips-form cones, and the sharp `L^s` duality bound
  `eLpNorm_le_of_lintegral_mul_le`.
- Erratum witness `erratum_def_2_1_lc2_counterexample` for `main.tex:237-238`.

The Radon–Nikodym characterization and parts (a)–(b) are proved in `LpFormTopologies.lean`; part
(c) and the `C(K)` companions for parts (a)–(c) are proved in `LpBoundedElements.lean`; part (d)
and the Banach quasi GA\*-algebra conclusions are proved in `LpGAStar.lean`. All results are
proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2304_05725

open MeasureTheory
open scoped ComplexOrder Topology Uniformity NNReal ENNReal

/-! ## Conjugate Exponent `s = p / (p - 2)` and Hölder Triples -/

/-- The conjugate exponent `s = p / (p - 2)` (with `s = ∞` when `p = 2`) of `p / 2` in
Example 6.4 (`main.tex:956`). -/
noncomputable def lpConjExp (p : ℝ) : ℝ≥0∞ :=
  if p = 2 then ∞ else ENNReal.ofReal (p / (p - 2))

theorem lpConjExp_def (p : ℝ) :
    lpConjExp p = if p = 2 then ∞ else ENNReal.ofReal (p / (p - 2)) := by rfl

@[simp]
theorem lpConjExp_two : lpConjExp 2 = ∞ := by
  simp [lpConjExp]

theorem lpConjExp_of_gt_two {p : ℝ} (hp : 2 < p) :
    lpConjExp p = ENNReal.ofReal (p / (p - 2)) := by
  simp [lpConjExp, hp.ne']

theorem one_le_ofReal_of_one_le {p : ℝ} (hp : 1 ≤ p) : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal hp

theorem one_le_ofReal_of_two_le {p : ℝ} (hp : 2 ≤ p) : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (by linarith)

theorem one_le_ofReal_half_of_two_le {p : ℝ} (hp : 2 ≤ p) :
    (1 : ℝ≥0∞) ≤ ENNReal.ofReal (p / 2) := by
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (by linarith)

private lemma ofReal_pos_of_two_le {p : ℝ} (hp : 2 ≤ p) : (0 : ℝ≥0∞) < ENNReal.ofReal p :=
  ENNReal.ofReal_pos.mpr (by linarith)

private lemma ofReal_half_pos_of_two_le {p : ℝ} (hp : 2 ≤ p) :
    (0 : ℝ≥0∞) < ENNReal.ofReal (p / 2) :=
  ENNReal.ofReal_pos.mpr (by linarith)

theorem one_le_lpConjExp {p : ℝ} (hp : 2 ≤ p) : (1 : ℝ≥0∞) ≤ lpConjExp p := by
  by_cases h2 : p = 2
  · simp [h2]
  · have hlt : 2 < p := lt_of_le_of_ne hp (Ne.symm h2)
    rw [lpConjExp_of_gt_two hlt, ← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    rw [le_div_iff₀ (by linarith)]
    linarith

theorem holderTriple_p_p_half {p : ℝ} (hp : 2 ≤ p) :
    ENNReal.HolderTriple (ENNReal.ofReal p) (ENNReal.ofReal p) (ENNReal.ofReal (p / 2)) := by
  refine ⟨?_⟩
  have hp0 : 0 < p := by linarith
  have hp2 : 0 < p / 2 := by linarith
  rw [← ENNReal.ofReal_inv_of_pos hp0, ← ENNReal.ofReal_inv_of_pos hp2,
    ← ENNReal.ofReal_add (inv_nonneg.mpr hp0.le) (inv_nonneg.mpr hp0.le)]
  congr 1
  field_simp
  ring

theorem holderTriple_half_conj_one {p : ℝ} (hp : 2 ≤ p) :
    ENNReal.HolderTriple (ENNReal.ofReal (p / 2)) (lpConjExp p) 1 := by
  refine ⟨?_⟩
  by_cases h2 : p = 2
  · subst h2
    simp [lpConjExp]
  · have hlt : 2 < p := lt_of_le_of_ne hp (Ne.symm h2)
    rw [lpConjExp_of_gt_two hlt]
    have hp2 : 0 < p / 2 := by linarith
    have hs : 0 < p / (p - 2) := div_pos (by linarith) (by linarith)
    rw [← ENNReal.ofReal_inv_of_pos hp2, ← ENNReal.ofReal_inv_of_pos hs,
      ← ENNReal.ofReal_add (inv_nonneg.mpr hp2.le) (inv_nonneg.mpr hs.le), inv_one,
      ← ENNReal.ofReal_one]
    congr 1
    field_simp
    ring

/-! ## Scoped Involution on `Lp ℂ q μ` -/

section LpStar

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {q : ℝ≥0∞}

/-- Pointwise complex conjugation on `Lp ℂ q μ`. -/
noncomputable scoped instance instStarLp : Star (Lp ℂ q μ) where
  star f := (Lp.memLp f).star.toLp (star (f : α → ℂ))

theorem coeFn_starLp (f : Lp ℂ q μ) :
    ((star f : Lp ℂ q μ) : α → ℂ) =ᵐ[μ] fun x ↦ star (f x) :=
  (Lp.memLp f).star.coeFn_toLp

/-- `StarAddMonoid` structure on `Lp ℂ q μ` given by pointwise complex conjugation. -/
noncomputable scoped instance instStarAddMonoidLp : StarAddMonoid (Lp ℂ q μ) where
  star_involutive f := by
    apply Lp.ext
    filter_upwards [coeFn_starLp (star f), coeFn_starLp f] with x hx1 hx2
    rw [hx1, hx2, star_star]
  star_add f g := by
    apply Lp.ext
    filter_upwards [coeFn_starLp (f + g), Lp.coeFn_add f g, Lp.coeFn_add (star f) (star g),
      coeFn_starLp f, coeFn_starLp g] with x h1 h2 h3 h4 h5
    change (star (f + g) : Lp ℂ q μ) x = (star f + star g : Lp ℂ q μ) x
    rw [h1, h2, h3, Pi.add_apply, Pi.add_apply, h4, h5, star_add]

/-- `StarModule ℂ` structure on `Lp ℂ q μ` given by pointwise complex conjugation. -/
noncomputable scoped instance instStarModuleLp : StarModule ℂ (Lp ℂ q μ) where
  star_smul c f := by
    apply Lp.ext
    filter_upwards [coeFn_starLp (c • f), Lp.coeFn_smul c f, Lp.coeFn_smul (star c) (star f),
      coeFn_starLp f] with x h1 h2 h3 h4
    change (star (c • f) : Lp ℂ q μ) x = (star c • star f : Lp ℂ q μ) x
    rw [h1, h2, h3, Pi.smul_apply, Pi.smul_apply, h4, star_smul]

theorem norm_starLp (f : Lp ℂ q μ) : ‖star f‖ = ‖f‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  congr 1
  refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
  filter_upwards [coeFn_starLp f] with x hx
  rw [hx, norm_star]

theorem isometry_starLp [Fact (1 ≤ q)] : Isometry (star : Lp ℂ q μ → Lp ℂ q μ) := by
  rw [isometry_iff_dist_eq]
  intro f g
  rw [dist_eq_norm, dist_eq_norm, ← star_sub, norm_starLp]

theorem continuous_starLp [Fact (1 ≤ q)] : Continuous (star : Lp ℂ q μ → Lp ℂ q μ) :=
  isometry_starLp.continuous

end LpStar

/-! ## Compact-Support Measure Helpers, Subalgebras `C(K)` and `L^∞(K, m)`, and Quasi *-Algebras -/

theorem isFiniteMeasure_restrict_compact {K : Set ℝ} (hK : IsCompact K) :
    IsFiniteMeasure (volume.restrict K) :=
  ⟨by simp [hK.measure_lt_top]⟩

private lemma weaklyRegular_restrict_compact {K : Set ℝ} (hK : IsCompact K) :
    (volume.restrict K).WeaklyRegular :=
  Measure.WeaklyRegular.restrict_of_measure_ne_top hK.measure_lt_top.ne

/-- The subalgebra `L^∞(K, m)` inside `L^p(K, m)`. -/
def LinftySubmodule (K : Set ℝ) (p : ℝ) :
    Submodule ℂ (Lp ℂ (ENNReal.ofReal p) (volume.restrict K)) where
  carrier := {f | MemLp (f : ℝ → ℂ) ∞ (volume.restrict K)}
  add_mem' {f g} hf hg := (hf.add hg).ae_eq (Lp.coeFn_add f g).symm
  zero_mem' := (MemLp.zero (μ := volume.restrict K)).ae_eq (Lp.coeFn_zero _ _ _).symm
  smul_mem' c {f} hf := (hf.const_smul c).ae_eq (Lp.coeFn_smul c f).symm

@[simp]
theorem mem_LinftySubmodule_iff {K : Set ℝ} {p : ℝ}
    {f : Lp ℂ (ENNReal.ofReal p) (volume.restrict K)} :
    f ∈ LinftySubmodule K p ↔ MemLp (f : ℝ → ℂ) ∞ (volume.restrict K) :=
  Iff.rfl

/-- The subalgebra `C(K)` of continuous functions on `K` inside `L^p(K, m)` (`main.tex:956`). -/
def CKSubmodule (K : Set ℝ) (p : ℝ) :
    Submodule ℂ (Lp ℂ (ENNReal.ofReal p) (volume.restrict K)) where
  carrier := {f | ∃ g : ℝ → ℂ, ContinuousOn g K ∧ (f : ℝ → ℂ) =ᵐ[volume.restrict K] g}
  add_mem' := by
    rintro f₁ f₂ ⟨g₁, hg₁, hfg₁⟩ ⟨g₂, hg₂, hfg₂⟩
    refine ⟨fun x ↦ g₁ x + g₂ x, hg₁.add hg₂, ?_⟩
    filter_upwards [Lp.coeFn_add f₁ f₂, hfg₁, hfg₂] with x ha h1 h2
    change (f₁ + f₂ : Lp ℂ (ENNReal.ofReal p) (volume.restrict K)) x = g₁ x + g₂ x
    rw [ha, Pi.add_apply, h1, h2]
  zero_mem' := ⟨0, continuousOn_const, Lp.coeFn_zero _ _ _⟩
  smul_mem' := by
    rintro c f ⟨g, hg, hfg⟩
    refine ⟨fun x ↦ c • g x, hg.const_smul c, ?_⟩
    filter_upwards [Lp.coeFn_smul c f, hfg] with x hs h1
    change (c • f : Lp ℂ (ENNReal.ofReal p) (volume.restrict K)) x = c • g x
    rw [hs, Pi.smul_apply, h1]

@[simp]
theorem mem_CKSubmodule_iff {K : Set ℝ} {p : ℝ}
    {f : Lp ℂ (ENNReal.ofReal p) (volume.restrict K)} :
    f ∈ CKSubmodule K p ↔ ∃ g : ℝ → ℂ, ContinuousOn g K ∧ (f : ℝ → ℂ) =ᵐ[volume.restrict K] g :=
  Iff.rfl

theorem CKSubmodule_le_LinftySubmodule {K : Set ℝ} (hK : IsCompact K) (p : ℝ) :
    CKSubmodule K p ≤ LinftySubmodule K p := by
  rintro f ⟨g, hg, hfg⟩
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hg
  rw [mem_LinftySubmodule_iff, memLp_iff, eLpNorm_exponent_top (Lp.aestronglyMeasurable f)]
  refine eLpNormEssSup_lt_top_of_ae_bound (C := C) ?_
  filter_upwards [hfg, ae_restrict_mem hK.measurableSet] with x hx hxK
  rw [hx]
  exact hC x hxK

/-- The constant function `1` in `L^p(K, m)` for compact `K`. -/
noncomputable def lpOne {K : Set ℝ} (hK : IsCompact K) (p : ℝ) :
    Lp ℂ (ENNReal.ofReal p) (volume.restrict K) :=
  let _ : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict_compact hK
  (memLp_const (1 : ℂ)).toLp (fun _ ↦ (1 : ℂ))

theorem coeFn_lpOne {K : Set ℝ} (hK : IsCompact K) (p : ℝ) :
    (lpOne hK p : ℝ → ℂ) =ᵐ[volume.restrict K] fun _ ↦ (1 : ℂ) := by
  let _ : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict_compact hK
  exact (memLp_const (1 : ℂ)).coeFn_toLp

theorem lpOne_mem_CKSubmodule {K : Set ℝ} (hK : IsCompact K) (p : ℝ) :
    lpOne hK p ∈ CKSubmodule K p :=
  ⟨fun _ ↦ (1 : ℂ), continuousOn_const, coeFn_lpOne hK p⟩

theorem lpOne_mem_LinftySubmodule {K : Set ℝ} (hK : IsCompact K) (p : ℝ) :
    lpOne hK p ∈ LinftySubmodule K p :=
  CKSubmodule_le_LinftySubmodule hK p (lpOne_mem_CKSubmodule hK p)

/-- Pointwise product `f * g` in `L^p(K, m)` for `f ∈ L^p(K, m)` and `g ∈ L^∞(K, m)`. -/
noncomputable def lpMul {K : Set ℝ} {p : ℝ}
    (f : Lp ℂ (ENNReal.ofReal p) (volume.restrict K))
    {g : Lp ℂ (ENNReal.ofReal p) (volume.restrict K)}
    (hg : MemLp (g : ℝ → ℂ) ∞ (volume.restrict K)) :
    Lp ℂ (ENNReal.ofReal p) (volume.restrict K) :=
  ((Lp.memLp f).mul hg).toLp (fun x ↦ f x * g x)

theorem coeFn_lpMul {K : Set ℝ} {p : ℝ}
    (f : Lp ℂ (ENNReal.ofReal p) (volume.restrict K))
    {g : Lp ℂ (ENNReal.ofReal p) (volume.restrict K)}
    (hg : MemLp (g : ℝ → ℂ) ∞ (volume.restrict K)) :
    (lpMul f hg : ℝ → ℂ) =ᵐ[volume.restrict K] fun x ↦ f x * g x :=
  ((Lp.memLp f).mul hg).coeFn_toLp

theorem eLpNorm_lpMul_le {K : Set ℝ} {p : ℝ}
    (f : Lp ℂ (ENNReal.ofReal p) (volume.restrict K))
    {g : Lp ℂ (ENNReal.ofReal p) (volume.restrict K)}
    (hg : MemLp (g : ℝ → ℂ) ∞ (volume.restrict K)) :
    eLpNorm (lpMul f hg : ℝ → ℂ) (ENNReal.ofReal p) (volume.restrict K) ≤
      eLpNorm (f : ℝ → ℂ) (ENNReal.ofReal p) (volume.restrict K) *
        eLpNorm (g : ℝ → ℂ) ∞ (volume.restrict K) := by
  rw [eLpNorm_congr_ae (coeFn_lpMul f hg)]
  have hle := eLpNorm_le_eLpNorm_mul_eLpNorm_top (f := (f : ℝ → ℂ)) (g := (g : ℝ → ℂ))
    (ENNReal.ofReal p) (fun a b : ℂ ↦ a * b) 1 continuous_mul
    (Lp.aestronglyMeasurable g) (Filter.Eventually.of_forall fun x ↦ by simp)
  simpa using hle

theorem norm_lpMul_le {K : Set ℝ} {p : ℝ} (hp : 1 ≤ p)
    (f : Lp ℂ (ENNReal.ofReal p) (volume.restrict K))
    {g : Lp ℂ (ENNReal.ofReal p) (volume.restrict K)}
    (hg : MemLp (g : ℝ → ℂ) ∞ (volume.restrict K)) :
    let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_one_le hp⟩
    ‖lpMul f hg‖ ≤ ‖f‖ * (eLpNorm (g : ℝ → ℂ) ∞ (volume.restrict K)).toReal := by
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_one_le hp⟩
  rw [Lp.norm_def, Lp.norm_def, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top (Lp.eLpNorm_ne_top f) hg.eLpNorm_ne_top)
    (eLpNorm_lpMul_le f hg)

private lemma lpMul_lpOne {K : Set ℝ} (hK : IsCompact K) (p : ℝ)
    (a : Lp ℂ (ENNReal.ofReal p) (volume.restrict K)) :
    lpMul a (lpOne_mem_LinftySubmodule hK p) = a := by
  apply Lp.ext
  filter_upwards [coeFn_lpMul a (lpOne_mem_LinftySubmodule hK p), coeFn_lpOne hK p] with t h1 h2
  rw [h1, h2, mul_one]

private lemma lpMul_comm {K : Set ℝ} {p : ℝ}
    {a b : Lp ℂ (ENNReal.ofReal p) (volume.restrict K)}
    (ha : MemLp (a : ℝ → ℂ) ∞ (volume.restrict K))
    (hb : MemLp (b : ℝ → ℂ) ∞ (volume.restrict K)) :
    lpMul a hb = lpMul b ha := by
  apply Lp.ext
  filter_upwards [coeFn_lpMul a hb, coeFn_lpMul b ha] with t h1 h2
  rw [h1, h2, mul_comm]

private lemma lpMul_add_left {K : Set ℝ} {p : ℝ}
    (a b : Lp ℂ (ENNReal.ofReal p) (volume.restrict K))
    {x : Lp ℂ (ENNReal.ofReal p) (volume.restrict K)}
    (hx : MemLp (x : ℝ → ℂ) ∞ (volume.restrict K)) :
    lpMul (a + b) hx = lpMul a hx + lpMul b hx := by
  apply Lp.ext
  filter_upwards [coeFn_lpMul (a + b) hx, Lp.coeFn_add a b,
    Lp.coeFn_add (lpMul a hx) (lpMul b hx), coeFn_lpMul a hx, coeFn_lpMul b hx]
    with t h1 h2 h3 h4 h5
  rw [h1, h2, h3, Pi.add_apply, Pi.add_apply, h4, h5, add_mul]

private lemma lpMul_smul_left {K : Set ℝ} {p : ℝ} (c : ℂ)
    (a : Lp ℂ (ENNReal.ofReal p) (volume.restrict K))
    {x : Lp ℂ (ENNReal.ofReal p) (volume.restrict K)}
    (hx : MemLp (x : ℝ → ℂ) ∞ (volume.restrict K)) :
    lpMul (c • a) hx = c • lpMul a hx := by
  apply Lp.ext
  filter_upwards [coeFn_lpMul (c • a) hx, Lp.coeFn_smul c a,
    Lp.coeFn_smul c (lpMul a hx), coeFn_lpMul a hx] with t h1 h2 h3 h4
  rw [h1, h2, h3, Pi.smul_apply, Pi.smul_apply, h4, smul_eq_mul, smul_eq_mul, mul_assoc]

private lemma lpMul_add_right {K : Set ℝ} {p : ℝ}
    (a : Lp ℂ (ENNReal.ofReal p) (volume.restrict K))
    {x y : Lp ℂ (ENNReal.ofReal p) (volume.restrict K)}
    (hx : MemLp (x : ℝ → ℂ) ∞ (volume.restrict K))
    (hy : MemLp (y : ℝ → ℂ) ∞ (volume.restrict K))
    (hxy : MemLp ((x + y : Lp ℂ (ENNReal.ofReal p) (volume.restrict K)) : ℝ → ℂ) ∞
      (volume.restrict K)) :
    lpMul a hxy = lpMul a hx + lpMul a hy := by
  apply Lp.ext
  filter_upwards [coeFn_lpMul a hxy, Lp.coeFn_add x y,
    Lp.coeFn_add (lpMul a hx) (lpMul a hy), coeFn_lpMul a hx, coeFn_lpMul a hy]
    with t h1 h2 h3 h4 h5
  rw [h1, h2, h3, Pi.add_apply, Pi.add_apply, h4, h5, mul_add]

private lemma lpMul_smul_right {K : Set ℝ} {p : ℝ} (c : ℂ)
    (a : Lp ℂ (ENNReal.ofReal p) (volume.restrict K))
    {x : Lp ℂ (ENNReal.ofReal p) (volume.restrict K)}
    (hx : MemLp (x : ℝ → ℂ) ∞ (volume.restrict K))
    (hcx : MemLp ((c • x : Lp ℂ (ENNReal.ofReal p) (volume.restrict K)) : ℝ → ℂ) ∞
      (volume.restrict K)) :
    lpMul a hcx = c • lpMul a hx := by
  apply Lp.ext
  filter_upwards [coeFn_lpMul a hcx, Lp.coeFn_smul c x,
    Lp.coeFn_smul c (lpMul a hx), coeFn_lpMul a hx] with t h1 h2 h3 h4
  rw [h1, h2, h3, Pi.smul_apply, Pi.smul_apply, h4, smul_eq_mul, smul_eq_mul]
  ring

private lemma lpMul_assoc_aux {K : Set ℝ} {p : ℝ}
    (a : Lp ℂ (ENNReal.ofReal p) (volume.restrict K))
    {x y : Lp ℂ (ENNReal.ofReal p) (volume.restrict K)}
    (hx : MemLp (x : ℝ → ℂ) ∞ (volume.restrict K))
    (hy : MemLp (y : ℝ → ℂ) ∞ (volume.restrict K))
    (hxy : MemLp (lpMul x hy : ℝ → ℂ) ∞ (volume.restrict K)) :
    lpMul a hxy = lpMul (lpMul a hx) hy := by
  apply Lp.ext
  filter_upwards [coeFn_lpMul a hxy, coeFn_lpMul x hy,
    coeFn_lpMul (lpMul a hx) hy, coeFn_lpMul a hx] with t h1 h2 h3 h4
  rw [h1, h2, h3, h4, mul_assoc]

private lemma lpMul_swap_assoc {K : Set ℝ} {p : ℝ}
    (a : Lp ℂ (ENNReal.ofReal p) (volume.restrict K))
    {x y : Lp ℂ (ENNReal.ofReal p) (volume.restrict K)}
    (hx : MemLp (x : ℝ → ℂ) ∞ (volume.restrict K))
    (hy : MemLp (y : ℝ → ℂ) ∞ (volume.restrict K)) :
    lpMul (lpMul a hx) hy = lpMul (lpMul a hy) hx := by
  apply Lp.ext
  filter_upwards [coeFn_lpMul (lpMul a hx) hy, coeFn_lpMul a hx,
    coeFn_lpMul (lpMul a hy) hx, coeFn_lpMul a hy] with t h1 h2 h3 h4
  rw [h1, h2, h3, h4]
  ring

private lemma star_lpMul {K : Set ℝ} {p : ℝ}
    (a : Lp ℂ (ENNReal.ofReal p) (volume.restrict K))
    {x : Lp ℂ (ENNReal.ofReal p) (volume.restrict K)}
    (hx : MemLp (x : ℝ → ℂ) ∞ (volume.restrict K))
    (hsx : MemLp ((star x : Lp ℂ (ENNReal.ofReal p) (volume.restrict K)) : ℝ → ℂ) ∞
      (volume.restrict K)) :
    star (lpMul a hx) = lpMul (star a) hsx := by
  apply Lp.ext
  filter_upwards [coeFn_starLp (lpMul a hx), coeFn_lpMul a hx,
    coeFn_lpMul (star a) hsx, coeFn_starLp a, coeFn_starLp x] with t h1 h2 h3 h4 h5
  rw [h1, h2, h3, h4, h5, star_mul']

/-- Canonical `UnitalQuasiStarAlgebra` structure on `(L^p(K, m), L^∞(K, m))`. -/
@[instance_reducible]
noncomputable def unitalQuasiStarAlgebra_Linfty {K : Set ℝ} (hK : IsCompact K) (p : ℝ) :
    UnitalQuasiStarAlgebra (Lp ℂ (ENNReal.ofReal p) (volume.restrict K))
      (LinftySubmodule K p) where
  star_mem {x} hx := hx.star.ae_eq (coeFn_starLp x).symm
  lmul :=
    { toFun := fun x ↦
        { toFun := fun a ↦ lpMul a x.2
          map_add' := fun a b ↦ lpMul_add_left a b x.2
          map_smul' := fun c a ↦ lpMul_smul_left c a x.2 }
      map_add' := fun x y ↦ LinearMap.ext fun a ↦ lpMul_add_right a x.2 y.2 (x + y).2
      map_smul' := fun c x ↦ LinearMap.ext fun a ↦ lpMul_smul_right c a x.2 (c • x).2 }
  rmul :=
    { toFun := fun a ↦
        { toFun := fun x ↦ lpMul a x.2
          map_add' := fun x y ↦ lpMul_add_right a x.2 y.2 (x + y).2
          map_smul' := fun c x ↦ lpMul_smul_right c a x.2 (c • x).2 }
      map_add' := fun a b ↦ LinearMap.ext fun x ↦ lpMul_add_left a b x.2
      map_smul' := fun c a ↦ LinearMap.ext fun x ↦ lpMul_smul_left c a x.2 }
  lmul_eq_rmul x y := (lpMul_comm x.2 y.2).symm
  mul_mem x y := (x.2.mul y.2).ae_eq (coeFn_lpMul x.1 y.2).symm
  lmul_rmul_assoc x a y := lpMul_swap_assoc a x.2 y.2
  rmul_assoc a x y := lpMul_assoc_aux a x.2 y.2 ((x.2.mul y.2).ae_eq (coeFn_lpMul x.1 y.2).symm)
  star_rmul a x := star_lpMul a x.2 (x.2.star.ae_eq (coeFn_starLp x.1).symm)
  eq_zero_of_rmul_eq_zero {a} ha := by
    have h1 := ha ⟨lpOne hK p, lpOne_mem_LinftySubmodule hK p⟩
    change lpMul a (lpOne_mem_LinftySubmodule hK p) = 0 at h1
    rwa [lpMul_lpOne hK p a] at h1
  eq_zero_of_all_rmul_eq_zero {x} hx := by
    ext1
    have h1 := hx (lpOne hK p)
    change lpMul (lpOne hK p) x.2 = 0 at h1
    rwa [lpMul_comm (lpOne_mem_LinftySubmodule hK p) x.2, lpMul_lpOne hK p x.1] at h1
  unit := ⟨lpOne hK p, lpOne_mem_LinftySubmodule hK p⟩
  rmul_unit a := lpMul_lpOne hK p a
  lmul_unit a := lpMul_lpOne hK p a

/-- Canonical `UnitalQuasiStarAlgebra` structure on `(L^p(K, m), C(K))` (`main.tex:956`). -/
@[instance_reducible]
noncomputable def unitalQuasiStarAlgebra_CK {K : Set ℝ} (hK : IsCompact K) (p : ℝ) :
    UnitalQuasiStarAlgebra (Lp ℂ (ENNReal.ofReal p) (volume.restrict K)) (CKSubmodule K p) where
  star_mem := by
    rintro x ⟨g, hg, hxg⟩
    refine ⟨fun t ↦ star (g t), hg.star, ?_⟩
    filter_upwards [coeFn_starLp x, hxg] with t h1 h2
    rw [h1, h2]
  lmul :=
    { toFun := fun x ↦
        { toFun := fun a ↦ lpMul a (CKSubmodule_le_LinftySubmodule hK p x.2)
          map_add' := fun a b ↦ lpMul_add_left a b (CKSubmodule_le_LinftySubmodule hK p x.2)
          map_smul' := fun c a ↦ lpMul_smul_left c a (CKSubmodule_le_LinftySubmodule hK p x.2) }
      map_add' := fun x y ↦ LinearMap.ext fun a ↦
        lpMul_add_right a (CKSubmodule_le_LinftySubmodule hK p x.2)
          (CKSubmodule_le_LinftySubmodule hK p y.2)
          (CKSubmodule_le_LinftySubmodule hK p (x + y).2)
      map_smul' := fun c x ↦ LinearMap.ext fun a ↦
        lpMul_smul_right c a (CKSubmodule_le_LinftySubmodule hK p x.2)
          (CKSubmodule_le_LinftySubmodule hK p (c • x).2) }
  rmul :=
    { toFun := fun a ↦
        { toFun := fun x ↦ lpMul a (CKSubmodule_le_LinftySubmodule hK p x.2)
          map_add' := fun x y ↦
            lpMul_add_right a (CKSubmodule_le_LinftySubmodule hK p x.2)
              (CKSubmodule_le_LinftySubmodule hK p y.2)
              (CKSubmodule_le_LinftySubmodule hK p (x + y).2)
          map_smul' := fun c x ↦
            lpMul_smul_right c a (CKSubmodule_le_LinftySubmodule hK p x.2)
              (CKSubmodule_le_LinftySubmodule hK p (c • x).2) }
      map_add' := fun a b ↦ LinearMap.ext fun x ↦
        lpMul_add_left a b (CKSubmodule_le_LinftySubmodule hK p x.2)
      map_smul' := fun c a ↦ LinearMap.ext fun x ↦
        lpMul_smul_left c a (CKSubmodule_le_LinftySubmodule hK p x.2) }
  lmul_eq_rmul x y :=
    (lpMul_comm (CKSubmodule_le_LinftySubmodule hK p x.2)
      (CKSubmodule_le_LinftySubmodule hK p y.2)).symm
  mul_mem x y := by
    rcases x.2 with ⟨gx, hgx, hx⟩
    rcases y.2 with ⟨gy, hgy, hy⟩
    refine ⟨fun t ↦ gx t * gy t, hgx.mul hgy, ?_⟩
    filter_upwards [coeFn_lpMul x.1 (CKSubmodule_le_LinftySubmodule hK p y.2), hx, hy]
      with t h1 h2 h3
    change lpMul x.1 (CKSubmodule_le_LinftySubmodule hK p y.2) t = gx t * gy t
    rw [h1, h2, h3]
  lmul_rmul_assoc x a y :=
    lpMul_swap_assoc a (CKSubmodule_le_LinftySubmodule hK p x.2)
      (CKSubmodule_le_LinftySubmodule hK p y.2)
  rmul_assoc a x y :=
    lpMul_assoc_aux a (CKSubmodule_le_LinftySubmodule hK p x.2)
      (CKSubmodule_le_LinftySubmodule hK p y.2)
      (((CKSubmodule_le_LinftySubmodule hK p x.2).mul
        (CKSubmodule_le_LinftySubmodule hK p y.2)).ae_eq
        (coeFn_lpMul x.1 (CKSubmodule_le_LinftySubmodule hK p y.2)).symm)
  star_rmul a x :=
    star_lpMul a (CKSubmodule_le_LinftySubmodule hK p x.2)
      ((CKSubmodule_le_LinftySubmodule hK p x.2).star.ae_eq (coeFn_starLp x.1).symm)
  eq_zero_of_rmul_eq_zero {a} ha := by
    have h1 := ha ⟨lpOne hK p, lpOne_mem_CKSubmodule hK p⟩
    change lpMul a (lpOne_mem_LinftySubmodule hK p) = 0 at h1
    rwa [lpMul_lpOne hK p a] at h1
  eq_zero_of_all_rmul_eq_zero {x} hx := by
    ext1
    have h1 := hx (lpOne hK p)
    change lpMul (lpOne hK p) (CKSubmodule_le_LinftySubmodule hK p x.2) = 0 at h1
    rwa [lpMul_comm (lpOne_mem_LinftySubmodule hK p) (CKSubmodule_le_LinftySubmodule hK p x.2),
      lpMul_lpOne hK p x.1] at h1
  unit := ⟨lpOne hK p, lpOne_mem_CKSubmodule hK p⟩
  rmul_unit a := lpMul_lpOne hK p a
  lmul_unit a := lpMul_lpOne hK p a

theorem qrmul_Linfty_eq {K : Set ℝ} (hK : IsCompact K) (p : ℝ)
    (a : Lp ℂ (ENNReal.ofReal p) (volume.restrict K)) (x : LinftySubmodule K p) :
    let _ := unitalQuasiStarAlgebra_Linfty hK p
    qrmul a x = lpMul a (mem_LinftySubmodule_iff.mp x.2) := by
  dsimp only
  let _ := unitalQuasiStarAlgebra_Linfty hK p
  rw [qrmul_def]; rfl

theorem qlmul_Linfty_eq {K : Set ℝ} (hK : IsCompact K) (p : ℝ)
    (x : LinftySubmodule K p) (a : Lp ℂ (ENNReal.ofReal p) (volume.restrict K)) :
    let _ := unitalQuasiStarAlgebra_Linfty hK p
    qlmul x a = lpMul a (mem_LinftySubmodule_iff.mp x.2) := by
  dsimp only
  let _ := unitalQuasiStarAlgebra_Linfty hK p
  rw [qlmul_def]; rfl

theorem qunit_Linfty_eq {K : Set ℝ} (hK : IsCompact K) (p : ℝ) :
    let _ := unitalQuasiStarAlgebra_Linfty hK p
    ((qunit (Lp ℂ (ENNReal.ofReal p) (volume.restrict K)) (LinftySubmodule K p) :
      LinftySubmodule K p) : Lp ℂ (ENNReal.ofReal p) (volume.restrict K)) = lpOne hK p := by
  dsimp only
  let _ := unitalQuasiStarAlgebra_Linfty hK p
  rw [qunit_def]; rfl

theorem qrmul_CK_eq {K : Set ℝ} (hK : IsCompact K) (p : ℝ)
    (a : Lp ℂ (ENNReal.ofReal p) (volume.restrict K)) (x : CKSubmodule K p) :
    let _ := unitalQuasiStarAlgebra_CK hK p
    qrmul a x = lpMul a (mem_LinftySubmodule_iff.mp (CKSubmodule_le_LinftySubmodule hK p x.2)) := by
  dsimp only
  let _ := unitalQuasiStarAlgebra_CK hK p
  rw [qrmul_def]; rfl

theorem qlmul_CK_eq {K : Set ℝ} (hK : IsCompact K) (p : ℝ)
    (x : CKSubmodule K p) (a : Lp ℂ (ENNReal.ofReal p) (volume.restrict K)) :
    let _ := unitalQuasiStarAlgebra_CK hK p
    qlmul x a = lpMul a (mem_LinftySubmodule_iff.mp (CKSubmodule_le_LinftySubmodule hK p x.2)) := by
  dsimp only
  let _ := unitalQuasiStarAlgebra_CK hK p
  rw [qlmul_def]; rfl

theorem qunit_CK_eq {K : Set ℝ} (hK : IsCompact K) (p : ℝ) :
    let _ := unitalQuasiStarAlgebra_CK hK p
    ((qunit (Lp ℂ (ENNReal.ofReal p) (volume.restrict K)) (CKSubmodule K p) :
      CKSubmodule K p) : Lp ℂ (ENNReal.ofReal p) (volume.restrict K)) = lpOne hK p := by
  dsimp only
  let _ := unitalQuasiStarAlgebra_CK hK p
  rw [qunit_def]; rfl

/-- Density of `C(K)` in `L^p(K, m)` for compact `K` and `p ≥ 1`. -/
theorem dense_CKSubmodule {K : Set ℝ} (hK : IsCompact K) {p : ℝ} (hp : 1 ≤ p) :
    let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_one_le hp⟩
    Dense (CKSubmodule K p : Set (Lp ℂ (ENNReal.ofReal p) (volume.restrict K))) := by
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_one_le hp⟩
  let _ : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict_compact hK
  let _ : (volume.restrict K).WeaklyRegular := weaklyRegular_restrict_compact hK
  have hdr := BoundedContinuousFunction.toLp_denseRange (α := ℝ) (E := ℂ) (𝕜 := ℂ)
    (p := ENNReal.ofReal p) (μ := volume.restrict K) ENNReal.ofReal_ne_top
  refine hdr.mono ?_
  rintro _ ⟨f, rfl⟩
  exact ⟨f, f.continuous.continuousOn,
    BoundedContinuousFunction.coeFn_toLp (ENNReal.ofReal p) (volume.restrict K) ℂ f⟩

/-- Density of `L^∞(K, m)` in `L^p(K, m)` for compact `K` and `p ≥ 1`. -/
theorem dense_LinftySubmodule {K : Set ℝ} (hK : IsCompact K) {p : ℝ} (hp : 1 ≤ p) :
    let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_one_le hp⟩
    Dense (LinftySubmodule K p : Set (Lp ℂ (ENNReal.ofReal p) (volume.restrict K))) := by
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_one_le hp⟩
  exact (dense_CKSubmodule hK hp).mono (CKSubmodule_le_LinftySubmodule hK p)

private lemma locallyConvexSpace_Lp_real {K : Set ℝ} {p : ℝ} (hp : 1 ≤ p) :
    let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_one_le hp⟩
    @LocallyConvexSpace ℝ (Lp ℂ (ENNReal.ofReal p) (volume.restrict K)) _ _ _
      (Module.complexToReal _) _ := by
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_one_le hp⟩
  let _ : Module ℝ (Lp ℂ (ENNReal.ofReal p) (volume.restrict K)) := Module.complexToReal _
  have _ : IsScalarTower ℝ ℂ (Lp ℂ (ENNReal.ofReal p) (volume.restrict K)) :=
    ⟨fun r z a ↦ by change ((r * z : ℂ)) • a = (r : ℂ) • (z • a); rw [mul_smul]⟩
  exact NormedSpace.toLocallyConvexSpace' (𝕜 := ℂ)

private lemma continuous_lpMul_left {K : Set ℝ} {p : ℝ} (hp : 1 ≤ p)
    {g : Lp ℂ (ENNReal.ofReal p) (volume.restrict K)}
    (hg : MemLp (g : ℝ → ℂ) ∞ (volume.restrict K)) :
    let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_one_le hp⟩
    Continuous (fun a : Lp ℂ (ENNReal.ofReal p) (volume.restrict K) ↦ lpMul a hg) := by
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_one_le hp⟩
  let L : Lp ℂ (ENNReal.ofReal p) (volume.restrict K) →ₗ[ℂ]
      Lp ℂ (ENNReal.ofReal p) (volume.restrict K) :=
    { toFun := fun a ↦ lpMul a hg
      map_add' := fun a b ↦ lpMul_add_left a b hg
      map_smul' := fun c a ↦ lpMul_smul_left c a hg }
  have hbd : ∀ a, ‖L a‖ ≤ (eLpNorm (g : ℝ → ℂ) ∞ (volume.restrict K)).toReal * ‖a‖ := fun a ↦ by
    rw [mul_comm]; exact norm_lpMul_le hp a hg
  exact (L.mkContinuous _ hbd).continuous

/-- Example 6.4 (`main.tex:956`): `(L^p(K, m), C(K))` is a Banach quasi \*-algebra. -/
theorem isBanachQuasiStarAlgebra_CK {K : Set ℝ} (hK : IsCompact K) {p : ℝ} (hp : 1 ≤ p) :
    let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_one_le hp⟩
    let _ := unitalQuasiStarAlgebra_CK hK p
    IsBanachQuasiStarAlgebra (Lp ℂ (ENNReal.ofReal p) (volume.restrict K)) (CKSubmodule K p) := by
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_one_le hp⟩
  let _ := unitalQuasiStarAlgebra_CK hK p
  refine ⟨⟨⟨inferInstance, inferInstance, locallyConvexSpace_Lp_real hp,
    continuous_starLp.comp continuous_subtype_val, ?_, ?_,
    dense_CKSubmodule hK hp⟩, norm_starLp⟩, inferInstance⟩
  · intro x
    have hfun : (fun a ↦ qrmul a x) = fun a ↦ lpMul a (CKSubmodule_le_LinftySubmodule hK p x.2) :=
      funext fun a ↦ qrmul_CK_eq hK p a x
    rw [hfun]
    exact continuous_lpMul_left hp (CKSubmodule_le_LinftySubmodule hK p x.2)
  · intro x
    have hfun : (fun a ↦ qlmul x a) = fun a ↦ lpMul a (CKSubmodule_le_LinftySubmodule hK p x.2) :=
      funext fun a ↦ qlmul_CK_eq hK p x a
    rw [hfun]
    exact continuous_lpMul_left hp (CKSubmodule_le_LinftySubmodule hK p x.2)

/-- `(L^p(K, m), L^∞(K, m))` is a Banach quasi \*-algebra (`main.tex:967`). -/
theorem isBanachQuasiStarAlgebra_Linfty {K : Set ℝ} (hK : IsCompact K) {p : ℝ} (hp : 1 ≤ p) :
    let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_one_le hp⟩
    let _ := unitalQuasiStarAlgebra_Linfty hK p
    IsBanachQuasiStarAlgebra (Lp ℂ (ENNReal.ofReal p) (volume.restrict K))
      (LinftySubmodule K p) := by
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_one_le hp⟩
  let _ := unitalQuasiStarAlgebra_Linfty hK p
  refine ⟨⟨⟨inferInstance, inferInstance, locallyConvexSpace_Lp_real hp,
    continuous_starLp.comp continuous_subtype_val, ?_, ?_,
    dense_LinftySubmodule hK hp⟩, norm_starLp⟩, inferInstance⟩
  · intro x
    have hfun : (fun a ↦ qrmul a x) = fun a ↦ lpMul a x.2 := funext fun a ↦ qrmul_Linfty_eq hK p a x
    rw [hfun]
    exact continuous_lpMul_left hp x.2
  · intro x
    have hfun : (fun a ↦ qlmul x a) = fun a ↦ lpMul a x.2 := funext fun a ↦ qlmul_Linfty_eq hK p x a
    rw [hfun]
    exact continuous_lpMul_left hp x.2

/-! ## Erratum Witness for Definition 2.1 `(lc2)` (`main.tex:237-238`) -/

private lemma norm_sq_eq_integral_norm_sq {μ : Measure ℝ} {f : ℝ → ℂ}
    (hf : MemLp f (ENNReal.ofReal (2 : ℝ)) μ) :
    let _ : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := ⟨one_le_ofReal_of_two_le le_rfl⟩
    ‖hf.toLp f‖ ^ 2 = ∫ t, ‖f t‖ ^ 2 ∂μ := by
  let _ : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := ⟨one_le_ofReal_of_two_le le_rfl⟩
  have h2 : ENNReal.ofReal (2 : ℝ) = (2 : ℝ≥0∞) := by norm_num
  rw [Lp.norm_def, eLpNorm_congr_ae hf.coeFn_toLp]
  have h2eq : eLpNorm f (ENNReal.ofReal (2 : ℝ)) μ = eLpNorm f 2 μ := by rw [h2]
  rw [h2eq, eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) hf.aestronglyMeasurable,
    eLpNorm'_eq_lintegral_eNorm]
  simp only [ENNReal.toReal_ofNat, one_div]
  rw [← ENNReal.toReal_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg]
  norm_num
  have h1' : (∫⁻ t, ‖f t‖ₑ ^ (2 : ℕ) ∂μ) = ∫⁻ t, ‖‖f t‖ ^ 2‖ₑ ∂μ := by
    refine lintegral_congr fun t ↦ ?_
    rw [Real.eNorm_eq_ofReal (sq_nonneg _), ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  have hmeas : AEStronglyMeasurable (fun t ↦ ‖f t‖ ^ 2) μ := hf.aestronglyMeasurable.norm.pow 2
  rw [h1', ← integral_norm_eq_lintegral_eNorm hmeas]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]

/-- Erratum witness for Definition 2.1 `(lc2)` (`main.tex:237-238`): the literal text asks for
`x ↦ a x` to be continuous from `A₀` (with the subspace topology of `A`) into `A` for every
`a ∈ A`, swapping the roles of `a ∈ A` and `x ∈ A₀` compared to `main.tex:850`. On the paper's
own Example 6.4 (`(L^2([0, 1], m), C([0, 1]))`), `a(t) = t^{-1/4}` belongs to `L^2([0, 1])`, yet
`x ↦ a x` is discontinuous from `C([0, 1])` (in the `L^2` norm) into `L^2([0, 1])`. -/
theorem erratum_def_2_1_lc2_counterexample :
    let _ : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := ⟨one_le_ofReal_of_two_le le_rfl⟩
    let _ := unitalQuasiStarAlgebra_CK (isCompact_Icc (a := (0 : ℝ)) (b := 1)) 2
    ∃ a : Lp ℂ (ENNReal.ofReal (2 : ℝ)) (volume.restrict (Set.Icc (0 : ℝ) 1)),
      ¬ Continuous (fun x : CKSubmodule (Set.Icc (0 : ℝ) 1) 2 ↦ qrmul a x) := by
  let _ : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := ⟨one_le_ofReal_of_two_le le_rfl⟩
  let hK : IsCompact (Set.Icc (0 : ℝ) 1) := isCompact_Icc
  let _ : IsFiniteMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    isFiniteMeasure_restrict_compact hK
  let _ := unitalQuasiStarAlgebra_CK hK 2
  let f : ℝ → ℂ := fun t ↦ if 0 < t then ((t ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) else 0
  have hf_meas : AEStronglyMeasurable f (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    (Measurable.ite (measurableSet_lt measurable_const measurable_id)
      (Complex.measurable_ofReal.comp (measurable_id.pow_const _))
      measurable_const).aestronglyMeasurable
  have hf_sq : IntegrableOn (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ))) (Set.Icc (0 : ℝ) 1) volume :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mp
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
  have hf_mem : MemLp f (ENNReal.ofReal (2 : ℝ)) (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
    rw [show ENNReal.ofReal (2 : ℝ) = (2 : ℝ≥0∞) by norm_num,
      memLp_two_iff_integrable_sq_norm hf_meas]
    refine hf_sq.congr_fun (g := fun t ↦ ‖f t‖ ^ 2) (fun t ht ↦ ?_) measurableSet_Icc
    by_cases ht0 : 0 < t
    · simp only [f, ht0, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg ht0.le _)]
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le]; norm_num
    · have hteq : t = 0 := le_antisymm (not_lt.mp ht0) ht.1
      subst hteq; simp [f]
  refine ⟨hf_mem.toLp f, fun hcont ↦ ?_⟩
  let a : Lp ℂ (ENNReal.ofReal (2 : ℝ)) (volume.restrict (Set.Icc (0 : ℝ) 1)) := hf_mem.toLp f
  obtain ⟨δ, hδ, hball⟩ := (Metric.continuousAt_iff.mp
    (hcont.continuousAt (x := (0 : CKSubmodule (Set.Icc (0 : ℝ) 1) 2)))) 1 zero_lt_one
  obtain ⟨n, hn⟩ := exists_nat_gt (max (4 / δ ^ 2) (128 / δ ^ 4))
  have hn_pos : (0 : ℝ) < n :=
    lt_trans (lt_of_lt_of_le (by positivity) (le_max_left _ _)) hn
  have hn1 : (1 : ℝ) ≤ n := by
    have : 0 < n := by exact_mod_cast hn_pos
    exact_mod_cast (Nat.succ_le_of_lt this)
  let c : ℝ := δ / 2 * Real.sqrt n
  have hc_pos : 0 < c := by positivity
  let g : ℝ → ℂ := fun t ↦ ((c * max 0 (1 - (n : ℝ) * t) : ℝ) : ℂ)
  have hg_cont : Continuous g :=
    Complex.continuous_ofReal.comp
      (continuous_const.mul (continuous_const.max (continuous_const.sub
        (continuous_const.mul continuous_id))))
  have hg_mem : MemLp g (ENNReal.ofReal (2 : ℝ)) (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hg_cont.continuousOn
    refine (memLp_const B).mono' hg_cont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact hB t ht
  let x : CKSubmodule (Set.Icc (0 : ℝ) 1) 2 :=
    ⟨hg_mem.toLp g, ⟨g, hg_cont.continuousOn, hg_mem.coeFn_toLp⟩⟩
  have hx_norm_sq : ‖(x : Lp ℂ (ENNReal.ofReal (2 : ℝ))
      (volume.restrict (Set.Icc (0 : ℝ) 1)))‖ ^ 2 ≤ c ^ 2 / n := by
    rw [show (x : Lp ℂ (ENNReal.ofReal (2 : ℝ)) (volume.restrict (Set.Icc (0 : ℝ) 1))) =
      hg_mem.toLp g from rfl, norm_sq_eq_integral_norm_sq hg_mem]
    have hle : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖g t‖ ^ 2 ≤ (Set.Icc (0 : ℝ) (1 / (n : ℝ))).indicator (fun _ ↦ c ^ 2) t := by
      intro t ht
      by_cases htn : t ≤ 1 / (n : ℝ)
      · rw [Set.indicator_of_mem (show t ∈ Set.Icc (0 : ℝ) (1 / (n : ℝ)) from ⟨ht.1, htn⟩)]
        simp only [g, Complex.norm_real, Real.norm_eq_abs]
        have h01 : 0 ≤ max 0 (1 - (n : ℝ) * t) ∧ max 0 (1 - (n : ℝ) * t) ≤ 1 :=
          ⟨le_max_left _ _, max_le zero_le_one (by nlinarith [ht.1])⟩
        rw [abs_of_nonneg (mul_nonneg hc_pos.le h01.1), mul_pow]
        exact mul_le_of_le_one_right (sq_nonneg c) (by nlinarith [h01.1, h01.2])
      · rw [Set.indicator_of_notMem (fun h : t ∈ Set.Icc (0 : ℝ) (1 / (n : ℝ)) ↦ htn h.2)]
        have hle0 : 1 - (n : ℝ) * t ≤ 0 := by
          rw [not_le, div_lt_iff₀ hn_pos] at htn; linarith
        simp [g, max_eq_left hle0]
    calc
      ∫ t in Set.Icc (0 : ℝ) 1, ‖g t‖ ^ 2
          ≤ ∫ t in Set.Icc (0 : ℝ) 1,
              (Set.Icc (0 : ℝ) (1 / (n : ℝ))).indicator (fun _ ↦ c ^ 2) t :=
            setIntegral_mono_on ((hg_cont.continuousOn.norm.pow 2).integrableOn_compact hK)
              ((integrableOn_const (hs := hK.measure_lt_top.ne)).indicator measurableSet_Icc)
              measurableSet_Icc hle
      _ ≤ ∫ t in Set.Icc (0 : ℝ) (1 / (n : ℝ)), c ^ 2 := by
            rw [setIntegral_indicator measurableSet_Icc]
            exact setIntegral_mono_set (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne))
              (Filter.Eventually.of_forall fun _ ↦ sq_nonneg c)
              (Filter.Eventually.of_forall Set.inter_subset_right)
      _ = c ^ 2 / n := by
            rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by positivity),
              sub_zero, one_div, mul_comm, div_eq_mul_inv]
  have hx_dist : dist x 0 < δ := by
    rw [Subtype.dist_eq, Submodule.coe_zero, dist_zero_right]
    have hsq : ‖(x : Lp ℂ (ENNReal.ofReal (2 : ℝ)) (volume.restrict (Set.Icc (0 : ℝ) 1)))‖ ^ 2 <
        δ ^ 2 := by
      calc
        ‖(x : Lp ℂ (ENNReal.ofReal (2 : ℝ)) (volume.restrict (Set.Icc (0 : ℝ) 1)))‖ ^ 2
            ≤ c ^ 2 / n := hx_norm_sq
        _ = δ ^ 2 / 4 := by
            dsimp [c]; rw [mul_pow, Real.sq_sqrt hn_pos.le]; field_simp [hn_pos.ne']; ring
        _ < δ ^ 2 := by nlinarith [sq_pos_of_pos hδ]
    nlinarith [norm_nonneg
      (x : Lp ℂ (ENNReal.ofReal (2 : ℝ)) (volume.restrict (Set.Icc (0 : ℝ) 1)))]
  have hlt1 : ‖qrmul a x‖ < 1 := by simpa [dist_eq_norm] using hball hx_dist
  have hge1 : 1 ≤ ‖qrmul a x‖ ^ 2 := by
    have hae : ((qrmul a x : Lp ℂ (ENNReal.ofReal (2 : ℝ))
        (volume.restrict (Set.Icc (0 : ℝ) 1))) : ℝ → ℂ) =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)]
        fun t ↦ f t * g t := by
      rw [qrmul_CK_eq hK 2 a x]
      filter_upwards [coeFn_lpMul a
        (mem_LinftySubmodule_iff.mp (CKSubmodule_le_LinftySubmodule hK 2 x.2)),
        hf_mem.coeFn_toLp, hg_mem.coeFn_toLp] with t h1 h2 h3
      rw [h1, h2, h3]
    have hax_mem : MemLp (fun t ↦ f t * g t) (ENNReal.ofReal (2 : ℝ))
        (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
      (Lp.memLp (qrmul a x)).ae_eq hae
    have hax_int : IntegrableOn (fun t ↦ ‖f t * g t‖ ^ 2) (Set.Icc (0 : ℝ) 1) volume := by
      have h2 : ENNReal.ofReal (2 : ℝ) = (2 : ℝ≥0∞) := by norm_num
      have hmem2 : MemLp (fun t ↦ f t * g t) 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) := h2 ▸ hax_mem
      exact (memLp_two_iff_integrable_sq_norm hmem2.aestronglyMeasurable).mp hmem2
    have hax_eq : qrmul a x = hax_mem.toLp (fun t ↦ f t * g t) :=
      Lp.ext (hae.trans hax_mem.coeFn_toLp.symm)
    rw [hax_eq, norm_sq_eq_integral_norm_sq hax_mem]
    have hsub : Set.Icc (0 : ℝ) (1 / (2 * (n : ℝ))) ⊆ Set.Icc (0 : ℝ) 1 := fun t ht ↦
      ⟨ht.1, ht.2.trans ((div_le_one (by positivity)).mpr (by linarith))⟩
    have hlow : ∀ t ∈ Set.Icc (0 : ℝ) (1 / (2 * (n : ℝ))),
        (c ^ 2 / 4) * t ^ (-(1 / 2 : ℝ)) ≤ ‖f t * g t‖ ^ 2 := by
      intro t ht
      by_cases ht0 : 0 < t
      · have hnt : (n : ℝ) * t ≤ 1 / 2 := by
          have := ht.2; rw [le_div_iff₀ (by positivity)] at this; linarith
        have hgt : c / 2 ≤ ‖g t‖ := by
          simp only [g, Complex.norm_real, Real.norm_eq_abs]
          rw [abs_of_nonneg (mul_nonneg hc_pos.le (le_max_left _ _))]
          linarith [mul_le_mul_of_nonneg_left
            (le_trans (show (1 / 2 : ℝ) ≤ 1 - (n : ℝ) * t by linarith) (le_max_right 0 _))
            hc_pos.le]
        have hft : ‖f t‖ ^ 2 = t ^ (-(1 / 2 : ℝ)) := by
          simp only [f, ht0, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (Real.rpow_nonneg ht0.le _)]
          rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le]; norm_num
        rw [norm_mul, mul_pow ‖f t‖ ‖g t‖ 2, hft, mul_comm (c ^ 2 / 4)]
        exact mul_le_mul_of_nonneg_left (by nlinarith) (Real.rpow_nonneg ht0.le _)
      · have hteq : t = 0 := le_antisymm (not_lt.mp ht0) ht.1
        subst hteq; simp [f]
    have hcalc : ∫ t in Set.Icc (0 : ℝ) (1 / (2 * (n : ℝ))),
        (c ^ 2 / 4) * t ^ (-(1 / 2 : ℝ)) = c ^ 2 / (2 * Real.sqrt (2 * n)) := by
      rw [integral_const_mul, setIntegral_congr_set Ioc_ae_eq_Icc.symm,
        ← intervalIntegral.integral_of_le (by positivity),
        integral_rpow (Or.inl (by norm_num)), Real.zero_rpow (by norm_num), sub_zero]
      rw [show (-(1 / 2 : ℝ) + 1) = (1 / 2 : ℝ) by norm_num, ← Real.sqrt_eq_rpow,
        one_div, Real.sqrt_inv]
      field_simp [Real.sqrt_ne_zero'.mpr (show (0 : ℝ) < 2 * n by positivity)]
      ring
    calc
      (1 : ℝ) ≤ c ^ 2 / (2 * Real.sqrt (2 * n)) := by
        have hsqrt_pos : 0 < Real.sqrt (2 * n) := Real.sqrt_pos.mpr (by positivity)
        rw [le_div_iff₀ (by positivity)]
        dsimp [c]
        have hn128 : 128 / δ ^ 4 < n := lt_of_le_of_lt (le_max_right _ _) hn
        have hδn : 128 < (n : ℝ) * δ ^ 4 := by rwa [div_lt_iff₀ (by positivity)] at hn128
        have hsq_le : (2 * Real.sqrt (2 * n)) ^ 2 ≤ ((δ / 2 * Real.sqrt n) ^ 2) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt hn_pos.le]
          have h1 : 8 < δ ^ 4 / 16 * n := by linarith
          nlinarith
        nlinarith [sq_nonneg ((δ / 2 * Real.sqrt n) ^ 2), hsqrt_pos]
      _ = ∫ t in Set.Icc (0 : ℝ) (1 / (2 * (n : ℝ))), (c ^ 2 / 4) * t ^ (-(1 / 2 : ℝ)) :=
        hcalc.symm
      _ ≤ ∫ t in Set.Icc (0 : ℝ) (1 / (2 * (n : ℝ))), ‖f t * g t‖ ^ 2 :=
        setIntegral_mono_on ((hf_sq.mono_set hsub).const_mul _)
          (hax_int.mono_set hsub) measurableSet_Icc hlow
      _ ≤ ∫ t in Set.Icc (0 : ℝ) 1, ‖f t * g t‖ ^ 2 :=
        setIntegral_mono_set hax_int (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
          (Filter.Eventually.of_forall hsub)
  nlinarith [norm_nonneg (qrmul a x)]

/-! ## Weighted Sesquilinear Forms and Full Characterization of `ℳ = 𝒫_{C(K)}(L^p(K, m))` -/

theorem memLp_ofReal_complex {μ : Measure ℝ} {w : ℝ → ℝ} {q : ℝ≥0∞}
    (hw : MemLp w q μ) : MemLp (fun x ↦ (w x : ℂ)) q μ := by
  rw [memLp_iff]
  have heq : eLpNorm (fun x ↦ (w x : ℂ)) q μ = eLpNorm w q μ :=
    eLpNorm_congr_norm_ae (Complex.continuous_ofReal.comp_aestronglyMeasurable
      hw.aestronglyMeasurable) hw.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ by simp)
  rw [heq]
  exact hw.eLpNorm_lt_top

/-- Hölder integrability and bound for `f * star g * w` on `L^p(K, m)` with `w ∈ L^s(K, m)`. -/
theorem integrable_mul_star_mul_weight {K : Set ℝ} {p : ℝ} (hp : 2 ≤ p)
    {w : ℝ → ℝ} (hw : MemLp w (lpConjExp p) (volume.restrict K))
    (f g : Lp ℂ (ENNReal.ofReal p) (volume.restrict K)) :
    Integrable (fun x ↦ f x * star (g x) * (w x : ℂ)) (volume.restrict K) := by
  let _ : ENNReal.HolderTriple (ENNReal.ofReal p) (ENNReal.ofReal p) (ENNReal.ofReal (p / 2)) :=
    holderTriple_p_p_half hp
  let _ : ENNReal.HolderTriple (ENNReal.ofReal (p / 2)) (lpConjExp p) 1 :=
    holderTriple_half_conj_one hp
  have hfg : MemLp (fun x ↦ f x * star (g x)) (ENNReal.ofReal (p / 2)) (volume.restrict K) :=
    (Lp.memLp f).mul (Lp.memLp g).star
  exact memLp_one_iff_integrable.mp (hfg.mul (memLp_ofReal_complex hw))

theorem norm_integral_mul_star_mul_weight_le {K : Set ℝ} {p : ℝ} (hp : 2 ≤ p)
    {w : ℝ → ℝ} (hw : MemLp w (lpConjExp p) (volume.restrict K))
    (f g : Lp ℂ (ENNReal.ofReal p) (volume.restrict K)) :
    let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_two_le hp⟩
    ‖∫ x, f x * star (g x) * (w x : ℂ) ∂(volume.restrict K)‖ ≤
      ‖f‖ * ‖g‖ * (eLpNorm w (lpConjExp p) (volume.restrict K)).toReal := by
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_two_le hp⟩
  let _ : ENNReal.HolderTriple (ENNReal.ofReal p) (ENNReal.ofReal p) (ENNReal.ofReal (p / 2)) :=
    holderTriple_p_p_half hp
  let _ : ENNReal.HolderTriple (ENNReal.ofReal (p / 2)) (lpConjExp p) 1 :=
    holderTriple_half_conj_one hp
  have hint := integrable_mul_star_mul_weight hp hw f g
  have hfg : MemLp (fun x ↦ f x * star (g x)) (ENNReal.ofReal (p / 2)) (volume.restrict K) :=
    (Lp.memLp f).mul (Lp.memLp g).star
  have h1 : eLpNorm (fun x ↦ f x * star (g x)) (ENNReal.ofReal (p / 2)) (volume.restrict K) ≤
      eLpNorm (f : ℝ → ℂ) (ENNReal.ofReal p) (volume.restrict K) *
        eLpNorm (g : ℝ → ℂ) (ENNReal.ofReal p) (volume.restrict K) := by
    have hle := eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (p := ENNReal.ofReal p)
      (q := ENNReal.ofReal p) (r := ENNReal.ofReal (p / 2))
      (fun a b : ℂ ↦ a * star b) 1
      (continuous_mul.comp (continuous_fst.prodMk (continuous_star.comp continuous_snd)))
      (Lp.aestronglyMeasurable f) (Lp.aestronglyMeasurable g)
      (Filter.Eventually.of_forall fun x ↦ by simp)
    simpa using hle
  have h2 : eLpNorm (fun x ↦ f x * star (g x) * (w x : ℂ)) 1 (volume.restrict K) ≤
      eLpNorm (fun x ↦ f x * star (g x)) (ENNReal.ofReal (p / 2)) (volume.restrict K) *
        eLpNorm w (lpConjExp p) (volume.restrict K) := by
    have hle := eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (p := ENNReal.ofReal (p / 2))
      (q := lpConjExp p) (r := 1)
      (fun (a : ℂ) (b : ℝ) ↦ a * (b : ℂ)) 1
      (continuous_mul.comp (continuous_fst.prodMk (Complex.continuous_ofReal.comp continuous_snd)))
      hfg.aestronglyMeasurable hw.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ by simp)
    simpa using hle
  have h3 : eLpNorm (fun x ↦ f x * star (g x) * (w x : ℂ)) 1 (volume.restrict K) ≤
      eLpNorm (f : ℝ → ℂ) (ENNReal.ofReal p) (volume.restrict K) *
        eLpNorm (g : ℝ → ℂ) (ENNReal.ofReal p) (volume.restrict K) *
        eLpNorm w (lpConjExp p) (volume.restrict K) :=
    h2.trans (mul_le_mul_of_nonneg_right h1 bot_le)
  calc
    ‖∫ x, f x * star (g x) * (w x : ℂ) ∂(volume.restrict K)‖
        ≤ ∫ x, ‖f x * star (g x) * (w x : ℂ)‖ ∂(volume.restrict K) :=
          norm_integral_le_integral_norm _
    _ = (eLpNorm (fun x ↦ f x * star (g x) * (w x : ℂ)) 1 (volume.restrict K)).toReal := by
          rw [eLpNorm_one_eq_lintegral_eNorm hint.aestronglyMeasurable,
            integral_norm_eq_lintegral_eNorm hint.aestronglyMeasurable]
    _ ≤ (eLpNorm (f : ℝ → ℂ) (ENNReal.ofReal p) (volume.restrict K) *
          eLpNorm (g : ℝ → ℂ) (ENNReal.ofReal p) (volume.restrict K) *
          eLpNorm w (lpConjExp p) (volume.restrict K)).toReal :=
          ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.mul_ne_top (Lp.eLpNorm_ne_top f)
            (Lp.eLpNorm_ne_top g)) hw.eLpNorm_ne_top) h3
    _ = ‖f‖ * ‖g‖ * (eLpNorm w (lpConjExp p) (volume.restrict K)).toReal := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_mul, Lp.norm_def, Lp.norm_def]

/-- The sesquilinear form `φ_w(f, g) = ∫_K f(x) conj(g(x)) w(x) dx` on `L^p(K, m)`
associated to a weight `w ∈ L^s(K, m)` (`main.tex:957`). -/
noncomputable def weightedForm {K : Set ℝ} {p : ℝ} (hp : 2 ≤ p)
    {w : ℝ → ℝ} (hw : MemLp w (lpConjExp p) (volume.restrict K)) :
    SesquilinearForm (Lp ℂ (ENNReal.ofReal p) (volume.restrict K)) where
  toFun f :=
    { toFun := fun g ↦ ∫ x, f x * star (g x) * (w x : ℂ) ∂(volume.restrict K)
      map_add' := fun g₁ g₂ ↦ by
        have hcongr : (fun x ↦ f x * star ((g₁ + g₂ : Lp ℂ (ENNReal.ofReal p)
            (volume.restrict K)) x) * (w x : ℂ)) =ᵐ[volume.restrict K]
            fun x ↦ f x * star (g₁ x) * (w x : ℂ) + f x * star (g₂ x) * (w x : ℂ) := by
          filter_upwards [Lp.coeFn_add g₁ g₂] with x hx
          rw [hx, Pi.add_apply, star_add]; ring
        rw [integral_congr_ae hcongr,
          integral_add (integrable_mul_star_mul_weight hp hw f g₁)
            (integrable_mul_star_mul_weight hp hw f g₂)]
      map_smul' := fun c g ↦ by
        have hcongr : (fun x ↦ f x * star ((c • g : Lp ℂ (ENNReal.ofReal p)
            (volume.restrict K)) x) * (w x : ℂ)) =ᵐ[volume.restrict K]
            fun x ↦ star c * (f x * star (g x) * (w x : ℂ)) := by
          filter_upwards [Lp.coeFn_smul c g] with x hx
          rw [hx, Pi.smul_apply, smul_eq_mul, star_mul']; ring
        rw [integral_congr_ae hcongr, integral_const_mul]; rfl }
  map_add' f₁ f₂ := by
    ext g
    change (∫ x, (f₁ + f₂ : Lp ℂ (ENNReal.ofReal p) (volume.restrict K)) x *
        star (g x) * (w x : ℂ) ∂(volume.restrict K)) =
      (∫ x, f₁ x * star (g x) * (w x : ℂ) ∂(volume.restrict K)) +
      (∫ x, f₂ x * star (g x) * (w x : ℂ) ∂(volume.restrict K))
    have hcongr : (fun x ↦ (f₁ + f₂ : Lp ℂ (ENNReal.ofReal p) (volume.restrict K)) x *
        star (g x) * (w x : ℂ)) =ᵐ[volume.restrict K]
        fun x ↦ f₁ x * star (g x) * (w x : ℂ) + f₂ x * star (g x) * (w x : ℂ) := by
      filter_upwards [Lp.coeFn_add f₁ f₂] with x hx
      rw [hx, Pi.add_apply]; ring
    rw [integral_congr_ae hcongr,
      integral_add (integrable_mul_star_mul_weight hp hw f₁ g)
        (integrable_mul_star_mul_weight hp hw f₂ g)]
  map_smul' c f := by
    ext g
    change (∫ x, (c • f : Lp ℂ (ENNReal.ofReal p) (volume.restrict K)) x *
        star (g x) * (w x : ℂ) ∂(volume.restrict K)) =
      c * (∫ x, f x * star (g x) * (w x : ℂ) ∂(volume.restrict K))
    have hcongr : (fun x ↦ (c • f : Lp ℂ (ENNReal.ofReal p) (volume.restrict K)) x *
        star (g x) * (w x : ℂ)) =ᵐ[volume.restrict K]
        fun x ↦ c * (f x * star (g x) * (w x : ℂ)) := by
      filter_upwards [Lp.coeFn_smul c f] with x hx
      rw [hx, Pi.smul_apply, smul_eq_mul]; ring
    rw [integral_congr_ae hcongr, integral_const_mul]

@[simp]
theorem weightedForm_apply {K : Set ℝ} {p : ℝ} (hp : 2 ≤ p)
    {w : ℝ → ℝ} (hw : MemLp w (lpConjExp p) (volume.restrict K))
    (f g : Lp ℂ (ENNReal.ofReal p) (volume.restrict K)) :
    weightedForm hp hw f g = ∫ x, f x * star (g x) * (w x : ℂ) ∂(volume.restrict K) := by rfl

theorem weightedForm_self_re {K : Set ℝ} {p : ℝ} (hp : 2 ≤ p)
    {w : ℝ → ℝ} (hw : MemLp w (lpConjExp p) (volume.restrict K))
    (f : Lp ℂ (ENNReal.ofReal p) (volume.restrict K)) :
    (weightedForm hp hw f f).re = ∫ x, ‖f x‖ ^ 2 * w x ∂(volume.restrict K) := by
  rw [weightedForm_apply]
  have hpoint : ∀ x : ℝ, f x * star (f x) * (w x : ℂ) = ((‖f x‖ ^ 2 * w x : ℝ) : ℂ) := fun x ↦ by
    rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_mul, Complex.ofReal_pow]
  have heq : (∫ x, f x * star (f x) * (w x : ℂ) ∂(volume.restrict K)) =
      ((∫ x, ‖f x‖ ^ 2 * w x ∂(volume.restrict K) : ℝ) : ℂ) := by
    simp_rw [hpoint]
    exact integral_ofReal
  rw [heq, Complex.ofReal_re]

theorem weightedForm_mem_PA_Linfty {K : Set ℝ} (hK : IsCompact K) {p : ℝ} (hp : 2 ≤ p)
    {w : ℝ → ℝ} (hw_nn : 0 ≤ᵐ[volume.restrict K] w)
    (hw : MemLp w (lpConjExp p) (volume.restrict K)) :
    let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_two_le hp⟩
    let _ := unitalQuasiStarAlgebra_Linfty hK p
    weightedForm hp hw ∈ PA (A₀ := LinftySubmodule K p) := by
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_two_le hp⟩
  let _ := unitalQuasiStarAlgebra_Linfty hK p
  refine ⟨⟨fun f ↦ ?_, fun f x y ↦ ?_⟩, ?_⟩
  · rw [weightedForm_apply]
    have hpoint : ∀ t : ℝ, f t * star (f t) * (w t : ℂ) = ((‖f t‖ ^ 2 * w t : ℝ) : ℂ) := fun t ↦ by
      rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_mul, Complex.ofReal_pow]
    have heq : (∫ t, f t * star (f t) * (w t : ℂ) ∂(volume.restrict K)) =
        ((∫ t, ‖f t‖ ^ 2 * w t ∂(volume.restrict K) : ℝ) : ℂ) := by
      simp_rw [hpoint]
      exact integral_ofReal
    rw [heq, Complex.nonneg_iff]
    refine ⟨?_, by simp⟩
    simp only [Complex.ofReal_re]
    refine integral_nonneg_of_ae ?_
    filter_upwards [hw_nn] with t ht
    exact mul_nonneg (sq_nonneg _) ht
  · simp only [weightedForm_apply, qrmul_Linfty_eq]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_lpMul f (mem_LinftySubmodule_iff.mp x.2),
      coeFn_lpMul (star f) (mem_LinftySubmodule_iff.mp y.2), coeFn_starLp f] with t h1 h2 h3
    rw [h1, h2, star_mul', h3, star_star]
    ring
  · let c : ℝ≥0 := ⟨Real.sqrt (eLpNorm w (lpConjExp p) (volume.restrict K)).toReal,
      Real.sqrt_nonneg _⟩
    let psem : Seminorm ℂ (Lp ℂ (ENNReal.ofReal p) (volume.restrict K)) :=
      c • normSeminorm ℂ (Lp ℂ (ENNReal.ofReal p) (volume.restrict K))
    refine ⟨psem, ?_, fun f g ↦ ?_⟩
    · have hfn : (psem : Lp ℂ (ENNReal.ofReal p) (volume.restrict K) → ℝ) =
          fun f ↦ (c : ℝ) * ‖f‖ := rfl
      rw [hfn]
      exact continuous_const.mul continuous_norm
    · have hbd := norm_integral_mul_star_mul_weight_le hp hw f g
      change ‖∫ x, f x * star (g x) * (w x : ℂ) ∂(volume.restrict K)‖ ≤
        ((c : ℝ) * ‖f‖) * ((c : ℝ) * ‖g‖)
      have hc : (c : ℝ) * (c : ℝ) = (eLpNorm w (lpConjExp p) (volume.restrict K)).toReal :=
        Real.mul_self_sqrt ENNReal.toReal_nonneg
      calc
        ‖∫ x, f x * star (g x) * (w x : ℂ) ∂(volume.restrict K)‖
            ≤ ‖f‖ * ‖g‖ * (eLpNorm w (lpConjExp p) (volume.restrict K)).toReal := hbd
        _ = ((c : ℝ) * ‖f‖) * ((c : ℝ) * ‖g‖) := by rw [← hc]; ring

theorem weightedForm_mem_PA_CK {K : Set ℝ} (hK : IsCompact K) {p : ℝ} (hp : 2 ≤ p)
    {w : ℝ → ℝ} (hw_nn : 0 ≤ᵐ[volume.restrict K] w)
    (hw : MemLp w (lpConjExp p) (volume.restrict K)) :
    let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_two_le hp⟩
    let _ := unitalQuasiStarAlgebra_CK hK p
    weightedForm hp hw ∈ PA (A₀ := CKSubmodule K p) := by
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_two_le hp⟩
  have hL := weightedForm_mem_PA_Linfty hK hp hw_nn hw
  let _ := unitalQuasiStarAlgebra_CK hK p
  refine ⟨⟨hL.1.1, fun f x y ↦ ?_⟩, hL.2⟩
  have h1 := hL.1.2 f ⟨x.1, CKSubmodule_le_LinftySubmodule hK p x.2⟩
    ⟨y.1, CKSubmodule_le_LinftySubmodule hK p y.2⟩
  simpa only [qrmul_CK_eq, qrmul_Linfty_eq] using h1

/-- A jointly continuous sesquilinear form on `Lp ℂ (ENNReal.ofReal p) (volume.restrict K)` is
bounded with respect to the `L^p` norm and separately continuous in each argument. -/
theorem continuous_form_of_mem_PA {K : Set ℝ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    {φ : SesquilinearForm (Lp ℂ (ENNReal.ofReal p) (volume.restrict K))}
    (hcont : ∃ q : Seminorm ℂ (Lp ℂ (ENNReal.ofReal p) (volume.restrict K)),
      Continuous q ∧ ∀ a b, ‖φ a b‖ ≤ q a * q b) :
    (∃ M : ℝ, 0 ≤ M ∧ ∀ a b, ‖φ a b‖ ≤ M * ‖a‖ * ‖b‖) ∧
    (∀ b, Continuous (fun a ↦ φ a b)) ∧ (∀ a, Continuous (fun b ↦ φ a b)) := by
  rcases hcont with ⟨q, hq_cont, hq_bd⟩
  obtain ⟨δ, hδ, hball⟩ :=
    (Metric.continuousAt_iff.mp (hq_cont.continuousAt (x := 0))) 1 zero_lt_one
  have hq_le : ∀ a, q a ≤ (2 / δ) * ‖a‖ := fun a ↦ by
    by_cases ha : a = 0
    · subst ha; simp [map_zero]
    · have hpos : 0 < ‖a‖ := norm_pos_iff.mpr ha
      let c : ℂ := ((δ / (2 * ‖a‖) : ℝ) : ℂ)
      have hc_pos : 0 < δ / (2 * ‖a‖) := by positivity
      have hdist : dist (c • a) 0 < δ := by
        rw [dist_zero_right, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc_pos]
        have hval : δ / (2 * ‖a‖) * ‖a‖ = δ / 2 := by field_simp [hpos.ne']
        linarith
      have h1 : q (c • a) < 1 := by
        have hb := hball hdist
        rw [map_zero, Real.dist_eq, sub_zero, abs_of_nonneg (apply_nonneg q _)] at hb
        exact hb
      rw [map_smul_eq_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc_pos] at h1
      have h2 := mul_le_mul_of_nonneg_left h1.le (show 0 ≤ 2 * ‖a‖ / δ by positivity)
      have hcancel : (2 * ‖a‖ / δ) * (δ / (2 * ‖a‖)) = 1 := by
        field_simp [hδ.ne', hpos.ne']
      rw [← mul_assoc, hcancel, one_mul, mul_one] at h2
      linarith [show 2 * ‖a‖ / δ = 2 / δ * ‖a‖ by ring]
  have hM : ∃ M : ℝ, 0 ≤ M ∧ ∀ a b, ‖φ a b‖ ≤ M * ‖a‖ * ‖b‖ := by
    refine ⟨(2 / δ) ^ 2, sq_nonneg _, fun a b ↦ ?_⟩
    calc
      ‖φ a b‖ ≤ q a * q b := hq_bd a b
      _ ≤ ((2 / δ) * ‖a‖) * ((2 / δ) * ‖b‖) :=
        mul_le_mul (hq_le a) (hq_le b) (apply_nonneg q b) (by positivity)
      _ = (2 / δ) ^ 2 * ‖a‖ * ‖b‖ := by ring
  rcases hM with ⟨M, hM0, hMbd⟩
  refine ⟨⟨M, hM0, hMbd⟩, fun b ↦ ?_, fun a ↦ ?_⟩
  · rw [Metric.continuous_iff]
    intro a₀ ε hε
    refine ⟨ε / (M * ‖b‖ + 1), by positivity, fun a ha ↦ ?_⟩
    rw [dist_eq_norm, ← LinearMap.sub_apply, ← map_sub]
    calc
      ‖φ (a - a₀) b‖ ≤ M * ‖a - a₀‖ * ‖b‖ := hMbd (a - a₀) b
      _ = (M * ‖b‖) * dist a a₀ := by rw [dist_eq_norm]; ring
      _ ≤ (M * ‖b‖ + 1) * dist a a₀ := by nlinarith [dist_nonneg (x := a) (y := a₀)]
      _ < (M * ‖b‖ + 1) * (ε / (M * ‖b‖ + 1)) :=
        mul_lt_mul_of_pos_left ha (by positivity)
      _ = ε := by field_simp [show M * ‖b‖ + 1 ≠ 0 by positivity]
  · rw [Metric.continuous_iff]
    intro b₀ ε hε
    refine ⟨ε / (M * ‖a‖ + 1), by positivity, fun b hb ↦ ?_⟩
    rw [dist_eq_norm, ← map_sub]
    calc
      ‖φ a (b - b₀)‖ ≤ M * ‖a‖ * ‖b - b₀‖ := hMbd a (b - b₀)
      _ = (M * ‖a‖) * dist b b₀ := by rw [dist_eq_norm]
      _ ≤ (M * ‖a‖ + 1) * dist b b₀ := by nlinarith [dist_nonneg (x := b) (y := b₀)]
      _ < (M * ‖a‖ + 1) * (ε / (M * ‖a‖ + 1)) :=
        mul_lt_mul_of_pos_left hb (by positivity)
      _ = ε := by field_simp [show M * ‖a‖ + 1 ≠ 0 by positivity]

/-- Example 6.4 (`main.tex:956-957`): jointly continuous ips-forms on `(L^p(K, m), C(K))` and on
`(L^p(K, m), L^∞(K, m))` coincide. -/
theorem PA_CK_eq_PA_Linfty {K : Set ℝ} (hK : IsCompact K) {p : ℝ} (hp : 2 ≤ p) :
    let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_two_le hp⟩
    @PA (Lp ℂ (ENNReal.ofReal p) (volume.restrict K)) _ _ _ _ (CKSubmodule K p)
        (unitalQuasiStarAlgebra_CK hK p).toQuasiStarAlgebra _ =
      @PA (Lp ℂ (ENNReal.ofReal p) (volume.restrict K)) _ _ _ _ (LinftySubmodule K p)
        (unitalQuasiStarAlgebra_Linfty hK p).toQuasiStarAlgebra _ := by
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨one_le_ofReal_of_two_le hp⟩
  ext φ
  constructor
  · rintro ⟨⟨hpos, hinv⟩, hcont⟩
    obtain ⟨_, hcontL, hcontR⟩ := continuous_form_of_mem_PA hcont
    have hdense := dense_CKSubmodule hK (by linarith : (1 : ℝ) ≤ p)
    have hstep1 : ∀ (f y : CKSubmodule K p) (x : LinftySubmodule K p),
        φ (lpMul f.1 (mem_LinftySubmodule_iff.mp x.2)) y.1 =
          φ x.1 (lpMul (star f.1) (mem_LinftySubmodule_iff.mp
            (CKSubmodule_le_LinftySubmodule hK p y.2))) := by
      intro f y x
      have hf_inf := mem_LinftySubmodule_iff.mp (CKSubmodule_le_LinftySubmodule hK p f.2)
      have hy_inf := mem_LinftySubmodule_iff.mp (CKSubmodule_le_LinftySubmodule hK p y.2)
      rw [lpMul_comm hf_inf (mem_LinftySubmodule_iff.mp x.2)]
      have heq : (fun a ↦ φ (lpMul a hf_inf) y.1) = fun a ↦ φ a (lpMul (star f.1) hy_inf) := by
        refine Continuous.ext_on hdense
          ((hcontL y.1).comp (continuous_lpMul_left (by linarith : (1 : ℝ) ≤ p) hf_inf))
          (hcontL _) (fun a ha ↦ ?_)
        have h := hinv f.1 ⟨a, ha⟩ y
        rw [qrmul_CK_eq, qrmul_CK_eq] at h
        rw [lpMul_comm (mem_LinftySubmodule_iff.mp (CKSubmodule_le_LinftySubmodule hK p ha)) hf_inf]
        exact h
      exact congrFun heq x.1
    have hstep2 : ∀ (f : CKSubmodule K p) (x y : LinftySubmodule K p),
        φ (lpMul f.1 (mem_LinftySubmodule_iff.mp x.2)) y.1 =
          φ x.1 (lpMul (star f.1) (mem_LinftySubmodule_iff.mp y.2)) := by
      intro f x y
      have hsf_inf : MemLp ((star f.1 : Lp ℂ (ENNReal.ofReal p) (volume.restrict K)) : ℝ → ℂ) ∞
          (volume.restrict K) :=
        (mem_LinftySubmodule_iff.mp (CKSubmodule_le_LinftySubmodule hK p f.2)).star.ae_eq
          (coeFn_starLp f.1).symm
      rw [lpMul_comm hsf_inf (mem_LinftySubmodule_iff.mp y.2)]
      have heq : (fun b ↦ φ (lpMul f.1 (mem_LinftySubmodule_iff.mp x.2)) b) =
          fun b ↦ φ x.1 (lpMul b hsf_inf) := by
        refine Continuous.ext_on hdense (hcontR _)
          ((hcontR x.1).comp (continuous_lpMul_left (by linarith : (1 : ℝ) ≤ p) hsf_inf))
          (fun b hb ↦ ?_)
        rw [lpMul_comm
          (mem_LinftySubmodule_iff.mp (CKSubmodule_le_LinftySubmodule hK p hb)) hsf_inf]
        exact hstep1 f ⟨b, hb⟩ x
      exact congrFun heq y.1
    refine ⟨⟨hpos, fun f x y ↦ ?_⟩, hcont⟩
    rw [qrmul_Linfty_eq, qrmul_Linfty_eq]
    have heq : (fun a ↦ φ (lpMul a (mem_LinftySubmodule_iff.mp x.2)) y.1) =
        fun a ↦ φ x.1 (lpMul (star a) (mem_LinftySubmodule_iff.mp y.2)) := by
      refine Continuous.ext_on hdense
        ((hcontL y.1).comp
          (continuous_lpMul_left (by linarith : (1 : ℝ) ≤ p) (mem_LinftySubmodule_iff.mp x.2)))
        ((hcontR x.1).comp
          ((continuous_lpMul_left (by linarith : (1 : ℝ) ≤ p)
            (mem_LinftySubmodule_iff.mp y.2)).comp continuous_starLp))
        (fun a ha ↦ hstep2 ⟨a, ha⟩ x y)
    exact congrFun heq f
  · rintro ⟨⟨hpos, hinv⟩, hcont⟩
    refine ⟨⟨hpos, fun f x y ↦ ?_⟩, hcont⟩
    have h1 := hinv f ⟨x.1, CKSubmodule_le_LinftySubmodule hK p x.2⟩
      ⟨y.1, CKSubmodule_le_LinftySubmodule hK p y.2⟩
    simpa only [qrmul_CK_eq, qrmul_Linfty_eq] using h1

/-- Sharp `L^s` duality norm bound: if `∫⁻ u * w ≤ M * ‖u‖_{p/2}` for all bounded measurable
`u : ℝ → ℝ≥0∞`, then `eLpNorm w (lpConjExp p) (volume.restrict K) ≤ ENNReal.ofReal M`. -/
theorem eLpNorm_le_of_lintegral_mul_le {K : Set ℝ} (hK : IsCompact K) {p : ℝ} (hp : 2 ≤ p)
    {w : ℝ → ℝ≥0∞} (hw : Measurable w) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ u : ℝ → ℝ≥0∞, Measurable u → (∃ R : ℝ≥0, ∀ x, u x ≤ R) →
      ∫⁻ x, u x * w x ∂(volume.restrict K) ≤
        ENNReal.ofReal M * eLpNorm u (ENNReal.ofReal (p / 2)) (volume.restrict K)) :
    eLpNorm w (lpConjExp p) (volume.restrict K) ≤ ENNReal.ofReal M := by
  let _ : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict_compact hK
  by_cases h2 : p = 2
  · subst h2
    rw [lpConjExp_two, eLpNorm_exponent_top hw.aestronglyMeasurable]
    refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
    have hnull : ∀ n : ℕ,
        (volume.restrict K) {x | ENNReal.ofReal (M + 1 / ((n : ℝ) + 1)) < w x} = 0 := by
      intro n
      let E := {x | ENNReal.ofReal (M + 1 / ((n : ℝ) + 1)) < w x}
      have hE : MeasurableSet E := measurableSet_lt measurable_const hw
      let uE : ℝ → ℝ≥0∞ := E.indicator (fun _ ↦ (1 : ℝ≥0∞))
      have hu := hbound uE (measurable_const.indicator hE)
        ⟨1, fun x ↦ by dsimp [uE]; by_cases hx : x ∈ E <;> simp [hx]⟩
      have h1 : ENNReal.ofReal (M + 1 / ((n : ℝ) + 1)) * (volume.restrict K) E ≤
          ∫⁻ x, uE x * w x ∂(volume.restrict K) := by
        calc
          ENNReal.ofReal (M + 1 / ((n : ℝ) + 1)) * (volume.restrict K) E
              = ∫⁻ _ in E, ENNReal.ofReal (M + 1 / ((n : ℝ) + 1)) ∂(volume.restrict K) := by
                rw [setLIntegral_const]
          _ ≤ ∫⁻ x in E, w x ∂(volume.restrict K) :=
                setLIntegral_mono' hE fun x hx ↦ le_of_lt hx
          _ = ∫⁻ x, uE x * w x ∂(volume.restrict K) := by
                rw [← lintegral_indicator hE]
                refine lintegral_congr fun x ↦ ?_
                dsimp [uE]; by_cases hx : x ∈ E <;> simp [hx]
      have h2' : eLpNorm uE (ENNReal.ofReal ((2 : ℝ) / 2)) (volume.restrict K) =
          (volume.restrict K) E := by
        rw [show ENNReal.ofReal ((2 : ℝ) / 2) = 1 by norm_num,
          eLpNorm_one_eq_lintegral_eNorm (measurable_const.indicator hE).aestronglyMeasurable]
        change ∫⁻ x, uE x ∂(volume.restrict K) = (volume.restrict K) E
        dsimp only [uE]
        rw [lintegral_indicator hE, setLIntegral_const, one_mul]
      rw [h2'] at hu
      have hle := h1.trans hu
      by_contra hne
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have hlt : ENNReal.ofReal M < ENNReal.ofReal (M + 1 / ((n : ℝ) + 1)) :=
        (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
      have hstrict : ENNReal.ofReal M * (volume.restrict K) E <
          ENNReal.ofReal (M + 1 / ((n : ℝ) + 1)) * (volume.restrict K) E :=
        ENNReal.mul_lt_mul_left hne (measure_ne_top _ _) hlt
      exact not_lt_of_ge hle hstrict
    have hall : ∀ᵐ x ∂(volume.restrict K), ∀ n : ℕ,
        w x ≤ ENNReal.ofReal (M + 1 / ((n : ℝ) + 1)) := by
      rw [ae_all_iff]
      intro n
      have := hnull n
      rw [ae_iff]
      simpa only [not_le] using this
    filter_upwards [hall] with x hx
    change w x ≤ ENNReal.ofReal M
    by_contra hgt
    rw [not_le] at hgt
    obtain ⟨r, hr1, hr2⟩ := exists_between hgt
    have hr_ne_top : r ≠ ∞ := ne_top_of_lt hr2
    have hr_gt : M < r.toReal := by
      have := ENNReal.toReal_strict_mono hr_ne_top hr1
      rwa [ENNReal.toReal_ofReal hM] at this
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hr_gt)
    have hstep : ENNReal.ofReal (M + 1 / ((n : ℝ) + 1)) < r := by
      rw [← ENNReal.ofReal_toReal hr_ne_top]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
    exact not_lt_of_ge (hx n) (hstep.trans hr2)
  · have hlt : 2 < p := lt_of_le_of_ne hp (Ne.symm h2)
    let s : ℝ := p / (p - 2)
    have hs1 : 1 < s := by
      dsimp [s]; rw [one_lt_div (by linarith)]; linarith
    have hs_pos : 0 < s := by linarith
    have hs_sub : 0 < s - 1 := by linarith
    have hp2_pos : 0 < p / 2 := by linarith
    have hmul_exp : (s - 1) * (p / 2) = s := by
      dsimp [s]; field_simp [show p - 2 ≠ 0 by linarith]; ring
    have hinv_add : 1 / s + 2 / p = 1 := by
      dsimp [s]; field_simp [show p ≠ 0 by linarith]; ring
    have htrunc : ∀ n : ℕ, ∫⁻ x, (min (w x) n) ^ s ∂(volume.restrict K) ≤
        (ENNReal.ofReal M) ^ s := by
      intro n
      let wn : ℝ → ℝ≥0∞ := fun x ↦ min (w x) n
      let un : ℝ → ℝ≥0∞ := fun x ↦ (wn x) ^ (s - 1)
      have hwn_meas : Measurable wn := hw.min measurable_const
      have hun_meas : Measurable un := hwn_meas.pow_const (s - 1)
      have hun_bd : ∃ R : ℝ≥0, ∀ x, un x ≤ R := by
        refine ⟨(n : ℝ≥0) ^ (s - 1), fun x ↦ ?_⟩
        dsimp [un, wn]
        rw [ENNReal.coe_rpow_of_nonneg _ hs_sub.le, ENNReal.coe_natCast]
        exact ENNReal.rpow_le_rpow (min_le_right _ _) hs_sub.le
      have hIn_lt_top : ∫⁻ x, (wn x) ^ s ∂(volume.restrict K) < ∞ := by
        have hle : ∀ x, (wn x) ^ s ≤ (n : ℝ≥0∞) ^ s := fun x ↦
          ENNReal.rpow_le_rpow (min_le_right _ _) hs_pos.le
        calc
          ∫⁻ x, (wn x) ^ s ∂(volume.restrict K)
              ≤ ∫⁻ _ : ℝ, (n : ℝ≥0∞) ^ s ∂(volume.restrict K) := lintegral_mono hle
          _ = (n : ℝ≥0∞) ^ s * (volume.restrict K) Set.univ := lintegral_const _
          _ < ∞ := ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hs_pos.le
              (ENNReal.natCast_ne_top n)) (measure_lt_top _ _)
      have hprod : ∀ x, (wn x) ^ s = un x * wn x := fun x ↦ by
        dsimp [un]
        calc
          (wn x) ^ s = (wn x) ^ ((s - 1) + 1) := by congr 1; ring
          _ = (wn x) ^ (s - 1) * (wn x) ^ (1 : ℝ) :=
            ENNReal.rpow_add_of_nonneg _ _ hs_sub.le zero_le_one
          _ = (wn x) ^ (s - 1) * wn x := by rw [ENNReal.rpow_one]
      have heLp_un : eLpNorm un (ENNReal.ofReal (p / 2)) (volume.restrict K) =
          (∫⁻ x, (wn x) ^ s ∂(volume.restrict K)) ^ (2 / p) := by
        rw [eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr hp2_pos).ne' ENNReal.ofReal_ne_top
          hun_meas.aestronglyMeasurable, eLpNorm'_eq_lintegral_eNorm,
          ENNReal.toReal_ofReal hp2_pos.le]
        have hpt : ∀ x, ‖un x‖ₑ ^ (p / 2) = (wn x) ^ s := fun x ↦ by
          change (un x) ^ (p / 2) = (wn x) ^ s
          dsimp [un]
          rw [← ENNReal.rpow_mul, hmul_exp]
        simp_rw [hpt, one_div_div]
      let In := ∫⁻ x, (wn x) ^ s ∂(volume.restrict K)
      have hstep : In ≤ ENNReal.ofReal M * In ^ (2 / p) := by
        calc
          In = ∫⁻ x, un x * wn x ∂(volume.restrict K) := lintegral_congr hprod
          _ ≤ ∫⁻ x, un x * w x ∂(volume.restrict K) :=
              lintegral_mono fun x ↦ by gcongr; exact min_le_left _ _
          _ ≤ ENNReal.ofReal M * eLpNorm un (ENNReal.ofReal (p / 2)) (volume.restrict K) :=
              hbound un hun_meas hun_bd
          _ = ENNReal.ofReal M * In ^ (2 / p) := by rw [heLp_un]
      have hroot : In ^ (1 / s) ≤ ENNReal.ofReal M := by
        by_cases h0 : In = 0
        · rw [h0, ENNReal.zero_rpow_of_pos (one_div_pos.mpr hs_pos)]; exact bot_le
        · have hsplit : In = In ^ (1 / s) * In ^ (2 / p) := by
            rw [← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity), hinv_add,
              ENNReal.rpow_one]
          have hstep' : In ^ (1 / s) * In ^ (2 / p) ≤ ENNReal.ofReal M * In ^ (2 / p) :=
            hsplit.symm.le.trans hstep
          have hne0 : In ^ (2 / p) ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.mpr h0)
            hIn_lt_top.ne).ne'
          have hnet : In ^ (2 / p) ≠ ∞ :=
            (ENNReal.rpow_lt_top_of_nonneg (by positivity) hIn_lt_top.ne).ne
          exact (ENNReal.mul_le_mul_iff_left hne0 hnet).mp hstep'
      calc
        In = (In ^ (1 / s)) ^ s := by
          rw [← ENNReal.rpow_mul, one_div_mul_cancel hs_pos.ne', ENNReal.rpow_one]
        _ ≤ (ENNReal.ofReal M) ^ s := ENNReal.rpow_le_rpow hroot hs_pos.le
    rw [lpConjExp_of_gt_two hlt, eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr hs_pos).ne'
      ENNReal.ofReal_ne_top hw.aestronglyMeasurable, eLpNorm'_eq_lintegral_eNorm,
      ENNReal.toReal_ofReal hs_pos.le]
    have hsup : ∫⁻ x, ‖w x‖ₑ ^ s ∂(volume.restrict K) =
        ⨆ n : ℕ, ∫⁻ x, (min (w x) n) ^ s ∂(volume.restrict K) := by
      have hmon : Monotone (fun n : ℕ ↦ fun x ↦ (min (w x) n) ^ s) := fun m n hmn x ↦
        ENNReal.rpow_le_rpow (min_le_min_left _ (Nat.cast_le.mpr hmn)) hs_pos.le
      rw [← lintegral_iSup (fun n ↦ (hw.min measurable_const).pow_const s) hmon]
      refine lintegral_congr fun x ↦ ?_
      change (w x) ^ s = ⨆ n : ℕ, (min (w x) n) ^ s
      apply le_antisymm
      · by_cases htop : w x = ∞
        · rw [htop, ENNReal.top_rpow_of_pos hs_pos]
          simp only [min_eq_right le_top]
          refine le_of_forall_lt_imp_le_of_dense fun b hb ↦ ?_
          have hb_ne : b ≠ ∞ := ne_top_of_lt hb
          obtain ⟨n, hn⟩ := exists_nat_gt (b.toReal ^ (1 / s))
          refine le_trans ?_ (le_iSup (fun n : ℕ ↦ (n : ℝ≥0∞) ^ s) n)
          rw [← ENNReal.ofReal_toReal hb_ne]
          calc
            ENNReal.ofReal b.toReal = ENNReal.ofReal ((b.toReal ^ (1 / s)) ^ s) := by
              rw [← Real.rpow_mul ENNReal.toReal_nonneg, one_div_mul_cancel hs_pos.ne',
                Real.rpow_one]
            _ ≤ ENNReal.ofReal ((n : ℝ) ^ s) :=
              ENNReal.ofReal_le_ofReal
                (Real.rpow_le_rpow (Real.rpow_nonneg ENNReal.toReal_nonneg _) hn.le hs_pos.le)
            _ = (n : ℝ≥0∞) ^ s := by
              rw [← ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg n) hs_pos.le,
                ENNReal.ofReal_natCast]
        · obtain ⟨n, hn⟩ := exists_nat_ge (w x).toReal
          refine le_iSup_of_le n ?_
          have hle : w x ≤ n := by
            rw [← ENNReal.ofReal_toReal htop, ← ENNReal.ofReal_natCast]
            exact ENNReal.ofReal_le_ofReal hn
          rw [min_eq_left hle]
      · exact iSup_le fun n ↦ ENNReal.rpow_le_rpow (min_le_left _ _) hs_pos.le
    rw [hsup]
    calc
      (⨆ n : ℕ, ∫⁻ x, (min (w x) n) ^ s ∂(volume.restrict K)) ^ (1 / s)
          ≤ ((ENNReal.ofReal M) ^ s) ^ (1 / s) :=
            ENNReal.rpow_le_rpow (iSup_le htrunc) (by positivity)
      _ = ENNReal.ofReal M := by
            rw [← ENNReal.rpow_mul, mul_one_div_cancel hs_pos.ne', ENNReal.rpow_one]

end Papers.arxiv_2304_05725
