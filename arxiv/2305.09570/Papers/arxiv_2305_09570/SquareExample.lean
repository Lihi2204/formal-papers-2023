module

/- Source paper attribution (adapted work):
   Adapted from: Talat Nazir and Sergei Silvestrov, "Common end points of multivalued mappings
   in ordered metric spaces", arXiv:2305.09570 (v1), https://arxiv.org/abs/2305.09570v1.
   Copyright (c) 2023 Talat Nazir and Sergei Silvestrov, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2305_09570.CommonEndPoint
public import Papers.arxiv_2305_09570.SquareDomain

/-!
# Planar Square Example for Generalized $(\psi, \varphi)$-Weak Contractions

This module completes the formalization of the two-dimensional multivalued example on
`UnitQuarterSquare` ($X = [0, 1/4] \times [0, 1/4] \subset \mathbb{R}^2$) from Section 2 of
Talat Nazir and Sergei Silvestrov, *"Common end points of multivalued mappings in ordered metric
spaces"* (`arXiv:2305.09570v1`), together with an explicit sequential analysis of its piecewise
control function and an order-dual companion model:

1. **Lower control function $\varphi$** (`squareExamplePhi`, `tendsto_zero_of_squareExamplePhi`):
   sequential zero detection for $\varphi(t) = t/5$ on $[0, 5)$ and $1/2$ on $[5, \infty)$.
2. **Jump analysis of the raw control function $\psi_{\mathrm{raw}}$** (`squareExamplePsiRaw`,
   `monotone_squareExamplePsiRaw`, `isGenWeakContraction_squareExamplePsiRaw`,
   `not_mem_upsilon_squareExamplePsiRaw`): monotonicity and generalized $(\psi, \varphi)$-weak
   contractivity of $(S, T)$ for $\psi_{\mathrm{raw}}(t) = 2t$ on $[0, 1/2)$ and $3$ on
   $[1/2, \infty)$, alongside an explicit sequential witness showing
   $\psi_{\mathrm{raw}} \notin \Upsilon$ due to the jump at $t = 1/2$.
3. **Repaired continuous control function $\psi \in \Upsilon$ and unique common end point**
   (`squareExamplePsi`, `squareExamplePsi_eq_min`, `squareExamplePsi_eq_raw_of_lt_half`,
   `mem_upsilon_squareExamplePsi`, `isGenWeakContraction_squareExample`,
   `existsUnique_commonEndPt_squareExample`, `isCommonEndPt_squareOrigin`): replacing the value
   for $t \ge 1/2$ by $1$ yields a monotone continuous function $\psi(t) = \min(2t, 1) \in \Upsilon$
   agreeing with $\psi_{\mathrm{raw}}$ on $[0, 1/2)$, where $M(x, y) \le \sqrt{2}/4 < 1/2$,
   establishing `squareOrigin` as the unique common end point of `squareExampleS` and
   `squareExampleT` via `existsUnique_commonEndPt_of_isPartiallyDominated`.
4. **Order-dual partially dominating model** (`squareDualExampleS`, `squareDualExampleT`,
   `squareDualExampleS_ne_squareDualExampleT`, `existsUnique_commonEndPt_squareDualExample`):
   non-degenerate two-dimensional multivalued correspondences on `UnitQuarterSquareᵒᵈ` satisfying
   all hypotheses of `existsUnique_commonEndPt_of_isPartiallyDominating`.

## Formalization Notes

In `\label{ExampleNazSe:2.}` of `arXiv:2305.09570v1` (`main.tex`,
lines 628–638), the piecewise control function $\psi(t) = 2t$ on $[0, 1/2)$ and $3$ on
$[1/2, \infty)$ has a jump discontinuity from $1$ to $3$ at $t = 1/2$ and therefore does not
belong to $\Upsilon$ (`not_mem_upsilon_squareExamplePsiRaw`). Replacing the constant value on
$[1/2, \infty)$ by $1$ (`squareExamplePsi`) preserves $\psi$ on $[0, 1/2)$, where
$M(x, y) \le \sqrt{2}/4 < 1/2$ for all $x, y \in [0, 1/4]^2$, belongs to $\Upsilon$
(`mem_upsilon_squareExamplePsi`), and satisfies all hypotheses of the common end-point existence
and uniqueness theorem (`existsUnique_commonEndPt_squareExample`).
-/

public section

namespace Papers.arxiv_2305_09570

open scoped NNReal Metric

/-! ### Control Functions, Discrepancy at $t = 1/2$, and Repaired Contraction -/

/-- The lower control function $\varphi : \mathbb{R}_{\ge 0} \to \mathbb{R}_{\ge 0}$ given by
$\varphi(t) = t / 5$ for $t < 5$ and $\varphi(t) = 1 / 2$ for $t \ge 5$. -/
noncomputable def squareExamplePhi (t : ℝ≥0) : ℝ≥0 :=
  if t < 5 then t / 5 else 1 / 2

/-- Definitional unfolding of `squareExamplePhi`. -/
lemma squareExamplePhi_def (t : ℝ≥0) :
    squareExamplePhi t = if t < 5 then t / 5 else 1 / 2 := by rfl

lemma squareExamplePhi_of_lt {t : ℝ≥0} (ht : t < 5) : squareExamplePhi t = t / 5 :=
  ite_eq_left_iff.mpr fun h ↦ (h ht).elim

lemma squareExamplePhi_of_ge {t : ℝ≥0} (ht : 5 ≤ t) : squareExamplePhi t = 1 / 2 :=
  ite_eq_right_iff.mpr fun h ↦ (not_lt_of_ge ht h).elim

/-- Sequential zero detection for `squareExamplePhi`: if $\varphi(t_n) \to 0$, then
$t_n \to 0$. -/
theorem tendsto_zero_of_squareExamplePhi (t : ℕ → ℝ≥0)
    (ht : Filter.Tendsto (squareExamplePhi ∘ t) Filter.atTop (nhds 0)) :
    Filter.Tendsto t Filter.atTop (nhds 0) := by
  have hev : ∀ᶠ n in Filter.atTop, (squareExamplePhi ∘ t) n < (1 / 2 : ℝ≥0) :=
    ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ≥0) < 1 / 2))
  have heq : (fun n ↦ 5 * (squareExamplePhi ∘ t) n) =ᶠ[Filter.atTop] t := by
    filter_upwards [hev] with n hn
    have hlt5 : t n < 5 := by
      by_contra hge
      rw [Function.comp_apply, squareExamplePhi_of_ge (le_of_not_gt hge)] at hn
      exact lt_irrefl _ hn
    simp only [Function.comp_apply, squareExamplePhi_of_lt hlt5]
    ext
    push_cast
    ring
  have h5 : Filter.Tendsto (fun n ↦ 5 * (squareExamplePhi ∘ t) n) Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using ht.const_mul (5 : ℝ≥0)
  exact h5.congr' heq

/-- The raw piecewise control function $\psi_{\mathrm{raw}} : \mathbb{R}_{\ge 0} \to
\mathbb{R}_{\ge 0}$ from `\label{ExampleNazSe:2.}` of `arXiv:2305.09570v1`, defined by
$\psi_{\mathrm{raw}}(t) = 2t$ for $t < 1/2$ and $\psi_{\mathrm{raw}}(t) = 3$ for $t \ge 1/2$. -/
noncomputable def squareExamplePsiRaw (t : ℝ≥0) : ℝ≥0 :=
  if t < 1 / 2 then 2 * t else 3

/-- Definitional unfolding of `squareExamplePsiRaw`. -/
lemma squareExamplePsiRaw_def (t : ℝ≥0) :
    squareExamplePsiRaw t = if t < 1 / 2 then 2 * t else 3 := by rfl

lemma squareExamplePsiRaw_of_lt {t : ℝ≥0} (ht : t < 1 / 2) :
    squareExamplePsiRaw t = 2 * t :=
  ite_eq_left_iff.mpr fun h ↦ (h ht).elim

lemma squareExamplePsiRaw_of_ge {t : ℝ≥0} (ht : 1 / 2 ≤ t) :
    squareExamplePsiRaw t = 3 :=
  ite_eq_right_iff.mpr fun h ↦ (not_lt_of_ge ht h).elim

/-- `squareExamplePsiRaw` is monotone on $\mathbb{R}_{\ge 0}$. -/
theorem monotone_squareExamplePsiRaw : Monotone squareExamplePsiRaw := by
  intro a b hab
  rw [squareExamplePsiRaw_def, squareExamplePsiRaw_def]
  split_ifs with ha hb hb
  · exact mul_le_mul_of_nonneg_left hab zero_le
  · rw [← NNReal.coe_le_coe]
    have haR : (a : ℝ) < 1 / 2 := by exact_mod_cast ha
    push_cast
    linarith
  · exact False.elim (ha (hab.trans_lt hb))
  · exact le_rfl

/-- `(squareExampleS, squareExampleT)` satisfies the generalized
$(\psi_{\mathrm{raw}}, \varphi)$-weak contractive inequality on `UnitQuarterSquare`. -/
theorem isGenWeakContraction_squareExamplePsiRaw :
    IsGenWeakContraction squareExampleS squareExampleT
      squareExamplePsiRaw squareExamplePhi := by
  refine isGenWeakContraction_iff.mpr
    ⟨isBoundedNonemptyValued_squareExampleS, isBoundedNonemptyValued_squareExampleT,
      fun x y hxy ↦ ?_⟩
  have hM_half : genContractionMax squareExampleS squareExampleT x y < 1 / 2 :=
    genContractionMax_squareExample_lt_half x y
  have hM_five : genContractionMax squareExampleS squareExampleT x y < 5 :=
    hM_half.trans (by norm_num)
  have hd_le := subsetSupDist_squareExample_le hxy
  have hM_nonneg :
      0 ≤ (genContractionMax squareExampleS squareExampleT x y : ℝ) :=
    NNReal.coe_nonneg _
  have hd_half :
      NNReal.mk (Metric.subsetSupDist (squareExampleS x) (squareExampleT y))
        Metric.subsetSupDist_nonneg < 1 / 2 := by
    rw [← NNReal.coe_lt_coe]
    have hM_halfR :
        (genContractionMax squareExampleS squareExampleT x y : ℝ) < 1 / 2 := by
      exact_mod_cast hM_half
    push_cast
    linarith
  rw [squareExamplePsiRaw_of_lt hd_half, squareExamplePsiRaw_of_lt hM_half,
    squareExamplePhi_of_lt hM_five]
  push_cast
  linarith

/-- `squareExamplePsiRaw` does not belong to `Upsilon`: the sequences
$a_n = \frac{1}{2} - \frac{1}{n + 4}$ and $b_n = \frac{1}{2}$ in $\mathbb{R}_{\ge 0}$ both
converge to $\frac{1}{2}$, whereas $\psi_{\mathrm{raw}}(a_n) \to 1$ and
$\psi_{\mathrm{raw}}(b_n) \to 3$. -/
theorem not_mem_upsilon_squareExamplePsiRaw : squareExamplePsiRaw ∉ Upsilon := by
  intro hψ
  let a : ℕ → ℝ≥0 := fun n ↦
    ⟨1 / 2 - 1 / ((n : ℝ) + 4), by
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have hdiv : 1 / ((n : ℝ) + 4) ≤ 1 / 4 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith)
      linarith⟩
  let b : ℕ → ℝ≥0 := fun _ ↦ 1 / 2
  have ha_lim : Filter.Tendsto a Filter.atTop (nhds (1 / 2 : ℝ≥0)) := by
    rw [← NNReal.tendsto_coe]
    have hinv : Filter.Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 4)) Filter.atTop (nhds 0) := by
      simpa only [Nat.cast_add, Nat.cast_ofNat] using
        (Filter.tendsto_add_atTop_iff_nat 4).2 (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hsub : Filter.Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) - 1 / ((n : ℝ) + 4))
        Filter.atTop (nhds ((1 / 2 : ℝ) - 0)) :=
      tendsto_const_nhds.sub hinv
    rw [sub_zero] at hsub
    exact hsub
  have hb_lim : Filter.Tendsto b Filter.atTop (nhds (1 / 2 : ℝ≥0)) := tendsto_const_nhds
  have hψa : squareExamplePsiRaw ∘ a = fun n ↦ 2 * a n := by
    refine funext fun n ↦ ?_
    simp only [Function.comp_apply]
    refine squareExamplePsiRaw_of_lt ?_
    rw [← NNReal.coe_lt_coe]
    have hpos : 0 < 1 / ((n : ℝ) + 4) := by positivity
    change (1 / 2 : ℝ) - 1 / ((n : ℝ) + 4) < (1 / 2 : ℝ≥0)
    push_cast
    linarith
  have hψb : squareExamplePsiRaw ∘ b = fun _ ↦ 3 :=
    funext fun _ ↦ squareExamplePsiRaw_of_ge le_rfl
  have ha_img : Filter.Tendsto (squareExamplePsiRaw ∘ a) Filter.atTop (nhds 1) := by
    rw [hψa]
    have h := ha_lim.const_mul (2 : ℝ≥0)
    have h1 : (2 : ℝ≥0) * (1 / 2 : ℝ≥0) = 1 := by norm_num
    exact h1 ▸ h
  have hb_img : Filter.Tendsto (squareExamplePsiRaw ∘ b) Filter.atTop (nhds 3) := by
    rw [hψb]
    exact tendsto_const_nhds
  obtain ⟨M, hMa, hMb⟩ := (mem_upsilon_iff.mp hψ).2 ha_lim hb_lim
  have hM1 : M = 1 := tendsto_nhds_unique hMa ha_img
  have hM3 : M = 3 := tendsto_nhds_unique hMb hb_img
  have h13 : (1 : ℝ≥0) = 3 := hM1.symm.trans hM3
  norm_num at h13

/-- The repaired continuous control function $\psi : \mathbb{R}_{\ge 0} \to \mathbb{R}_{\ge 0}$
given by $\psi(t) = 2t$ for $t < 1/2$ and $\psi(t) = 1$ for $t \ge 1/2$. -/
noncomputable def squareExamplePsi (t : ℝ≥0) : ℝ≥0 :=
  if t < 1 / 2 then 2 * t else 1

/-- Definitional unfolding of `squareExamplePsi`. -/
lemma squareExamplePsi_def (t : ℝ≥0) :
    squareExamplePsi t = if t < 1 / 2 then 2 * t else 1 := by rfl

lemma squareExamplePsi_of_lt {t : ℝ≥0} (ht : t < 1 / 2) : squareExamplePsi t = 2 * t :=
  ite_eq_left_iff.mpr fun h ↦ (h ht).elim

lemma squareExamplePsi_of_ge {t : ℝ≥0} (ht : 1 / 2 ≤ t) : squareExamplePsi t = 1 :=
  ite_eq_right_iff.mpr fun h ↦ (not_lt_of_ge ht h).elim

/-- Closed-form minimum representation $\psi(t) = \min(2t, 1)$ for `squareExamplePsi`. -/
theorem squareExamplePsi_eq_min (t : ℝ≥0) : squareExamplePsi t = min (2 * t) 1 := by
  rw [squareExamplePsi_def]
  split_ifs with ht
  · refine (min_eq_left ?_).symm
    rw [← NNReal.coe_le_coe]
    have htR : (t : ℝ) < 1 / 2 := by exact_mod_cast ht
    push_cast
    linarith
  · refine (min_eq_right ?_).symm
    rw [← NNReal.coe_le_coe]
    have htR : (1 / 2 : ℝ) ≤ t := by exact_mod_cast le_of_not_gt ht
    push_cast
    linarith

/-- On $[0, 1/2)$, `squareExamplePsi` agrees identically with `squareExamplePsiRaw`. -/
theorem squareExamplePsi_eq_raw_of_lt_half {t : ℝ≥0} (ht : t < 1 / 2) :
    squareExamplePsi t = squareExamplePsiRaw t := by
  rw [squareExamplePsi_of_lt ht, squareExamplePsiRaw_of_lt ht]

/-- `squareExamplePsi` is monotone on $\mathbb{R}_{\ge 0}$. -/
theorem monotone_squareExamplePsi : Monotone squareExamplePsi := by
  have heq : squareExamplePsi = fun t ↦ min (2 * t) 1 := funext squareExamplePsi_eq_min
  rw [heq]
  exact (monotone_id.const_mul (zero_le : (0 : ℝ≥0) ≤ 2)).min monotone_const

/-- `squareExamplePsi` is continuous on $\mathbb{R}_{\ge 0}$. -/
theorem continuous_squareExamplePsi : Continuous squareExamplePsi := by
  have heq : squareExamplePsi = fun t ↦ min (2 * t) 1 := funext squareExamplePsi_eq_min
  rw [heq]
  exact (continuous_const.mul continuous_id).min continuous_const

/-- `squareExamplePsi` belongs to the control-function class `Upsilon`. -/
theorem mem_upsilon_squareExamplePsi : squareExamplePsi ∈ Upsilon :=
  mem_upsilon_iff_monotone_and_continuous.mpr
    ⟨monotone_squareExamplePsi, continuous_squareExamplePsi⟩

/-- `(squareExampleS, squareExampleT)` satisfies the generalized $(\psi, \varphi)$-weak
contractive condition on `UnitQuarterSquare` with `squareExamplePsi` and `squareExamplePhi`. -/
theorem isGenWeakContraction_squareExample :
    IsGenWeakContraction squareExampleS squareExampleT
      squareExamplePsi squareExamplePhi := by
  refine isGenWeakContraction_iff.mpr
    ⟨isBoundedNonemptyValued_squareExampleS, isBoundedNonemptyValued_squareExampleT,
      fun x y hxy ↦ ?_⟩
  have hM_half : genContractionMax squareExampleS squareExampleT x y < 1 / 2 :=
    genContractionMax_squareExample_lt_half x y
  have hd_le := subsetSupDist_squareExample_le hxy
  have hM_nonneg :
      0 ≤ (genContractionMax squareExampleS squareExampleT x y : ℝ) :=
    NNReal.coe_nonneg _
  have hd_half :
      NNReal.mk (Metric.subsetSupDist (squareExampleS x) (squareExampleT y))
        Metric.subsetSupDist_nonneg < 1 / 2 := by
    rw [← NNReal.coe_lt_coe]
    have hM_halfR :
        (genContractionMax squareExampleS squareExampleT x y : ℝ) < 1 / 2 := by
      exact_mod_cast hM_half
    push_cast
    linarith
  rw [squareExamplePsi_eq_raw_of_lt_half hd_half, squareExamplePsi_eq_raw_of_lt_half hM_half]
  exact isGenWeakContraction_squareExamplePsiRaw.apply_le hxy

/-! ### Common End Points on `UnitQuarterSquare` and `UnitQuarterSquareᵒᵈ` -/

/-- Every common end point of `(squareExampleS, squareExampleT)` on `UnitQuarterSquare` equals
`squareOrigin`. -/
theorem eq_squareOrigin_of_isCommonEndPt_squareExample {u : UnitQuarterSquare}
    (hu : IsCommonEndPt squareExampleS squareExampleT u) : u = squareOrigin := by
  have hmem : squareOrigin ∈ ({u} : Set UnitQuarterSquare) :=
    (isCommonEndPt_iff.mp hu).1 ▸ squareOrigin_mem_squareExampleS u
  exact (Set.mem_singleton_iff.mp hmem).symm

/-- Any two common end points of `(squareExampleS, squareExampleT)` on `UnitQuarterSquare` form a
comparable pair. -/
theorem isComparablePair_of_isCommonEndPt_squareExample {u v : UnitQuarterSquare}
    (hu : IsCommonEndPt squareExampleS squareExampleT u)
    (hv : IsCommonEndPt squareExampleS squareExampleT v) :
    IsComparablePair u v := by
  rw [eq_squareOrigin_of_isCommonEndPt_squareExample hu,
    eq_squareOrigin_of_isCommonEndPt_squareExample hv]
  exact isComparablePair_self squareOrigin

/-- Existence of a common end point for `(squareExampleS, squareExampleT)` on `UnitQuarterSquare`,
obtained directly from `exists_commonEndPt_of_isPartiallyDominated`. -/
theorem exists_commonEndPt_squareExample :
    ∃ u : UnitQuarterSquare, IsCommonEndPt squareExampleS squareExampleT u :=
  exists_commonEndPt_of_isPartiallyDominated
    isPartiallyDominated_squareExampleS
    isPartiallyDominated_squareExampleT
    isGenWeakContraction_squareExample
    mem_upsilon_squareExamplePsi
    tendsto_zero_of_squareExamplePhi

/-- Existence and uniqueness of a common end point for `(squareExampleS, squareExampleT)` on
`UnitQuarterSquare`, obtained directly from `existsUnique_commonEndPt_of_isPartiallyDominated`. -/
theorem existsUnique_commonEndPt_squareExample :
    ∃! u : UnitQuarterSquare, IsCommonEndPt squareExampleS squareExampleT u :=
  existsUnique_commonEndPt_of_isPartiallyDominated
    isPartiallyDominated_squareExampleS
    isPartiallyDominated_squareExampleT
    isGenWeakContraction_squareExample
    mem_upsilon_squareExamplePsi
    tendsto_zero_of_squareExamplePhi
    (fun _ _ hu hv ↦ isComparablePair_of_isCommonEndPt_squareExample hu hv)

/-- The origin `squareOrigin` is a common end point of `squareExampleS` and `squareExampleT`. -/
theorem isCommonEndPt_squareOrigin :
    IsCommonEndPt squareExampleS squareExampleT squareOrigin := by
  obtain ⟨u, hu, _⟩ := existsUnique_commonEndPt_squareExample
  exact eq_squareOrigin_of_isCommonEndPt_squareExample hu ▸ hu

/-- Characterization of common end points of `(squareExampleS, squareExampleT)` on
`UnitQuarterSquare`: $Su = Tu = \{u\}$ holds if and only if $u = (0, 0)$. -/
@[simp]
theorem isCommonEndPt_squareExample_iff {u : UnitQuarterSquare} :
    IsCommonEndPt squareExampleS squareExampleT u ↔ u = squareOrigin :=
  ⟨eq_squareOrigin_of_isCommonEndPt_squareExample, fun h ↦ h ▸ isCommonEndPt_squareOrigin⟩

/-- The order-dual line-segment correspondence on `UnitQuarterSquareᵒᵈ`. -/
noncomputable def squareDualExampleS (x : UnitQuarterSquareᵒᵈ) : Set UnitQuarterSquareᵒᵈ :=
  OrderDual.ofDual ⁻¹' squareExampleS (OrderDual.ofDual x)

/-- Definitional unfolding of `squareDualExampleS`. -/
lemma squareDualExampleS_def (x : UnitQuarterSquareᵒᵈ) :
    squareDualExampleS x = OrderDual.ofDual ⁻¹' squareExampleS (OrderDual.ofDual x) := by rfl

@[simp, grind =]
lemma mem_squareDualExampleS_iff {x y : UnitQuarterSquareᵒᵈ} :
    y ∈ squareDualExampleS x ↔ OrderDual.ofDual y ∈ squareExampleS (OrderDual.ofDual x) := by
  rw [squareDualExampleS_def]
  rfl

/-- The order-dual rectangle correspondence on `UnitQuarterSquareᵒᵈ`. -/
def squareDualExampleT (x : UnitQuarterSquareᵒᵈ) : Set UnitQuarterSquareᵒᵈ :=
  OrderDual.ofDual ⁻¹' squareExampleT (OrderDual.ofDual x)

/-- Definitional unfolding of `squareDualExampleT`. -/
lemma squareDualExampleT_def (x : UnitQuarterSquareᵒᵈ) :
    squareDualExampleT x = OrderDual.ofDual ⁻¹' squareExampleT (OrderDual.ofDual x) := by rfl

@[simp, grind =]
lemma mem_squareDualExampleT_iff {x y : UnitQuarterSquareᵒᵈ} :
    y ∈ squareDualExampleT x ↔ OrderDual.ofDual y ∈ squareExampleT (OrderDual.ofDual x) := by
  rw [squareDualExampleT_def]
  rfl

/-- Non-degeneracy of the order-dual pair: `squareDualExampleS ≠ squareDualExampleT` on
`UnitQuarterSquareᵒᵈ`. -/
theorem squareDualExampleS_ne_squareDualExampleT : squareDualExampleS ≠ squareDualExampleT := by
  intro h
  refine squareExampleS_ne_squareExampleT ?_
  ext x y
  have hmem := Set.ext_iff.mp (congrFun h (OrderDual.toDual x)) (OrderDual.toDual y)
  simpa only [mem_squareDualExampleS_iff, mem_squareDualExampleT_iff,
    OrderDual.ofDual_toDual] using hmem

/-- `squareDualExampleS` takes nonempty bounded values on `UnitQuarterSquareᵒᵈ`. -/
theorem isBoundedNonemptyValued_squareDualExampleS :
    Metric.IsBoundedNonemptyValued squareDualExampleS := by
  rw [funext squareDualExampleS_def]
  exact isBoundedNonemptyValued_orderDual_iff.mpr isBoundedNonemptyValued_squareExampleS

/-- `squareDualExampleT` takes nonempty bounded values on `UnitQuarterSquareᵒᵈ`. -/
theorem isBoundedNonemptyValued_squareDualExampleT :
    Metric.IsBoundedNonemptyValued squareDualExampleT := by
  rw [funext squareDualExampleT_def]
  exact isBoundedNonemptyValued_orderDual_iff.mpr isBoundedNonemptyValued_squareExampleT

/-- `squareDualExampleS` is partially dominating on `UnitQuarterSquareᵒᵈ`. -/
theorem isPartiallyDominating_squareDualExampleS :
    IsPartiallyDominating squareDualExampleS := by
  rw [funext squareDualExampleS_def]
  exact isPartiallyDominated_squareExampleS.isPartiallyDominating_orderDual

/-- `squareDualExampleT` is partially dominating on `UnitQuarterSquareᵒᵈ`. -/
theorem isPartiallyDominating_squareDualExampleT :
    IsPartiallyDominating squareDualExampleT := by
  rw [funext squareDualExampleT_def]
  exact isPartiallyDominated_squareExampleT.isPartiallyDominating_orderDual

/-- `(squareDualExampleS, squareDualExampleT)` satisfies the generalized $(\psi, \varphi)$-weak
contractive condition on `UnitQuarterSquareᵒᵈ`. -/
theorem isGenWeakContraction_squareDualExample :
    IsGenWeakContraction squareDualExampleS squareDualExampleT
      squareExamplePsi squareExamplePhi := by
  rw [funext squareDualExampleS_def, funext squareDualExampleT_def]
  exact isGenWeakContraction_squareExample.orderDual

/-- Any two common end points of `(squareDualExampleS, squareDualExampleT)` on
`UnitQuarterSquareᵒᵈ` form a comparable pair. -/
theorem isComparablePair_of_isCommonEndPt_squareDualExample {u v : UnitQuarterSquareᵒᵈ}
    (hu : IsCommonEndPt squareDualExampleS squareDualExampleT u)
    (hv : IsCommonEndPt squareDualExampleS squareDualExampleT v) :
    IsComparablePair u v := by
  rw [← isComparablePair_ofDual_iff]
  rw [funext squareDualExampleS_def, funext squareDualExampleT_def] at hu hv
  exact isComparablePair_of_isCommonEndPt_squareExample
    (isCommonEndPt_orderDual_iff.mp hu)
    (isCommonEndPt_orderDual_iff.mp hv)

/-- Existence of a common end point for `(squareDualExampleS, squareDualExampleT)` on the complete
ordered $L_\uparrow$ metric space `UnitQuarterSquareᵒᵈ`, obtained directly from
`exists_commonEndPt_of_isPartiallyDominating`. -/
theorem exists_commonEndPt_squareDualExample :
    ∃ u : UnitQuarterSquareᵒᵈ,
      IsCommonEndPt squareDualExampleS squareDualExampleT u :=
  exists_commonEndPt_of_isPartiallyDominating
    isPartiallyDominating_squareDualExampleS
    isPartiallyDominating_squareDualExampleT
    isGenWeakContraction_squareDualExample
    mem_upsilon_squareExamplePsi
    tendsto_zero_of_squareExamplePhi

/-- Existence and uniqueness of a common end point for `(squareDualExampleS, squareDualExampleT)`
on the complete ordered $L_\uparrow$ metric space `UnitQuarterSquareᵒᵈ`, obtained directly from
`existsUnique_commonEndPt_of_isPartiallyDominating`. -/
theorem existsUnique_commonEndPt_squareDualExample :
    ∃! u : UnitQuarterSquareᵒᵈ,
      IsCommonEndPt squareDualExampleS squareDualExampleT u :=
  existsUnique_commonEndPt_of_isPartiallyDominating
    isPartiallyDominating_squareDualExampleS
    isPartiallyDominating_squareDualExampleT
    isGenWeakContraction_squareDualExample
    mem_upsilon_squareExamplePsi
    tendsto_zero_of_squareExamplePhi
    (fun _ _ hu hv ↦ isComparablePair_of_isCommonEndPt_squareDualExample hu hv)

/-- `OrderDual.toDual squareOrigin` is a common end point of `squareDualExampleS` and
`squareDualExampleT`. -/
theorem isCommonEndPt_toDual_squareOrigin :
    IsCommonEndPt squareDualExampleS squareDualExampleT
      (OrderDual.toDual squareOrigin) :=
  isCommonEndPt_toDual_iff.mpr isCommonEndPt_squareOrigin

/-- Characterization of common end points of `(squareDualExampleS, squareDualExampleT)` on
`UnitQuarterSquareᵒᵈ`. -/
@[simp]
theorem isCommonEndPt_squareDualExample_iff {u : UnitQuarterSquareᵒᵈ} :
    IsCommonEndPt squareDualExampleS squareDualExampleT u ↔
      u = OrderDual.toDual squareOrigin := by
  rw [funext squareDualExampleS_def, funext squareDualExampleT_def,
    isCommonEndPt_orderDual_iff, isCommonEndPt_squareExample_iff]
  exact OrderDual.toDual.injective.eq_iff.symm

end Papers.arxiv_2305_09570
