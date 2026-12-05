module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: François Golse, "A Duality-Based Proof of
   the Triangle Inequality for the Wasserstein Distances", arXiv:2308.03133,
   https://arxiv.org/abs/2308.03133. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_03133.Preliminaries
public import TauCeti.MeasureTheory.OptimalTransport.CTransform.Quadratic
public import TauCeti.MeasureTheory.OptimalTransport.Duality.BoundedAbove
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein

/-!
# Kantorovich Duality, Optimal Potentials, and Legendre Transforms

Section 2 of François Golse, *A Duality-Based Proof of the Triangle Inequality for the
Wasserstein Distances* (`arXiv:2308.03133`, `main.tex`).

## Main declarations

- `Papers.arxiv_2308_03133.pLegendreTransform`,
  `Papers.arxiv_2308_03133.coe_mul_pLegendreTransform_coe_inv_mul`,
  and `Papers.arxiv_2308_03133.IsDPConcave`: the `p`-Legendre transform
  `f^{[p*]}(y) = ⨅ x, (d(x, y)^p - f(x))`, positive rescaling, and `d^p`-concavity for
  potentials taking values in `ℝ ∪ {-∞}`.
- `Papers.arxiv_2308_03133.normalize_feasible_of_null_compl`,
  `Papers.arxiv_2308_03133.exists_null_compl_feasible_of_ae_prod`, and
  `Papers.arxiv_2308_03133.normalize_feasible_of_ae_prod`: normalization of `(μ ⊗ ν)`-almost
  everywhere dual feasible potentials to everywhere dual feasible Borel `EReal` potentials.
- `Papers.arxiv_2308_03133.kantorovichDualValue_le_wassersteinDist_rpow`,
  `Papers.arxiv_2308_03133.kantorovichDualValue_le_wassersteinDist_rpow_of_ae`,
  `Papers.arxiv_2308_03133.kantorovichDualValue_ereal_le_wassersteinDist_rpow`,
  `Papers.arxiv_2308_03133.wassersteinDist_rpow_eq_sSup_boundedContinuous`,
  `Papers.arxiv_2308_03133.wassersteinDist_rpow_eq_sSup_integrable_ae`, and
  `sSup_boundedContinuous_eq_sSup_integrable_ae`: weak and strong Kantorovich
  duality over bounded continuous and almost-everywhere feasible integrable pairs.
- `Papers.arxiv_2308_03133.exists_optimal_kantorovich_potentials`: existence of `p`-Legendre
  conjugate optimal Kantorovich potentials `(a, b)` in `L¹(μ) × L¹(ν)`.
- `Papers.arxiv_2308_03133.wassersteinDist_one_eq_sSup_lipschitz`,
  `Papers.arxiv_2308_03133.double_oneLegendreTransform_eq_neg`, and
  `Papers.arxiv_2308_03133.oneLegendreTransform_lipschitzWith`: Kantorovich–Rubinstein duality for
  `W₁` and contraction property of `(φ^{[1*]})^{[1*]} = -φ^{[1*]}`.
- `Papers.arxiv_2308_03133.twoLegendreTransform_iff_fenchelConjugate`: reduction of `2`-Legendre
  duality on a real inner product space to the classical Legendre–Fenchel conjugate.

## Source correspondence

- `main.tex`, Section 2 (lines 102–160).
-/

public section

noncomputable section

open MeasureTheory Set
open scoped BoundedContinuousFunction ENNReal RealInnerProductSpace

namespace Papers.arxiv_2308_03133

section PTransform

variable {E : Type*} [MetricSpace E]

/-- The `p`-Legendre transform `f^{[p*]}(y) = inf_{x ∈ E} (d(x, y)^p - f(x))`, defined via
`TauCeti.cTransform` for the cost `dist x y ^ p`. -/
def pLegendreTransform (p : ℝ) (f : E → EReal) (y : E) : EReal :=
  TauCeti.cTransform (fun z : E × E ↦ dist z.1 z.2 ^ p) f y

theorem pLegendreTransform_def (p : ℝ) (f : E → EReal) (y : E) :
    pLegendreTransform p f y =
      TauCeti.cTransform (fun z : E × E ↦ dist z.1 z.2 ^ p) f y := by
  rw [pLegendreTransform]

theorem pLegendreTransform_apply (p : ℝ) (f : E → EReal) (y : E) :
    pLegendreTransform p f y = ⨅ x : E, ((dist x y ^ p : ℝ) : EReal) - f x := by
  rw [pLegendreTransform_def, TauCeti.cTransform_apply]

/-- Symmetry of the metric gives equality with `TauCeti.cTransformSymm`. -/
theorem pLegendreTransform_eq_cTransformSymm (p : ℝ) (g : E → EReal) :
    pLegendreTransform p g =
      TauCeti.cTransformSymm (fun z : E × E ↦ dist z.1 z.2 ^ p) g := by
  ext x
  simp only [pLegendreTransform_def, TauCeti.cTransform_apply, TauCeti.cTransformSymm_apply,
    dist_comm]

theorem pLegendreTransform_le (p : ℝ) (f : E → EReal) (x y : E) :
    pLegendreTransform p f y ≤ ((dist x y ^ p : ℝ) : EReal) - f x :=
  TauCeti.cTransform_le _ f x y

theorem add_pLegendreTransform_le (p : ℝ) (f : E → EReal) (x y : E) :
    f x + pLegendreTransform p f y ≤ ((dist x y ^ p : ℝ) : EReal) :=
  TauCeti.add_cTransform_le _ f x y

theorem le_pLegendreTransform_iff {p : ℝ} {f g : E → EReal} :
    g ≤ pLegendreTransform p f ↔
      ∀ x y : E, f x + g y ≤ ((dist x y ^ p : ℝ) : EReal) :=
  TauCeti.le_cTransform_iff

theorem pLegendreTransform_antitone (p : ℝ) : Antitone (pLegendreTransform p (E := E)) :=
  TauCeti.cTransform_antitone _

theorem le_double_pLegendreTransform (p : ℝ) (f : E → EReal) :
    f ≤ pLegendreTransform p (pLegendreTransform p f) := by
  rw [pLegendreTransform_eq_cTransformSymm]
  exact TauCeti.le_cTransformSymm_cTransform _ f

@[simp]
theorem triple_pLegendreTransform (p : ℝ) (f : E → EReal) :
    pLegendreTransform p (pLegendreTransform p (pLegendreTransform p f)) =
      pLegendreTransform p f := by
  have h0 : pLegendreTransform p f =
      TauCeti.cTransform (fun z : E × E ↦ dist z.1 z.2 ^ p) f := by
    ext y
    exact pLegendreTransform_def p f y
  have h1 : pLegendreTransform p (pLegendreTransform p f) =
      TauCeti.cTransformSymm (fun z : E × E ↦ dist z.1 z.2 ^ p)
        (TauCeti.cTransform (fun z : E × E ↦ dist z.1 z.2 ^ p) f) := by
    rw [pLegendreTransform_eq_cTransformSymm, h0]
  ext x
  rw [pLegendreTransform_def, h1, TauCeti.cTransform_cTransformSymm_cTransform,
    ← pLegendreTransform_def]

theorem pLegendreTransform_lt_top (p : ℝ) {f : E → EReal} {x : E} (hx : f x ≠ ⊥) (y : E) :
    pLegendreTransform p f y < ⊤ :=
  TauCeti.cTransform_lt_top_of_ne_bot _ hx y

theorem pLegendreTransform_ne_top (p : ℝ) {f : E → EReal} {x : E} (hx : f x ≠ ⊥) (y : E) :
    pLegendreTransform p f y ≠ ⊤ :=
  (pLegendreTransform_lt_top p hx y).ne

private lemma coe_mul_sub_coe_inv_mul_ereal {a b : ℝ} (ha : 0 < a) (w : EReal) :
    (a : EReal) * ((b : EReal) - ((a⁻¹ : ℝ) : EReal) * w) =
      ((a * b : ℝ) : EReal) - w := by
  induction w using EReal.rec with
  | bot =>
    rw [EReal.mul_bot_of_pos (EReal.coe_pos.2 (inv_pos.2 ha)),
      EReal.sub_bot (EReal.coe_ne_bot b), EReal.coe_mul_top_of_pos ha, EReal.coe_sub_bot]
  | top =>
    rw [EReal.mul_top_of_pos (EReal.coe_pos.2 (inv_pos.2 ha)), EReal.sub_top,
      EReal.mul_bot_of_pos (EReal.coe_pos.2 ha), EReal.sub_top]
  | coe r =>
    norm_cast
    field_simp

private lemma coe_mul_coe_inv_mul_ereal {a : ℝ} (ha : 0 < a) (w : EReal) :
    (a : EReal) * (((a⁻¹ : ℝ) : EReal) * w) = w := by
  induction w using EReal.rec with
  | bot =>
    rw [EReal.mul_bot_of_pos (EReal.coe_pos.2 (inv_pos.2 ha)),
      EReal.mul_bot_of_pos (EReal.coe_pos.2 ha)]
  | top =>
    rw [EReal.mul_top_of_pos (EReal.coe_pos.2 (inv_pos.2 ha)),
      EReal.mul_top_of_pos (EReal.coe_pos.2 ha)]
  | coe r =>
    norm_cast
    field_simp

/-- Rescaling identity for the `p`-Legendre transform: multiplying the `p`-Legendre transform of
`c⁻¹ * g` by `c > 0` pulls `c` inside the infimum onto `dist z y ^ p`. -/
theorem coe_mul_pLegendreTransform_coe_inv_mul {p c : ℝ} (hc : 0 < c)
    (g : E → EReal) (y : E) :
    (c : EReal) * pLegendreTransform p (fun z ↦ (((c⁻¹ : ℝ) : EReal) * g z)) y =
      ⨅ z : E, ((c * dist z y ^ p : ℝ) : EReal) - g z := by
  rw [pLegendreTransform_apply]
  have hc0 : (0 : EReal) ≤ (c : EReal) := (EReal.coe_pos.2 hc).le
  have hcinv0 : (0 : EReal) ≤ ((c⁻¹ : ℝ) : EReal) := (EReal.coe_pos.2 (inv_pos.2 hc)).le
  refine le_antisymm ?_ ?_
  · refine le_iInf fun z ↦ ?_
    have hle := mul_le_mul_of_nonneg_left
      (iInf_le (fun w : E ↦ ((dist w y ^ p : ℝ) : EReal) - ((c⁻¹ : ℝ) : EReal) * g w) z) hc0
    exact hle.trans_eq (coe_mul_sub_coe_inv_mul_ereal hc (g z))
  · have hinv : ((c⁻¹ : ℝ) : EReal) * ⨅ z : E, ((c * dist z y ^ p : ℝ) : EReal) - g z ≤
        ⨅ z : E, ((dist z y ^ p : ℝ) : EReal) - ((c⁻¹ : ℝ) : EReal) * g z := by
      refine le_iInf fun z ↦ ?_
      have hle := mul_le_mul_of_nonneg_left
        (iInf_le (fun w : E ↦ ((c * dist w y ^ p : ℝ) : EReal) - g w) z) hcinv0
      have hres := coe_mul_sub_coe_inv_mul_ereal (a := c⁻¹) (b := c * dist z y ^ p)
        (inv_pos.2 hc) (((c⁻¹ : ℝ) : EReal) * g z)
      rw [inv_inv, coe_mul_coe_inv_mul_ereal hc (g z), inv_mul_cancel_left₀ hc.ne'] at hres
      exact hle.trans_eq hres
    calc ⨅ z : E, ((c * dist z y ^ p : ℝ) : EReal) - g z
        = (c : EReal) * (((c⁻¹ : ℝ) : EReal) *
            ⨅ z : E, ((c * dist z y ^ p : ℝ) : EReal) - g z) :=
          (coe_mul_coe_inv_mul_ereal hc _).symm
      _ ≤ (c : EReal) * ⨅ z : E, ((dist z y ^ p : ℝ) : EReal) - ((c⁻¹ : ℝ) : EReal) * g z :=
          mul_le_mul_of_nonneg_left hinv hc0

/-- Upper semicontinuity of the `p`-Legendre transform (`0 ≤ p`). -/
theorem upperSemicontinuous_pLegendreTransform {p : ℝ} (hp : 0 ≤ p) (f : E → EReal) :
    UpperSemicontinuous (pLegendreTransform p f) := by
  refine TauCeti.upperSemicontinuous_cTransform_of_continuous (fun x ↦ ?_) f
  exact (continuous_const.dist continuous_id).rpow_const fun y ↦ by
    by_cases h : dist x y = 0
    · exact Or.inr hp
    · exact Or.inl h

/-- Borel measurability of the `p`-Legendre transform (`0 ≤ p`). -/
theorem measurable_pLegendreTransform [MeasurableSpace E] [OpensMeasurableSpace E]
    {p : ℝ} (hp : 0 ≤ p) (f : E → EReal) :
    Measurable (pLegendreTransform p f) :=
  (upperSemicontinuous_pLegendreTransform hp f).measurable

/-- A function `g : E → ℝ ∪ {-∞}` (modeled in `EReal`) is `d^p`-concave when it is the
`p`-Legendre transform of some `f : E → ℝ ∪ {-∞}` not identically `-∞`. -/
def IsDPConcave (p : ℝ) (g : E → EReal) : Prop :=
  ∃ f : E → EReal, (∀ x, f x ≠ ⊤) ∧ (∃ x, f x ≠ ⊥) ∧ g = pLegendreTransform p f

theorem isDPConcave_def (p : ℝ) (g : E → EReal) :
    IsDPConcave p g ↔
      ∃ f : E → EReal, (∀ x, f x ≠ ⊤) ∧ (∃ x, f x ≠ ⊥) ∧ g = pLegendreTransform p f := by
  rw [IsDPConcave]

theorem isDPConcave_pLegendreTransform (p : ℝ) {f : E → EReal}
    (htop : ∀ x, f x ≠ ⊤) (hbot : ∃ x, f x ≠ ⊥) :
    IsDPConcave p (pLegendreTransform p f) :=
  ⟨f, htop, hbot, rfl⟩

/-- If `g` avoids `⊤` and is not identically `⊥`, then `g` is `d^p`-concave iff it is fixed by
the double `p`-Legendre transform (which then satisfies `IsCConcave`). -/
theorem isDPConcave_iff_double_of_exists_ne_bot (p : ℝ) {g : E → EReal}
    (hg_top : ∀ x, g x ≠ ⊤) (hg_bot : ∃ x, g x ≠ ⊥) :
    IsDPConcave p g ↔ pLegendreTransform p (pLegendreTransform p g) = g := by
  constructor
  · rintro ⟨f, _, _, rfl⟩
    exact triple_pLegendreTransform p f
  · intro h
    refine ⟨pLegendreTransform p g, fun y ↦ pLegendreTransform_ne_top p hg_bot.choose_spec y,
      ?_, h.symm⟩
    by_contra hall
    push Not at hall
    have htop : pLegendreTransform p (pLegendreTransform p g) = fun _ ↦ ⊤ := by
      ext x
      rw [pLegendreTransform_apply]
      simp [hall]
    obtain ⟨x₀, hx₀⟩ := hg_bot
    have h' := congrFun (htop ▸ h) x₀
    exact hg_top x₀ h'.symm

/-- Every `d^p`-concave function is `TauCeti.IsCConcave` for the cost `dist ^ p`. -/
theorem IsDPConcave.isCConcave {p : ℝ} {g : E → EReal} (hg : IsDPConcave p g) :
    TauCeti.IsCConcave (fun z : E × E ↦ dist z.1 z.2 ^ p) g := by
  obtain ⟨f, _, _, rfl⟩ := hg
  rw [pLegendreTransform_eq_cTransformSymm]
  exact TauCeti.isCConcave_cTransformSymm _ f

end PTransform

section Normalization

variable {E : Type*} [MetricSpace E] [MeasurableSpace E]

/-- Given measurable representatives `a₀, b₀ : E → ℝ` and negligible sets `M, N` such that
`a₀ x + b₀ y ≤ dist x y ^ p` off `M` and `N`, setting them to `-∞` on measurable full-null
enclosures produces normalized Borel `EReal` representatives feasible everywhere on `E × E`. -/
theorem normalize_feasible_of_null_compl {p : ℝ} {μ ν : Measure E}
    {a₀ b₀ : E → ℝ} (ha₀ : Measurable a₀) (hb₀ : Measurable b₀)
    {M N : Set E} (hM : μ M = 0) (hN : ν N = 0)
    (hfeas : ∀ x ∉ M, ∀ y ∉ N, a₀ x + b₀ y ≤ dist x y ^ p) :
    ∃ a b : E → EReal, Measurable a ∧ Measurable b ∧
      (∀ x, a x ≠ ⊤) ∧ (∀ y, b y ≠ ⊤) ∧
      (a =ᵐ[μ] fun x ↦ (a₀ x : EReal)) ∧
      (b =ᵐ[ν] fun y ↦ (b₀ y : EReal)) ∧
      ∀ x y : E, a x + b y ≤ ((dist x y ^ p : ℝ) : EReal) := by
  classical
  set M' := toMeasurable μ M
  set N' := toMeasurable ν N
  have hM'_meas : MeasurableSet M' := measurableSet_toMeasurable μ M
  have hN'_meas : MeasurableSet N' := measurableSet_toMeasurable ν N
  have hM' : μ M' = 0 := by change μ (toMeasurable μ M) = 0; rw [measure_toMeasurable, hM]
  have hN' : ν N' = 0 := by change ν (toMeasurable ν N) = 0; rw [measure_toMeasurable, hN]
  let a : E → EReal := fun x ↦ if x ∈ M' then ⊥ else (a₀ x : EReal)
  let b : E → EReal := fun y ↦ if y ∈ N' then ⊥ else (b₀ y : EReal)
  refine ⟨a, b, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Measurable.ite hM'_meas measurable_const (measurable_coe_real_ereal.comp ha₀)
  · exact Measurable.ite hN'_meas measurable_const (measurable_coe_real_ereal.comp hb₀)
  · intro x
    dsimp [a]
    split_ifs <;> simp
  · intro y
    dsimp [b]
    split_ifs <;> simp
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 hM'] with x hx
    simp [a, hx]
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN'] with y hy
    simp [b, hy]
  · intro x y
    by_cases hx : x ∈ M' <;> by_cases hy : y ∈ N' <;> simp only [a, b, hx, hy, ↓reduceIte]
    · simp
    · simp
    · simp
    · have hxM : x ∉ M := fun h ↦ hx (subset_toMeasurable μ M h)
      have hyN : y ∉ N := fun h ↦ hy (subset_toMeasurable ν N h)
      rw [← EReal.coe_add, EReal.coe_le_coe_iff]
      exact hfeas x hxM y hyN

/-- Extracting a product of full-measure sets `Mᶜ ×ˢ Nᶜ` from `(μ ⊗ ν)`-almost everywhere
feasibility `a₀ x + b₀ y ≤ dist x y ^ p` on a Polish metric space. -/
theorem exists_null_compl_feasible_of_ae_prod [PolishSpace E] [BorelSpace E]
    {p : ℝ} (hp : 0 ≤ p) {μ ν : Measure E} [IsFiniteMeasure ν]
    {a₀ b₀ : E → ℝ} (ha₀ : AEMeasurable a₀ μ) (hb₀ : AEMeasurable b₀ ν)
    (hae : ∀ᵐ z ∂(μ.prod ν), a₀ z.1 + b₀ z.2 ≤ dist z.1 z.2 ^ p) :
    ∃ M N : Set E, MeasurableSet M ∧ MeasurableSet N ∧ μ M = 0 ∧ ν N = 0 ∧
      ∀ x ∉ M, ∀ y ∉ N, a₀ x + b₀ y ≤ dist x y ^ p := by
  let a₁ := ha₀.mk a₀
  let b₁ := hb₀.mk b₀
  have ha₁ : Measurable a₁ := ha₀.measurable_mk
  have hb₁ : Measurable b₁ := hb₀.measurable_mk
  let f : E → E × ℝ := fun x ↦ (x, a₁ x)
  let g : E → E × ℝ := fun y ↦ (y, b₁ y)
  have hf : Measurable f := measurable_id.prodMk ha₁
  have hg : Measurable g := measurable_id.prodMk hb₁
  let μ' : Measure (E × ℝ) := μ.map f
  let ν' : Measure (E × ℝ) := ν.map g
  let Ma : Set E := toMeasurable μ {x | a₀ x ≠ a₁ x} ∪ f ⁻¹' (Measure.support μ')ᶜ
  let Nb : Set E := toMeasurable ν {y | b₀ y ≠ b₁ y} ∪ g ⁻¹' (Measure.support ν')ᶜ
  have hMa_meas : MeasurableSet Ma :=
    (measurableSet_toMeasurable _ _).union (hf Measure.isClosed_support.measurableSet.compl)
  have hNb_meas : MeasurableSet Nb :=
    (measurableSet_toMeasurable _ _).union (hg Measure.isClosed_support.measurableSet.compl)
  have hMa_null : μ Ma = 0 := by
    refine measure_union_null ?_ ?_
    · rw [measure_toMeasurable]
      exact ae_iff.1 ha₀.ae_eq_mk
    · rw [← Measure.map_apply hf Measure.isClosed_support.measurableSet.compl]
      exact Measure.measure_compl_support
  have hNb_null : ν Nb = 0 := by
    refine measure_union_null ?_ ?_
    · rw [measure_toMeasurable]
      exact ae_iff.1 hb₀.ae_eq_mk
    · rw [← Measure.map_apply hg Measure.isClosed_support.measurableSet.compl]
      exact Measure.measure_compl_support
  refine ⟨Ma, Nb, hMa_meas, hNb_meas, hMa_null, hNb_null, ?_⟩
  intro x hx y hy
  have hax : a₀ x = a₁ x := by
    by_contra hne
    exact hx (Or.inl (subset_toMeasurable _ _ hne))
  have hby : b₀ y = b₁ y := by
    by_contra hne
    exact hy (Or.inl (subset_toMeasurable _ _ hne))
  have hfx : f x ∈ Measure.support μ' := by
    by_contra hmem
    exact hx (Or.inr hmem)
  have hgy : g y ∈ Measure.support ν' := by
    by_contra hmem
    exact hy (Or.inr hmem)
  rw [hax, hby]
  by_contra! hgt
  let F : (E × ℝ) × (E × ℝ) → ℝ := fun w ↦ w.1.2 + w.2.2 - dist w.1.1 w.2.1 ^ p
  have hF : Continuous F := by
    refine (continuous_snd.comp continuous_fst).add (continuous_snd.comp continuous_snd) |>.sub ?_
    exact ((continuous_fst.comp continuous_fst).dist
      (continuous_fst.comp continuous_snd)).rpow_const fun w ↦ by
        by_cases h : dist w.1.1 w.2.1 = 0
        · exact Or.inr hp
        · exact Or.inl h
  have hF_pos : 0 < F (f x, g y) := sub_pos.2 hgt
  have hopen : IsOpen {w : (E × ℝ) × (E × ℝ) | 0 < F w} := isOpen_lt continuous_const hF
  obtain ⟨U, V, hU_open, hV_open, hxU, hyV, hUV⟩ :=
    isOpen_prod_iff.1 hopen (f x) (g y) hF_pos
  have hμU : 0 < μ' U := (Measure.mem_support_iff_forall (f x)).1 hfx U (hU_open.mem_nhds hxU)
  have hνV : 0 < ν' V := (Measure.mem_support_iff_forall (g y)).1 hgy V (hV_open.mem_nhds hyV)
  have hprod_pos : 0 < (μ'.prod ν') (U ×ˢ V) := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_pos hμU.ne' hνV.ne'
  have hmap_prod : (μ.prod ν).map (Prod.map f g) = μ'.prod ν' :=
    (Measure.map_prod_map μ ν hf hg).symm
  have hbad_null : (μ'.prod ν') {w : (E × ℝ) × (E × ℝ) | 0 < F w} = 0 := by
    rw [← hmap_prod, Measure.map_apply (hf.prodMap hg) hopen.measurableSet]
    have hae₁ : ∀ᵐ z ∂(μ.prod ν), a₀ z.1 = a₁ z.1 :=
      QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst ha₀.ae_eq_mk
    have hae₂ : ∀ᵐ z ∂(μ.prod ν), b₀ z.2 = b₁ z.2 :=
      QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd hb₀.ae_eq_mk
    have hae_le : ∀ᵐ z ∂(μ.prod ν), ¬ 0 < F (Prod.map f g z) := by
      filter_upwards [hae, hae₁, hae₂] with z hz hz1 hz2
      change ¬ 0 < (a₁ z.1 + b₁ z.2 - dist z.1 z.2 ^ p)
      rw [← hz1, ← hz2, not_lt, sub_nonpos]
      exact hz
    have hset : Prod.map f g ⁻¹' {w | 0 < F w} =
        {z : E × E | ¬¬0 < F (Prod.map f g z)} := by
      ext z
      simp
    rw [hset]
    exact ae_iff.1 hae_le
  have hUV_zero : (μ'.prod ν') (U ×ˢ V) = 0 := measure_mono_null hUV hbad_null
  exact hprod_pos.ne' hUV_zero

/-- Full normalization from a `(μ ⊗ ν)`-almost everywhere feasible pair `(a₀, b₀)` of integrable
real functions: produces Borel `EReal` functions equal a.e. to `a₀, b₀`, avoiding `⊤` everywhere,
and satisfying `a x + b y ≤ d(x, y)^p` for all `x, y : E`. -/
theorem normalize_feasible_of_ae_prod [PolishSpace E] [BorelSpace E]
    {p : ℝ} (hp : 0 ≤ p) {μ ν : Measure E} [IsFiniteMeasure ν]
    {a₀ b₀ : E → ℝ} (ha₀ : Integrable a₀ μ) (hb₀ : Integrable b₀ ν)
    (hae : ∀ᵐ z ∂(μ.prod ν), a₀ z.1 + b₀ z.2 ≤ dist z.1 z.2 ^ p) :
    ∃ a b : E → EReal, Measurable a ∧ Measurable b ∧
      (∀ x, a x ≠ ⊤) ∧ (∀ y, b y ≠ ⊤) ∧
      (a =ᵐ[μ] fun x ↦ (a₀ x : EReal)) ∧
      (b =ᵐ[ν] fun y ↦ (b₀ y : EReal)) ∧
      ∀ x y : E, a x + b y ≤ ((dist x y ^ p : ℝ) : EReal) := by
  have hma := ha₀.aestronglyMeasurable
  have hmb := hb₀.aestronglyMeasurable
  let a₁ := hma.mk a₀
  let b₁ := hmb.mk b₀
  have ha₁_meas : Measurable a₁ := hma.stronglyMeasurable_mk.measurable
  have hb₁_meas : Measurable b₁ := hmb.stronglyMeasurable_mk.measurable
  have hae₁ : ∀ᵐ z ∂(μ.prod ν), a₁ z.1 + b₁ z.2 ≤ dist z.1 z.2 ^ p := by
    have h1 : ∀ᵐ z ∂(μ.prod ν), a₀ z.1 = a₁ z.1 :=
      QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst hma.ae_eq_mk
    have h2 : ∀ᵐ z ∂(μ.prod ν), b₀ z.2 = b₁ z.2 :=
      QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd hmb.ae_eq_mk
    filter_upwards [hae, h1, h2] with z hz hz1 hz2
    rwa [← hz1, ← hz2]
  obtain ⟨M, N, _, _, hM, hN, hfeas⟩ :=
    exists_null_compl_feasible_of_ae_prod hp ha₁_meas.aemeasurable hb₁_meas.aemeasurable hae₁
  obtain ⟨a, b, ha_meas, hb_meas, ha_top, hb_top, ha_ae, hb_ae, hab⟩ :=
    normalize_feasible_of_null_compl ha₁_meas hb₁_meas hM hN hfeas
  refine ⟨a, b, ha_meas, hb_meas, ha_top, hb_top, ?_, ?_, hab⟩
  · filter_upwards [ha_ae, hma.ae_eq_mk] with x hx1 hx2
    rw [hx1, hx2]
  · filter_upwards [hb_ae, hmb.ae_eq_mk] with y hy1 hy2
    rw [hy1, hy2]

end Normalization

section KantorovichDuality

variable {E : Type*} [MetricSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]

/-- **Weak Kantorovich duality** for everywhere dual-feasible integrable real potentials. -/
theorem kantorovichDualValue_le_wassersteinDist_rpow {p : ℝ} (hp : 0 < p)
    {μ ν : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : TauCeti.HasFiniteMoment (ENNReal.ofReal p) μ)
    (hν : TauCeti.HasFiniteMoment (ENNReal.ofReal p) ν)
    {a b : E → ℝ} (ha : Integrable a μ) (hb : Integrable b ν)
    (hfeas : ∀ x y : E, a x + b y ≤ dist x y ^ p) :
    ∫ x, a x ∂μ + ∫ y, b y ∂ν ≤ wassersteinDist p μ ν ^ p := by
  have htr := transportCost_dist_rpow_ne_top hp hμ hν
  have hdf : TauCeti.DualFeasible
      (fun z : E × E ↦ ((edist z.1 z.2 ^ p : ℝ≥0∞) : EReal)) a b :=
    TauCeti.dualFeasible_iff_ofReal_add_le.2 fun x y ↦ by
      dsimp only
      rw [edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg hp.le]
      exact ENNReal.ofReal_le_ofReal (hfeas x y)
  rw [wassersteinDist_rpow_eq_toReal_transportCost hp,
    ← TauCeti.kantorovichDualValue_def μ ν a b]
  exact hdf.kantorovichDualValue_le_toReal_transportCost htr ha hb

/-- **Weak Kantorovich duality** for `(μ ⊗ ν)`-almost everywhere dual-feasible integrable real
potentials. -/
theorem kantorovichDualValue_le_wassersteinDist_rpow_of_ae {p : ℝ} (hp : 0 < p)
    {μ ν : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : TauCeti.HasFiniteMoment (ENNReal.ofReal p) μ)
    (hν : TauCeti.HasFiniteMoment (ENNReal.ofReal p) ν)
    {a b : E → ℝ} (ha : Integrable a μ) (hb : Integrable b ν)
    (hae : ∀ᵐ z ∂(μ.prod ν), a z.1 + b z.2 ≤ dist z.1 z.2 ^ p) :
    ∫ x, a x ∂μ + ∫ y, b y ∂ν ≤ wassersteinDist p μ ν ^ p := by
  obtain ⟨M, N, _, _, hM, hN, hfeas⟩ :=
    exists_null_compl_feasible_of_ae_prod hp.le ha.aestronglyMeasurable.aemeasurable
      hb.aestronglyMeasurable.aemeasurable hae
  have htr := transportCost_dist_rpow_ne_top hp hμ hν
  have hA : μ Mᶜᶜ = 0 := by rwa [compl_compl]
  have hB : ν Nᶜᶜ = 0 := by rwa [compl_compl]
  have hle := TauCeti.ofReal_kantorovichDualValue_le_transportCost_of_null_compl
    (c := fun z : E × E ↦ edist z.1 z.2 ^ p) hA hB ha hb fun x hx y hy ↦ by
      dsimp only
      rw [edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg hp.le]
      exact ENNReal.ofReal_le_ofReal (hfeas x hx y hy)
  rw [TauCeti.kantorovichDualValue_def] at hle
  rw [wassersteinDist_rpow_eq_toReal_transportCost hp]
  exact (ENNReal.ofReal_le_iff_le_toReal htr).1 hle

/-- **Weak Kantorovich duality for `EReal`-valued potentials** that avoid `⊤` everywhere, avoid
`⊥` almost everywhere, have integrable `.toReal` parts, and satisfy `a x + b y ≤ d(x, y)^p`
pointwise. -/
theorem kantorovichDualValue_ereal_le_wassersteinDist_rpow {p : ℝ} (hp : 0 < p)
    {μ ν : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : TauCeti.HasFiniteMoment (ENNReal.ofReal p) μ)
    (hν : TauCeti.HasFiniteMoment (ENNReal.ofReal p) ν)
    {a b : E → EReal} (ha_top : ∀ x, a x ≠ ⊤) (hb_top : ∀ y, b y ≠ ⊤)
    (ha_bot : ∀ᵐ x ∂μ, a x ≠ ⊥) (hb_bot : ∀ᵐ y ∂ν, b y ≠ ⊥)
    (ha_int : Integrable (fun x ↦ (a x).toReal) μ)
    (hb_int : Integrable (fun y ↦ (b y).toReal) ν)
    (hfeas : ∀ x y : E, a x + b y ≤ ((dist x y ^ p : ℝ) : EReal)) :
    ∫ x, (a x).toReal ∂μ + ∫ y, (b y).toReal ∂ν ≤ wassersteinDist p μ ν ^ p := by
  have htr := transportCost_dist_rpow_ne_top hp hμ hν
  set A : Set E := {x | a x ≠ ⊥}
  set B : Set E := {y | b y ≠ ⊥}
  have hA : μ Aᶜ = 0 := ae_iff.1 ha_bot
  have hB : ν Bᶜ = 0 := ae_iff.1 hb_bot
  have hle := TauCeti.ofReal_kantorovichDualValue_le_transportCost_of_null_compl
    (c := fun z : E × E ↦ edist z.1 z.2 ^ p) hA hB ha_int hb_int fun x hx y hy ↦ by
      have hax : ((a x).toReal : EReal) = a x := EReal.coe_toReal (ha_top x) hx
      have hby : ((b y).toReal : EReal) = b y := EReal.coe_toReal (hb_top y) hy
      have hxy : (((a x).toReal + (b y).toReal : ℝ) : EReal) ≤ ((dist x y ^ p : ℝ) : EReal) := by
        rw [EReal.coe_add, hax, hby]
        exact hfeas x y
      dsimp only
      rw [edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg hp.le]
      exact ENNReal.ofReal_le_ofReal (EReal.coe_le_coe_iff.1 hxy)
  rw [TauCeti.kantorovichDualValue_def] at hle
  rw [wassersteinDist_rpow_eq_toReal_transportCost hp]
  exact (ENNReal.ofReal_le_iff_le_toReal htr).1 hle

/-- **Strong Kantorovich duality over bounded continuous potentials `C_b(E)`** for `μ, ν ∈ 𝒫_p(E)`
(`p > 0`). -/
theorem wassersteinDist_rpow_eq_sSup_boundedContinuous {p : ℝ} (hp : 0 < p)
    (μ ν : ProbabilityMeasure E)
    (hμ : TauCeti.HasFiniteMoment (ENNReal.ofReal p) (μ : Measure E))
    (hν : TauCeti.HasFiniteMoment (ENNReal.ofReal p) (ν : Measure E)) :
    wassersteinDist p (μ : Measure E) (ν : Measure E) ^ p =
      sSup {r : ℝ | ∃ a b : E →ᵇ ℝ,
        (∀ x y : E, a x + b y ≤ dist x y ^ p) ∧
        r = ∫ x, a x ∂(μ : Measure E) + ∫ y, b y ∂(ν : Measure E)} := by
  set S : Set ℝ := {r : ℝ | ∃ a b : E →ᵇ ℝ,
    (∀ x y : E, a x + b y ≤ dist x y ^ p) ∧
    r = ∫ x, a x ∂(μ : Measure E) + ∫ y, b y ∂(ν : Measure E)}
  have hS_ne : S.Nonempty := ⟨0, 0, 0, fun _ _ ↦ by simpa using Real.rpow_nonneg dist_nonneg _,
    by simp⟩
  have hS_ub : ∀ r ∈ S, r ≤ wassersteinDist p (μ : Measure E) (ν : Measure E) ^ p := by
    rintro r ⟨a, b, hab, rfl⟩
    exact kantorovichDualValue_le_wassersteinDist_rpow hp hμ hν
      (a.integrable (μ : Measure E)) (b.integrable (ν : Measure E)) hab
  have hS_bdd : BddAbove S := ⟨wassersteinDist p (μ : Measure E) (ν : Measure E) ^ p, hS_ub⟩
  refine le_antisymm ?_ (csSup_le hS_ne hS_ub)
  have hc_lsc : LowerSemicontinuous (fun z : E × E ↦ edist z.1 z.2 ^ p) :=
    (ENNReal.continuous_rpow_const.comp continuous_edist).lowerSemicontinuous
  have hLUB := TauCeti.isLUB_ofReal_kantorovichDualValue_boundedContinuous_of_lowerSemicontinuous
    (μ := (μ : Measure E)) (ν := (ν : Measure E)) hc_lsc
  have hle_enn : TauCeti.transportCost (fun z : E × E ↦ edist z.1 z.2 ^ p)
      (μ : Measure E) (ν : Measure E) ≤ ENNReal.ofReal (sSup S) := by
    refine hLUB.2 ?_
    rintro r ⟨φ, ψ, hfeas, rfl⟩
    have hfeas' : ∀ x y : E, φ x + ψ y ≤ dist x y ^ p := by
      intro x y
      have hxy := TauCeti.dualFeasible_iff_ofReal_add_le.1 hfeas x y
      dsimp only at hxy
      rw [edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg hp.le] at hxy
      exact (ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg dist_nonneg _)).1 hxy
    have hmem : (TauCeti.kantorovichDualValue (μ : Measure E) (ν : Measure E) φ ψ) ∈ S :=
      ⟨φ, ψ, hfeas', TauCeti.kantorovichDualValue_def _ _ _ _⟩
    exact ENNReal.ofReal_le_ofReal (le_csSup hS_bdd hmem)
  rw [wassersteinDist_rpow_eq_toReal_transportCost hp]
  have hsSup_nonneg : 0 ≤ sSup S :=
    le_csSup hS_bdd ⟨0, 0, fun _ _ ↦ by simpa using Real.rpow_nonneg dist_nonneg _, by simp⟩
  exact ENNReal.toReal_le_of_le_ofReal hsSup_nonneg hle_enn

/-- **Strong Kantorovich duality over `(μ ⊗ ν)`-a.e. feasible integrable pairs** for
`μ, ν ∈ 𝒫_p(E)` (`p > 0`). -/
theorem wassersteinDist_rpow_eq_sSup_integrable_ae {p : ℝ} (hp : 0 < p)
    (μ ν : ProbabilityMeasure E)
    (hμ : TauCeti.HasFiniteMoment (ENNReal.ofReal p) (μ : Measure E))
    (hν : TauCeti.HasFiniteMoment (ENNReal.ofReal p) (ν : Measure E)) :
    wassersteinDist p (μ : Measure E) (ν : Measure E) ^ p =
      sSup {r : ℝ | ∃ a b : E → ℝ, Integrable a (μ : Measure E) ∧
        Integrable b (ν : Measure E) ∧
        (∀ᵐ z ∂((μ : Measure E).prod (ν : Measure E)), a z.1 + b z.2 ≤ dist z.1 z.2 ^ p) ∧
        r = ∫ x, a x ∂(μ : Measure E) + ∫ y, b y ∂(ν : Measure E)} := by
  set S : Set ℝ := {r : ℝ | ∃ a b : E → ℝ, Integrable a (μ : Measure E) ∧
    Integrable b (ν : Measure E) ∧
    (∀ᵐ z ∂((μ : Measure E).prod (ν : Measure E)), a z.1 + b z.2 ≤ dist z.1 z.2 ^ p) ∧
    r = ∫ x, a x ∂(μ : Measure E) + ∫ y, b y ∂(ν : Measure E)}
  have hS_bdd : BddAbove S := ⟨wassersteinDist p (μ : Measure E) (ν : Measure E) ^ p, by
    rintro r ⟨a, b, ha, hb, hae, rfl⟩
    exact kantorovichDualValue_le_wassersteinDist_rpow_of_ae hp hμ hν ha hb hae⟩
  refine le_antisymm ?_ ?_
  · rw [wassersteinDist_rpow_eq_sSup_boundedContinuous hp μ ν hμ hν]
    refine csSup_le ⟨0, 0, 0, fun _ _ ↦ by simpa using Real.rpow_nonneg dist_nonneg _, by simp⟩ ?_
    rintro r ⟨a, b, hab, rfl⟩
    refine le_csSup hS_bdd ⟨a, b, a.integrable (μ : Measure E), b.integrable (ν : Measure E),
      .of_forall fun z ↦ hab z.1 z.2, rfl⟩
  · refine csSup_le ⟨0, fun _ ↦ 0, fun _ ↦ 0, integrable_zero _ _ _, integrable_zero _ _ _,
      .of_forall fun z ↦ by simpa using Real.rpow_nonneg dist_nonneg _, by simp⟩ ?_
    rintro r ⟨a, b, ha, hb, hae, rfl⟩
    exact kantorovichDualValue_le_wassersteinDist_rpow_of_ae hp hμ hν ha hb hae

/-- Equivalence between the bounded continuous and `L¹` (`μ ⊗ ν`-a.e. feasible) Kantorovich
dual suprema. -/
theorem sSup_boundedContinuous_eq_sSup_integrable_ae {p : ℝ} (hp : 0 < p)
    (μ ν : ProbabilityMeasure E)
    (hμ : TauCeti.HasFiniteMoment (ENNReal.ofReal p) (μ : Measure E))
    (hν : TauCeti.HasFiniteMoment (ENNReal.ofReal p) (ν : Measure E)) :
    sSup {r : ℝ | ∃ a b : E →ᵇ ℝ,
        (∀ x y : E, a x + b y ≤ dist x y ^ p) ∧
        r = ∫ x, a x ∂(μ : Measure E) + ∫ y, b y ∂(ν : Measure E)} =
      sSup {r : ℝ | ∃ a b : E → ℝ, Integrable a (μ : Measure E) ∧
        Integrable b (ν : Measure E) ∧
        (∀ᵐ z ∂((μ : Measure E).prod (ν : Measure E)), a z.1 + b z.2 ≤ dist z.1 z.2 ^ p) ∧
        r = ∫ x, a x ∂(μ : Measure E) + ∫ y, b y ∂(ν : Measure E)} := by
  rw [← wassersteinDist_rpow_eq_sSup_boundedContinuous hp μ ν hμ hν,
    ← wassersteinDist_rpow_eq_sSup_integrable_ae hp μ ν hμ hν]

/-- **Existence of conjugate optimal Kantorovich potentials**: for `μ, ν ∈ 𝒫_p(E)` (`p > 0`),
there exist Borel `a, b : E → ℝ ∪ {-∞}` that are mutually `p`-Legendre conjugate
(`b = a^{[p*]}` and `a = b^{[p*]}`), `μ`-a.e. and `ν`-a.e. finite with integrable real parts,
realizing `W_p(μ, ν)^p = ∫ a dμ + ∫ b dν`. -/
theorem exists_optimal_kantorovich_potentials {p : ℝ} (hp : 0 < p)
    (μ ν : ProbabilityMeasure E)
    (hμ : TauCeti.HasFiniteMoment (ENNReal.ofReal p) (μ : Measure E))
    (hν : TauCeti.HasFiniteMoment (ENNReal.ofReal p) (ν : Measure E)) :
    ∃ a b : E → EReal, Measurable a ∧ Measurable b ∧
      b = pLegendreTransform p a ∧ a = pLegendreTransform p b ∧
      (∀ x, a x ≠ ⊤) ∧ (∀ y, b y ≠ ⊤) ∧
      (∀ᵐ x ∂(μ : Measure E), a x ≠ ⊥) ∧ (∀ᵐ y ∂(ν : Measure E), b y ≠ ⊥) ∧
      Integrable (fun x ↦ (a x).toReal) (μ : Measure E) ∧
      Integrable (fun y ↦ (b y).toReal) (ν : Measure E) ∧
      wassersteinDist p (μ : Measure E) (ν : Measure E) ^ p =
        ∫ x, (a x).toReal ∂(μ : Measure E) + ∫ y, (b y).toReal ∂(ν : Measure E) := by
  obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure (μ : Measure E)
  set C : ℝ := (ENNReal.LpAddConst (ENNReal.ofReal p)⁻¹).toReal
  let cX : E → ℝ := fun x ↦ C * dist x₀ x ^ p
  let cY : E → ℝ := fun y ↦ C * dist x₀ y ^ p
  obtain ⟨u₁, hu₁⟩ := (hasFiniteMoment_iff_exists_integrable_dist_rpow hp).1 hμ
  obtain ⟨u₂, hu₂⟩ := (hasFiniteMoment_iff_exists_integrable_dist_rpow hp).1 hν
  have hcX : Integrable cX (μ : Measure E) :=
    (integrable_dist_rpow_of_exists hp.le hu₁ x₀).const_mul C
  have hcY : Integrable cY (ν : Measure E) :=
    (integrable_dist_rpow_of_exists hp.le hu₂ x₀).const_mul C
  have hle : ∀ x y : E, edist x y ^ p ≤ ENNReal.ofReal (cX x + cY y) := by
    intro x y
    have htri := TauCeti.edist_rpow_le_mul_edist_rpow_add_mul_edist_rpow hp.le x₀ x y
    refine htri.trans_eq ?_
    rw [ENNReal.ofReal_add (mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg dist_nonneg _))
        (mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg dist_nonneg _)),
      ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (ENNReal.LpAddConst_lt_top _).ne,
      ← ENNReal.ofReal_rpow_of_nonneg dist_nonneg hp.le,
      ← ENNReal.ofReal_rpow_of_nonneg dist_nonneg hp.le,
      ← edist_dist, ← edist_dist]
  have hc_lsc : LowerSemicontinuous (fun z : E × E ↦ edist z.1 z.2 ^ p) :=
    (ENNReal.continuous_rpow_const.comp continuous_edist).lowerSemicontinuous
  obtain ⟨φ, ψ, A, B, _, _, hμA, hνB, hφ_int, hψ_int, hfeas, hval⟩ :=
    TauCeti.exists_kantorovichDualValue_eq_of_le_add hc_lsc hcX hcY hle
  classical
  have hAae : ∀ᵐ x ∂(μ : Measure E), x ∈ A := by
    rw [ae_iff]
    exact hμA
  have hBae : ∀ᵐ y ∂(ν : Measure E), y ∈ B := by
    rw [ae_iff]
    exact hνB
  obtain ⟨x₁, hx₁⟩ := hAae.exists
  obtain ⟨y₁, hy₁⟩ := hBae.exists
  let a₀ : E → EReal := fun x ↦ if x ∈ A then (φ x : EReal) else ⊥
  let b₀ : E → EReal := fun y ↦ if y ∈ B then (ψ y : EReal) else ⊥
  let b : E → EReal := pLegendreTransform p a₀
  let a : E → EReal := pLegendreTransform p b
  have hb_meas : Measurable b := measurable_pLegendreTransform hp.le a₀
  have ha_meas : Measurable a := measurable_pLegendreTransform hp.le b
  have ha_conj : b = pLegendreTransform p a := (triple_pLegendreTransform p a₀).symm
  have hb_top : ∀ y, b y ≠ ⊤ := fun y ↦ pLegendreTransform_ne_top p (x := x₁) (by simp [a₀, hx₁]) y
  have hb₀_le_b : b₀ ≤ b := by
    intro y
    dsimp [b₀]
    split_ifs with hy
    · dsimp [b]
      rw [pLegendreTransform_apply]
      refine le_iInf (α := EReal) fun x ↦ ?_
      dsimp [a₀]
      split_ifs with hx
      · rw [EReal.le_sub_iff_add_le (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _)),
          ← EReal.coe_add]
        have hxy := hfeas x hx y hy
        dsimp only at hxy
        rw [edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg hp.le, add_comm] at hxy
        exact EReal.coe_le_coe_iff.2
          ((ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg dist_nonneg _)).1 hxy)
      · simp
    · exact bot_le
  have hy₁_bot : b y₁ ≠ ⊥ := by
    have hle₁ : (ψ y₁ : EReal) ≤ b y₁ := by simpa [b₀, hy₁] using hb₀_le_b y₁
    exact ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe _) hle₁)
  have ha_top : ∀ x, a x ≠ ⊤ := fun x ↦ pLegendreTransform_ne_top p hy₁_bot x
  have ha₀_le_a : a₀ ≤ a := le_double_pLegendreTransform p a₀
  have hφ_le_a : ∀ x ∈ A, a x ≠ ⊥ ∧ φ x ≤ (a x).toReal := by
    intro x hx
    have hle_x : (φ x : EReal) ≤ a x := by simpa [a₀, hx] using ha₀_le_a x
    have hbot_x : a x ≠ ⊥ := ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe _) hle_x)
    refine ⟨hbot_x, ?_⟩
    rw [← EReal.coe_le_coe_iff, EReal.coe_toReal (ha_top x) hbot_x]
    exact hle_x
  have hψ_le_b : ∀ y ∈ B, b y ≠ ⊥ ∧ ψ y ≤ (b y).toReal := by
    intro y hy
    have hle_y : (ψ y : EReal) ≤ b y := by simpa [b₀, hy] using hb₀_le_b y
    have hbot_y : b y ≠ ⊥ := ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe _) hle_y)
    refine ⟨hbot_y, ?_⟩
    rw [← EReal.coe_le_coe_iff, EReal.coe_toReal (hb_top y) hbot_y]
    exact hle_y
  have ha_bot : ∀ᵐ x ∂(μ : Measure E), a x ≠ ⊥ := hAae.mono fun x hx ↦ (hφ_le_a x hx).1
  have hb_bot : ∀ᵐ y ∂(ν : Measure E), b y ≠ ⊥ := hBae.mono fun y hy ↦ (hψ_le_b y hy).1
  have ha_upper : ∀ x ∈ A, (a x).toReal ≤ dist x y₁ ^ p - (b y₁).toReal := by
    intro x hx
    have hle1 : a x ≤ ((dist x y₁ ^ p : ℝ) : EReal) - b y₁ := by
      simpa only [dist_comm] using pLegendreTransform_le p b y₁ x
    have hax : ((a x).toReal : EReal) = a x := EReal.coe_toReal (ha_top x) (hφ_le_a x hx).1
    have hby : ((b y₁).toReal : EReal) = b y₁ := EReal.coe_toReal (hb_top y₁) hy₁_bot
    rw [← hax, ← hby, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hle1
    exact hle1
  have hb_upper : ∀ y ∈ B, (b y).toReal ≤ dist x₁ y ^ p - (a x₁).toReal := by
    intro y hy
    have hle1 : b y ≤ ((dist x₁ y ^ p : ℝ) : EReal) - a x₁ := by
      rw [ha_conj]
      exact pLegendreTransform_le p a x₁ y
    have hby : ((b y).toReal : EReal) = b y := EReal.coe_toReal (hb_top y) (hψ_le_b y hy).1
    have hax : ((a x₁).toReal : EReal) = a x₁ := EReal.coe_toReal (ha_top x₁) (hφ_le_a x₁ hx₁).1
    rw [← hby, ← hax, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hle1
    exact hle1
  have ha_dom : Integrable (fun x ↦ |φ x| + |dist x y₁ ^ p - (b y₁).toReal|) (μ : Measure E) := by
    obtain ⟨v₁, hv₁⟩ := (hasFiniteMoment_iff_exists_integrable_dist_rpow hp).1 hμ
    have hdy₁ : Integrable (fun x ↦ dist x y₁ ^ p) (μ : Measure E) := by
      simpa only [dist_comm] using integrable_dist_rpow_of_exists hp.le hv₁ y₁
    exact hφ_int.abs.add ((hdy₁.sub (integrable_const _)).abs)
  have hb_dom : Integrable (fun y ↦ |ψ y| + |dist x₁ y ^ p - (a x₁).toReal|) (ν : Measure E) := by
    obtain ⟨v₂, hv₂⟩ := (hasFiniteMoment_iff_exists_integrable_dist_rpow hp).1 hν
    have hdx₁ : Integrable (fun y ↦ dist x₁ y ^ p) (ν : Measure E) :=
      integrable_dist_rpow_of_exists hp.le hv₂ x₁
    exact hψ_int.abs.add ((hdx₁.sub (integrable_const _)).abs)
  have ha_int : Integrable (fun x ↦ (a x).toReal) (μ : Measure E) := by
    refine ha_dom.mono' ha_meas.ereal_toReal.aestronglyMeasurable ?_
    filter_upwards [hAae] with x hx
    rw [Real.norm_eq_abs]
    have h1 := (hφ_le_a x hx).2
    have h2 := ha_upper x hx
    exact abs_le.2 ⟨by linarith [neg_abs_le (φ x), abs_nonneg (dist x y₁ ^ p - (b y₁).toReal)],
      by linarith [le_abs_self (dist x y₁ ^ p - (b y₁).toReal), abs_nonneg (φ x)]⟩
  have hb_int : Integrable (fun y ↦ (b y).toReal) (ν : Measure E) := by
    refine hb_dom.mono' hb_meas.ereal_toReal.aestronglyMeasurable ?_
    filter_upwards [hBae] with y hy
    rw [Real.norm_eq_abs]
    have h1 := (hψ_le_b y hy).2
    have h2 := hb_upper y hy
    exact abs_le.2 ⟨by linarith [neg_abs_le (ψ y), abs_nonneg (dist x₁ y ^ p - (a x₁).toReal)],
      by linarith [le_abs_self (dist x₁ y ^ p - (a x₁).toReal), abs_nonneg (ψ y)]⟩
  have hlow : wassersteinDist p (μ : Measure E) (ν : Measure E) ^ p ≤
      ∫ x, (a x).toReal ∂(μ : Measure E) + ∫ y, (b y).toReal ∂(ν : Measure E) := by
    rw [wassersteinDist_rpow_eq_toReal_transportCost hp, ← hval,
      TauCeti.kantorovichDualValue_def]
    exact add_le_add
      (integral_mono_ae hφ_int ha_int (hAae.mono fun x hx ↦ (hφ_le_a x hx).2))
      (integral_mono_ae hψ_int hb_int (hBae.mono fun y hy ↦ (hψ_le_b y hy).2))
  have hup : ∫ x, (a x).toReal ∂(μ : Measure E) + ∫ y, (b y).toReal ∂(ν : Measure E) ≤
      wassersteinDist p (μ : Measure E) (ν : Measure E) ^ p := by
    refine kantorovichDualValue_ereal_le_wassersteinDist_rpow hp hμ hν ha_top hb_top
      ha_bot hb_bot ha_int hb_int fun x y ↦ ?_
    rw [add_comm, dist_comm]
    exact add_pLegendreTransform_le p b y x
  exact ⟨a, b, ha_meas, hb_meas, ha_conj, rfl, ha_top, hb_top, ha_bot, hb_bot, ha_int, hb_int,
    le_antisymm hlow hup⟩

end KantorovichDuality

section KantorovichRubinstein

variable {E : Type*} [MetricSpace E]

/-- **Kantorovich–Rubinstein duality formula** (`p = 1`) for Polish metric spaces and probability
measures in `𝒫_1(E)`. -/
theorem wassersteinDist_one_eq_sSup_lipschitz [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    (μ ν : ProbabilityMeasure E)
    (hμ : TauCeti.HasFiniteMoment 1 (μ : Measure E))
    (hν : TauCeti.HasFiniteMoment 1 (ν : Measure E)) :
    wassersteinDist 1 (μ : Measure E) (ν : Measure E) =
      sSup {r : ℝ | ∃ φ : E → ℝ, LipschitzWith 1 φ ∧
        r = |∫ z, φ z ∂(μ : Measure E) - ∫ z, φ z ∂(ν : Measure E)|} := by
  set S : Set ℝ := {r : ℝ | ∃ φ : E → ℝ, LipschitzWith 1 φ ∧
    r = |∫ z, φ z ∂(μ : Measure E) - ∫ z, φ z ∂(ν : Measure E)|}
  have hS_ne : S.Nonempty :=
    ⟨0, fun _ ↦ 0, (LipschitzWith.const (0 : ℝ)).weaken zero_le_one, by simp⟩
  have hKR := TauCeti.wassersteinEDist_one_eq_iSup
    (μ := (μ : Measure E)) (ν := (ν : Measure E)) hμ hν
  have hfin : TauCeti.wassersteinEDist 1 (μ : Measure E) (ν : Measure E) ≠ ⊤ := by
    simpa only [ENNReal.ofReal_one] using wassersteinEDist_ne_top_of_hasFiniteMoment (p := 1)
      (by simpa only [ENNReal.ofReal_one] using hμ) (by simpa only [ENNReal.ofReal_one] using hν)
  have hS_ub : ∀ r ∈ S, r ≤ wassersteinDist 1 (μ : Measure E) (ν : Measure E) := by
    rintro r ⟨φ, hφ, rfl⟩
    have hle_pos : ENNReal.ofReal (∫ z, φ z ∂(μ : Measure E) - ∫ z, φ z ∂(ν : Measure E)) ≤
        TauCeti.wassersteinEDist 1 (μ : Measure E) (ν : Measure E) := by
      rw [hKR]
      exact le_iSup₂ (f := fun (f : E → ℝ) (_ : LipschitzWith 1 f) ↦
        ENNReal.ofReal (∫ z, f z ∂(μ : Measure E) - ∫ z, f z ∂(ν : Measure E))) φ hφ
    have hle_neg : ENNReal.ofReal (∫ z, (-φ) z ∂(μ : Measure E) - ∫ z, (-φ) z ∂(ν : Measure E)) ≤
        TauCeti.wassersteinEDist 1 (μ : Measure E) (ν : Measure E) := by
      rw [hKR]
      exact le_iSup₂ (f := fun (f : E → ℝ) (_ : LipschitzWith 1 f) ↦
        ENNReal.ofReal (∫ z, f z ∂(μ : Measure E) - ∫ z, f z ∂(ν : Measure E))) (-φ) hφ.neg
    have h1 : ∫ z, φ z ∂(μ : Measure E) - ∫ z, φ z ∂(ν : Measure E) ≤
        wassersteinDist 1 (μ : Measure E) (ν : Measure E) := by
      rw [wassersteinDist_def, ENNReal.ofReal_one]
      exact (ENNReal.ofReal_le_iff_le_toReal hfin).1 hle_pos
    have h2 : -(∫ z, φ z ∂(μ : Measure E) - ∫ z, φ z ∂(ν : Measure E)) ≤
        wassersteinDist 1 (μ : Measure E) (ν : Measure E) := by
      rw [wassersteinDist_def, ENNReal.ofReal_one]
      have hneg_eq : ∫ z, (-φ) z ∂(μ : Measure E) - ∫ z, (-φ) z ∂(ν : Measure E) =
          -(∫ z, φ z ∂(μ : Measure E) - ∫ z, φ z ∂(ν : Measure E)) := by
        simp only [Pi.neg_apply, integral_neg]
        ring
      rw [← hneg_eq]
      exact (ENNReal.ofReal_le_iff_le_toReal hfin).1 hle_neg
    exact abs_le.2 ⟨by linarith, h1⟩
  have hS_bdd : BddAbove S := ⟨wassersteinDist 1 (μ : Measure E) (ν : Measure E), hS_ub⟩
  refine le_antisymm ?_ (csSup_le hS_ne hS_ub)
  have hsSup_nonneg : 0 ≤ sSup S :=
    le_csSup hS_bdd ⟨fun _ ↦ 0, (LipschitzWith.const (0 : ℝ)).weaken zero_le_one, by simp⟩
  have hle_enn : TauCeti.wassersteinEDist 1 (μ : Measure E) (ν : Measure E) ≤
      ENNReal.ofReal (sSup S) := by
    rw [hKR]
    refine iSup₂_le fun φ hφ ↦ ENNReal.ofReal_le_ofReal ?_
    exact (le_abs_self _).trans (le_csSup hS_bdd ⟨φ, hφ, rfl⟩)
  rw [wassersteinDist_def, ENNReal.ofReal_one]
  exact ENNReal.toReal_le_of_le_ofReal hsSup_nonneg hle_enn

private theorem oneLegendreTransform_le_add_dist (φ : E → EReal) (y z : E) :
    pLegendreTransform 1 φ y ≤ pLegendreTransform 1 φ z + ((dist y z : ℝ) : EReal) := by
  refine (EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))).1 ?_
  conv_rhs => rw [pLegendreTransform_apply]
  refine le_iInf (α := EReal) fun u ↦ EReal.sub_le_of_le_add ?_
  refine (pLegendreTransform_le 1 φ u y).trans ?_
  simp only [Real.rpow_one]
  induction hφu : φ u using EReal.rec with
  | bot => simp
  | top => simp
  | coe r =>
    norm_cast
    linarith [dist_triangle u z y, dist_comm y z]

/-- For any `φ : E → EReal` not identically `-∞`, the double `1`-Legendre transform satisfies
`(φ^{[1*]})^{[1*]} = -φ^{[1*]}`. -/
theorem double_oneLegendreTransform_eq_neg {φ : E → EReal} (hbot : ∃ x₀ : E, φ x₀ ≠ ⊥) :
    pLegendreTransform 1 (pLegendreTransform 1 φ) = fun x ↦ -pLegendreTransform 1 φ x := by
  ext x
  have hle : pLegendreTransform 1 (pLegendreTransform 1 φ) x ≤ -pLegendreTransform 1 φ x := by
    simpa only [dist_self, Real.rpow_one, EReal.coe_zero, zero_sub] using
      pLegendreTransform_le 1 (pLegendreTransform 1 φ) x x
  refine le_antisymm hle ?_
  by_cases hbot_g : ∃ y₀ : E, pLegendreTransform 1 φ y₀ ≠ ⊥
  · obtain ⟨y₀, hy₀⟩ := hbot_g
    obtain ⟨x₀, hx₀⟩ := hbot
    have hfin_g : ∀ y : E,
        pLegendreTransform 1 φ y ≠ ⊥ ∧ pLegendreTransform 1 φ y ≠ ⊤ := by
      intro y
      refine ⟨fun hbot_y ↦ hy₀ (le_bot_iff.1 ?_), pLegendreTransform_ne_top 1 hx₀ y⟩
      have hle_y := oneLegendreTransform_le_add_dist φ y₀ y
      rwa [hbot_y, EReal.bot_add] at hle_y
    conv_rhs => rw [pLegendreTransform_apply]
    refine le_iInf (α := EReal) fun y ↦ ?_
    have hgx : ((pLegendreTransform 1 φ x).toReal : EReal) = pLegendreTransform 1 φ x :=
      EReal.coe_toReal (hfin_g x).2 (hfin_g x).1
    have hgy : ((pLegendreTransform 1 φ y).toReal : EReal) = pLegendreTransform 1 φ y :=
      EReal.coe_toReal (hfin_g y).2 (hfin_g y).1
    have hstep := oneLegendreTransform_le_add_dist φ y x
    rw [← hgx, ← hgy, ← EReal.coe_add, EReal.coe_le_coe_iff] at hstep
    rw [← hgx, ← hgy, ← EReal.coe_neg, Real.rpow_one, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    linarith
  · push Not at hbot_g
    have htop : pLegendreTransform 1 (pLegendreTransform 1 φ) x = ⊤ := by
      rw [pLegendreTransform_apply]
      simp [hbot_g]
    simp [htop, hbot_g x]

/-- When `φ^{[1*]}` is finite at one point (hence finite everywhere), its real representative
is a `1`-Lipschitz contraction on `(E, d)`. -/
theorem oneLegendreTransform_lipschitzWith {φ : E → EReal}
    (hbot : ∃ x₀ : E, φ x₀ ≠ ⊥) (hy₀ : ∃ y₀ : E, pLegendreTransform 1 φ y₀ ≠ ⊥) :
    (∀ y, pLegendreTransform 1 φ y ≠ ⊥ ∧ pLegendreTransform 1 φ y ≠ ⊤) ∧
      LipschitzWith 1 (fun y ↦ (pLegendreTransform 1 φ y).toReal) := by
  obtain ⟨x₀, hx₀⟩ := hbot
  obtain ⟨y₀, hy₀⟩ := hy₀
  have hfin : ∀ y : E, pLegendreTransform 1 φ y ≠ ⊥ ∧ pLegendreTransform 1 φ y ≠ ⊤ := fun y ↦
    ⟨fun hbot_y ↦ hy₀ (le_bot_iff.1 (by
        have hle_y := oneLegendreTransform_le_add_dist φ y₀ y
        rwa [hbot_y, EReal.bot_add] at hle_y)),
      pLegendreTransform_ne_top 1 hx₀ y⟩
  refine ⟨hfin, LipschitzWith.of_le_add fun y z ↦ ?_⟩
  have hstep := oneLegendreTransform_le_add_dist φ y z
  have hgy : ((pLegendreTransform 1 φ y).toReal : EReal) = pLegendreTransform 1 φ y :=
    EReal.coe_toReal (hfin y).2 (hfin y).1
  have hgz : ((pLegendreTransform 1 φ z).toReal : EReal) = pLegendreTransform 1 φ z :=
    EReal.coe_toReal (hfin z).2 (hfin z).1
  rw [← hgy, ← hgz, ← EReal.coe_add, EReal.coe_le_coe_iff] at hstep
  exact hstep

end KantorovichRubinstein

section QuadraticEuclidean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma half_coe_sub_ereal (r : ℝ) (u : EReal) :
    ((r / 2 : ℝ) : EReal) - ((1 / 2 : ℝ) : EReal) * u =
      ((1 / 2 : ℝ) : EReal) * ((r : EReal) - u) := by
  induction u using EReal.rec with
  | bot =>
    rw [EReal.mul_bot_of_pos (EReal.coe_pos.2 one_half_pos),
      EReal.coe_sub_bot, EReal.coe_sub_bot, EReal.coe_mul_top_of_pos one_half_pos]
  | top =>
    rw [EReal.mul_top_of_pos (EReal.coe_pos.2 one_half_pos), EReal.sub_top,
      EReal.sub_top, EReal.mul_bot_of_pos (EReal.coe_pos.2 one_half_pos)]
  | coe s =>
    norm_cast
    ring

private lemma coe_sub_coe_sub_cancel (r : ℝ) (u : EReal) :
    (r : EReal) - ((r : EReal) - u) = u := by
  induction u using EReal.rec with
  | bot => simp
  | top => simp
  | coe s =>
    norm_cast
    ring

private lemma coe_sub_two_mul_half_coe_sub (r : ℝ) (u : EReal) :
    (r : EReal) - ((2 : ℝ) : EReal) * (((1 / 2 : ℝ) : EReal) * ((r : EReal) - u)) = u := by
  induction u using EReal.rec with
  | bot =>
    rw [EReal.sub_bot (EReal.coe_ne_bot _), EReal.coe_mul_top_of_pos one_half_pos,
      EReal.coe_mul_top_of_pos two_pos, EReal.sub_top]
  | top =>
    rw [EReal.sub_top, EReal.mul_bot_of_pos (EReal.coe_pos.2 one_half_pos),
      EReal.mul_bot_of_pos (EReal.coe_pos.2 two_pos), EReal.sub_bot (EReal.coe_ne_bot _)]
  | coe s =>
    norm_cast
    ring

/-- **Reduction of `2`-Legendre duality to the classical Legendre–Fenchel transform** on a real
inner product space: setting `F(x) = (‖x‖^2 - f(x)) / 2` and `G(y) = (‖y‖^2 - g(y)) / 2`, we have
`g = f^{[2*]}` iff `G = F^*`. -/
theorem twoLegendreTransform_iff_fenchelConjugate (f g : E → EReal) :
    g = pLegendreTransform 2 f ↔
      (fun y ↦ ((1 / 2 : ℝ) : EReal) * (((‖y‖ ^ 2 : ℝ) : EReal) - g y)) =
        TauCeti.fenchelConjugate (innerₗ E)
          (fun x ↦ ((1 / 2 : ℝ) : EReal) * (((‖x‖ ^ 2 : ℝ) : EReal) - f x)) := by
  have hkey : ∀ y : E,
      ((1 / 2 : ℝ) : EReal) * (((‖y‖ ^ 2 : ℝ) : EReal) - pLegendreTransform 2 f y) =
        TauCeti.fenchelConjugate (innerₗ E)
          (fun x ↦ ((1 / 2 : ℝ) : EReal) * (((‖x‖ ^ 2 : ℝ) : EReal) - f x)) y := by
    intro y
    have hscale : ((1 / 2 : ℝ) : EReal) * pLegendreTransform 2 f y =
        TauCeti.cTransform (fun z : E × E ↦ ‖z.1 - z.2‖ ^ 2 / 2)
          (fun x ↦ ((1 / 2 : ℝ) : EReal) * f x) y := by
      have hres := coe_mul_pLegendreTransform_coe_inv_mul (p := 2) (hc := one_half_pos)
        (fun x ↦ ((1 / 2 : ℝ) : EReal) * f x) y
      have hinv : (fun z : E ↦ (((1 / 2 : ℝ)⁻¹ : ℝ) : EReal) *
          (((1 / 2 : ℝ) : EReal) * f z)) = f := by
        ext z
        rw [show (1 / 2 : ℝ) = 2⁻¹ from one_div 2, inv_inv]
        exact coe_mul_coe_inv_mul_ereal (by norm_num : (0 : ℝ) < 2) (f z)
      rw [hinv] at hres
      rw [hres, TauCeti.cTransform_apply]
      refine iInf_congr fun x ↦ ?_
      have hc : (1 / 2 : ℝ) * dist x y ^ (2 : ℝ) = ‖x - y‖ ^ 2 / 2 := by
        rw [dist_eq_norm, Real.rpow_two]
        ring
      rw [hc]
    rw [← half_coe_sub_ereal, hscale, TauCeti.cTransform_norm_sub_sq_div_two]
    have hF : (fun x : E ↦ ((‖x‖ ^ 2 / 2 : ℝ) : EReal) - ((1 / 2 : ℝ) : EReal) * f x) =
        fun x ↦ ((1 / 2 : ℝ) : EReal) * (((‖x‖ ^ 2 : ℝ) : EReal) - f x) := by
      ext x
      exact half_coe_sub_ereal (‖x‖ ^ 2) (f x)
    rw [hF, coe_sub_coe_sub_cancel]
  constructor
  · rintro rfl
    ext y
    exact hkey y
  · intro h
    ext y
    have hy := congrFun h y
    rw [← hkey y] at hy
    calc g y = ((‖y‖ ^ 2 : ℝ) : EReal) - ((2 : ℝ) : EReal) *
            (((1 / 2 : ℝ) : EReal) * (((‖y‖ ^ 2 : ℝ) : EReal) - g y)) :=
          (coe_sub_two_mul_half_coe_sub (‖y‖ ^ 2) (g y)).symm
      _ = ((‖y‖ ^ 2 : ℝ) : EReal) - ((2 : ℝ) : EReal) *
            (((1 / 2 : ℝ) : EReal) * (((‖y‖ ^ 2 : ℝ) : EReal) - pLegendreTransform 2 f y)) := by
          rw [hy]
      _ = pLegendreTransform 2 f y :=
          coe_sub_two_mul_half_coe_sub (‖y‖ ^ 2) (pLegendreTransform 2 f y)

end QuadraticEuclidean

end Papers.arxiv_2308_03133

end

end
