module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Puneesh Deora, Rouzbeh Ghaderi, Hossein
   Taheri, Christos Thrampoulidis, "On the Optimization and Generalization of Multi-head
   Attention", arXiv:2310.12680 (v2), https://arxiv.org/abs/2310.12680v2. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_12680.Defs
public import Papers.arxiv_2310_12680.TokenMixtureDefs
public import Papers.arxiv_2310_12680.GradientHessianBounds
public import Papers.arxiv_2310_12680.Concentration
public import Papers.arxiv_2310_12680.OptimalMargin
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Tokenized-Mixture NTK Good Initialization Analysis

Verification of properties P1 (per-head norm bound), P2 (initialization output bound), and P3
(NTK separability with margin $\gamma_\star / 2$) for the second-phase initialization
$\widetilde{\boldsymbol{\theta}}^{(1)}$ on `model1` in `arXiv:2310.12680v2`, using standard Lean
axioms only.

## Main declarations

* `firstPhaseInitMultiHead`, `multiHeadNtkStar`: Multi-head initialization
  $\widetilde{\boldsymbol{\theta}}^{(1)}$ and NTK separator
  $\widetilde{\boldsymbol{\theta}}_\star$.
* `norm_firstPhaseInitHead_le_tight`, `norm_firstPhaseInitHead_le`,
  `norm_headSlice_firstPhaseInitMultiHead_le`, `norm_multiHeadNtkStar`: P1 bounds and
  $\|\widetilde{\boldsymbol{\theta}}_\star\|_2 = \sqrt{2}$.
* `inner_gradient_multiHeadAttn`, `singleHeadAttn_firstPhaseInitHead_eq`,
  `abs_singleHeadAttn_firstPhaseInitHead_le`, `init_bound_prob`, `init_bound_prob_of_tokenMixture`,
  `init_bound_dataset_prob`, `init_bound_unadjusted_false`: Repaired P2 bounds (`lem:init bound`,
  $\log(2/\delta)$ and $\log(2n/\delta)$) and counterexample to the $\log(1/\delta)$ bound.
* `singleHeadNtk_U_part`, `singleHeadNtk_W_part_tight`, `singleHeadNtk_W_part`,
  `singleHead_ntk_pointwise`, `singleHead_ntk_expectation`: Single-head NTK bounds
  (`lem: singlehead ntk`).
* `abs_singleHead_ntk_le`, `empirical_margin_general`, `margin_whp`, `propo_good_init_dm1`,
  `propo_good_init_dm1_unadjusted_false`: Concentration (`lem:empirical margin general`,
  `lem: margin whp`), repaired `propo:good init dm1`, and small-$S$ counterexample.

## Source correspondence & errata

* `ntk.tex` (§E.2): `lem:init bound`, `lem: singlehead ntk`, `lem:empirical margin general`,
  `lem: margin whp`; `specific_results.tex`: `propo:good init dm1`.
* `lem:init bound` and `propo:good init dm1` P2 omit factor $2$ in $\log(2/\delta)$ and
  $\log(2n/\delta)$; refuted by `init_bound_unadjusted_false` and repaired in `init_bound_prob`
  and `init_bound_dataset_prob`.
* `propo:good init dm1` omits $1 \le \sqrt{T}(S + P)$ needed for $1 \le B_2, B_\Phi$ in
  `def:good init`; refuted for small $S$ by `propo_good_init_dm1_unadjusted_false` and repaired
  in `propo_good_init_dm1` via `max 1 ...`.
* Dividing `Term I`/`Term II` in `lem: singlehead ntk` by $\|\mathbf{W}_\star\|_F =
  S^2\sqrt{2(M+1)}$ gives $2\sqrt{2(M+1)}$ and $P T^{3/2}(S+Z)^3$; a tighter variance bound shows
  both that bound and `ntkMarginGammaStar` ($4\sqrt{2(M+1)}$) hold unconditionally.
-/

public section

namespace Papers.arxiv_2310_12680

open scoped BigOperators InnerProductSpace Matrix NNReal ENNReal ProbabilityTheory
open MeasureTheory ProbabilityTheory

private lemma dict_S_pos {d M : ℕ} {dict : TokenMixtureDictionary d M} {S : ℝ}
    (hdict : dict.IsOrthogonalEqualEnergy S) : 0 < S :=
  (TokenMixtureDictionary.isOrthogonalEqualEnergy_iff.mp hdict).1

private lemma le_of_sq_le_sq_nonneg {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b :=
  le_of_pow_le_pow_left₀ two_ne_zero hb h

private lemma prob_ge_one_sub_of_compl {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {s : Set Ω} {δ : ℝ} (hδ : 0 ≤ δ) (hc : P sᶜ ≤ ENNReal.ofReal δ) :
    ENNReal.ofReal (1 - δ) ≤ P s := by
  rcases le_or_gt 1 δ with h1 | h1
  · rw [ENNReal.ofReal_eq_zero.mpr (by linarith)]; exact bot_le
  · have hu : (1 : ℝ≥0∞) ≤ P s + P sᶜ :=
      measure_univ (μ := P) ▸ Set.union_compl_self s ▸ measure_union_le s sᶜ
    have hs : ENNReal.ofReal (1 - δ) + ENNReal.ofReal δ = 1 := by
      rw [← ENNReal.ofReal_add (by linarith) hδ, sub_add_cancel, ENNReal.ofReal_one]
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp (hs.symm ▸ hu.trans (by gcongr))

private lemma compl_le_of_prob_ge_one_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {s : Set Ω} {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1)
    (hs_meas : MeasurableSet s) (hs : ENNReal.ofReal (1 - δ) ≤ P s) :
    P sᶜ ≤ ENNReal.ofReal δ := by
  have hsum : P sᶜ + P s = 1 := by
    rw [measure_compl hs_meas (measure_ne_top _ _), measure_univ]
    exact tsub_add_cancel_of_le ((measure_mono (Set.subset_univ s)).trans_eq measure_univ)
  have hadd : ENNReal.ofReal δ + ENNReal.ofReal (1 - δ) = 1 := by
    rw [← ENNReal.ofReal_add hδ.1.le (by linarith [hδ.2]), add_sub_cancel, ENNReal.ofReal_one]
  exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp
    ((add_le_add le_rfl hs).trans_eq (hsum.trans hadd.symm))

private lemma prob_inter_ge_one_sub_add {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A B : Set Ω} {δ₁ δ₂ : ℝ} (h1 : 0 ≤ δ₁) (h2 : 0 ≤ δ₂)
    (hA : P Aᶜ ≤ ENNReal.ofReal δ₁) (hB : P Bᶜ ≤ ENNReal.ofReal δ₂) :
    ENNReal.ofReal (1 - (δ₁ + δ₂)) ≤ P (A ∩ B) := by
  refine prob_ge_one_sub_of_compl (add_nonneg h1 h2) ?_
  rw [Set.compl_inter, ENNReal.ofReal_add h1 h2]; exact (measure_union_le Aᶜ Bᶜ).trans (by gcongr)

private lemma prob_forall_fin_ge {n : ℕ} (hn : 0 < n) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1)
    (E : Fin n → Set Ω) (hmeas : ∀ i : Fin n, MeasurableSet (E i))
    (hE : ∀ i : Fin n, ENNReal.ofReal (1 - δ / (n : ℝ)) ≤ P (E i)) :
    ENNReal.ofReal (1 - δ) ≤ P {ω | ∀ i : Fin n, ω ∈ E i} := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hδn : δ / (n : ℝ) ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨div_pos hδ.1 hn_pos, (div_lt_one hn_pos).mpr (lt_of_lt_of_le hδ.2 (Nat.one_le_cast.mpr hn))⟩
  refine prob_ge_one_sub_of_compl hδ.1.le ?_
  rw [show {ω | ∀ i : Fin n, ω ∈ E i}ᶜ = ⋃ i : Fin n, (E i)ᶜ by ext ω; simp]
  refine (measure_iUnion_fintype_le (μ := P) fun i ↦ (E i)ᶜ).trans
    ((Finset.sum_le_sum fun i _ ↦ compl_le_of_prob_ge_one_sub hδn (hmeas i) (hE i)).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hn_pos.le, mul_div_cancel₀ δ hn_pos.ne']

private lemma rademacher_coord_properties {H : ℕ} :
    iIndepFun (fun (h : Fin H) (α : Fin H → Bool) ↦ α h) (rademacherProductMeasure (Fin H)) ∧
    (∀ h : Fin H, MeasurePreserving (fun α : Fin H → Bool ↦ α h)
      (rademacherProductMeasure (Fin H))
      (bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩)) := by
  rw [rademacherProductMeasure_def]
  exact ⟨iIndepFun_pi fun _ ↦ measurable_id.aemeasurable, fun h ↦ measurePreserving_eval _ h⟩

private lemma integral_rademacher_coord {H : ℕ} (h : Fin H) (f : Bool → ℝ) :
    ∫ α : Fin H → Bool, f (α h) ∂rademacherProductMeasure (Fin H) =
      ∫ b : Bool, f b ∂bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩ := by
  have hmp := (rademacher_coord_properties (H := H)).2 h
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable
    (Measurable.of_discrete (f := f)).aestronglyMeasurable]

private lemma two_mul_sqrt_div_two {a b : ℝ} (hb : 0 < b) :
    2 * Real.sqrt (a / (2 * b)) = Real.sqrt (2 * a / b) := by
  conv_lhs => arg 1; rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  rw [← Real.sqrt_mul (by norm_num)]; congr 1; field_simp [hb.ne']

/-! ### 1. Multi-Head Initialization, NTK Separator, and Property P1 -/

/-- Concatenated $H$-head second-phase initialization
$\widetilde{\boldsymbol{\theta}}^{(1)}(\alpha) = \mathrm{concat}(\boldsymbol{\theta}_1^{(1)},
\dots, \boldsymbol{\theta}_H^{(1)})$ with Rademacher head signs `boolSign (α h)`. -/
noncomputable def firstPhaseInitMultiHead {d M : ℕ} (H T : ℕ) (dict : TokenMixtureDictionary d M)
    (ζ : ℝ) (α : Fin H → Bool) (p : EuclideanSpace ℝ (Fin d)) : MultiHeadSpace H T d :=
  concatHeads fun h ↦ firstPhaseInitHead T dict ζ (boolSign (α h)) p

lemma firstPhaseInitMultiHead_def {d M : ℕ} (H T : ℕ) (dict : TokenMixtureDictionary d M)
    (ζ : ℝ) (α : Fin H → Bool) (p : EuclideanSpace ℝ (Fin d)) :
    firstPhaseInitMultiHead H T dict ζ α p =
      concatHeads fun h ↦ firstPhaseInitHead T dict ζ (boolSign (α h)) p := by rfl

@[simp]
lemma headSlice_firstPhaseInitMultiHead {d M : ℕ} (H T : ℕ) (dict : TokenMixtureDictionary d M)
    (ζ : ℝ) (α : Fin H → Bool) (p : EuclideanSpace ℝ (Fin d)) (h : Fin H) :
    headSlice (firstPhaseInitMultiHead H T dict ζ α p) h =
      firstPhaseInitHead T dict ζ (boolSign (α h)) p :=
  headSlice_concatHeads _ h

/-- Normalized multi-head NTK separator
$\widetilde{\boldsymbol{\theta}}_\star(\alpha) = \frac{1}{\sqrt{H}}
\mathrm{concat}(\boldsymbol{\theta}_\star(\alpha_1), \dots,
\boldsymbol{\theta}_\star(\alpha_H))$ (`lem:empirical margin general`). -/
noncomputable def multiHeadNtkStar {d M : ℕ} (H T : ℕ) (S : ℝ)
    (dict : TokenMixtureDictionary d M) (α : Fin H → Bool) : MultiHeadSpace H T d :=
  (Real.sqrt H)⁻¹ • concatHeads fun h ↦ singleHeadNtkStar T S dict (boolSign (α h))

lemma multiHeadNtkStar_def {d M : ℕ} (H T : ℕ) (S : ℝ) (dict : TokenMixtureDictionary d M)
    (α : Fin H → Bool) :
    multiHeadNtkStar H T S dict α =
      (Real.sqrt H)⁻¹ • concatHeads fun h ↦ singleHeadNtkStar T S dict (boolSign (α h)) := by rfl

@[simp]
lemma headSlice_multiHeadNtkStar {d M : ℕ} (H T : ℕ) (S : ℝ) (dict : TokenMixtureDictionary d M)
    (α : Fin H → Bool) (h : Fin H) :
    headSlice (multiHeadNtkStar H T S dict α) h =
      (Real.sqrt H)⁻¹ • singleHeadNtkStar T S dict (boolSign (α h)) := by
  rw [multiHeadNtkStar_def, headSlice_smul, headSlice_concatHeads]

private lemma norm_firstPhaseInitHead_eq {d M : ℕ} (T : ℕ) (dict : TokenMixtureDictionary d M)
    (ζ αh : ℝ) (p : EuclideanSpace ℝ (Fin d)) :
    ‖firstPhaseInitHead T dict ζ αh p‖ =
      Real.sqrt T * |αh| * ‖(ζ / 2) • oracleClassifier dict + p‖ := by
  have hsq : ‖firstPhaseInitHead T dict ζ αh p‖ ^ 2 =
      (Real.sqrt T * |αh| * ‖(ζ / 2) • oracleClassifier dict + p‖) ^ 2 := by
    rw [firstPhaseInitHead_def, norm_sq_mkHeadParam, matFrobNorm_sq (0 : Matrix (Fin d) (Fin d) ℝ)]
    simp only [Matrix.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero, add_zero, matFrobNorm_sq, Matrix.of_apply]
    have hrow : ∑ j : Fin d, (αh * ((ζ / 2) * (oracleClassifier dict).ofLp j + p.ofLp j)) ^ 2 =
        αh ^ 2 * ‖(ζ / 2) • oracleClassifier dict + p‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [Real.norm_eq_abs]; ring
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hrow,
      mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg T), sq_abs]; ring
  exact le_antisymm (le_of_sq_le_sq_nonneg (by positivity) hsq.le)
    (le_of_sq_le_sq_nonneg (norm_nonneg _) hsq.symm.le)

/-- Tight per-head Euclidean norm bound for `firstPhaseInitHead` (`ntk.tex:43`):
$\|\boldsymbol{\theta}_h^{(1)}\|_2 \le \frac{\zeta}{2}\sqrt{T}\sqrt{2} S + \sqrt{T} P$. -/
theorem norm_firstPhaseInitHead_le_tight {d M : ℕ} (T : ℕ) {dict : TokenMixtureDictionary d M}
    {S ζ αh P : ℝ} {p : EuclideanSpace ℝ (Fin d)} (hdict : dict.IsOrthogonalEqualEnergy S)
    (hζ0 : 0 ≤ ζ) (hα : αh = 1 ∨ αh = -1) (hp : ‖p‖ ≤ P) :
    ‖firstPhaseInitHead T dict ζ αh p‖ ≤
      (ζ / 2) * Real.sqrt T * Real.sqrt 2 * S + Real.sqrt T * P := by
  have hα_abs : |αh| = 1 := by rcases hα with rfl | rfl <;> norm_num
  have hvec : ‖(ζ / 2) • oracleClassifier dict + p‖ ≤ (ζ / 2) * (Real.sqrt 2 * S) + P :=
    (norm_add_le _ _).trans (add_le_add (by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), norm_oracleClassifier hdict]) hp)
  rw [norm_firstPhaseInitHead_eq, hα_abs, mul_one]
  exact (mul_le_mul_of_nonneg_left hvec (Real.sqrt_nonneg T)).trans_eq (by ring)

private lemma sqrt_two_le_two : Real.sqrt 2 ≤ 2 := by
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by norm_num)

/-- Simplified per-head Euclidean norm bound for property P1 (`specific_results.tex:171`):
$\|\boldsymbol{\theta}_h^{(1)}\|_2 \le \sqrt{T}(S + P)$. -/
theorem norm_firstPhaseInitHead_le {d M : ℕ} (T : ℕ) {dict : TokenMixtureDictionary d M}
    {S ζ αh P : ℝ} {p : EuclideanSpace ℝ (Fin d)} (hdict : dict.IsOrthogonalEqualEnergy S)
    (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1) (hα : αh = 1 ∨ αh = -1) (hp : ‖p‖ ≤ P) :
    ‖firstPhaseInitHead T dict ζ αh p‖ ≤ Real.sqrt T * (S + P) := by
  have hS : 0 ≤ S := (dict_S_pos hdict).le
  have h2 : (ζ / 2) * Real.sqrt 2 ≤ 1 := by nlinarith [sqrt_two_le_two]
  exact (norm_firstPhaseInitHead_le_tight T hdict hζ0 hα hp).trans
    (by nlinarith [mul_le_mul_of_nonneg_right h2 hS, Real.sqrt_nonneg T])

/-- Property P1 for the concatenated multi-head initialization (`specific_results.tex:171`):
every head slice satisfies $\|\boldsymbol{\theta}_h^{(1)}\|_2 \le \sqrt{T}(S + P)$. -/
theorem norm_headSlice_firstPhaseInitMultiHead_le {d M : ℕ} (H T : ℕ)
    {dict : TokenMixtureDictionary d M} {S ζ P : ℝ} {p : EuclideanSpace ℝ (Fin d)}
    (hdict : dict.IsOrthogonalEqualEnergy S) (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1)
    (α : Fin H → Bool) (hp : ‖p‖ ≤ P) (h : Fin H) :
    ‖headSlice (firstPhaseInitMultiHead H T dict ζ α p) h‖ ≤ Real.sqrt T * (S + P) := by
  rw [headSlice_firstPhaseInitMultiHead]
  exact norm_firstPhaseInitHead_le T hdict hζ0 hζ1 (by cases α h <;> simp) hp

/-- Under orthogonal equal-energy patterns and $H, T > 0$, the multi-head NTK separator satisfies
$\|\widetilde{\boldsymbol{\theta}}_\star(\alpha)\|_2 = \sqrt{2}$. -/
theorem norm_multiHeadNtkStar {d M : ℕ} {H T : ℕ} (hH : 0 < H) (hT : 0 < T)
    {dict : TokenMixtureDictionary d M} {S : ℝ} (hdict : dict.IsOrthogonalEqualEnergy S)
    (α : Fin H → Bool) :
    ‖multiHeadNtkStar H T S dict α‖ = Real.sqrt 2 := by
  have hH_pos : (0 : ℝ) < H := Nat.cast_pos.mpr hH
  have hsq : ‖multiHeadNtkStar H T S dict α‖ ^ 2 = 2 := by
    rw [multiHeadNtkStar_def, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow,
      Real.sq_sqrt hH_pos.le, norm_sq_multiHead_eq_sum]
    simp_rw [headSlice_concatHeads, norm_singleHeadNtkStar hT hdict, Real.sq_sqrt zero_le_two,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hH_pos.ne']
  rw [← Real.sqrt_sq (norm_nonneg _), hsq]

/-! ### 2. Multi-Head Gradients and Property P2 (`lem:init bound`) -/

private noncomputable def headSliceCLM (H T d : ℕ) (h : Fin H) :
    MultiHeadSpace H T d →L[ℝ] SingleHeadSpace T d :=
  LinearMap.toContinuousLinearMap
    { toFun := fun θ ↦ headSlice θ h
      map_add' := fun _ _ ↦ by ext idx; simp
      map_smul' := fun _ _ ↦ by ext idx; simp }

private lemma hasGradientAt_multiHeadAttn_aux {H T d : ℕ} (X : Matrix (Fin T) (Fin d) ℝ)
    (θ : MultiHeadSpace H T d) :
    HasGradientAt (multiHeadAttn X)
      ((Real.sqrt H)⁻¹ • concatHeads fun h : Fin H ↦ gradient (singleHeadAttn X) (headSlice θ h))
      θ := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hsum : HasFDerivAt
      (fun θ' : MultiHeadSpace H T d ↦ ∑ h : Fin H, singleHeadAttn X (headSlice θ' h))
      (∑ h : Fin H, ((InnerProductSpace.toDual ℝ (SingleHeadSpace T d)
        (gradient (singleHeadAttn X) (headSlice θ h)) : SingleHeadSpace T d →L[ℝ] ℝ)).comp
        (headSliceCLM H T d h)) θ :=
    HasFDerivAt.fun_sum fun h _ ↦ (hasGradientAt_iff_hasFDerivAt.mp
      (((contDiff_singleHeadAttn (n := 2) X).differentiable (by decide)
        (headSlice θ h)).hasGradientAt)).comp θ (headSliceCLM H T d h).hasFDerivAt
  have hmul := hsum.const_mul (Real.sqrt H)⁻¹
  rw [show (fun θ' ↦ (Real.sqrt H)⁻¹ * ∑ h : Fin H, singleHeadAttn X (headSlice θ' h)) =
      multiHeadAttn X by ext θ'; exact (multiHeadAttn_def X θ').symm] at hmul
  refine hmul.congr_fderiv (ContinuousLinearMap.ext fun δ ↦ ?_)
  simp only [smul_apply, sum_apply, ContinuousLinearMap.comp_apply,
    InnerProductSpace.toDual_apply_apply, smul_eq_mul, inner_smul_left, RCLike.conj_to_real]
  rw [inner_multiHead_eq_sum]
  exact congrArg _ (Finset.sum_congr rfl fun h _ ↦ by rw [headSlice_concatHeads]; rfl)

/-- Inner product of $\nabla \widetilde{\Phi}(\mathbf{X}; \widetilde{\boldsymbol{\theta}})$ with
$\widetilde{\boldsymbol{\theta}}'$ decomposes headwise. -/
theorem inner_gradient_multiHeadAttn {H T d : ℕ} (X : Matrix (Fin T) (Fin d) ℝ)
    (θ θ' : MultiHeadSpace H T d) :
    ⟪gradient (multiHeadAttn X) θ, θ'⟫_ℝ = (Real.sqrt H)⁻¹ *
      ∑ h : Fin H, ⟪gradient (singleHeadAttn X) (headSlice θ h), headSlice θ' h⟫_ℝ := by
  rw [(hasGradientAt_multiHeadAttn_aux X θ).gradient, real_inner_smul_left, inner_multiHead_eq_sum]
  congr 1; exact Finset.sum_congr rfl fun h _ ↦ by rw [headSlice_concatHeads]

private lemma softmaxVec_zero_apply {T : ℕ} (hT : 0 < T) (τ : Fin T) :
    softmaxVec (0 : Fin T → ℝ) τ = (T : ℝ)⁻¹ := by
  rw [softmaxVec_def, show (0 : Fin T → ℝ) = fun _ ↦ 0 from rfl]
  simpa using Finset.softmax_const ⟨⟨0, hT⟩, Finset.mem_univ _⟩ 0 τ

private lemma rowSoftmax_zero_apply {T : ℕ} (hT : 0 < T) (t τ : Fin T) :
    rowSoftmax (0 : Matrix (Fin T) (Fin T) ℝ) t τ = (T : ℝ)⁻¹ := by
  rw [rowSoftmax_apply]; exact softmaxVec_zero_apply hT τ

private lemma sum_ofLp_mul_eq_inner' {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    ∑ j : Fin d, u.ofLp j * v.ofLp j = ⟪u, v⟫_ℝ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm]

/-- Exact evaluation of `singleHeadAttn` at the first-phase initialization head when $T > 0$:
$\Phi(\mathbf{X}; \boldsymbol{\theta}_h^{(1)}) = \alpha_h \langle \frac{\zeta}{2}\mathbf{u}_\star
+ \mathbf{p}, \sum_{t=1}^T \mathbf{x}_t \rangle$. -/
theorem singleHeadAttn_firstPhaseInitHead_eq {T d M : ℕ} (hT : 0 < T)
    (dict : TokenMixtureDictionary d M) (ζ αh : ℝ) (p : EuclideanSpace ℝ (Fin d))
    (X : Matrix (Fin T) (Fin d) ℝ) :
    singleHeadAttn X (firstPhaseInitHead T dict ζ αh p) =
      αh * ⟪(ζ / 2) • oracleClassifier dict + p, ∑ t : Fin T, tokenRow X t⟫_ℝ := by
  have hT_ne : (T : ℝ) ≠ 0 := (Nat.cast_pos.mpr hT).ne'
  rw [singleHeadAttn_def, projU_firstPhaseInitHead, projW_firstPhaseInitHead, Matrix.mul_zero,
    Matrix.zero_mul, matFrobInner_def]
  have hrow : ∀ t : Fin T, ∀ j : Fin d,
      (rowSoftmax (0 : Matrix (Fin T) (Fin T) ℝ) * X) t j = (T : ℝ)⁻¹ * ∑ τ : Fin T, X τ j :=
    fun t j ↦ by
      rw [Matrix.mul_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun τ _ ↦ by rw [rowSoftmax_zero_apply hT t τ]
  simp_rw [Matrix.of_apply, hrow]
  rw [Finset.sum_congr rfl fun t _ ↦ show ∑ j : Fin d,
      αh * ((ζ / 2) * (oracleClassifier dict).ofLp j + p.ofLp j) *
        ((T : ℝ)⁻¹ * ∑ τ : Fin T, X τ j) =
      (T : ℝ)⁻¹ * (αh * ⟪(ζ / 2) • oracleClassifier dict + p, ∑ τ : Fin T, tokenRow X τ⟫_ℝ) by
    rw [← sum_ofLp_mul_eq_inner', Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply,
        tokenRow_apply]; ring]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ hT_ne, one_mul]

/-- Deterministic single-head output bound at `firstPhaseInitHead`:
$|\Phi(\mathbf{X}; \boldsymbol{\theta}_h^{(1)})| \le T R (S + P)$. -/
theorem abs_singleHeadAttn_firstPhaseInitHead_le {T d M : ℕ} {dict : TokenMixtureDictionary d M}
    {S ζ αh P R : ℝ} {p : EuclideanSpace ℝ (Fin d)} (hdict : dict.IsOrthogonalEqualEnergy S)
    (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1) (hα : αh = 1 ∨ αh = -1) (hp : ‖p‖ ≤ P)
    {X : Matrix (Fin T) (Fin d) ℝ} (hX : ∀ t : Fin T, ‖tokenRow X t‖ ≤ R) :
    |singleHeadAttn X (firstPhaseInitHead T dict ζ αh p)| ≤ (T : ℝ) * R * (S + P) := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp [singleHeadAttn_def, matFrobInner_def]
  · have hS : 0 ≤ S := (dict_S_pos hdict).le
    have hP : 0 ≤ P := (norm_nonneg p).trans hp
    have hα_abs : |αh| = 1 := by rcases hα with rfl | rfl <;> norm_num
    have hvec : ‖(ζ / 2) • oracleClassifier dict + p‖ ≤ S + P := by
      have h1 : ‖(ζ / 2) • oracleClassifier dict + p‖ ≤ (ζ / 2) * (Real.sqrt 2 * S) + P :=
        (norm_add_le _ _).trans (add_le_add (by
          rw [norm_smul, Real.norm_of_nonneg (by positivity), norm_oracleClassifier hdict]) hp)
      have h2 : (ζ / 2) * Real.sqrt 2 ≤ 1 := by nlinarith [sqrt_two_le_two]
      nlinarith [mul_le_mul_of_nonneg_right h2 hS]
    have hsumX : ‖∑ t : Fin T, tokenRow X t‖ ≤ (T : ℝ) * R := (norm_sum_le _ _).trans
      ((Finset.sum_le_sum fun t _ ↦ hX t).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul]))
    rw [singleHeadAttn_firstPhaseInitHead_eq hT, abs_mul, hα_abs, one_mul]
    exact (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul hvec hsumX (norm_nonneg _) (by positivity)).trans_eq (by ring))

/-- Repaired Lemma `lem:init bound` (`ntk.tex:48-78`) with $\log(2/\delta)$:
with probability at least $1 - \delta$ over $\alpha \sim \mathrm{Unif}\{\pm 1\}^H$,
$|\widetilde{\Phi}(\mathbf{X}; \widetilde{\boldsymbol{\theta}}^{(1)})| \le
T R (S + P)\sqrt{2\log(2/\delta)}$. -/
theorem init_bound_prob {H T d M : ℕ} (hH : 0 < H) (hT : 0 < T)
    {dict : TokenMixtureDictionary d M} {S ζ P R : ℝ} {p : EuclideanSpace ℝ (Fin d)}
    (hdict : dict.IsOrthogonalEqualEnergy S) (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1) (hp : ‖p‖ ≤ P)
    {X : Matrix (Fin T) (Fin d) ℝ} (hX : ∀ t : Fin T, ‖tokenRow X t‖ ≤ R) (hR : 0 ≤ R)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) :
    ENNReal.ofReal (1 - δ) ≤ rademacherProductMeasure (Fin H)
      {α | |multiHeadAttn X (firstPhaseInitMultiHead H T dict ζ α p)| ≤
        (T : ℝ) * R * (S + P) * Real.sqrt (2 * Real.log (2 / δ))} := by
  have hS : 0 ≤ S := (dict_S_pos hdict).le
  have hP : 0 ≤ P := (norm_nonneg p).trans hp
  have hB : 0 ≤ (T : ℝ) * R * (S + P) := by positivity
  have hH_pos : (0 : ℝ) < H := Nat.cast_pos.mpr hH
  obtain ⟨hindep, hmp⟩ := rademacher_coord_properties (H := H)
  let c : ℝ := ⟪(ζ / 2) • oracleClassifier dict + p, ∑ t : Fin T, tokenRow X t⟫_ℝ
  let Xh : Fin H → (Fin H → Bool) → ℝ := fun h α ↦ boolSign (α h) * c
  have hmeas : Measurable (fun b : Bool ↦ boolSign b * c) := Measurable.of_discrete
  have hintX : ∀ h : Fin H, Integrable (Xh h) (rademacherProductMeasure (Fin H)) := fun h ↦
    Integrable.of_bound (hmeas.comp (hmp h).measurable).aestronglyMeasurable |c|
      (Filter.Eventually.of_forall fun α ↦ by simp [Xh, abs_boolSign])
  have hmeanX : ∀ h : Fin H, ∫ α, Xh h α ∂rademacherProductMeasure (Fin H) = 0 := fun h ↦ by
    rw [show (fun α ↦ Xh h α) = fun α ↦ (fun b : Bool ↦ boolSign b * c) (α h) from rfl,
      integral_rademacher_coord h (fun b : Bool ↦ boolSign b * c), integral_bernoulliMeasure]
    simp; ring
  have habsX : ∀ h : Fin H, ∀ᵐ α ∂rademacherProductMeasure (Fin H),
      |Xh h α| ≤ (T : ℝ) * R * (S + P) := fun h ↦ Filter.Eventually.of_forall fun α ↦ by
    have hα : boolSign (α h) = 1 ∨ boolSign (α h) = -1 := by cases α h <;> simp
    have h1 := abs_singleHeadAttn_firstPhaseInitHead_le hdict hζ0 hζ1 hα hp hX
    dsimp only [Xh, c]; rwa [← singleHeadAttn_firstPhaseInitHead_eq hT]
  refine (hoeffding_avg_abs_sub_le (rademacherProductMeasure (Fin H)) hH
    (hindep.comp (fun _ b ↦ boolSign b * c) fun _ ↦ hmeas) hintX hmeanX hB habsX hδ).trans_eq
    (congrArg (rademacherProductMeasure (Fin H)) ?_)
  ext α; simp only [Set.mem_ofPred_eq, sub_zero]
  have hΦ : multiHeadAttn X (firstPhaseInitMultiHead H T dict ζ α p) =
      Real.sqrt H * ((H : ℝ)⁻¹ * ∑ h : Fin H, Xh h α) := by
    rw [multiHeadAttn_def, show (Real.sqrt H)⁻¹ = Real.sqrt H * (H : ℝ)⁻¹ by
      field_simp [(Real.sqrt_pos.mpr hH_pos).ne']; exact (Real.sq_sqrt hH_pos.le).symm, mul_assoc]
    congr 2; exact Finset.sum_congr rfl fun h _ ↦ by
      rw [headSlice_firstPhaseInitMultiHead, singleHeadAttn_firstPhaseInitHead_eq hT]
  have hsqrt_id : Real.sqrt H * (2 * Real.sqrt (Real.log (2 / δ) / (2 * (H : ℝ)))) =
      Real.sqrt (2 * Real.log (2 / δ)) := by
    rw [two_mul_sqrt_div_two hH_pos, ← Real.sqrt_mul hH_pos.le, mul_div_cancel₀ _ hH_pos.ne']
  rw [hΦ, abs_mul (Real.sqrt H), abs_of_nonneg (Real.sqrt_nonneg H),
    show (T : ℝ) * R * (S + P) * Real.sqrt (2 * Real.log (2 / δ)) = Real.sqrt H *
      (2 * ((T : ℝ) * R * (S + P)) * Real.sqrt (Real.log (2 / δ) / (2 * (H : ℝ)))) by
      rw [← hsqrt_id]; ring]
  exact (mul_le_mul_iff_right₀ (Real.sqrt_pos.mpr hH_pos)).symm

/-- Tokenized-mixture specialization of `init_bound_prob`. -/
theorem init_bound_prob_of_tokenMixture {H T d M : ℕ} (hH : 0 < H) (hT : 0 < T)
    {dict : TokenMixtureDictionary d M} {relSet : Finset (Fin T)}
    {S ζ Zmu Znu Z P R : ℝ} {p : EuclideanSpace ℝ (Fin d)}
    {X : Matrix (Fin T) (Fin d) ℝ} {y : ℝ} (hdict : dict.IsOrthogonalEqualEnergy S)
    (hex : IsTokenMixtureExample dict relSet ζ Zmu Znu Z X y)
    (hp : ‖p‖ ≤ P) (hR1 : 1 ≤ R)
    (hRS : Real.sqrt (S ^ 2 + Z ^ 2 + 2 * Znu / (M : ℝ)) ≤ R) {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) :
    ENNReal.ofReal (1 - δ) ≤ rademacherProductMeasure (Fin H)
      {α | |multiHeadAttn X (firstPhaseInitMultiHead H T dict ζ α p)| ≤
        (T : ℝ) * R * (S + P) * Real.sqrt (2 * Real.log (2 / δ))} := by
  rcases isTokenMixtureExample_iff.mp hex with ⟨_, hζ0, hζ1, _, _⟩
  exact init_bound_prob hH hT hdict hζ0.le hζ1.le hp
    (fun t ↦ (tokenRow_norm_le_of_tokenMixture hdict hex t).trans hRS) (by linarith) hδ

/-- Multi-sample repaired initialization bound (`lem:init bound` / `propo:good init dm1` P2) with
$\log(2n/\delta)$ via union bound over $n$ samples. -/
theorem init_bound_dataset_prob {n H T d M : ℕ} (hn : 0 < n) (hH : 0 < H) (hT : 0 < T)
    {dict : TokenMixtureDictionary d M} {S ζ P R : ℝ} {p : EuclideanSpace ℝ (Fin d)}
    (hdict : dict.IsOrthogonalEqualEnergy S) (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1) (hp : ‖p‖ ≤ P)
    (S_data : Fin n → Matrix (Fin T) (Fin d) ℝ × ℝ)
    (hS_data : ∀ i : Fin n, ∀ t : Fin T, ‖tokenRow (S_data i).1 t‖ ≤ R) (hR : 0 ≤ R)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) :
    ENNReal.ofReal (1 - δ) ≤ rademacherProductMeasure (Fin H)
      {α | ∀ i : Fin n, |multiHeadAttn (S_data i).1 (firstPhaseInitMultiHead H T dict ζ α p)| ≤
        (T : ℝ) * R * (S + P) * Real.sqrt (2 * Real.log (2 * (n : ℝ) / δ))} := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hδn : δ / (n : ℝ) ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨div_pos hδ.1 hn_pos, (div_lt_one hn_pos).mpr (lt_of_lt_of_le hδ.2 (Nat.one_le_cast.mpr hn))⟩
  have hdiv : 2 / (δ / (n : ℝ)) = 2 * (n : ℝ) / δ := by field_simp [hδ.1.ne', hn_pos.ne']
  exact prob_forall_fin_ge hn hδ _ (fun _ ↦ MeasurableSet.of_discrete) fun i ↦ by
    have hi := init_bound_prob hH hT hdict hζ0 hζ1 hp (hS_data i) hR hδn (p := p); rwa [hdiv] at hi

private noncomputable def ceInitDict : TokenMixtureDictionary 3 1 where
  muPos := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  muNeg := EuclideanSpace.single (1 : Fin 3) (1 : ℝ)
  nu := fun _ ↦ EuclideanSpace.single (2 : Fin 3) (1 : ℝ)

/-- Counterexample showing the unadjusted $\log(1/\delta)$ form of `lem:init bound` (`ntk.tex:53`)
and P2 of `propo:good init dm1` at $n = 1$ fails even for noiseless DM1 ($H = 1$, $T = 2$,
$\zeta = 1/2$, $S = R = 1$, $P = 0$, $\mathbf{p} = 0$, $\delta = e^{-1/200}$). -/
theorem init_bound_unadjusted_false :
    ∃ (dict : TokenMixtureDictionary 3 1) (X : Matrix (Fin 2) (Fin 3) ℝ),
      dict.IsOrthogonalEqualEnergy 1 ∧
      IsTokenMixtureExample dict ({0} : Finset (Fin 2)) (1 / 2) 0 0 0 X 1 ∧
      (∀ t : Fin 2, ‖tokenRow X t‖ ≤ 1) ∧
      Real.exp (-1 / 200 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧
      rademacherProductMeasure (Fin 1)
        {α : Fin 1 → Bool | |multiHeadAttn X (firstPhaseInitMultiHead 1 2 dict (1 / 2) α 0)| ≤
          (2 : ℝ) * 1 * (1 + 0) * Real.sqrt (2 * Real.log (1 / Real.exp (-1 / 200 : ℝ)))} = 0 ∧
      rademacherProductMeasure (Fin 1)
        {α : Fin 1 → Bool | |multiHeadAttn X (firstPhaseInitMultiHead 1 2 dict (1 / 2) α 0)| ≤
          (2 : ℝ) * 1 * (1 + 0) * Real.sqrt (2 * Real.log (1 / Real.exp (-1 / 200 : ℝ)))} <
        ENNReal.ofReal (1 - Real.exp (-1 / 200 : ℝ)) := by
  let X : Matrix (Fin 2) (Fin 3) ℝ := tokenMixtureMatrix ceInitDict {0} (fun _ ↦ 0) (fun _ ↦ 0) 1
  have hdict : ceInitDict.IsOrthogonalEqualEnergy 1 :=
    TokenMixtureDictionary.isOrthogonalEqualEnergy_iff.mpr
      ⟨zero_lt_one, by simp [ceInitDict], by simp [ceInitDict], fun _ ↦ by simp [ceInitDict],
        by simp [ceInitDict, EuclideanSpace.inner_single_right],
        fun _ ↦ by simp [ceInitDict, EuclideanSpace.inner_single_right],
        fun _ ↦ by simp [ceInitDict, EuclideanSpace.inner_single_right],
        fun ℓ ℓ' hne ↦ absurd (Subsingleton.elim ℓ ℓ') hne⟩
  have hex : IsTokenMixtureExample ceInitDict ({0} : Finset (Fin 2)) (1 / 2) 0 0 0 X 1 :=
    isTokenMixtureExample_iff.mpr ⟨Or.inl rfl, by norm_num, by norm_num, by norm_num, fun t ↦
      ⟨fun ht ↦ by simp [X, ht], fun ht ↦ ⟨0, 0, by simp [isBoundedMixtureNoise_iff],
        by simp [X, ht]⟩⟩⟩
  have hδ : Real.exp (-1 / 200 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨Real.exp_pos _, by simpa using Real.exp_lt_exp.mpr (by norm_num : (-1 / 200 : ℝ) < 0)⟩
  have hrhs : (2 : ℝ) * 1 * (1 + 0) * Real.sqrt (2 * Real.log (1 / Real.exp (-1 / 200 : ℝ))) =
      1 / 5 := by
    rw [one_div, ← Real.exp_neg, show -(-1 / 200 : ℝ) = 1 / 200 by ring, Real.log_exp,
      show 2 * (1 / 200 : ℝ) = (1 / 10 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  have hval : ∀ α : Fin 1 → Bool,
      |multiHeadAttn X (firstPhaseInitMultiHead 1 2 ceInitDict (1 / 2) α 0)| = 1 / 4 := fun α ↦ by
    rw [multiHeadAttn_def, Fin.sum_univ_one, Nat.cast_one, Real.sqrt_one, inv_one, one_mul,
      headSlice_firstPhaseInitMultiHead, singleHeadAttn_firstPhaseInitHead_eq (by decide : 0 < 2),
      add_zero, Fin.sum_univ_two, show tokenRow X 0 = ceInitDict.muPos by simp [X],
      show tokenRow X 1 = ceInitDict.nu 0 by simp [X], real_inner_smul_left, inner_add_right,
      oracleClassifier_def, inner_sub_left, inner_sub_left]
    simp [ceInitDict, EuclideanSpace.inner_single_right]; norm_num [abs_mul, abs_boolSign]
  have hempty : {α : Fin 1 → Bool |
      |multiHeadAttn X (firstPhaseInitMultiHead 1 2 ceInitDict (1 / 2) α 0)| ≤
        (2 : ℝ) * 1 * (1 + 0) * Real.sqrt (2 * Real.log (1 / Real.exp (-1 / 200 : ℝ)))} = ∅ := by
    rw [hrhs]; ext α; simp only [hval α, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    norm_num
  exact ⟨ceInitDict, X, hdict, hex,
    fun t ↦ by simpa using tokenRow_norm_le_of_tokenMixture hdict hex t, hδ,
    by rw [hempty, measure_empty],
    by rw [hempty, measure_empty]; exact ENNReal.ofReal_pos.mpr (by linarith [hδ.2])⟩

/-! ### 3. Single-Head NTK Separability (`lem: singlehead ntk`) -/

/-- Exact $\mathbf{U}$-part of Lemma `lem: singlehead ntk` (`eq: margin-U` in `ntk.tex:129-130`):
$y\langle \nabla_{\mathbf{U}}\Phi(\mathbf{X}; \boldsymbol{\theta}^{(1)}),
\mathbf{U}_{\mathrm{opt}}\rangle_F \ge \frac{S\sqrt{T}}{\sqrt{2}}\big(\zeta - 2(1-\zeta)
\frac{Z_\mu}{S^2}\big)$. -/
theorem singleHeadNtk_U_part {T d M : ℕ} (hT : 0 < T) {dict : TokenMixtureDictionary d M}
    {S : ℝ} (hdict : dict.IsOrthogonalEqualEnergy S) {relSet : Finset (Fin T)}
    {ζ Zmu Znu Z : ℝ} {X : Matrix (Fin T) (Fin d) ℝ} {y : ℝ}
    (hex : IsTokenMixtureExample dict relSet ζ Zmu Znu Z X y)
    (αh : ℝ) (p : EuclideanSpace ℝ (Fin d)) :
    S * Real.sqrt T * (ζ - 2 * (1 - ζ) * Zmu / S ^ 2) / Real.sqrt 2 ≤
      y * matFrobInner (projU (gradient (singleHeadAttn X) (firstPhaseInitHead T dict ζ αh p)))
        (optU T S dict) := by
  have hT_ne : (T : ℝ) ≠ 0 := (Nat.cast_pos.mpr hT).ne'
  rw [projU_gradient_singleHeadAttn, projW_firstPhaseInitHead, Matrix.mul_zero, Matrix.zero_mul]
  have hrow : ∀ t : Fin T, ∀ j : Fin d,
      (rowSoftmax (0 : Matrix (Fin T) (Fin T) ℝ) * X) t j = (T : ℝ)⁻¹ * ∑ τ : Fin T, X τ j :=
    fun t j ↦ by
      rw [Matrix.mul_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun τ _ ↦ by rw [rowSoftmax_zero_apply hT t τ]
  have hlin : matFrobInner (rowSoftmax (0 : Matrix (Fin T) (Fin T) ℝ) * X) (optU T S dict) =
      linearAttnModel X (optU T S dict) := by
    rw [linearAttnModel_def, matFrobInner_def, matFrobInner_def]; simp_rw [hrow, optU_apply,
      targetUStar_apply]
    trans ∑ j : Fin d, ∑ τ : Fin T,
        X τ j * ((S * Real.sqrt (2 * (T : ℝ)))⁻¹ * (oracleClassifier dict).ofLp j)
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun τ _ ↦ by
        rw [show (T : ℝ) * ((T : ℝ)⁻¹ * X τ j *
            ((S * Real.sqrt (2 * (T : ℝ)))⁻¹ * (oracleClassifier dict).ofLp j)) =
          ((T : ℝ) * (T : ℝ)⁻¹) *
            (X τ j * ((S * Real.sqrt (2 * (T : ℝ)))⁻¹ * (oracleClassifier dict).ofLp j)) by ring,
          mul_inv_cancel₀ hT_ne, one_mul]
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [hlin]; have hmarg := linearAttnModel_optU_margin hT hdict hex
  rw [linearMarginGamma_def] at hmarg; exact hmarg.trans_eq' (by ring)

private lemma attnLogits_eq_mulVec' {T d : ℕ} (X : Matrix (Fin T) (Fin d) ℝ)
    (Q : Matrix (Fin d) (Fin d) ℝ) (t : Fin T) : (X * Q * Xᵀ) t = (X * Qᵀ).mulVec (X t) := by
  ext τ; simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct,
    Finset.sum_mul]
  exact Finset.sum_comm.trans
    (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)

private lemma dotProduct_transpose_mul_mulVec' {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (y : Fin m → ℝ) (b : Fin n → ℝ) : dotProduct (Aᵀ.mulVec y) b = dotProduct (A.mulVec b) y := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.sum_mul]
  exact Finset.sum_comm.trans
    (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)

private lemma matFrobInner_vecMulVec_mulVec {T d : ℕ} (X : Matrix (Fin T) (Fin d) ℝ)
    (w : Fin d → ℝ) (Q : Matrix (Fin d) (Fin d) ℝ) (t : Fin T) :
    matFrobInner (Matrix.vecMulVec (X t) ((Xᵀ * softmaxJac (0 : Fin T → ℝ) * X).mulVec w)) Q =
      dotProduct (X.mulVec w) ((softmaxJac (0 : Fin T → ℝ)).mulVec ((X * Q * Xᵀ) t)) := by
  rw [attnLogits_eq_mulVec', dotProduct_comm (X.mulVec w),
    ← dotProduct_transpose_mul_mulVec' (softmaxJac 0), softmaxJac_transpose,
    ← Matrix.mulVec_mulVec (X t) X Qᵀ, dotProduct_comm,
    ← dotProduct_transpose_mul_mulVec' X, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  simp only [matFrobInner_def, Matrix.vecMulVec_apply, dotProduct, Matrix.mulVec,
    Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)

private lemma matFrobNorm_mul_le {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin k) ℝ) :
    matFrobNorm (A * B) ≤ matFrobNorm A * matFrobNorm B := by
  refine le_of_sq_le_sq_nonneg (mul_nonneg (matFrobNorm_nonneg A) (matFrobNorm_nonneg B)) ?_
  rw [matFrobNorm_sq, mul_pow, matFrobNorm_sq, matFrobNorm_sq]
  calc ∑ i : Fin m, ∑ l : Fin k, (A * B) i l ^ 2
      ≤ ∑ i : Fin m, ∑ l : Fin k, (∑ j : Fin n, A i j ^ 2) * (∑ j : Fin n, B j l ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun l _ ↦ by
            rw [Matrix.mul_apply]
            exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ A i j) (fun j ↦ B j l)
    _ = (∑ i : Fin m, ∑ j : Fin n, A i j ^ 2) * (∑ j : Fin n, ∑ l : Fin k, B j l ^ 2) := by
          rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun j l ↦ B j l ^ 2),
            Finset.sum_mul]
          simp_rw [Finset.mul_sum]

private lemma norm_mulVec_le_matFrobNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    ‖WithLp.toLp 2 (A.mulVec v.ofLp)‖ ≤ matFrobNorm A * ‖v‖ := by
  refine le_of_sq_le_sq_nonneg (mul_nonneg (matFrobNorm_nonneg A) (norm_nonneg v)) ?_
  rw [EuclideanSpace.norm_sq_eq, mul_pow, matFrobNorm_sq, EuclideanSpace.norm_sq_eq]
  have hrow : ∀ i : Fin m,
      ‖(A.mulVec v.ofLp) i‖ ^ 2 ≤ (∑ j : Fin n, A i j ^ 2) * (∑ j : Fin n, ‖v.ofLp j‖ ^ 2) :=
    fun i ↦ by
      rw [Real.norm_eq_abs, sq_abs, Matrix.mulVec, dotProduct]
      simpa [Real.norm_eq_abs, sq_abs] using
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ A i j) (fun j ↦ v.ofLp j)
  exact (Finset.sum_le_sum fun i _ ↦ hrow i).trans_eq (Finset.sum_mul _ _ _).symm

private lemma matFrobNorm_transpose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    matFrobNorm Aᵀ = matFrobNorm A := by
  rw [matFrobNorm_def, matFrobNorm_def]; congr 1; exact Finset.sum_comm

private lemma matFrobNorm_softmaxJac_zero_le {T : ℕ} (hT : 0 < T) :
    matFrobNorm (softmaxJac (0 : Fin T → ℝ)) ≤ (Real.sqrt T)⁻¹ := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  refine le_of_sq_le_sq_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg T)) ?_
  rw [matFrobNorm_sq, inv_pow, Real.sq_sqrt hT_pos.le]
  have hent : ∀ t τ : Fin T, softmaxJac (0 : Fin T → ℝ) t τ =
      (if t = τ then (T : ℝ)⁻¹ else 0) - ((T : ℝ)⁻¹ * (T : ℝ)⁻¹) := fun t τ ↦ by
    rw [softmaxJac_apply, softmaxVec_zero_apply hT t, softmaxVec_zero_apply hT τ]
  simp_rw [hent, sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have h1 : ∑ t : Fin T, ∑ τ : Fin T, (if t = τ then (T : ℝ)⁻¹ else 0) ^ 2 = (T : ℝ)⁻¹ := by
    have hr : ∀ t : Fin T, ∑ τ : Fin T, (if t = τ then (T : ℝ)⁻¹ else 0) ^ 2 = ((T : ℝ)⁻¹) ^ 2 :=
      fun t ↦ by rw [Finset.sum_eq_single t (fun _ _ h ↦ by simp [h.symm]) (by simp)]; simp
    simp_rw [hr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hT_pos.ne']
  have h2 : ∑ t : Fin T, ∑ τ : Fin T,
      2 * (if t = τ then (T : ℝ)⁻¹ else 0) * ((T : ℝ)⁻¹ * (T : ℝ)⁻¹) = 2 * ((T : ℝ)⁻¹) ^ 2 := by
    have hr : ∀ t : Fin T, ∑ τ : Fin T,
        2 * (if t = τ then (T : ℝ)⁻¹ else 0) * ((T : ℝ)⁻¹ * (T : ℝ)⁻¹) = 2 * ((T : ℝ)⁻¹) ^ 3 :=
      fun t ↦ by
        rw [Finset.sum_eq_single t (fun _ _ h ↦ by simp [h.symm]) (by simp)]; simp [pow_three]; ring
    simp_rw [hr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hT_pos.ne']
  have h3 : ∑ t : Fin T, ∑ τ : Fin T, ((T : ℝ)⁻¹ * (T : ℝ)⁻¹) ^ 2 = ((T : ℝ)⁻¹) ^ 2 := by
    simp [Finset.sum_const, nsmul_eq_mul]; field_simp [hT_pos.ne']
  rw [h1, h2, h3]; linarith [sq_nonneg ((T : ℝ)⁻¹)]

private lemma abs_matFrobInner_le {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    |matFrobInner A B| ≤ matFrobNorm A * matFrobNorm B := by
  have hsq : |matFrobInner A B| ^ 2 ≤ (matFrobNorm A * matFrobNorm B) ^ 2 := by
    rw [sq_abs, matFrobInner_def, mul_pow, matFrobNorm_sq, matFrobNorm_sq]
    simpa only [Fintype.sum_prod_type] using Finset.sum_mul_sq_le_sq_mul_sq
      (Finset.univ : Finset (Fin m × Fin n)) (fun p ↦ A p.1 p.2) (fun p ↦ B p.1 p.2)
  exact le_of_sq_le_sq_nonneg (mul_nonneg (matFrobNorm_nonneg A) (matFrobNorm_nonneg B)) hsq

private lemma matFrobInner_sum_left {ι : Type*} {m n : ℕ} (s : Finset ι)
    (F : ι → Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin m) (Fin n) ℝ) :
    matFrobInner (∑ i ∈ s, F i) B = ∑ i ∈ s, matFrobInner (F i) B := by
  simp only [matFrobInner_def, Matrix.sum_apply, Finset.sum_mul]
  exact (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm

private lemma abs_termII_le {T d M : ℕ} (hT : 0 < T) {dict : TokenMixtureDictionary d M}
    {S : ℝ} (hdict : dict.IsOrthogonalEqualEnergy S) {relSet : Finset (Fin T)}
    {ζ Zmu Znu Z P : ℝ} {X : Matrix (Fin T) (Fin d) ℝ} {y : ℝ}
    (hex : IsTokenMixtureExample dict relSet ζ Zmu Znu Z X y)
    {p : EuclideanSpace ℝ (Fin d)} (hp : ‖p‖ ≤ P) :
    |y * ∑ t : Fin T, matFrobInner
        (Matrix.vecMulVec (X t) ((Xᵀ * softmaxJac (0 : Fin T → ℝ) * X).mulVec p.ofLp))
        (targetWStar dict)| ≤
      Real.sqrt (2 * ((M : ℝ) + 1)) * S ^ 2 * P * (T : ℝ) * Real.sqrt T * (S + Z) ^ 3 := by
  obtain ⟨hy, _, _, _, htok_ex⟩ := isTokenMixtureExample_iff.mp hex
  have hy_abs : |y| = 1 := by rcases hy with rfl | rfl <;> norm_num
  have hS : 0 < S := dict_S_pos hdict
  obtain ⟨_, _, _, hZ⟩ := isTokenMixtureExample_nonneg_bounds hT hex
  have hP : 0 ≤ P := (norm_nonneg p).trans hp
  have htok : ∀ t : Fin T, ‖tokenRow X t‖ ≤ S + Z := fun t ↦ by
    by_cases ht : t ∈ relSet
    · rw [(htok_ex t).1 ht]
      rcases TokenMixtureDictionary.isOrthogonalEqualEnergy_iff.mp hdict with ⟨_, hmp, hmn, _⟩
      split_ifs <;> linarith
    · obtain ⟨ℓ, z, hz, hxt⟩ := (htok_ex t).2 ht
      rw [hxt]; exact (norm_add_le _ _).trans (add_le_add
        ((TokenMixtureDictionary.isOrthogonalEqualEnergy_iff.mp hdict).2.2.2.1 ℓ).le
        (isBoundedMixtureNoise_iff.mp hz).2.2.2.2.2.2)
  have hX_frob : matFrobNorm X ≤ Real.sqrt T * (S + Z) := by
    refine le_of_sq_le_sq_nonneg (mul_nonneg (Real.sqrt_nonneg T) (by linarith)) ?_
    rw [matFrobNorm_sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg T)]
    exact (Finset.sum_le_sum fun t _ ↦ show ∑ j : Fin d, X t j ^ 2 ≤ (S + Z) ^ 2 by
      simpa [EuclideanSpace.norm_sq_eq, tokenRow_apply, Real.norm_eq_abs, sq_abs] using
        pow_le_pow_left₀ (norm_nonneg _) (htok t) 2).trans_eq
      (by simp [Finset.sum_const, nsmul_eq_mul])
  have hM_norm : matFrobNorm (Xᵀ * softmaxJac (0 : Fin T → ℝ) * X) ≤
      Real.sqrt T * (S + Z) ^ 2 := by
    have h1 := (matFrobNorm_mul_le (Xᵀ * softmaxJac 0) X).trans
      (mul_le_mul_of_nonneg_right (matFrobNorm_mul_le Xᵀ (softmaxJac 0)) (matFrobNorm_nonneg X))
    rw [matFrobNorm_transpose] at h1
    refine h1.trans ((mul_le_mul (mul_le_mul hX_frob (matFrobNorm_softmaxJac_zero_le hT)
      (matFrobNorm_nonneg _) (by positivity)) hX_frob (matFrobNorm_nonneg _)
      (by positivity)).trans_eq (by field_simp [(Real.sqrt_pos.mpr (Nat.cast_pos.mpr hT)).ne']))
  have hw_norm : ‖WithLp.toLp 2 ((Xᵀ * softmaxJac (0 : Fin T → ℝ) * X).mulVec p.ofLp)‖ ≤
      Real.sqrt T * (S + Z) ^ 2 * P :=
    (norm_mulVec_le_matFrobNorm _ p).trans (mul_le_mul hM_norm hp (norm_nonneg p) (by positivity))
  have hW_norm : matFrobNorm (targetWStar dict) = S ^ 2 * Real.sqrt (2 * ((M : ℝ) + 1)) := by
    rw [← Real.sqrt_sq (matFrobNorm_nonneg (targetWStar dict)), matFrobNorm_sq_targetWStar hdict,
      mul_comm (2 * ((M : ℝ) + 1)), Real.sqrt_mul (by positivity),
      show S ^ 4 = (S ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg S)]
  have hpt : ∀ t : Fin T, |matFrobInner (Matrix.vecMulVec (X t)
        ((Xᵀ * softmaxJac (0 : Fin T → ℝ) * X).mulVec p.ofLp)) (targetWStar dict)| ≤
      (S + Z) * (Real.sqrt T * (S + Z) ^ 2 * P) * (S ^ 2 * Real.sqrt (2 * ((M : ℝ) + 1))) :=
    fun t ↦ by
      have hvmv : matFrobNorm (Matrix.vecMulVec (X t)
          ((Xᵀ * softmaxJac (0 : Fin T → ℝ) * X).mulVec p.ofLp)) ≤ ‖tokenRow X t‖ *
            ‖WithLp.toLp 2 ((Xᵀ * softmaxJac (0 : Fin T → ℝ) * X).mulVec p.ofLp)‖ :=
        le_of_sq_le_sq_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) <| by
          simp only [matFrobNorm_sq, mul_pow, EuclideanSpace.norm_sq_eq, Matrix.vecMulVec_apply,
            Real.norm_eq_abs, sq_abs, tokenRow_apply, ← Finset.mul_sum, ← Finset.sum_mul, le_rfl]
      refine (abs_matFrobInner_le _ _).trans ?_; rw [hW_norm]
      exact mul_le_mul_of_nonneg_right
        (hvmv.trans (mul_le_mul (htok t) hw_norm (norm_nonneg _) (by positivity))) (by positivity)
  rw [abs_mul, hy_abs, one_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun t _ ↦ hpt t).trans_eq (by simp [Finset.sum_const]; ring))

private lemma termI_poly_lower {ζ S Zbar a₁ b₁ c₁ va vb cab : ℝ}
    (hζ0 : 0 < ζ) (hζ1 : ζ < 1) (hS : 0 < S) (hZ : 0 ≤ Zbar)
    (ha₁ : |a₁| ≤ Zbar) (hb₁ : |b₁| ≤ Zbar) (hc₁ : |c₁| ≤ Zbar)
    (hva_nn : 0 ≤ va) (hva_le : va ≤ Zbar ^ 2) (hvb_nn : 0 ≤ vb) (hvb_le : vb ≤ Zbar ^ 2)
    (hcab : |cab| ≤ (va + vb) / 2) :
    (1 - ζ) * ζ * (ζ * S ^ 6 - 3 * Zbar * S ^ 4 - (5 / 2) * Zbar ^ 2 * S ^ 2 -
        6 * Zbar ^ 3) / 2 ≤
      (ζ / 2) * (ζ * (1 - ζ) * S ^ 6
        + ζ * (1 - ζ) * (-(1 + ζ) * a₁ + ζ * b₁ + (1 - ζ) * c₁) * S ^ 4
        + (1 - ζ) * (va - (1 - ζ) * vb - ζ * cab + ζ * (2 * ζ - 1) * a₁ ^ 2
            - 2 * ζ * (1 - ζ) * b₁ ^ 2 + ζ * (1 - 2 * ζ) * a₁ * b₁
            - 2 * ζ * (1 - ζ) * a₁ * c₁) * S ^ 2
        + (1 - ζ) ^ 2 * (ζ * (a₁ - b₁) * (a₁ ^ 2 + b₁ ^ 2 + c₁ * (a₁ + b₁))
            + c₁ * (va - vb) + a₁ * va - b₁ * vb - (a₁ - b₁) * cab)) := by
  have h1ζ : 0 < 1 - ζ := sub_pos.mpr hζ1
  rcases abs_le.mp ha₁ with ⟨_, _⟩; rcases abs_le.mp hb₁ with ⟨_, _⟩
  rcases abs_le.mp hc₁ with ⟨_, _⟩
  have hS4_term : -(3 * Zbar) ≤ -(1 + ζ) * a₁ + ζ * b₁ + (1 - ζ) * c₁ := by nlinarith
  have hS2_term : -(5 / 2) * Zbar ^ 2 ≤
      va - (1 - ζ) * vb - ζ * cab + ζ * (2 * ζ - 1) * a₁ ^ 2 - 2 * ζ * (1 - ζ) * b₁ ^ 2 +
        ζ * (1 - 2 * ζ) * a₁ * b₁ - 2 * ζ * (1 - ζ) * a₁ * c₁ := by
    have hvar : -(Zbar ^ 2) ≤ va - (1 - ζ) * vb - ζ * cab := by
      have := (abs_le.mp hcab).2; nlinarith [sq_nonneg Zbar]
    have h1 : 0 ≤ Zbar ^ 2 - a₁ ^ 2 := by nlinarith
    have h2 : 0 ≤ Zbar ^ 2 - b₁ ^ 2 := by nlinarith
    have h3 : 0 ≤ Zbar ^ 2 + a₁ * b₁ := by nlinarith
    have h4 : 0 ≤ Zbar ^ 2 - a₁ * b₁ := by nlinarith
    have h5 : 0 ≤ Zbar ^ 2 - a₁ * c₁ := by nlinarith
    have hK : -(3 / 2) * Zbar ^ 2 ≤
        ζ * (2 * ζ - 1) * a₁ ^ 2 - 2 * ζ * (1 - ζ) * b₁ ^ 2 +
          ζ * (1 - 2 * ζ) * a₁ * b₁ - 2 * ζ * (1 - ζ) * a₁ * c₁ := by
      rcases le_total ζ (1 / 2) with hhalf | hhalf
      · have hp : 0 ≤ ζ * (1 - 2 * ζ) * (Zbar ^ 2 - a₁ ^ 2) +
            ζ * (1 - 2 * ζ) * (Zbar ^ 2 + a₁ * b₁) + 2 * ζ * (1 - ζ) * (Zbar ^ 2 - b₁ ^ 2) +
            2 * ζ * (1 - ζ) * (Zbar ^ 2 - a₁ * c₁) + (8 * (ζ - 3 / 8) ^ 2 + 3 / 8) * Zbar ^ 2 :=
          by have : 0 ≤ 1 - 2 * ζ := sub_nonneg.mpr (by linarith); positivity
        linarith [show ζ * (2 * ζ - 1) * a₁ ^ 2 - 2 * ζ * (1 - ζ) * b₁ ^ 2 +
            ζ * (1 - 2 * ζ) * a₁ * b₁ - 2 * ζ * (1 - ζ) * a₁ * c₁ + (3 / 2) * Zbar ^ 2 =
            ζ * (1 - 2 * ζ) * (Zbar ^ 2 - a₁ ^ 2) + ζ * (1 - 2 * ζ) * (Zbar ^ 2 + a₁ * b₁) +
              2 * ζ * (1 - ζ) * (Zbar ^ 2 - b₁ ^ 2) + 2 * ζ * (1 - ζ) * (Zbar ^ 2 - a₁ * c₁) +
              (8 * (ζ - 3 / 8) ^ 2 + 3 / 8) * Zbar ^ 2 by ring]
      · have hp : 0 ≤ ζ * (2 * ζ - 1) * a₁ ^ 2 + ζ * (2 * ζ - 1) * (Zbar ^ 2 - a₁ * b₁) +
            2 * ζ * (1 - ζ) * (Zbar ^ 2 - b₁ ^ 2) + 2 * ζ * (1 - ζ) * (Zbar ^ 2 - a₁ * c₁) +
            (2 * (ζ - 3 / 4) ^ 2 + 3 / 8) * Zbar ^ 2 :=
          by have : 0 ≤ 2 * ζ - 1 := sub_nonneg.mpr (by linarith); positivity
        linarith [show ζ * (2 * ζ - 1) * a₁ ^ 2 - 2 * ζ * (1 - ζ) * b₁ ^ 2 +
            ζ * (1 - 2 * ζ) * a₁ * b₁ - 2 * ζ * (1 - ζ) * a₁ * c₁ + (3 / 2) * Zbar ^ 2 =
            ζ * (2 * ζ - 1) * a₁ ^ 2 + ζ * (2 * ζ - 1) * (Zbar ^ 2 - a₁ * b₁) +
              2 * ζ * (1 - ζ) * (Zbar ^ 2 - b₁ ^ 2) + 2 * ζ * (1 - ζ) * (Zbar ^ 2 - a₁ * c₁) +
              (2 * (ζ - 3 / 4) ^ 2 + 3 / 8) * Zbar ^ 2 by ring]
    linarith
  have hS0_exact : -(8 * ζ + 5) * Zbar ^ 3 ≤
      ζ * (a₁ - b₁) * (a₁ ^ 2 + b₁ ^ 2 + c₁ * (a₁ + b₁)) + c₁ * (va - vb) +
        a₁ * va - b₁ * vb - (a₁ - b₁) * cab := by
    have hdiff_ab : |a₁ - b₁| ≤ 2 * Zbar := by linarith [abs_sub a₁ b₁]
    have hsum_ab : |a₁ + b₁| ≤ 2 * Zbar := by linarith [abs_add_le a₁ b₁]
    have hp1 : |ζ * (a₁ - b₁) * (a₁ ^ 2 + b₁ ^ 2 + c₁ * (a₁ + b₁))| ≤ 8 * ζ * Zbar ^ 3 := by
      have hc_ab : |c₁ * (a₁ + b₁)| ≤ 2 * Zbar ^ 2 := by
        rw [abs_mul]; exact (mul_le_mul hc₁ hsum_ab (abs_nonneg _) hZ).trans_eq (by ring)
      have hsq_ab : |a₁ ^ 2 + b₁ ^ 2| ≤ 2 * Zbar ^ 2 := by
        rw [abs_of_nonneg (add_nonneg (sq_nonneg a₁) (sq_nonneg b₁))]; nlinarith
      rw [abs_mul, abs_mul, abs_of_pos hζ0]
      exact (mul_le_mul (by nlinarith : ζ * |a₁ - b₁| ≤ 2 * ζ * Zbar)
        ((abs_add_le _ _).trans (by linarith : _ ≤ 4 * Zbar ^ 2))
        (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have hdv : |va - vb| ≤ Zbar ^ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hp2 : |c₁ * (va - vb)| ≤ Zbar ^ 3 := by
      rw [abs_mul]; exact (mul_le_mul hc₁ hdv (abs_nonneg _) hZ).trans_eq (by ring)
    have hp3 : |a₁ * va| ≤ Zbar ^ 3 := by
      rw [abs_mul, abs_of_nonneg hva_nn]
      exact (mul_le_mul ha₁ hva_le (by positivity) hZ).trans_eq (by ring)
    have hp4 : |b₁ * vb| ≤ Zbar ^ 3 := by
      rw [abs_mul, abs_of_nonneg hvb_nn]
      exact (mul_le_mul hb₁ hvb_le (by positivity) hZ).trans_eq (by ring)
    have hp5 : |(a₁ - b₁) * cab| ≤ 2 * Zbar ^ 3 := by
      rw [abs_mul]; exact (mul_le_mul hdiff_ab (hcab.trans (by linarith : (va + vb) / 2 ≤ Zbar ^ 2))
        (abs_nonneg _) (by linarith)).trans_eq (by ring)
    linarith [(abs_le.mp hp1).1, (abs_le.mp hp2).1, (abs_le.mp hp3).1, (abs_le.mp hp4).2,
      (abs_le.mp hp5).2]
  have h6 : (ζ / 2) * (ζ * (1 - ζ) * S ^ 6 + ζ * (1 - ζ) * (-(3 * Zbar)) * S ^ 4 +
      (1 - ζ) * (-(5 / 2) * Zbar ^ 2) * S ^ 2 + (1 - ζ) ^ 2 * (-(8 * ζ + 5) * Zbar ^ 3)) ≤ _ :=
    mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hS4_term (mul_nonneg hζ0.le h1ζ.le)) (by positivity)))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hS2_term h1ζ.le) (sq_nonneg S)))
      (mul_le_mul_of_nonneg_left hS0_exact (sq_nonneg (1 - ζ)))) (by positivity)
  linarith [show 0 ≤ (3 * (1 - ζ) ^ 2 * ζ * Zbar * S ^ 4 +
      (1 - ζ) * ζ * (8 * (ζ - 3 / 16) ^ 2 + 23 / 32) * Zbar ^ 3) / 2 by positivity,
    show (ζ / 2) * (ζ * (1 - ζ) * S ^ 6 + ζ * (1 - ζ) * (-(3 * Zbar)) * S ^ 4 +
      (1 - ζ) * (-(5 / 2) * Zbar ^ 2) * S ^ 2 + (1 - ζ) ^ 2 * (-(8 * ζ + 5) * Zbar ^ 3)) -
      (1 - ζ) * ζ * (ζ * S ^ 6 - 3 * Zbar * S ^ 4 - (5 / 2) * Zbar ^ 2 * S ^ 2 -
        6 * Zbar ^ 3) / 2 =
      (3 * (1 - ζ) ^ 2 * ζ * Zbar * S ^ 4 +
        (1 - ζ) * ζ * (8 * (ζ - 3 / 16) ^ 2 + 23 / 32) * Zbar ^ 3) / 2 by ring]

private lemma sum_rel_compl_prod {T : ℕ} (relSet : Finset (Fin T))
    (f : Fin T → Fin T → ℝ) (A B : ℝ) (C D : Fin T → ℝ)
    (h11 : ∀ t ∈ relSet, ∀ t' ∈ relSet, f t t' = A)
    (h12 : ∀ t ∈ relSet, ∑ t' ∈ relSetᶜ, f t t' = B)
    (h21 : ∀ t ∈ relSetᶜ, ∀ t' ∈ relSet, f t t' = C t)
    (h22 : ∀ t ∈ relSetᶜ, ∑ t' ∈ relSetᶜ, f t t' = D t) :
    ∑ t : Fin T, ∑ t' : Fin T, f t t' =
      (relSet.card : ℝ) * ((relSet.card : ℝ) * A + B) +
        ∑ t ∈ relSetᶜ, ((relSet.card : ℝ) * C t + D t) := by
  rw [← Finset.sum_add_sum_compl relSet]; congr 1
  · rw [Finset.sum_congr rfl fun t ht ↦ by rw [← Finset.sum_add_sum_compl relSet,
      Finset.sum_congr rfl (h11 t ht), Finset.sum_const, nsmul_eq_mul, h12 t ht],
      Finset.sum_const, nsmul_eq_mul]
  · exact Finset.sum_congr rfl fun t ht ↦ by
      rw [← Finset.sum_add_sum_compl relSet, Finset.sum_congr rfl (h21 t ht),
        Finset.sum_const, nsmul_eq_mul, h22 t ht]

private lemma termI_lower_bound {T d M : ℕ} (hT : 0 < T) {dict : TokenMixtureDictionary d M}
    {S : ℝ} (hdict : dict.IsOrthogonalEqualEnergy S) {relSet : Finset (Fin T)}
    {ζ Zmu Znu Z : ℝ} {X : Matrix (Fin T) (Fin d) ℝ} {y : ℝ}
    (hex : IsTokenMixtureExample dict relSet ζ Zmu Znu Z X y) :
    (T : ℝ) * (1 - ζ) * ζ * (ζ * S ^ 6 - 3 * max Zmu Znu * S ^ 4 -
        (5 / 2) * max Zmu Znu ^ 2 * S ^ 2 - 6 * max Zmu Znu ^ 3) / 2 ≤
      (ζ / 2) * (y * ∑ t : Fin T, matFrobInner
        (Matrix.vecMulVec (X t)
          ((Xᵀ * softmaxJac (0 : Fin T → ℝ) * X).mulVec (oracleClassifier dict).ofLp))
        (targetWStar dict)) := by
  have hS : 0 < S := dict_S_pos hdict
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  obtain ⟨hM_pos, hZmu, _, _⟩ := isTokenMixtureExample_nonneg_bounds hT hex
  rcases isTokenMixtureExample_iff.mp hex with ⟨hy, hζ0, hζ1, hcard, htok⟩
  have h1ζ : 0 < 1 - ζ := sub_pos.mpr hζ1
  have hcompl_card : ((relSetᶜ).card : ℝ) = (1 - ζ) * (T : ℝ) :=
    isTokenMixtureExample_card_compl hT hex
  have hZbar : 0 ≤ max Zmu Znu := le_max_of_le_left hZmu
  let zWit : Fin T → EuclideanSpace ℝ (Fin d) := fun t ↦
    if ht : t ∈ relSet then 0 else ((htok t).2 ht).choose_spec.choose
  let lWit : Fin T → Fin M := fun t ↦
    if ht : t ∈ relSet then ⟨0, hM_pos⟩ else ((htok t).2 ht).choose
  have hz_prop : ∀ t ∈ relSetᶜ, IsBoundedMixtureNoise dict Zmu Znu Z (zWit t) ∧
      tokenRow X t = dict.nu (lWit t) + zWit t := fun t ht ↦ by
    have hnt : t ∉ relSet := Finset.mem_compl.mp ht
    simp only [zWit, lWit, hnt, ↓reduceDIte]; exact ((htok t).2 hnt).choose_spec.choose_spec
  let a : Fin T → ℝ := fun t ↦ ⟪if y = 1 then dict.muPos else dict.muNeg, zWit t⟫_ℝ
  let b : Fin T → ℝ := fun t ↦ ⟪if y = 1 then dict.muNeg else dict.muPos, zWit t⟫_ℝ
  let c : Fin T → ℝ := fun t ↦ ∑ m : Fin M, ⟪dict.nu m, zWit t⟫_ℝ
  let w : ℝ := ((1 - ζ) * (T : ℝ))⁻¹
  have hw_pos : 0 < w := inv_pos.mpr (mul_pos h1ζ hT_pos)
  let a₁ := w * ∑ t ∈ relSetᶜ, a t
  let b₁ := w * ∑ t ∈ relSetᶜ, b t
  let c₁ := w * ∑ t ∈ relSetᶜ, c t
  let a₂ := w * ∑ t ∈ relSetᶜ, a t ^ 2
  let b₂ := w * ∑ t ∈ relSetᶜ, b t ^ 2
  let ab := w * ∑ t ∈ relSetᶜ, a t * b t
  let va := w * ∑ t ∈ relSetᶜ, (a t - a₁) ^ 2
  let vb := w * ∑ t ∈ relSetᶜ, (b t - b₁) ^ 2
  let cab := w * ∑ t ∈ relSetᶜ, (a t - a₁) * (b t - b₁)
  have hbounds : ∀ t ∈ relSetᶜ, |a t| ≤ max Zmu Znu ∧ |b t| ≤ max Zmu Znu ∧
      |c t| ≤ max Zmu Znu := fun t ht ↦ by
    rcases isBoundedMixtureNoise_iff.mp (hz_prop t ht).1 with ⟨_, _, _, _, _, hznu, _⟩
    have ha_le : |a t| ≤ Zmu := by dsimp only [a]; rw [real_inner_comm]; split_ifs <;> assumption
    have hb_le : |b t| ≤ Zmu := by dsimp only [b]; rw [real_inner_comm]; split_ifs <;> assumption
    have hc_le : |c t| ≤ Znu := by
      calc |c t| ≤ ∑ m : Fin M, |⟪dict.nu m, zWit t⟫_ℝ| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _m : Fin M, Znu / (M : ℝ) :=
            Finset.sum_le_sum fun m _ ↦ by rw [real_inner_comm]; exact hznu m
        _ = Znu := by simp [Finset.sum_const, mul_div_cancel₀ Znu (Nat.cast_ne_zero.mpr hM_pos.ne')]
    exact ⟨ha_le.trans (le_max_left _ _), hb_le.trans (le_max_left _ _),
      hc_le.trans (le_max_right _ _)⟩
  have havg_abs : ∀ (f : Fin T → ℝ) {B : ℝ} (_ : 0 ≤ B),
      (∀ t ∈ relSetᶜ, |f t| ≤ B) → |w * ∑ t ∈ relSetᶜ, f t| ≤ B := fun f B _ hf ↦ by
    rw [abs_mul, abs_of_pos hw_pos]
    exact (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum hf)) hw_pos.le).trans_eq (by
      rw [Finset.sum_const, nsmul_eq_mul, hcompl_card]; dsimp only [w]
      field_simp [h1ζ.ne', hT_pos.ne'])
  have ha₁ : |a₁| ≤ max Zmu Znu := havg_abs a hZbar fun t ht ↦ (hbounds t ht).1
  have hb₁ : |b₁| ≤ max Zmu Znu := havg_abs b hZbar fun t ht ↦ (hbounds t ht).2.1
  have hc₁ : |c₁| ≤ max Zmu Znu := havg_abs c hZbar fun t ht ↦ (hbounds t ht).2.2
  have ha₂_le : a₂ ≤ max Zmu Znu ^ 2 := (le_abs_self a₂).trans <| havg_abs (fun t ↦ a t ^ 2)
    (sq_nonneg _) fun t ht ↦ by
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hbounds t ht).1 2
  have hb₂_le : b₂ ≤ max Zmu Znu ^ 2 := (le_abs_self b₂).trans <| havg_abs (fun t ↦ b t ^ 2)
    (sq_nonneg _) fun t ht ↦ by
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hbounds t ht).2.1 2
  have hsum_eq : ∀ (f : Fin T → ℝ),
      ∑ t ∈ relSetᶜ, f t = (1 - ζ) * (T : ℝ) * (w * ∑ t ∈ relSetᶜ, f t) := fun f ↦ by
    dsimp only [w]; field_simp [h1ζ.ne', hT_pos.ne']
  have hcov_id : ∀ (f g : Fin T → ℝ) (mf mg : ℝ),
      ∑ t ∈ relSetᶜ, f t = (1 - ζ) * (T : ℝ) * mf →
      ∑ t ∈ relSetᶜ, g t = (1 - ζ) * (T : ℝ) * mg →
      w * ∑ t ∈ relSetᶜ, f t * g t =
        mf * mg + w * ∑ t ∈ relSetᶜ, (f t - mf) * (g t - mg) := fun f g mf mg hf hg ↦ by
    have hexp : ∑ t ∈ relSetᶜ, (f t - mf) * (g t - mg) = (∑ t ∈ relSetᶜ, f t * g t) -
        mf * (∑ t ∈ relSetᶜ, g t) - mg * (∑ t ∈ relSetᶜ, f t) +
          (relSetᶜ.card : ℝ) * (mf * mg) := by
      rw [Finset.sum_congr rfl fun t _ ↦ show (f t - mf) * (g t - mg) =
          f t * g t - mf * g t - mg * f t + mf * mg by ring]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      rw [← Finset.mul_sum, ← Finset.mul_sum]
    rw [hexp, hf, hg, hcompl_card]; dsimp only [w]; field_simp [h1ζ.ne', hT_pos.ne']; ring
  have hva_eq : a₂ = a₁ ^ 2 + va := by
    dsimp only [a₂, va]; simpa [sq] using hcov_id a a a₁ a₁ (hsum_eq a) (hsum_eq a)
  have hvb_eq : b₂ = b₁ ^ 2 + vb := by
    dsimp only [b₂, vb]; simpa [sq] using hcov_id b b b₁ b₁ (hsum_eq b) (hsum_eq b)
  have hcov_eq : ab = a₁ * b₁ + cab := hcov_id a b a₁ b₁ (hsum_eq a) (hsum_eq b)
  have hva_nn : 0 ≤ va := mul_nonneg hw_pos.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hvb_nn : 0 ≤ vb := mul_nonneg hw_pos.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hva_le : va ≤ max Zmu Znu ^ 2 := by linarith [sq_nonneg a₁]
  have hvb_le : vb ≤ max Zmu Znu ^ 2 := by linarith [sq_nonneg b₁]
  have hcab_le : |cab| ≤ (va + vb) / 2 := by
    dsimp only [cab, va, vb]; rw [abs_mul, abs_of_pos hw_pos]
    have hsum_le : |∑ t ∈ relSetᶜ, (a t - a₁) * (b t - b₁)| ≤
        ∑ t ∈ relSetᶜ, ((a t - a₁) ^ 2 + (b t - b₁) ^ 2) / 2 :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ ↦ by
        have h1 : 2 * |(a t - a₁) * (b t - b₁)| ≤ (a t - a₁) ^ 2 + (b t - b₁) ^ 2 := by
          rw [abs_mul, ← sq_abs (a t - a₁), ← sq_abs (b t - b₁)]
          linarith [sq_nonneg (|a t - a₁| - |b t - b₁|)]
        linarith)
    rw [← Finset.sum_div, Finset.sum_add_distrib] at hsum_le
    nlinarith [mul_le_mul_of_nonneg_left hsum_le hw_pos.le]
  let v : Fin T → ℝ := fun t' ↦ y * ⟪oracleClassifier dict, tokenRow X t'⟫_ℝ
  let r : Fin T → Fin T → ℝ := fun t t' ↦ (X * targetWStar dict * Xᵀ) t t'
  have hv_rel : ∀ t' ∈ relSet, v t' = S ^ 2 := fun t' ht' ↦
    mul_inner_oracleClassifier_rel hdict hex ht'
  have hv_irrel : ∀ t' ∈ relSetᶜ, v t' = a t' - b t' := fun t' ht' ↦ by
    dsimp only [v, a, b]
    rw [inner_oracleClassifier_irrel hdict (hz_prop t' ht').2, oracleClassifier_def, inner_sub_left]
    rcases hy with rfl | rfl <;> simp [show (-1 : ℝ) ≠ 1 by norm_num]
  have hr_irrel_rel : ∀ t ∈ relSetᶜ, ∀ t' ∈ relSet, r t t' = S ^ 4 + S ^ 2 * (a t + c t) :=
    fun t ht t' ht' ↦ by
      dsimp only [r, a, c]; rw [relevanceScore_irrel_rel hdict hex (hz_prop t ht).2 ht']; ring
  have hr_irrel_irrel : ∀ t ∈ relSetᶜ, ∀ t' ∈ relSetᶜ,
      r t t' = a t * a t' + b t * b t' + (S ^ 2 + c t) * (a t' + b t') := fun t ht t' ht' ↦ by
    dsimp only [r, a, b, c]
    rw [relevanceScore_irrel_irrel hdict (hz_prop t ht).2 (hz_prop t' ht').2, inner_add_left]
    rcases hy with rfl | rfl
    · simp
    · simp [show (-1 : ℝ) ≠ 1 by norm_num]; ring
  have hX_u : X.mulVec (oracleClassifier dict).ofLp =
      fun s ↦ ⟪oracleClassifier dict, tokenRow X s⟫_ℝ := funext fun s ↦ by
    rw [← sum_ofLp_mul_eq_inner', Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun j _ ↦ by simp only [tokenRow_apply]; ring
  have htermI_expand : y * ∑ t : Fin T, matFrobInner (Matrix.vecMulVec (X t)
        ((Xᵀ * softmaxJac (0 : Fin T → ℝ) * X).mulVec (oracleClassifier dict).ofLp))
        (targetWStar dict) =
      (T : ℝ)⁻¹ * (∑ t : Fin T, ∑ t' : Fin T, v t' * r t t') -
        ((T : ℝ) ^ 2)⁻¹ * (∑ t' : Fin T, v t') * (∑ t : Fin T, ∑ t' : Fin T, r t t') := by
    have hterm_t : ∀ t : Fin T, y * matFrobInner (Matrix.vecMulVec (X t)
          ((Xᵀ * softmaxJac (0 : Fin T → ℝ) * X).mulVec (oracleClassifier dict).ofLp))
          (targetWStar dict) =
        (T : ℝ)⁻¹ * (∑ t' : Fin T, v t' * r t t') -
          ((T : ℝ) ^ 2)⁻¹ * (∑ t' : Fin T, v t') * (∑ t' : Fin T, r t t') := fun t ↦ by
      rw [matFrobInner_vecMulVec_mulVec, hX_u, show (X * targetWStar dict * Xᵀ) t = r t from rfl]
      simp only [dotProduct, Matrix.mulVec, softmaxJac_apply]
      simp_rw [fun s : Fin T ↦ softmaxVec_zero_apply hT s, sub_mul, Finset.sum_sub_distrib,
        ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_sub,
        Finset.sum_sub_distrib]
      have h1 : y * ∑ x : Fin T, ⟪oracleClassifier dict, tokenRow X x⟫_ℝ * ((T : ℝ)⁻¹ * r t x) =
          (T : ℝ)⁻¹ * ∑ t' : Fin T, v t' * r t t' := by
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun t' _ ↦ by dsimp only [v]; ring
      have hrow : ∑ x₁ : Fin T, (T : ℝ)⁻¹ * (T : ℝ)⁻¹ * r t x₁ =
          ((T : ℝ) ^ 2)⁻¹ * ∑ t' : Fin T, r t t' := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have h2 : y * ∑ x : Fin T, ⟪oracleClassifier dict, tokenRow X x⟫_ℝ *
          ∑ x₁ : Fin T, (T : ℝ)⁻¹ * (T : ℝ)⁻¹ * r t x₁ =
          ((T : ℝ) ^ 2)⁻¹ * (∑ t' : Fin T, v t') * (∑ t' : Fin T, r t t') := by
        simp_rw [hrow, ← Finset.sum_mul]; rw [← mul_assoc, Finset.mul_sum]
        change (∑ t' : Fin T, v t') * (((T : ℝ) ^ 2)⁻¹ * ∑ t' : Fin T, r t t') = _; ring
      rw [mul_sub, h1, h2]
    rw [Finset.mul_sum]; simp_rw [hterm_t, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hlin_sum : ∀ (k₀ k₁ k₂ k₃ : ℝ),
      ∑ t ∈ relSetᶜ, (k₀ + k₁ * a t + k₂ * b t + k₃ * c t) =
        (1 - ζ) * (T : ℝ) * (k₀ + k₁ * a₁ + k₂ * b₁ + k₃ * c₁) := fun k₀ k₁ k₂ k₃ ↦ by
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcompl_card]
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hsum_eq a, hsum_eq b, hsum_eq c]
    dsimp only [a₁, b₁, c₁]; ring
  have hsum_v_eq : ∑ t' : Fin T, v t' = (T : ℝ) * (ζ * S ^ 2 + (1 - ζ) * (a₁ - b₁)) := by
    rw [← Finset.sum_add_sum_compl relSet, Finset.sum_congr rfl hv_rel, Finset.sum_const,
      nsmul_eq_mul, hcard, Finset.sum_congr rfl hv_irrel, Finset.sum_sub_distrib,
      hsum_eq a, hsum_eq b]; dsimp only [a₁, b₁]; ring
  have hsum_r_eq : ∑ t : Fin T, ∑ t' : Fin T, r t t' = (T : ℝ) ^ 2 *
      (ζ * S ^ 4 + ζ * (1 - ζ) * S ^ 2 * (2 * a₁ + c₁) +
        (1 - ζ) ^ 2 * (a₁ ^ 2 + b₁ ^ 2 + (S ^ 2 + c₁) * (a₁ + b₁))) := by
    have hr12 : ∀ t ∈ relSet, ∑ t' ∈ relSetᶜ, r t t' = (1 - ζ) * (T : ℝ) * (S ^ 2 * a₁) :=
      fun t ht ↦ by
        rw [Finset.sum_congr rfl fun t' ht' ↦ relevanceScore_rel_irrel hdict hex ht
          (hz_prop t' ht').2, ← Finset.mul_sum, hsum_eq a]; dsimp only [a₁]; ring
    have hr22 : ∀ t ∈ relSetᶜ, ∑ t' ∈ relSetᶜ, r t t' =
        (1 - ζ) * (T : ℝ) * (a t * a₁ + b t * b₁ + (S ^ 2 + c t) * (a₁ + b₁)) := fun t ht ↦ by
      rw [Finset.sum_congr rfl fun t' ht' ↦ show r t t' = 0 + (a t + (S ^ 2 + c t)) * a t' +
          (b t + (S ^ 2 + c t)) * b t' + 0 * c t' by rw [hr_irrel_irrel t ht t' ht']; ring,
        hlin_sum]; ring
    rw [sum_rel_compl_prod relSet r (S ^ 4) _ _ _ (fun t ht t' ht' ↦
        relevanceScore_rel_rel hdict hex ht ht') hr12 hr_irrel_rel hr22, hcard,
      Finset.sum_add_distrib, Finset.sum_congr rfl fun t _ ↦
        show (ζ * (T : ℝ)) * (S ^ 4 + S ^ 2 * (a t + c t)) = ζ * (T : ℝ) * S ^ 4 +
          (ζ * (T : ℝ) * S ^ 2) * a t + 0 * b t + (ζ * (T : ℝ) * S ^ 2) * c t by ring,
      Finset.sum_congr rfl fun t _ ↦ show (1 - ζ) * (T : ℝ) *
          (a t * a₁ + b t * b₁ + (S ^ 2 + c t) * (a₁ + b₁)) =
        (1 - ζ) * (T : ℝ) * S ^ 2 * (a₁ + b₁) + ((1 - ζ) * (T : ℝ) * a₁) * a t +
          ((1 - ζ) * (T : ℝ) * b₁) * b t + ((1 - ζ) * (T : ℝ) * (a₁ + b₁)) * c t by ring,
      hlin_sum, hlin_sum]; ring
  have hsum_vr_eq : ∑ t : Fin T, ∑ t' : Fin T, v t' * r t t' = (T : ℝ) ^ 2 *
      (ζ * S ^ 6 + ζ * (1 - ζ) * S ^ 4 * (a₁ + c₁) + ζ * (1 - ζ) * S ^ 2 * (a₂ - ab) +
        (1 - ζ) ^ 2 * (a₁ * (a₂ - ab) + b₁ * (ab - b₂) + (S ^ 2 + c₁) * (a₂ - b₂))) := by
    have hvr12 : ∀ t ∈ relSet, ∑ t' ∈ relSetᶜ, v t' * r t t' =
        (1 - ζ) * (T : ℝ) * S ^ 2 * (a₂ - ab) := fun t ht ↦ by
      rw [Finset.sum_congr rfl fun t' ht' ↦ show v t' * r t t' = S ^ 2 * (a t' ^ 2 - a t' * b t')
          by dsimp only [r]
             rw [hv_irrel t' ht', relevanceScore_rel_irrel hdict hex ht (hz_prop t' ht').2]; ring,
        ← Finset.mul_sum, Finset.sum_sub_distrib, hsum_eq (fun t' ↦ a t' ^ 2),
        hsum_eq (fun t' ↦ a t' * b t')]; dsimp only [a₂, ab]; ring
    have hvr22 : ∀ t ∈ relSetᶜ, ∑ t' ∈ relSetᶜ, v t' * r t t' = (1 - ζ) * (T : ℝ) *
        (a t * (a₂ - ab) + b t * (ab - b₂) + (S ^ 2 + c t) * (a₂ - b₂)) := fun t ht ↦ by
      rw [Finset.sum_congr rfl fun t' ht' ↦ show v t' * r t t' = a t * (a t' ^ 2 - a t' * b t') +
          b t * (a t' * b t' - b t' ^ 2) + (S ^ 2 + c t) * (a t' ^ 2 - b t' ^ 2) by
        rw [hv_irrel t' ht', hr_irrel_irrel t ht t' ht']; ring]
      simp only [Finset.sum_add_distrib]; rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
      simp only [Finset.sum_sub_distrib]
      rw [hsum_eq (fun t' ↦ a t' ^ 2), hsum_eq (fun t' ↦ a t' * b t'), hsum_eq (fun t' ↦ b t' ^ 2)]
      dsimp only [a₂, ab, b₂]; ring
    rw [sum_rel_compl_prod relSet (fun t t' ↦ v t' * r t t') (S ^ 6) _ _ _
      (fun t ht t' ht' ↦ by
        dsimp only [r]; rw [hv_rel t' ht', relevanceScore_rel_rel hdict hex ht ht']; ring)
      hvr12 (fun t ht t' ht' ↦ by rw [hv_rel t' ht', hr_irrel_rel t ht t' ht']) hvr22, hcard,
      Finset.sum_add_distrib, Finset.sum_congr rfl fun t _ ↦
        show (ζ * (T : ℝ)) * (S ^ 2 * (S ^ 4 + S ^ 2 * (a t + c t))) = ζ * (T : ℝ) * S ^ 6 +
          (ζ * (T : ℝ) * S ^ 4) * a t + 0 * b t + (ζ * (T : ℝ) * S ^ 4) * c t by ring,
      Finset.sum_congr rfl fun t _ ↦ show (1 - ζ) * (T : ℝ) * (a t * (a₂ - ab) + b t * (ab - b₂) +
          (S ^ 2 + c t) * (a₂ - b₂)) = (1 - ζ) * (T : ℝ) * S ^ 2 * (a₂ - b₂) +
          ((1 - ζ) * (T : ℝ) * (a₂ - ab)) * a t + ((1 - ζ) * (T : ℝ) * (ab - b₂)) * b t +
          ((1 - ζ) * (T : ℝ) * (a₂ - b₂)) * c t by ring,
      hlin_sum, hlin_sum]; ring
  rw [htermI_expand, hsum_v_eq, hsum_r_eq, hsum_vr_eq]
  have hid : (ζ / 2) * ((T : ℝ)⁻¹ * ((T : ℝ) ^ 2 *
      (ζ * S ^ 6 + ζ * (1 - ζ) * S ^ 4 * (a₁ + c₁) + ζ * (1 - ζ) * S ^ 2 * (a₂ - ab) +
        (1 - ζ) ^ 2 * (a₁ * (a₂ - ab) + b₁ * (ab - b₂) + (S ^ 2 + c₁) * (a₂ - b₂)))) -
      ((T : ℝ) ^ 2)⁻¹ * ((T : ℝ) * (ζ * S ^ 2 + (1 - ζ) * (a₁ - b₁))) * ((T : ℝ) ^ 2 *
        (ζ * S ^ 4 + ζ * (1 - ζ) * S ^ 2 * (2 * a₁ + c₁) +
          (1 - ζ) ^ 2 * (a₁ ^ 2 + b₁ ^ 2 + (S ^ 2 + c₁) * (a₁ + b₁))))) =
      (T : ℝ) * ((ζ / 2) * (ζ * (1 - ζ) * S ^ 6
        + ζ * (1 - ζ) * (-(1 + ζ) * a₁ + ζ * b₁ + (1 - ζ) * c₁) * S ^ 4
        + (1 - ζ) * (va - (1 - ζ) * vb - ζ * cab + ζ * (2 * ζ - 1) * a₁ ^ 2
            - 2 * ζ * (1 - ζ) * b₁ ^ 2 + ζ * (1 - 2 * ζ) * a₁ * b₁
            - 2 * ζ * (1 - ζ) * a₁ * c₁) * S ^ 2
        + (1 - ζ) ^ 2 * (ζ * (a₁ - b₁) * (a₁ ^ 2 + b₁ ^ 2 + c₁ * (a₁ + b₁))
            + c₁ * (va - vb) + a₁ * va - b₁ * vb - (a₁ - b₁) * cab))) := by
    rw [hva_eq, hvb_eq, hcov_eq]; field_simp [hT_pos.ne']; ring
  rw [hid]
  exact (mul_le_mul_of_nonneg_left (termI_poly_lower hζ0 hζ1 hS hZbar ha₁ hb₁ hc₁ hva_nn hva_le
    hvb_nn hvb_le hcab_le) hT_pos.le).trans_eq' (by ring)

/-- Tight $\mathbf{W}$-part of Lemma `lem: singlehead ntk` with $2\sqrt{2(M+1)}$ and
$P T^{3/2}(S+Z)^3$. -/
theorem singleHeadNtk_W_part_tight {T d M : ℕ} (hT : 0 < T) {dict : TokenMixtureDictionary d M}
    {S : ℝ} (hdict : dict.IsOrthogonalEqualEnergy S) {relSet : Finset (Fin T)}
    {ζ Zmu Znu Z P αh : ℝ} {p : EuclideanSpace ℝ (Fin d)}
    {X : Matrix (Fin T) (Fin d) ℝ} {y : ℝ}
    (hex : IsTokenMixtureExample dict relSet ζ Zmu Znu Z X y)
    (hp : ‖p‖ ≤ P) (hα : αh = 1 ∨ αh = -1) :
    (T : ℝ) * (1 - ζ) * ζ * (ζ * S ^ 4 - 3 * max Zmu Znu * S ^ 2 -
        (5 / 2) * max Zmu Znu ^ 2 - 6 * max Zmu Znu ^ 3 / S ^ 2) /
        (2 * Real.sqrt (2 * ((M : ℝ) + 1))) -
      P * (T : ℝ) * Real.sqrt T * (S + Z) ^ 3 ≤
      y * matFrobInner (projW (gradient (singleHeadAttn X) (firstPhaseInitHead T dict ζ αh p)))
        ((if 0 ≤ αh then (1 : ℝ) else -1) • optW S dict) := by
  have hS : 0 < S := dict_S_pos hdict
  have hM_pos : 0 < Real.sqrt (2 * ((M : ℝ) + 1)) := by positivity
  have hsign : (if 0 ≤ αh then (1 : ℝ) else -1) = αh := by rcases hα with rfl | rfl <;> norm_num
  have hα2 : αh * αh = 1 := by rcases hα with rfl | rfl <;> norm_num
  let A : Matrix (Fin d) (Fin d) ℝ := ∑ t : Fin T, Matrix.vecMulVec (X t)
    ((Xᵀ * softmaxJac (0 : Fin T → ℝ) * X).mulVec (oracleClassifier dict).ofLp)
  let B : Matrix (Fin d) (Fin d) ℝ := ∑ t : Fin T, Matrix.vecMulVec (X t)
    ((Xᵀ * softmaxJac (0 : Fin T → ℝ) * X).mulVec p.ofLp)
  have hgradW : projW (gradient (singleHeadAttn X) (firstPhaseInitHead T dict ζ αh p)) =
      (αh * (ζ / 2)) • A + αh • B := by
    rw [projW_gradient_singleHeadAttn, projW_firstPhaseInitHead]
    simp only [Matrix.transpose_zero, Matrix.mul_zero, Matrix.zero_mulVec, projU_firstPhaseInitHead]
    ext i j
    simp only [A, B, Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
      Matrix.mulVec, dotProduct, Matrix.of_apply, smul_eq_mul, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ ↦ by
      simp only [mul_add, Finset.sum_add_distrib]
      exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)
        (Finset.sum_congr rfl fun _ _ ↦ by ring)
  have hinner_eq : y * matFrobInner
      (projW (gradient (singleHeadAttn X) (firstPhaseInitHead T dict ζ αh p)))
      ((if 0 ≤ αh then (1 : ℝ) else -1) • optW S dict) =
      (S ^ 2 * Real.sqrt (2 * ((M : ℝ) + 1)))⁻¹ *
        ((ζ / 2) * (y * matFrobInner A (targetWStar dict)) +
          y * matFrobInner B (targetWStar dict)) := by
    rw [hsign, hgradW]
    have hpull : ∀ (c : ℝ) (K : Matrix (Fin d) (Fin d) ℝ),
        matFrobInner (c • K) (αh • optW S dict) = (S ^ 2 * Real.sqrt (2 * ((M : ℝ) + 1)))⁻¹ *
            ((αh * c) * matFrobInner K (targetWStar dict)) := fun c K ↦ by
      simp only [matFrobInner_def, Matrix.smul_apply, optW_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hadd : matFrobInner ((αh * (ζ / 2)) • A + αh • B) (αh • optW S dict) =
        matFrobInner ((αh * (ζ / 2)) • A) (αh • optW S dict) +
        matFrobInner (αh • B) (αh • optW S dict) := by
      simp only [matFrobInner_def, Matrix.add_apply, add_mul, Finset.sum_add_distrib]
    rw [hadd, hpull, hpull, show αh * (αh * (ζ / 2)) = ζ / 2 by rw [← mul_assoc, hα2, one_mul],
      hα2, one_mul]; ring
  rw [hinner_eq]
  have hI := termI_lower_bound hT hdict hex
  have hII := (abs_le.mp (abs_termII_le hT hdict hex hp)).1
  simp only [A, B, matFrobInner_sum_left]
  rw [show (T : ℝ) * (1 - ζ) * ζ * (ζ * S ^ 4 - 3 * max Zmu Znu * S ^ 2 -
      (5 / 2) * max Zmu Znu ^ 2 - 6 * max Zmu Znu ^ 3 / S ^ 2) /
      (2 * Real.sqrt (2 * ((M : ℝ) + 1))) - P * (T : ℝ) * Real.sqrt T * (S + Z) ^ 3 =
      (S ^ 2 * Real.sqrt (2 * ((M : ℝ) + 1)))⁻¹ *
        ((T : ℝ) * (1 - ζ) * ζ * (ζ * S ^ 6 - 3 * max Zmu Znu * S ^ 4 -
          (5 / 2) * max Zmu Znu ^ 2 * S ^ 2 - 6 * max Zmu Znu ^ 3) / 2 -
          Real.sqrt (2 * ((M : ℝ) + 1)) * S ^ 2 * P * (T : ℝ) * Real.sqrt T * (S + Z) ^ 3) by
    field_simp [hS.ne', hM_pos.ne']]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- Exact $\mathbf{W}$-part of Lemma `lem: singlehead ntk` (`eq: margin-W` in `ntk.tex:276`). -/
theorem singleHeadNtk_W_part {T d M : ℕ} (hT : 0 < T) {dict : TokenMixtureDictionary d M}
    {S : ℝ} (hdict : dict.IsOrthogonalEqualEnergy S) {relSet : Finset (Fin T)}
    {ζ Zmu Znu Z P αh : ℝ} {p : EuclideanSpace ℝ (Fin d)}
    {X : Matrix (Fin T) (Fin d) ℝ} {y : ℝ}
    (hex : IsTokenMixtureExample dict relSet ζ Zmu Znu Z X y)
    (hp : ‖p‖ ≤ P) (hα : αh = 1 ∨ αh = -1) :
    (T : ℝ) * (1 - ζ) * ζ * (ζ * S ^ 4 - 7 * max Zmu Znu * S ^ 2 -
        12 * max Zmu Znu ^ 2 - 16 * max Zmu Znu ^ 3 / S ^ 2) /
        (4 * Real.sqrt (2 * ((M : ℝ) + 1))) -
      P * (T : ℝ) ^ (2 : ℕ) * Real.sqrt T * (S + Z) ^ 3 ≤
      y * matFrobInner (projW (gradient (singleHeadAttn X) (firstPhaseInitHead T dict ζ αh p)))
        ((if 0 ≤ αh then (1 : ℝ) else -1) • optW S dict) := by
  have hS : 0 < S := dict_S_pos hdict
  obtain ⟨_, hZmu, _, hZ⟩ := isTokenMixtureExample_nonneg_bounds hT hex
  rcases isTokenMixtureExample_iff.mp hex with ⟨_, hζ0, hζ1, _, _⟩
  have h1ζ : 0 < 1 - ζ := sub_pos.mpr hζ1
  have hZbar : 0 ≤ max Zmu Znu := le_max_of_le_left hZmu
  have hP : 0 ≤ P := (norm_nonneg p).trans hp
  have hT1 : (1 : ℝ) ≤ T := Nat.one_le_cast.mpr hT
  have hP_le : P * (T : ℝ) * Real.sqrt T * (S + Z) ^ 3 ≤
      P * (T : ℝ) ^ (2 : ℕ) * Real.sqrt T * (S + Z) ^ 3 := by
    have hcoeff : 0 ≤ P * Real.sqrt T * (S + Z) ^ 3 := by positivity
    nlinarith [show (T : ℝ) ≤ (T : ℝ) ^ 2 by nlinarith]
  have hnum : (ζ * S ^ 4 - 7 * max Zmu Znu * S ^ 2 - 12 * max Zmu Znu ^ 2 -
      16 * max Zmu Znu ^ 3 / S ^ 2) / 4 ≤
      (ζ * S ^ 4 - 3 * max Zmu Znu * S ^ 2 - (5 / 2) * max Zmu Znu ^ 2 -
        6 * max Zmu Znu ^ 3 / S ^ 2) / 2 := by
    rw [mul_div_assoc 16, mul_div_assoc 6]
    linarith [mul_nonneg hζ0.le (pow_nonneg hS.le 4), mul_nonneg hZbar (sq_nonneg S),
      sq_nonneg (max Zmu Znu), div_nonneg (pow_nonneg hZbar 3) (sq_nonneg S)]
  have hW1 : (T : ℝ) * (1 - ζ) * ζ * (ζ * S ^ 4 - 7 * max Zmu Znu * S ^ 2 -
      12 * max Zmu Znu ^ 2 - 16 * max Zmu Znu ^ 3 / S ^ 2) /
      (4 * Real.sqrt (2 * ((M : ℝ) + 1))) ≤
      (T : ℝ) * (1 - ζ) * ζ * (ζ * S ^ 4 - 3 * max Zmu Znu * S ^ 2 -
        (5 / 2) * max Zmu Znu ^ 2 - 6 * max Zmu Znu ^ 3 / S ^ 2) /
        (2 * Real.sqrt (2 * ((M : ℝ) + 1))) :=
    ((mul_le_mul_of_nonneg_left hnum (show 0 ≤ (T : ℝ) * (1 - ζ) * ζ /
      Real.sqrt (2 * ((M : ℝ) + 1)) by positivity)).trans_eq (by ring)).trans_eq' (by ring)
  exact le_trans (sub_le_sub hW1 hP_le) (singleHeadNtk_W_part_tight hT hdict hex hp hα)

/-- Pointwise single-head NTK separability (`lem: singlehead ntk` for each sign $\alpha \in
\{\pm 1\}$): $y \langle \nabla \Phi(\mathbf{X}; \boldsymbol{\theta}^{(1)}(\alpha)),
\boldsymbol{\theta}_\star(\alpha) \rangle \ge \gamma_\star$. -/
theorem singleHead_ntk_pointwise {T d M : ℕ} (hT : 0 < T) {dict : TokenMixtureDictionary d M}
    {S : ℝ} (hdict : dict.IsOrthogonalEqualEnergy S) {relSet : Finset (Fin T)}
    {ζ Zmu Znu Z P αh : ℝ} {X : Matrix (Fin T) (Fin d) ℝ} {y : ℝ}
    (hex : IsTokenMixtureExample dict relSet ζ Zmu Znu Z X y)
    {p : EuclideanSpace ℝ (Fin d)} (hp : ‖p‖ ≤ P) (hα : αh = 1 ∨ αh = -1) :
    ntkMarginGammaStar T M ζ S Z Zmu Znu P ≤
      y * ⟪gradient (singleHeadAttn X) (firstPhaseInitHead T dict ζ αh p),
        singleHeadNtkStar T S dict αh⟫_ℝ := by
  have hdecomp : y * ⟪gradient (singleHeadAttn X) (firstPhaseInitHead T dict ζ αh p),
      singleHeadNtkStar T S dict αh⟫_ℝ =
      y * matFrobInner (projW (gradient (singleHeadAttn X) (firstPhaseInitHead T dict ζ αh p)))
        ((if 0 ≤ αh then (1 : ℝ) else -1) • optW S dict) +
      y * matFrobInner (projU (gradient (singleHeadAttn X) (firstPhaseInitHead T dict ζ αh p)))
        (optU T S dict) := by
    nth_rw 1 [← mkHeadParam_projU_projW (gradient (singleHeadAttn X) _)]
    rw [singleHeadNtkStar_def, inner_mkHeadParam, mul_add, add_comm]
  rw [hdecomp, ntkMarginGammaStar_def]
  exact add_le_add (singleHeadNtk_W_part hT hdict hex hp hα)
    (singleHeadNtk_U_part hT hdict hex αh p)

/-- Expectation form of Lemma `lem: singlehead ntk` (`ntk.tex:93`):
$\mathbb{E}_{\alpha \sim \mathrm{Unif}\{\pm 1\}}[y \langle \nabla \Phi(\mathbf{X};
\boldsymbol{\theta}^{(1)}(\alpha)), \boldsymbol{\theta}_\star(\alpha) \rangle] \ge
\gamma_\star$. -/
theorem singleHead_ntk_expectation {T d M : ℕ} (hT : 0 < T) {dict : TokenMixtureDictionary d M}
    {S : ℝ} (hdict : dict.IsOrthogonalEqualEnergy S) {relSet : Finset (Fin T)}
    {ζ Zmu Znu Z P : ℝ} {X : Matrix (Fin T) (Fin d) ℝ} {y : ℝ}
    (hex : IsTokenMixtureExample dict relSet ζ Zmu Znu Z X y)
    {p : EuclideanSpace ℝ (Fin d)} (hp : ‖p‖ ≤ P) :
    ntkMarginGammaStar T M ζ S Z Zmu Znu P ≤
      ∫ b : Bool, y * ⟪gradient (singleHeadAttn X) (firstPhaseInitHead T dict ζ (boolSign b) p),
        singleHeadNtkStar T S dict (boolSign b)⟫_ℝ
        ∂bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩ := by
  rw [integral_bernoulliMeasure]
  have ht := singleHead_ntk_pointwise hT hdict hex hp (Or.inl rfl)
  have hf := singleHead_ntk_pointwise hT hdict hex hp (Or.inr rfl)
  simp only [boolSign_true, boolSign_false, smul_eq_mul] at ht hf ⊢; linarith

/-! ### 4. Multi-Head NTK Margin Concentration
    (`lem:empirical margin general`, `lem: margin whp`) -/

/-- Per-head NTK inner-product magnitude bound (`ntk.tex:331`):
$|y \langle \nabla \Phi(\mathbf{X}; \boldsymbol{\theta}_h^{(1)}),
\boldsymbol{\theta}_\star(\alpha_h) \rangle| \le 2 (2 R^3 T (S + P) + \sqrt{T} R)$. -/
theorem abs_singleHead_ntk_le {T d M : ℕ} (hT : 0 < T) {dict : TokenMixtureDictionary d M}
    {S : ℝ} (hdict : dict.IsOrthogonalEqualEnergy S) {relSet : Finset (Fin T)}
    {ζ Zmu Znu Z P R : ℝ} {X : Matrix (Fin T) (Fin d) ℝ} {y : ℝ}
    (hex : IsTokenMixtureExample dict relSet ζ Zmu Znu Z X y)
    {p : EuclideanSpace ℝ (Fin d)} (hp : ‖p‖ ≤ P) (hR1 : 1 ≤ R)
    (hRS : Real.sqrt (S ^ 2 + Z ^ 2 + 2 * Znu / (M : ℝ)) ≤ R) (b : Bool) :
    |y * ⟪gradient (singleHeadAttn X) (firstPhaseInitHead T dict ζ (boolSign b) p),
        singleHeadNtkStar T S dict (boolSign b)⟫_ℝ| ≤
      2 * (2 * R ^ 3 * (T : ℝ) * (S + P) + Real.sqrt T * R) := by
  rcases isTokenMixtureExample_iff.mp hex with ⟨hy, hζ0, hζ1, _, _⟩
  have hy_abs : |y| = 1 := by rcases hy with rfl | rfl <;> norm_num
  have hS : 0 ≤ S := (dict_S_pos hdict).le
  have hP : 0 ≤ P := (norm_nonneg p).trans hp
  have hgrad := norm_gradient_singleHeadAttn_le_of_isBoundedTokenPair
    (isBoundedTokenPair_of_tokenMixture hdict hex hR1 hRS)
    (firstPhaseInitHead T dict ζ (boolSign b) p)
  have hθ_norm : matFrobNorm (projU (firstPhaseInitHead T dict ζ (boolSign b) p)) ≤
      Real.sqrt T * (S + P) := by
    have hsq : matFrobNorm (projU (firstPhaseInitHead T dict ζ (boolSign b) p)) ^ 2 =
        ‖firstPhaseInitHead T dict ζ (boolSign b) p‖ ^ 2 := by
      conv_rhs => rw [← mkHeadParam_projU_projW (firstPhaseInitHead T dict ζ (boolSign b) p)]
      simp [norm_sq_mkHeadParam, matFrobNorm_sq]
    exact le_of_sq_le_sq_nonneg (by positivity) (hsq ▸ pow_le_pow_left₀ (norm_nonneg _)
      (norm_firstPhaseInitHead_le T hdict hζ0.le hζ1.le (by cases b <;> simp) hp) 2)
  have hgrad2 : ‖gradient (singleHeadAttn X) (firstPhaseInitHead T dict ζ (boolSign b) p)‖ ≤
      2 * R ^ 3 * (T : ℝ) * (S + P) + Real.sqrt T * R := by
    have hmul : Real.sqrt T * R *
        (2 * R ^ 2 * matFrobNorm (projU (firstPhaseInitHead T dict ζ (boolSign b) p)) + 1) ≤
        Real.sqrt T * R * (2 * R ^ 2 * (Real.sqrt T * (S + P)) + 1) := by gcongr
    refine hgrad.trans (hmul.trans_eq ?_)
    rw [show Real.sqrt T * R * (2 * R ^ 2 * (Real.sqrt T * (S + P)) + 1) =
        2 * R ^ 3 * (Real.sqrt T * Real.sqrt T) * (S + P) + Real.sqrt T * R by ring,
      Real.mul_self_sqrt (Nat.cast_nonneg T)]
  rw [abs_mul, hy_abs, one_mul]
  refine (abs_real_inner_le_norm _ _).trans ?_; rw [norm_singleHeadNtkStar hT hdict]
  exact (mul_le_mul hgrad2 sqrt_two_le_two (by positivity) (by positivity)).trans_eq (by ring)

/-- Lemma `lem:empirical margin general` (`ntk.tex:315-351`): single-sample empirical NTK margin
concentration over $\alpha \sim \mathrm{Unif}\{\pm 1\}^H$ with probability at least $1 - \delta$. -/
theorem empirical_margin_general {H T d M : ℕ} (hH : 0 < H) (hT : 0 < T)
    {dict : TokenMixtureDictionary d M} {S : ℝ} (hdict : dict.IsOrthogonalEqualEnergy S)
    {relSet : Finset (Fin T)} {ζ Zmu Znu Z P R : ℝ} {X : Matrix (Fin T) (Fin d) ℝ} {y : ℝ}
    (hex : IsTokenMixtureExample dict relSet ζ Zmu Znu Z X y)
    {p : EuclideanSpace ℝ (Fin d)} (hp : ‖p‖ ≤ P) (hR1 : 1 ≤ R)
    (hRS : Real.sqrt (S ^ 2 + Z ^ 2 + 2 * Znu / (M : ℝ)) ≤ R) {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) :
    ENNReal.ofReal (1 - δ) ≤ rademacherProductMeasure (Fin H)
      {α | ntkMarginGammaStar T M ζ S Z Zmu Znu P -
          2 * (2 * R ^ 3 * (T : ℝ) * (S + P) + Real.sqrt T * R) *
            Real.sqrt (2 * Real.log (1 / δ) / (H : ℝ)) ≤
        y * ⟪gradient (multiHeadAttn X) (firstPhaseInitMultiHead H T dict ζ α p),
          multiHeadNtkStar H T S dict α⟫_ℝ} := by
  have hS : 0 ≤ S := (dict_S_pos hdict).le
  have hP : 0 ≤ P := (norm_nonneg p).trans hp
  have hH_pos : (0 : ℝ) < H := Nat.cast_pos.mpr hH
  let B : ℝ := 2 * (2 * R ^ 3 * (T : ℝ) * (S + P) + Real.sqrt T * R)
  have hB : 0 ≤ B := by positivity
  let f : Bool → ℝ := fun b ↦
    y * ⟪gradient (singleHeadAttn X) (firstPhaseInitHead T dict ζ (boolSign b) p),
      singleHeadNtkStar T S dict (boolSign b)⟫_ℝ
  let Xh : Fin H → (Fin H → Bool) → ℝ := fun h α ↦ f (α h)
  let μ : ℝ := ∫ b : Bool, f b ∂bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩
  obtain ⟨hindep, hmp⟩ := rademacher_coord_properties (H := H)
  have hmeas : Measurable f := Measurable.of_discrete
  have hintX : ∀ h : Fin H, Integrable (Xh h) (rademacherProductMeasure (Fin H)) := fun h ↦
    Integrable.of_bound (hmeas.comp (hmp h).measurable).aestronglyMeasurable B
      (Filter.Eventually.of_forall fun α ↦ by
        rw [Real.norm_eq_abs]; exact abs_singleHead_ntk_le hT hdict hex hp hR1 hRS (α h))
  have hhoeff := hoeffding_avg_ge_prob (rademacherProductMeasure (Fin H)) hH
    (hindep.comp (fun _ b ↦ f b) fun _ ↦ hmeas) hintX (fun h ↦ integral_rademacher_coord h f) hB
    (fun h ↦ Filter.Eventually.of_forall
      fun α ↦ abs_singleHead_ntk_le hT hdict hex hp hR1 hRS (α h)) hδ
  have hμ_ge : ntkMarginGammaStar T M ζ S Z Zmu Znu P ≤ μ :=
    singleHead_ntk_expectation hT hdict hex hp
  have hsqrt_id : 2 * B * Real.sqrt (Real.log (1 / δ) / (2 * (H : ℝ))) =
      B * Real.sqrt (2 * Real.log (1 / δ) / (H : ℝ)) := by
    rw [mul_comm 2 B, mul_assoc B 2, two_mul_sqrt_div_two hH_pos]
  refine hhoeff.trans (measure_mono fun α hα ↦ ?_); simp only [Set.mem_ofPred_eq] at hα ⊢
  have hinner : y * ⟪gradient (multiHeadAttn X) (firstPhaseInitMultiHead H T dict ζ α p),
      multiHeadNtkStar H T S dict α⟫_ℝ = (H : ℝ)⁻¹ * ∑ h : Fin H, Xh h α := by
    rw [inner_gradient_multiHeadAttn, Finset.sum_congr rfl fun h _ ↦ by
      rw [headSlice_firstPhaseInitMultiHead, headSlice_multiHeadNtkStar, real_inner_smul_right],
      ← Finset.mul_sum, ← mul_assoc (Real.sqrt H)⁻¹, ← mul_inv,
      Real.mul_self_sqrt hH_pos.le, mul_left_comm y, Finset.mul_sum]
  rw [hinner, ← hsqrt_id]; exact (sub_le_sub_right hμ_ge _).trans hα

/-- Lemma `lem: margin whp` (`ntk.tex:354-368`): uniform $n$-sample NTK separability with margin
$\gamma_\star / 2$ holding with probability at least $1 - \delta$. -/
theorem margin_whp {n H T d M : ℕ} (hn : 0 < n) (hH : 0 < H) (hT : 0 < T)
    {dict : TokenMixtureDictionary d M} {S : ℝ} (hdict : dict.IsOrthogonalEqualEnergy S)
    {ζ Zmu Znu Z P R : ℝ} (S_data : Fin n → Matrix (Fin T) (Fin d) ℝ × ℝ)
    (hS_data : ∀ i : Fin n, ∃ relSet : Finset (Fin T),
      IsTokenMixtureExample dict relSet ζ Zmu Znu Z (S_data i).1 (S_data i).2)
    {p : EuclideanSpace ℝ (Fin d)} (hp : ‖p‖ ≤ P) (hR1 : 1 ≤ R)
    (hRS : Real.sqrt (S ^ 2 + Z ^ 2 + 2 * Znu / (M : ℝ)) ≤ R)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1)
    (hγ : 0 < ntkMarginGammaStar T M ζ S Z Zmu Znu P)
    (hH_cond : 4 * ((2 * R ^ 3 * (T : ℝ) * (S + P) + Real.sqrt T * R) /
        ntkMarginGammaStar T M ζ S Z Zmu Znu P) * Real.sqrt (2 * Real.log ((n : ℝ) / δ)) ≤
      Real.sqrt H) :
    ENNReal.ofReal (1 - δ) ≤ rademacherProductMeasure (Fin H)
      {α | ∀ i : Fin n, ntkMarginGammaStar T M ζ S Z Zmu Znu P / 2 ≤
        (S_data i).2 * ⟪gradient (multiHeadAttn (S_data i).1)
          (firstPhaseInitMultiHead H T dict ζ α p), multiHeadNtkStar H T S dict α⟫_ℝ} := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hsqrtH_pos : 0 < Real.sqrt H := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hH)
  have hδn : δ / (n : ℝ) ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨div_pos hδ.1 hn_pos, (div_lt_one hn_pos).mpr (lt_of_lt_of_le hδ.2 hn1)⟩
  have hdiv : 1 / (δ / (n : ℝ)) = (n : ℝ) / δ := by field_simp [hδ.1.ne', hn_pos.ne']
  have hlog : 0 ≤ Real.log ((n : ℝ) / δ) :=
    (Real.log_pos (by rw [one_lt_div hδ.1]; exact lt_of_lt_of_le hδ.2 hn1)).le
  have herr_le : 2 * (2 * R ^ 3 * (T : ℝ) * (S + P) + Real.sqrt T * R) *
      Real.sqrt (2 * Real.log ((n : ℝ) / δ) / (H : ℝ)) ≤
      ntkMarginGammaStar T M ζ S Z Zmu Znu P / 2 := by
    rw [Real.sqrt_div (by positivity), ← mul_div_assoc, div_le_iff₀ hsqrtH_pos]
    have hm := mul_le_mul_of_nonneg_right hH_cond hγ.le
    have hid : 4 * (2 * R ^ 3 * (T : ℝ) * (S + P) + Real.sqrt T * R) *
        Real.sqrt (2 * Real.log ((n : ℝ) / δ)) =
        4 * ((2 * R ^ 3 * (T : ℝ) * (S + P) + Real.sqrt T * R) /
          ntkMarginGammaStar T M ζ S Z Zmu Znu P) * Real.sqrt (2 * Real.log ((n : ℝ) / δ)) *
          ntkMarginGammaStar T M ζ S Z Zmu Znu P := by field_simp [hγ.ne']
    linarith
  refine prob_forall_fin_ge hn hδ
    (fun i ↦ {α | ntkMarginGammaStar T M ζ S Z Zmu Znu P / 2 ≤ (S_data i).2 *
      ⟪gradient (multiHeadAttn (S_data i).1) (firstPhaseInitMultiHead H T dict ζ α p),
        multiHeadNtkStar H T S dict α⟫_ℝ})
    (fun _ ↦ MeasurableSet.of_discrete) fun i ↦ ?_
  obtain ⟨_, hex⟩ := hS_data i
  have hi := empirical_margin_general hH hT hdict hex hp hR1 hRS hδn
  rw [hdiv] at hi
  exact hi.trans (measure_mono fun α hα ↦ by simp only [Set.mem_ofPred_eq] at hα ⊢; linarith)

/-! ### 5. Proposition `propo:good init dm1` (`specific_results.tex:168-202`) -/

/-- Proposition `propo:good init dm1` (`specific_results.tex:168-202`):
for the first-phase initialization $\widetilde{\boldsymbol{\theta}}^{(1)}(\alpha)$ with
$\alpha_h \sim \mathrm{Unif}\{\pm 1\}$ and $\|\mathbf{p}\| \le P$, properties P1, P2 (with
repaired factor $\log(2n/\delta)$), P3, and the combined `IsGoodInitialization` event hold with
probabilities $1$, $\ge 1 - \delta$, $\ge 1 - \delta$, and $\ge 1 - 2\delta$ respectively, using
$B_2 = \max(1, \sqrt{T}(S + P))$ and $B_\Phi = \max(1, T R (S + P)\sqrt{2\log(2n/\delta)})$. -/
theorem propo_good_init_dm1 {n H T d M : ℕ} (hn : 0 < n) (hH : 0 < H) (hT : 0 < T)
    {dict : TokenMixtureDictionary d M} {S : ℝ} (hdict : dict.IsOrthogonalEqualEnergy S)
    {ζ Zmu Znu Z P R : ℝ} (S_data : Fin n → Matrix (Fin T) (Fin d) ℝ × ℝ)
    (hS_data : ∀ i : Fin n, ∃ relSet : Finset (Fin T),
      IsTokenMixtureExample dict relSet ζ Zmu Znu Z (S_data i).1 (S_data i).2)
    {p : EuclideanSpace ℝ (Fin d)} (hp : ‖p‖ ≤ P) (hR1 : 1 ≤ R)
    (hRS : Real.sqrt (S ^ 2 + Z ^ 2 + 2 * Znu / (M : ℝ)) ≤ R)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1)
    (hγ : 0 < ntkMarginGammaStar T M ζ S Z Zmu Znu P)
    (hH_cond : 4 * ((2 * R ^ 3 * (T : ℝ) * (S + P) + Real.sqrt T * R) /
        ntkMarginGammaStar T M ζ S Z Zmu Znu P) * Real.sqrt (2 * Real.log ((n : ℝ) / δ)) ≤
      Real.sqrt H) :
    let B₂ : ℝ := max 1 (Real.sqrt T * (S + P))
    let BΦ : ℝ := max 1 ((T : ℝ) * R * (S + P) * Real.sqrt (2 * Real.log (2 * (n : ℝ) / δ)))
    let γ : ℝ := ntkMarginGammaStar T M ζ S Z Zmu Znu P / 2
    let θ₁ : (Fin H → Bool) → MultiHeadSpace H T d :=
      fun α ↦ firstPhaseInitMultiHead H T dict ζ α p
    (1 ≤ B₂ ∧ ∀ (α : Fin H → Bool) (h : Fin H), ‖headSlice (θ₁ α) h‖ ≤ B₂) ∧
    (1 ≤ BΦ ∧ ENNReal.ofReal (1 - δ) ≤ rademacherProductMeasure (Fin H)
      {α | ∀ i : Fin n, |multiHeadAttn (S_data i).1 (θ₁ α)| ≤ BΦ}) ∧
    (0 < γ ∧ ENNReal.ofReal (1 - δ) ≤ rademacherProductMeasure (Fin H)
      {α | ‖multiHeadNtkStar H T S dict α‖ = Real.sqrt 2 ∧
        ∀ i : Fin n, γ ≤ (S_data i).2 *
          ⟪gradient (multiHeadAttn (S_data i).1) (θ₁ α),
            multiHeadNtkStar H T S dict α⟫_ℝ}) ∧
    ENNReal.ofReal (1 - 2 * δ) ≤ rademacherProductMeasure (Fin H)
      {α | IsGoodInitialization S_data (θ₁ α) B₂ BΦ γ} := by
  dsimp only
  obtain ⟨_, hex₀⟩ := hS_data ⟨0, hn⟩
  rcases isTokenMixtureExample_iff.mp hex₀ with ⟨_, hζ0, hζ1, _, _⟩
  have hP1 : ∀ (α : Fin H → Bool) (h : Fin H),
      ‖headSlice (firstPhaseInitMultiHead H T dict ζ α p) h‖ ≤
        max 1 (Real.sqrt T * (S + P)) := fun α h ↦
    (norm_headSlice_firstPhaseInitMultiHead_le H T hdict hζ0.le hζ1.le α hp h).trans
      (le_max_right _ _)
  have hP2 : ENNReal.ofReal (1 - δ) ≤ rademacherProductMeasure (Fin H)
      {α | ∀ i : Fin n, |multiHeadAttn (S_data i).1 (firstPhaseInitMultiHead H T dict ζ α p)| ≤
        max 1 ((T : ℝ) * R * (S + P) * Real.sqrt (2 * Real.log (2 * (n : ℝ) / δ)))} :=
    (init_bound_dataset_prob hn hH hT hdict hζ0.le hζ1.le hp S_data
      (fun i t ↦ (tokenRow_norm_le_of_tokenMixture hdict (hS_data i).choose_spec t).trans hRS)
      (by linarith) hδ).trans (measure_mono fun α hα i ↦ (hα i).trans (le_max_right _ _))
  have hP3 : ENNReal.ofReal (1 - δ) ≤ rademacherProductMeasure (Fin H)
      {α | ‖multiHeadNtkStar H T S dict α‖ = Real.sqrt 2 ∧
        ∀ i : Fin n, ntkMarginGammaStar T M ζ S Z Zmu Znu P / 2 ≤
          (S_data i).2 * ⟪gradient (multiHeadAttn (S_data i).1)
            (firstPhaseInitMultiHead H T dict ζ α p), multiHeadNtkStar H T S dict α⟫_ℝ} :=
    (margin_whp hn hH hT hdict S_data hS_data hp hR1 hRS hδ hγ hH_cond).trans
      (measure_mono fun α hα ↦ ⟨norm_multiHeadNtkStar hH hT hdict α, hα⟩)
  refine ⟨⟨le_max_left _ _, hP1⟩, ⟨le_max_left _ _, hP2⟩, ⟨half_pos hγ, hP3⟩, ?_⟩
  have hcomb := prob_inter_ge_one_sub_add hδ.1.le hδ.1.le
    (compl_le_of_prob_ge_one_sub hδ MeasurableSet.of_discrete hP2)
    (compl_le_of_prob_ge_one_sub hδ MeasurableSet.of_discrete hP3)
  rw [show δ + δ = 2 * δ by ring] at hcomb
  exact hcomb.trans (measure_mono fun α ⟨h2, h3⟩ ↦ isGoodInitialization_iff.mpr
    ⟨⟨le_max_left _ _, hP1 α⟩, ⟨le_max_left _ _, h2⟩,
      ⟨half_pos hγ, multiHeadNtkStar H T S dict α, h3.1, h3.2⟩⟩)

/-- Genuine DM1 counterexample showing the unclamped `propo:good init dm1` parameters
$B_2 = \sqrt{T}(S+P)$ and $B_\Phi = T R (S+P)\sqrt{2\log(n/\delta)}$ (or with $\log(2n/\delta)$)
fail `IsGoodInitialization` ($B_2, B_\Phi \ge 1$) for small $S > 0$ ($S = 1/10$). -/
theorem propo_good_init_dm1_unadjusted_false :
    let H : ℕ := 10 ^ 6
    let S : ℝ := 1 / 10
    let dict : TokenMixtureDictionary 3 1 :=
      ⟨EuclideanSpace.single 0 S, EuclideanSpace.single 1 S, fun _ ↦ EuclideanSpace.single 2 S⟩
    let X : Matrix (Fin 2) (Fin 3) ℝ := tokenMixtureMatrix dict {0} (fun _ ↦ 0) (fun _ ↦ 0) 1
    let S_data : Fin 1 → Matrix (Fin 2) (Fin 3) ℝ × ℝ := fun _ ↦ (X, 1)
    let B₂ : ℝ := Real.sqrt 2 * (S + 0)
    let BΦ : ℝ := (2 : ℝ) * 1 * (S + 0) * Real.sqrt (2 * Real.log ((1 : ℝ) / (1 / 4)))
    let BΦ_rep : ℝ := (2 : ℝ) * 1 * (S + 0) * Real.sqrt (2 * Real.log (2 * (1 : ℝ) / (1 / 4)))
    let γ : ℝ := ntkMarginGammaStar 2 1 (1 / 2) S 0 0 0 0 / 2
    dict.IsOrthogonalEqualEnergy S ∧
    IsTokenMixtureExample dict ({0} : Finset (Fin 2)) (1 / 2) 0 0 0 X 1 ∧
    Real.sqrt (S ^ 2 + 0 ^ 2 + 2 * 0 / (1 : ℝ)) ≤ 1 ∧
    0 < ntkMarginGammaStar 2 1 (1 / 2) S 0 0 0 0 ∧
    4 * ((2 * (1 : ℝ) ^ 3 * (2 : ℝ) * (S + 0) + Real.sqrt 2 * 1) /
        ntkMarginGammaStar 2 1 (1 / 2) S 0 0 0 0) *
      Real.sqrt (2 * Real.log ((1 : ℝ) / (1 / 4))) ≤ Real.sqrt H ∧
    B₂ < 1 ∧ BΦ < 1 ∧ BΦ_rep < 1 ∧
    rademacherProductMeasure (Fin H) {α | IsGoodInitialization S_data
      (firstPhaseInitMultiHead H 2 dict (1 / 2) α 0) B₂ BΦ γ} = 0 ∧
    rademacherProductMeasure (Fin H) {α | IsGoodInitialization S_data
      (firstPhaseInitMultiHead H 2 dict (1 / 2) α 0) B₂ BΦ_rep γ} = 0 := by
  dsimp only
  let H : ℕ := 10 ^ 6
  let S : ℝ := 1 / 10
  let dict : TokenMixtureDictionary 3 1 :=
    ⟨EuclideanSpace.single 0 S, EuclideanSpace.single 1 S, fun _ ↦ EuclideanSpace.single 2 S⟩
  let X : Matrix (Fin 2) (Fin 3) ℝ := tokenMixtureMatrix dict {0} (fun _ ↦ 0) (fun _ ↦ 0) 1
  have hdict : dict.IsOrthogonalEqualEnergy S :=
    TokenMixtureDictionary.isOrthogonalEqualEnergy_iff.mpr ⟨by norm_num [S], by simp [dict, S],
      by simp [dict, S], fun _ ↦ by simp [dict, S],
      by simp [dict, EuclideanSpace.inner_single_right],
      fun _ ↦ by simp [dict, EuclideanSpace.inner_single_right],
      fun _ ↦ by simp [dict, EuclideanSpace.inner_single_right],
      fun ℓ ℓ' hne ↦ absurd (Subsingleton.elim ℓ ℓ') hne⟩
  have hex : IsTokenMixtureExample dict ({0} : Finset (Fin 2)) (1 / 2) 0 0 0 X 1 :=
    isTokenMixtureExample_iff.mpr ⟨Or.inl rfl, by norm_num, by norm_num, by norm_num, fun t ↦
      ⟨fun ht ↦ by simp [X, ht], fun ht ↦ ⟨0, 0, by simp [isBoundedMixtureNoise_iff],
        by simp [X, ht]⟩⟩⟩
  have hγ_ge : 1 / 20 < ntkMarginGammaStar 2 1 (1 / 2) S 0 0 0 0 := by
    rw [ntkMarginGammaStar_def]; push_cast
    simp only [max_self, mul_zero, zero_mul, zero_div, zero_pow (by decide : 2 ≠ 0),
      zero_pow (by decide : 3 ≠ 0), sub_zero, add_zero]
    have hdiv : S * Real.sqrt 2 * (1 / 2) / Real.sqrt 2 = 1 / 20 := by
      field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne']; norm_num [S]
    linarith [show (0 : ℝ) < (2 : ℝ) * (1 - 1 / 2) * (1 / 2) * (1 / 2 * S ^ 4) /
        (4 * Real.sqrt (2 * ((1 : ℝ) + 1))) by positivity]
  have hlog2 : Real.log 2 < 1 := by
    rw [← Real.log_exp 1]; exact Real.log_lt_log zero_lt_two (by linarith [Real.exp_one_gt_d9])
  have hsq8 : Real.sqrt (2 * Real.log (2 * (1 : ℝ) / (1 / 4))) < 3 := by
    have h8 : Real.log (2 * (1 : ℝ) / (1 / 4)) < 3 := by
      rw [show 2 * (1 : ℝ) / (1 / 4) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow]; push_cast; linarith
    conv_rhs => rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
    exact Real.sqrt_lt_sqrt (mul_nonneg zero_le_two (Real.log_nonneg (by norm_num))) (by linarith)
  have hsq4 : Real.sqrt (2 * Real.log ((1 : ℝ) / (1 / 4))) < 2 := by
    have h4 : Real.log ((1 : ℝ) / (1 / 4)) < 2 := by
      rw [show (1 : ℝ) / (1 / 4) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast; linarith
    conv_rhs => rw [← Real.sqrt_sq zero_le_two]
    exact Real.sqrt_lt_sqrt (mul_nonneg zero_le_two (Real.log_nonneg (by norm_num))) (by linarith)
  have hB₂_lt : Real.sqrt 2 * (S + 0) < 1 := by dsimp only [S]; nlinarith [sqrt_two_le_two]
  have hH_cond : 4 * ((2 * (1 : ℝ) ^ 3 * (2 : ℝ) * (S + 0) + Real.sqrt 2 * 1) /
      ntkMarginGammaStar 2 1 (1 / 2) S 0 0 0 0) *
      Real.sqrt (2 * Real.log ((1 : ℝ) / (1 / 4))) ≤ Real.sqrt H := by
    have hdiv : (2 * (1 : ℝ) ^ 3 * (2 : ℝ) * (S + 0) + Real.sqrt 2 * 1) /
        ntkMarginGammaStar 2 1 (1 / 2) S 0 0 0 0 < 60 := by
      rw [div_lt_iff₀ (by linarith)]; dsimp only [S]; nlinarith [sqrt_two_le_two, hγ_ge]
    have h1 : 4 * ((2 * (1 : ℝ) ^ 3 * (2 : ℝ) * (S + 0) + Real.sqrt 2 * 1) /
        ntkMarginGammaStar 2 1 (1 / 2) S 0 0 0 0) *
        Real.sqrt (2 * Real.log ((1 : ℝ) / (1 / 4))) ≤ 4 * 60 * 2 := by gcongr
    refine h1.trans ?_
    rw [show (H : ℝ) = (1000 : ℝ) ^ 2 by norm_num [H], Real.sqrt_sq (by norm_num)]; norm_num
  have hm_empty : ∀ B : ℝ, rademacherProductMeasure (Fin H) {α | IsGoodInitialization
      (fun _ : Fin 1 ↦ (X, (1 : ℝ))) (firstPhaseInitMultiHead H 2 dict (1 / 2) α 0)
      (Real.sqrt 2 * (S + 0)) B (ntkMarginGammaStar 2 1 (1 / 2) S 0 0 0 0 / 2)} = 0 := fun B ↦
    (congrArg (rademacherProductMeasure (Fin H)) (Set.eq_empty_iff_forall_notMem.mpr
      fun α hα ↦ by rcases isGoodInitialization_iff.mp hα with ⟨⟨h1, _⟩, _⟩; linarith)).trans
      measure_empty
  exact ⟨hdict, hex, by rw [show S ^ 2 + 0 ^ 2 + 2 * 0 / (1 : ℝ) = S ^ 2 by ring,
      Real.sqrt_sq (by norm_num [S])]; norm_num [S], by linarith, hH_cond, hB₂_lt,
    by nlinarith [hsq4], by nlinarith [hsq8], hm_empty _, hm_empty _⟩

end Papers.arxiv_2310_12680
