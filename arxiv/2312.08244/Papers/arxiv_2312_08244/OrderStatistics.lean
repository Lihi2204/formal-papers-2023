module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihailo Stojnic, "Capacity of the treelike
   sign perceptrons neural networks with one hidden layer – RDT based upper bounds",
   arXiv:2312.08244, https://arxiv.org/abs/2312.08244, DOI:
   https://doi.org/10.1109/tit.2026.3732615. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/
public import Papers.arxiv_2312_08244.Defs
public import Papers.arxiv_2312_08244.RowSignProjection
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Distributions.Gaussian.Real
import Papers.arxiv_2312_08244.ErfMoments
import TauCeti.MeasureTheory.Constructions.Pi
/-!
# Gaussian Order-Statistic Moments and Low-Width Capacity Bounds

Closed-form one-dimensional integral evaluation of `orderStatSqMoment` for arbitrary `l` and `d`,
the reciprocal representation `rdtCapacityUpperBound_eq_inv_integral_rowSignDistSq`, exact
low-width evaluations for `d = 1`, `d = 3`, and `d = 5`, strict positivity
`rdtCapacityUpperBound_pos`, and tight numerical Table 1 evaluations (`4.025 < ĉ(3; sign) < 4.0255`
and `5.7685 < ĉ(5; sign) < 5.7695`, improving on Mitchell–Durban's `5.421` and `6.425`) under
standard Lean axioms.

## Main declarations

* `orderStatSqMoment_eq_phiOneIntegral`.
* `rdtCapacityUpperBound_eq_inv_integral_rowSignDistSq`, `orderStatSqMoment_one_one`,
  `phiOneIntegral_one_one`, `rdtCapacityUpperBound_one`.
* `integral_min_sq_eq_two_mul_phiGOne`, `integral_min_sum_two_sq_eq_six_mul_phiGTwo`,
  `rdtCapacityUpperBound_three_eq`.
* `integral_rowSignDistSq_pos`, `rdtCapacityUpperBound_pos`,
  `one_lt_rdtCapacityUpperBoundThree`, `rdtCapacityUpperBoundThree_lt_fifty`.
* `phiGOne_eq`, `phiGTwo_eq`, `rdtCapacityUpperBoundThree_eq`,
  `rdtCapacityUpperBoundThree_bounds`, `rdtCapacityUpperBoundThree_lt_mitchellDurban`,
  `rdtCapacityUpperBound_three_lt_mitchellDurban`.
* `phiOneIntegral_one_five`, `phiOneIntegral_two_five`, `phiOneIntegral_three_five`,
  `rdtCapacityUpperBound_five_eq`, `rdtCapacityUpperBound_five_bounds`,
  `rdtCapacityUpperBound_five_lt_mitchellDurban`.

## Source correspondence

* `nncapsph2lay.tex` (`arXiv:2312.08244v1`):
  Table 1, Eqs. (44)–(45), Eqs. (41)–(43),
  Eqs. (52)–(57).
-/
public section
namespace Papers.arxiv_2312_08244
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Matrix Topology
/-! ### Rowwise sign-constrained Euclidean projection -/
private lemma gaussianPDFReal_std (u : ℝ) :
    gaussianPDFReal 0 1 u = (1 / √(2 * Real.pi)) * Real.exp (-u ^ 2 / 2) := by
  rw [gaussianPDFReal_def]; simp [one_div]
private lemma hasDerivAt_half_erf_div_sqrt_two (u : ℝ) :
    HasDerivAt (fun t ↦ (1 / 2) * TauCeti.Real.erf (t / √2)) (gaussianPDFReal 0 1 u) u := by
  refine (((TauCeti.Real.hasDerivAt_erf (u / √2)).comp u
    ((hasDerivAt_id u).div_const √2)).const_mul (1 / 2)).congr_deriv ?_
  rw [gaussianPDFReal_std, div_pow, Real.sq_sqrt zero_le_two, Real.sqrt_mul zero_le_two Real.pi]
  have h2 : (√2 : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr zero_lt_two)
  have hpi : (√Real.pi : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos)
  field_simp
private lemma gaussianReal_real_abs_lt (x : ℝ) :
    (gaussianReal 0 1).real {z : ℝ | |z| < |x|} = phiFour x := by
  have hcont : Continuous (gaussianPDFReal 0 1) := by rw [gaussianPDFReal_def]; fun_prop
  have hset : {z : ℝ | |z| < |x|} = Set.Ioo (-|x|) |x| := by ext z; simp [abs_lt]
  rw [Measure.real, hset,
    gaussianReal_apply_eq_integral 0 one_ne_zero,
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioo fun z _ ↦
      gaussianPDFReal_nonneg 0 1 z), ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (neg_le_self (abs_nonneg x)),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hasDerivAt_half_erf_div_sqrt_two u)
      (hcont.intervalIntegrable (-|x|) |x|),
    phiFour_def, neg_div, TauCeti.Real.erf_neg]
  ring
private lemma gaussianReal_real_abs_gt (x : ℝ) :
    (gaussianReal 0 1).real {z : ℝ | |x| < |z|} = 1 - phiFour x := by
  let γ := gaussianReal 0 1
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  have hAm : MeasurableSet {z : ℝ | |z| < |x|} :=
    measurableSet_lt continuous_abs.measurable measurable_const
  have hZ0 : γ {x, -x} = 0 := measure_union_null (measure_singleton x) (measure_singleton (-x))
  have hsub1 : {z : ℝ | |x| < |z|} ⊆ {z : ℝ | |z| < |x|}ᶜ := by
    intro z hz hza; exact lt_asymm hz (Set.mem_ofPred_eq.mp hza)
  have hsub2 : {z : ℝ | |z| < |x|}ᶜ ⊆ {z : ℝ | |x| < |z|} ∪ {x, -x} := by
    intro z hz
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] at hz
    rcases lt_or_eq_of_le hz with hlt | heq
    · exact Or.inl hlt
    · right; rcases abs_eq_abs.mp heq.symm with rfl | rfl <;> simp
  have hγB : γ {z : ℝ | |x| < |z|} = γ {z : ℝ | |z| < |x|}ᶜ := le_antisymm
    (measure_mono hsub1)
    ((measure_mono hsub2).trans ((measure_union_le _ {x, -x}).trans_eq (by rw [hZ0, add_zero])))
  rw [Measure.real, hγB, prob_compl_eq_one_sub hAm,
    ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
  exact congr_arg (1 - ·) (gaussianReal_real_abs_lt x)
private lemma integral_sq_abs_lt_gaussianReal (x : ℝ) :
    ∫ z in {z : ℝ | |z| < |x|}, z ^ 2 ∂(gaussianReal 0 1) = phiThree x := by
  have hpdf_d : ∀ u : ℝ, HasDerivAt (gaussianPDFReal 0 1) (-u * gaussianPDFReal 0 1 u) u :=
    fun u ↦ by
      rw [funext gaussianPDFReal_std]
      have hd_arg : HasDerivAt (fun t : ℝ ↦ -t ^ 2 / 2) (-u) u :=
        (((hasDerivAt_pow 2 u).neg).div_const 2).congr_deriv (by ring)
      exact ((Real.hasDerivAt_exp (-u ^ 2 / 2)).comp u hd_arg |>.const_mul
        (1 / √(2 * Real.pi))).congr_deriv (by ring)
  have hset : {z : ℝ | |z| < |x|} = Set.Ioo (-|x|) |x| := by ext z; simp [abs_lt]
  rw [hset,
    ← integral_indicator measurableSet_Ioo, integral_gaussianReal_eq_integral_smul one_ne_zero,
    show (fun z : ℝ ↦ gaussianPDFReal 0 1 z • (Set.Ioo (-|x|) |x|).indicator (· ^ 2) z) =
      (Set.Ioo (-|x|) |x|).indicator (fun z ↦ gaussianPDFReal 0 1 z * z ^ 2) by
      ext z; by_cases hz : z ∈ Set.Ioo (-|x|) |x| <;> simp [hz],
    integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (neg_le_self (abs_nonneg x))]
  have hcont : Continuous (fun u : ℝ ↦ gaussianPDFReal 0 1 u * u ^ 2) := by
    have : Continuous (gaussianPDFReal 0 1) := by rw [gaussianPDFReal_def]; fun_prop
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ ↦ ((hasDerivAt_half_erf_div_sqrt_two u).sub
      ((hasDerivAt_id u).mul (hpdf_d u))).congr_deriv (by simp only [id_eq]; ring))
    (hcont.intervalIntegrable _ _), phiThree_def]
  simp only [Pi.sub_apply, Pi.mul_apply, id_eq, gaussianPDFReal_std]
  rw [show -|x| / √2 = -(|x| / √2) by ring, TauCeti.Real.erf_neg, neg_sq]; ring
private lemma measurable_ite_lt {α : Type*} [MeasurableSpace α] {f g : α → ℝ}
    (hf : Measurable f) (hg : Measurable g) :
    Measurable fun a ↦ if f a < g a then (1 : ℝ) else 0 :=
  Measurable.ite (measurableSet_lt hf hg) measurable_const measurable_const
/-- Closed-form one-dimensional integral identity `orderStatSqMoment l d = phiOneIntegral l d`
for all `l d : ℕ`. -/
theorem orderStatSqMoment_eq_phiOneIntegral (l d : ℕ) :
    orderStatSqMoment l d = phiOneIntegral l d := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · rw [orderStatSqMoment_def, phiOneIntegral_def, phiTwo_def]; simp
  classical
  let p := d / 2 + l; have hlp : l ≤ p := Nat.le_add_left l (d / 2)
  let γ := gaussianReal 0 1; let μ := Measure.pi fun _ : Fin p ↦ γ
  let Idx := {pair : Fin p × Finset (Fin p) // pair.1 ∉ pair.2 ∧ pair.2.card = l - 1}
  let ev : Idx → Set (Fin p → ℝ) := fun idx ↦ {g | (∀ r ∈ idx.1.2, |g r| < |g idx.1.1|) ∧
      (∀ u ∉ insert idx.1.1 idx.1.2, |g idx.1.1| < |g u|)}
  have hev_disj : ∀ (i₁ i₂ : Idx) (g : Fin p → ℝ), g ∈ ev i₁ → g ∈ ev i₂ → i₁ = i₂ :=
    fun i₁ i₂ g h1 h2 ↦ by
      let M₁ := insert i₁.1.1 i₁.1.2; let M₂ := insert i₂.1.1 i₂.1.2
      have hc₁ : M₁.card = l := by rw [Finset.card_insert_of_notMem i₁.2.1, i₁.2.2]; omega
      have hc₂ : M₂.card = l := by rw [Finset.card_insert_of_notMem i₂.2.1, i₂.2.2]; omega
      have hm₁ : ∀ r, r ∈ M₁ ↔ |g r| ≤ |g i₁.1.1| := fun r ↦
        ⟨fun hr ↦ (Finset.mem_insert.mp hr).elim (fun h ↦ h ▸ le_rfl) fun hs ↦ (h1.1 r hs).le,
          fun hle ↦ by_contra fun hn ↦ not_lt_of_ge hle (h1.2 r hn)⟩
      have hm₂ : ∀ r, r ∈ M₂ ↔ |g r| ≤ |g i₂.1.1| := fun r ↦
        ⟨fun hr ↦ (Finset.mem_insert.mp hr).elim (fun h ↦ h ▸ le_rfl) fun hs ↦ (h2.1 r hs).le,
          fun hle ↦ by_contra fun hn ↦ not_lt_of_ge hle (h2.2 r hn)⟩
      have hM : M₁ = M₂ := (le_total |g i₁.1.1| |g i₂.1.1|).elim
        (fun hle ↦ Finset.eq_of_subset_of_card_le
          (fun r hr ↦ (hm₂ r).mpr (((hm₁ r).mp hr).trans hle)) (by omega))
        (fun hge ↦ (Finset.eq_of_subset_of_card_le
          (fun r hr ↦ (hm₁ r).mpr (((hm₂ r).mp hr).trans hge)) (by omega)).symm)
      have hj : i₁.1.1 = i₂.1.1 := by_contra fun hne ↦ by
        have hi1 : i₁.1.1 ∈ M₂ := hM ▸ Finset.mem_insert_self i₁.1.1 i₁.1.2
        have hi2 : i₂.1.1 ∈ M₁ := hM.symm ▸ Finset.mem_insert_self i₂.1.1 i₂.1.2
        exact lt_asymm (h2.1 _ (Finset.mem_of_mem_insert_of_ne hi1 hne))
          (h1.1 _ (Finset.mem_of_mem_insert_of_ne hi2 (Ne.symm hne)))
      have her := congr_arg (Finset.erase · i₁.1.1) hM; dsimp only [M₁, M₂] at her
      rw [Finset.erase_insert i₁.2.1, hj, Finset.erase_insert i₂.2.1] at her
      exact Subtype.ext (Prod.ext hj her)
  let evVal : Idx → (Fin p → ℝ) → ℝ := fun idx g ↦
    if g ∈ ev idx then (g idx.1.1) ^ 2 + ∑ r ∈ idx.1.2, (g r) ^ 2 else 0
  have hae_part : ∀ᵐ g ∂μ, (∑ k : Fin l, (TauCeti.orderStatistic
      ⟨k.1, Nat.lt_of_lt_of_le k.2 hlp⟩ (fun r ↦ |g r|)) ^ 2) = ∑ idx : Idx, evVal idx g := by
    refine (ae_injective_abs_and_ne_zero p).mono fun g ⟨hinj, _⟩ ↦ ?_
    let w : Fin p → ℝ := fun r ↦ |g r|; let π : Equiv.Perm (Fin p) := Tuple.sort w
    have hw_strict := (Tuple.monotone_sort w).strictMono_of_injective (hinj.comp π.injective)
    let k_max : Fin p := ⟨l - 1, by omega⟩; let j₀ : Fin p := π k_max
    let S₀ := (Finset.univ.filter fun k : Fin p ↦ k.1 < l - 1).map π.toEmbedding
    have hj₀ : j₀ ∉ S₀ := by
      simp only [S₀, j₀, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Equiv.toEmbedding_apply, not_exists, not_and]
      intro k hk heq; cases π.injective heq; simp [k_max] at hk
    have hS₀ : S₀.card = l - 1 := by
      rw [Finset.card_map, show (Finset.univ.filter fun k : Fin p ↦ k.1 < l - 1) =
          Finset.univ.map (Fin.castLEEmb (by omega : l - 1 ≤ p)) by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Fin.castLEEmb_apply]; exact ⟨fun hk ↦ ⟨⟨k.1, hk⟩, rfl⟩, fun ⟨r, hr⟩ ↦ hr ▸ r.2⟩,
        Finset.card_map, Finset.card_univ, Fintype.card_fin]
    let idx₀ : Idx := ⟨(j₀, S₀), hj₀, hS₀⟩
    have hg₀ : g ∈ ev idx₀ := ⟨fun r hr ↦ by
      rcases Finset.mem_map.mp hr with ⟨k, hk, rfl⟩
      exact hw_strict ((Finset.mem_filter.mp hk).2 : k < k_max), fun u hu ↦ by
      have hk_ge : l ≤ (π.symm u).1 := by_contra fun hlt_l ↦ hu <|
        (Nat.lt_or_eq_of_le (Nat.le_sub_one_of_lt (not_le.mp hlt_l))).elim
          (fun hlt ↦ Finset.mem_insert_of_mem (Finset.mem_map.mpr
            ⟨π.symm u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, by simp⟩))
          (fun heq ↦ Finset.mem_insert.mpr (Or.inl
            ((π.apply_symm_apply u).symm.trans (congr_arg π (Fin.ext heq)))))
      have hlt_w : w (π k_max) < w (π (π.symm u)) :=
        hw_strict (show k_max < π.symm u by change l - 1 < (π.symm u).1; omega)
      simpa only [w, j₀, π.apply_symm_apply] using hlt_w⟩
    rw [Finset.sum_eq_single idx₀
      (fun idx _ hne ↦ ite_eq_right_iff.mpr fun hg' ↦ absurd (hev_disj idx idx₀ g hg' hg₀) hne)
      (fun h ↦ absurd (Finset.mem_univ idx₀) h)]
    simp only [hg₀, ↓reduceIte, idx₀]
    have hset_eq : insert j₀ S₀ = (Finset.univ.map (Fin.castLEEmb hlp)).map π.toEmbedding := by
      ext r; simp only [Finset.mem_insert, S₀, Finset.mem_map, Finset.mem_filter,
        Finset.mem_univ, true_and, Equiv.toEmbedding_apply, Fin.castLEEmb_apply]
      constructor
      · rintro (rfl | ⟨k, hk, rfl⟩)
        · exact ⟨k_max, ⟨⟨l - 1, by omega⟩, rfl⟩, rfl⟩
        · exact ⟨k, ⟨⟨k.1, by omega⟩, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_sub_one_of_lt k.2) with hlt | heq
        · exact Or.inr ⟨Fin.castLE hlp k, hlt, rfl⟩
        · exact Or.inl (congr_arg π (Fin.ext (by simpa [k_max] using heq)))
    rw [← Finset.sum_insert (f := fun r ↦ (g r) ^ 2) hj₀, hset_eq, Finset.sum_map, Finset.sum_map]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [TauCeti.orderStatistic_def]; simp [w, π, sq_abs]; rfl
  let C_val := (1 / √(2 * Real.pi)) * ∫ x : ℝ,
    (((l - 1 : ℕ) : ℝ) * phiThree x * phiFour x ^ (l - 2) + x ^ 2 * phiFour x ^ (l - 1)) *
      (1 - phiFour x) ^ (d / 2) * Real.exp (-x ^ 2 / 2)
  let indLt : ℝ → ℝ → ℝ := fun x z ↦ if |z| < |x| then 1 else 0
  let indGt : ℝ → ℝ → ℝ := fun x z ↦ if |x| < |z| then 1 else 0
  have heach : ∀ idx : Idx, Integrable (evVal idx) μ ∧ ∫ g, evVal idx g ∂μ = C_val := by
    rintro ⟨⟨j, S⟩, hjS, hS_card⟩
    let κ := {r : Fin p // r ≠ j}; let ν := Measure.pi fun _ : κ ↦ γ
    let S' : Finset κ := Finset.univ.filter fun r : κ ↦ r.1 ∈ S
    have hbij : S'.map ⟨Subtype.val, Subtype.val_injective⟩ = S := by
      ext r; simp only [S', Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨_, hu, h⟩ ↦ h ▸ hu, fun hr ↦ ⟨⟨r, fun h ↦ hjS (h ▸ hr)⟩, hr, rfl⟩⟩
    have hS'_c : S'.card = l - 1 := by rw [← hS_card, ← hbij, Finset.card_map]
    have hS'c_c : (S'ᶜ).card = d / 2 := by
      have htot := Finset.card_add_card_compl S'
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique, hS'_c] at htot; omega
    let fac : ℝ → κ → ℝ → ℝ := fun x r z ↦ if r ∈ S' then indLt x z else indGt x z
    let F_prod : ℝ × (κ → ℝ) → ℝ := fun q ↦
      (q.1 ^ 2 + ∑ r ∈ S', (q.2 r) ^ 2) * ∏ r : κ, fac q.1 r (q.2 r)
    have hev_comp : ∀ g : Fin p → ℝ,
        evVal ⟨(j, S), hjS, hS_card⟩ g = F_prod (Equiv.piSplitAt j (fun _ ↦ ℝ) g) := fun g ↦ by
      simp only [evVal, F_prod, Equiv.piSplitAt_apply]
      have hsum : ∑ r ∈ S, (g r) ^ 2 = ∑ r ∈ S', (g r.1) ^ 2 := by rw [← hbij, Finset.sum_map]; rfl
      by_cases hg : g ∈ ev ⟨(j, S), hjS, hS_card⟩
      · simp only [hg, ↓reduceIte, hsum]
        rw [Finset.prod_eq_one fun r _ ↦ by
          dsimp only [fac]; split_ifs with hrS'
          · have hlt : |g r.1| < |g j| := hg.1 r.1 (Finset.mem_filter.mp hrS').2; simp [indLt, hlt]
          · have hgt : |g j| < |g r.1| := hg.2 r.1 fun h ↦ (Finset.mem_insert.mp h).elim r.2
              fun hrS ↦ hrS' (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hrS⟩)
            simp [indGt, hgt], mul_one]
      · simp only [hg, ↓reduceIte]; symm
        have hex : ∃ r : κ, fac (g j) r (g r.1) = 0 := by
          by_contra hall; push Not at hall; refine hg ⟨fun r hrS ↦ ?_, fun u hu ↦ ?_⟩
          · have hrj : r ≠ j := by rintro rfl; exact hjS hrS
            have hrS' : (⟨r, hrj⟩ : κ) ∈ S' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrS⟩
            have h := hall ⟨r, hrj⟩; simp only [fac, hrS', ↓reduceIte, indLt] at h
            by_contra hlt; exact h (ite_eq_right_iff.mpr fun hc ↦ absurd hc hlt)
          · have huj : u ≠ j := by rintro rfl; exact hu (Finset.mem_insert_self _ _)
            have huS' : (⟨u, huj⟩ : κ) ∉ S' :=
              fun h ↦ hu (Finset.mem_insert_of_mem (Finset.mem_filter.mp h).2)
            have h := hall ⟨u, huj⟩; simp only [fac, huS', ↓reduceIte, indGt] at h
            by_contra hlt; exact h (ite_eq_right_iff.mpr fun hc ↦ absurd hc hlt)
        rcases hex with ⟨r₀, hr₀⟩; rw [Finset.prod_eq_zero (Finset.mem_univ r₀) hr₀, mul_zero]
    have hF_meas : Measurable F_prod :=
      (by fun_prop : Measurable fun q : ℝ × (κ → ℝ) ↦ q.1 ^ 2 + ∑ r ∈ S', (q.2 r) ^ 2).mul
        (Finset.measurable_prod _ fun r _ ↦ by
          dsimp only [fac]; split_ifs <;> exact measurable_ite_lt (by fun_prop) (by fun_prop))
    have hfac_b : ∀ x r z, 0 ≤ fac x r z ∧ fac x r z ≤ 1 := fun _ _ _ ↦ by
      dsimp only [fac, indLt, indGt]; split_ifs <;> norm_num
    have hF_int : Integrable F_prod (γ.prod ν) := by
      have hsq := (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq
      refine ((hsq.comp_fst ν).add
        ((integrable_finset_sum_real Finset.univ fun r _ ↦
          MeasureTheory.integrable_comp_eval (i := r) hsq).comp_snd γ)).mono'
        hF_meas.aestronglyMeasurable (Filter.Eventually.of_forall fun q ↦ ?_)
      have hp0 := Finset.prod_nonneg fun r (_ : r ∈ Finset.univ) ↦ (hfac_b q.1 r (q.2 r)).1
      have hp1 := Finset.prod_le_one₀ (fun r (_ : r ∈ Finset.univ) ↦ (hfac_b q.1 r (q.2 r)).1)
        fun r _ ↦ (hfac_b q.1 r (q.2 r)).2
      have hnn : 0 ≤ q.1 ^ 2 + ∑ r ∈ S', (q.2 r) ^ 2 :=
        add_nonneg (sq_nonneg q.1) (Finset.sum_nonneg fun r (_ : r ∈ S') ↦ sq_nonneg (q.2 r))
      change ‖F_prod q‖ ≤ q.1 ^ 2 + ∑ r : κ, (q.2 r) ^ 2
      rw [Real.norm_of_nonneg (mul_nonneg hnn hp0)]
      linarith [mul_le_of_le_one_right hnn hp1,
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S') fun r _ _ ↦ sq_nonneg (q.2 r)]
    have hmp := TauCeti.measurePreserving_piSplitAt (fun _ : Fin p ↦ γ) j
    refine ⟨by rw [funext hev_comp]; exact (integrable_map_measure hF_meas.aestronglyMeasurable
        hmp.measurable.aemeasurable).mp (hmp.map_eq.symm ▸ hF_int), ?_⟩
    simp_rw [hev_comp]
    rw [integral_comp_of_measurePreserving hmp hF_meas, MeasureTheory.integral_prod F_prod hF_int]
    have hinner : ∀ x : ℝ, ∫ y, F_prod (x, y) ∂ν =
        (((l - 1 : ℕ) : ℝ) * phiThree x * phiFour x ^ (l - 2) + x ^ 2 * phiFour x ^ (l - 1)) *
          (1 - phiFour x) ^ (d / 2) := fun x ↦ by
      have hm_lt : MeasurableSet {z : ℝ | |z| < |x|} :=
        measurableSet_lt continuous_abs.measurable measurable_const
      have hm_gt : MeasurableSet {z : ℝ | |x| < |z|} :=
        measurableSet_lt measurable_const continuous_abs.measurable
      have hindLt : ∫ z, indLt x z ∂γ = phiFour x := by
        rw [show indLt x = {z : ℝ | |z| < |x|}.indicator (fun _ ↦ (1 : ℝ)) by
            ext z; simp [indLt, Set.indicator],
          integral_indicator_const (1 : ℝ) hm_lt, smul_eq_mul, mul_one, gaussianReal_real_abs_lt]
      have hindGt : ∫ z, indGt x z ∂γ = 1 - phiFour x := by
        rw [show indGt x = {z : ℝ | |x| < |z|}.indicator (fun _ ↦ (1 : ℝ)) by
            ext z; simp [indGt, Set.indicator],
          integral_indicator_const (1 : ℝ) hm_gt, smul_eq_mul, mul_one, gaussianReal_real_abs_gt]
      have hsqLt : ∫ z, z ^ 2 * indLt x z ∂γ = phiThree x := by
        rw [show (fun z : ℝ ↦ z ^ 2 * indLt x z) = {z : ℝ | |z| < |x|}.indicator (· ^ 2) by
            ext z; simp [indLt, Set.indicator],
          integral_indicator hm_lt, integral_sq_abs_lt_gaussianReal]
      have hprod_fac : ∀ U : Finset κ, ∏ r ∈ U, (∫ z, fac x r z ∂γ) =
          phiFour x ^ (U ∩ S').card * (1 - phiFour x) ^ (U \ S').card := fun U ↦ by
        have hun : U ∩ S' ∪ U \ S' = U := by ext r; by_cases hr : r ∈ S' <;> simp
        conv_lhs => rw [← hun]
        rw [Finset.prod_union (Finset.disjoint_sdiff_inter U S').symm,
          (Finset.prod_congr (g := fun _ ↦ phiFour x) rfl fun r hr ↦ by
            simp [fac, (Finset.mem_inter.mp hr).2, hindLt]).trans (Finset.prod_const _),
          (Finset.prod_congr (g := fun _ ↦ 1 - phiFour x) rfl fun r hr ↦ by
            simp [fac, (Finset.mem_sdiff.mp hr).2, hindGt]).trans (Finset.prod_const _)]
      have hfac_int : ∀ r : κ, Integrable (fac x r) γ := fun r ↦ by
        refine (integrable_const (1 : ℝ)).mono' ?_ (Filter.Eventually.of_forall fun z ↦ by
          rw [Real.norm_of_nonneg (hfac_b x r z).1]; exact (hfac_b x r z).2)
        dsimp only [fac]; split_ifs <;>
          exact (measurable_ite_lt (by fun_prop) (by fun_prop)).aestronglyMeasurable
      have hterm2_int : ∀ r₀ ∈ S',
          Integrable (fun y : κ → ℝ ↦ (y r₀) ^ 2 * ∏ r : κ, fac x r (y r)) ν := fun r₀ _ ↦ by
        refine (MeasureTheory.integrable_comp_eval (i := r₀)
          ((memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq)).mono'
          (((measurable_pi_apply r₀).pow_const 2).mul (Finset.measurable_prod _ fun r _ ↦ by
            dsimp only [fac]; split_ifs <;>
              exact measurable_ite_lt (by fun_prop) (by fun_prop))).aestronglyMeasurable
          (Filter.Eventually.of_forall fun y ↦ ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _)
          (Finset.prod_nonneg fun r _ ↦ (hfac_b x r (y r)).1))]
        exact mul_le_of_le_one_right (sq_nonneg _)
          (Finset.prod_le_one₀ (fun r _ ↦ (hfac_b x r (y r)).1) fun r _ ↦ (hfac_b x r (y r)).2)
      rw [show (fun y : κ → ℝ ↦ F_prod (x, y)) = fun y ↦ x ^ 2 * (∏ r : κ, fac x r (y r)) +
            ∑ r₀ ∈ S', ((y r₀) ^ 2 * ∏ r : κ, fac x r (y r)) by
          ext y; simp [F_prod, add_mul, Finset.sum_mul],
        integral_add ((Integrable.fintype_prod hfac_int).const_mul (x ^ 2))
          (integrable_finset_sum_real S' hterm2_int),
        integral_const_mul, MeasureTheory.integral_fintype_prod_eq_prod, hprod_fac Finset.univ,
        Finset.univ_inter, show (Finset.univ : Finset κ) \ S' = S'ᶜ by ext r; simp, hS'_c, hS'c_c,
        integral_finset_sum_real S' hterm2_int]
      have heach_r : ∀ r₀ ∈ S', ∫ y : κ → ℝ, ((y r₀) ^ 2 * ∏ r : κ, fac x r (y r)) ∂ν =
          phiThree x * phiFour x ^ (l - 2) * (1 - phiFour x) ^ (d / 2) := fun r₀ hr₀ ↦ by
        let g_r : κ → ℝ → ℝ := fun r z ↦ if r = r₀ then z ^ 2 * fac x r z else fac x r z
        have hpt : ∀ y : κ → ℝ, (y r₀) ^ 2 * (∏ r : κ, fac x r (y r)) = ∏ r : κ, g_r r (y r) :=
          fun y ↦ by
            rw [← Finset.mul_prod_erase Finset.univ (fun r ↦ fac x r (y r)) (Finset.mem_univ r₀),
              ← Finset.mul_prod_erase Finset.univ (fun r ↦ g_r r (y r)) (Finset.mem_univ r₀),
              ← mul_assoc]
            simp only [g_r, ↓reduceIte]; congr 1
            exact Finset.prod_congr rfl fun r hr ↦ by simp [Finset.ne_of_mem_erase hr]
        simp_rw [hpt]
        rw [MeasureTheory.integral_fintype_prod_eq_prod,
          ← Finset.mul_prod_erase Finset.univ (fun r ↦ ∫ z, g_r r z ∂γ) (Finset.mem_univ r₀),
          show ∫ z, g_r r₀ z ∂γ = phiThree x by simp [g_r, fac, hr₀, hsqLt],
          Finset.prod_congr rfl fun r hr ↦ (by simp [g_r, Finset.ne_of_mem_erase hr] :
            ∫ z, g_r r z ∂γ = ∫ z, fac x r z ∂γ),
          hprod_fac (Finset.univ.erase r₀),
          show ((Finset.univ.erase r₀) ∩ S').card = l - 2 by
            rw [show (Finset.univ.erase r₀) ∩ S' = S'.erase r₀ by ext r; simp,
              Finset.card_erase_of_mem hr₀, hS'_c]; omega,
          show ((Finset.univ.erase r₀) \ S').card = d / 2 by
            rw [show (Finset.univ.erase r₀) \ S' = S'ᶜ by
              ext r; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, and_true,
                Finset.mem_compl]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun e ↦ h (e ▸ hr₀), h⟩⟩, hS'c_c]]
        ring
      rw [Finset.sum_congr rfl heach_r, Finset.sum_const, hS'_c, nsmul_eq_mul]; ring
    simp_rw [hinner]; rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
    simp_rw [gaussianPDFReal_std, smul_eq_mul]
    have hreord : (fun x : ℝ ↦ 1 / √(2 * Real.pi) * Real.exp (-x ^ 2 / 2) *
        ((((l - 1 : ℕ) : ℝ) * phiThree x * phiFour x ^ (l - 2) + x ^ 2 * phiFour x ^ (l - 1)) *
          (1 - phiFour x) ^ (d / 2))) = fun x : ℝ ↦ 1 / √(2 * Real.pi) *
        ((((l - 1 : ℕ) : ℝ) * phiThree x * phiFour x ^ (l - 2) + x ^ 2 * phiFour x ^ (l - 1)) *
          (1 - phiFour x) ^ (d / 2) * Real.exp (-x ^ 2 / 2)) := funext fun _ ↦ by ring
    rw [hreord, MeasureTheory.integral_const_mul]
  rw [orderStatSqMoment_def, integral_congr_ae hae_part,
    integral_finset_sum_real Finset.univ fun idx _ ↦ (heach idx).1]
  simp_rw [(heach _).2, Finset.sum_const, nsmul_eq_mul]
  have hcard_Idx : Fintype.card Idx = phiTwo l d := by
    let eIdx : Idx ≃ Σ j : Fin p, {S : Finset (Fin p) //
        S ∈ (Finset.univ.erase j).powersetCard (l - 1)} :=
      { toFun := fun idx ↦ ⟨idx.1.1, ⟨idx.1.2, Finset.mem_powersetCard.mpr
          ⟨fun r hr ↦ Finset.mem_erase.mpr ⟨fun h ↦ idx.2.1 (h ▸ hr), Finset.mem_univ r⟩,
            idx.2.2⟩⟩⟩
        invFun := fun s ↦ ⟨(s.1, s.2.1),
          fun hj ↦ (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp s.2.2).1 hj)).1 rfl,
          (Finset.mem_powersetCard.mp s.2.2).2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    rw [Fintype.card_congr eIdx, Fintype.card_sigma,
      Finset.sum_congr (g := fun _ ↦ (p - 1).choose (l - 1)) rfl fun j _ ↦ by
        rw [Fintype.card_coe, Finset.card_powersetCard,
          Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin],
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.nsmul_eq_mul]
    have hbinom := Nat.add_one_mul_choose_eq (p - 1) (l - 1)
    rw [show p - 1 + 1 = p by omega, show l - 1 + 1 = l by omega] at hbinom
    rw [hbinom, mul_comm, phiTwo_def]
  rw [Finset.card_univ, hcard_Idx, phiOneIntegral_def]; dsimp only [C_val]; ring
/-! ### Low-width specializations and strict positivity of the capacity bound -/
/-- For every odd hidden width `d`, `rdtCapacityUpperBound d` is the reciprocal of the Gaussian
expectation of `rowSignDistSq`. -/
theorem rdtCapacityUpperBound_eq_inv_integral_rowSignDistSq {d : ℕ} (hd : Odd d) :
    rdtCapacityUpperBound d =
      (∫ g : Fin d → ℝ, rowSignDistSq g ∂(Measure.pi fun _ ↦ gaussianReal 0 1))⁻¹ := by
  rw [rdtCapacityUpperBound_def, integral_rowSignDistSq_eq_sum_orderStatSqMoment hd, one_div]
  congr 1; rw [one_div, inv_mul_eq_div]; congr 1
  exact Finset.sum_congr rfl fun l _ ↦ by rw [orderStatSqMoment_eq_phiOneIntegral l d]
/-- At `d = 1` and `l = 1`, `orderStatSqMoment 1 1 = 1`. -/
theorem orderStatSqMoment_one_one : orderStatSqMoment 1 1 = 1 := by
  rw [orderStatSqMoment_def]
  have hfn : ∀ g : Fin 1 → ℝ, (∑ k : Fin 1,
      (TauCeti.orderStatistic ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.le_add_left 1 (1 / 2))⟩
        (fun r ↦ |g r|)) ^ 2) = (g 0) ^ 2 := fun g ↦ by
    rw [Finset.univ_unique, Finset.sum_singleton]
    change (TauCeti.orderStatistic 0 (fun r : Fin 1 ↦ |g r|)) ^ 2 = (g 0) ^ 2
    rw [TauCeti.orderStatistic_def, sq_abs,
      Subsingleton.elim (Tuple.sort (fun r : Fin 1 ↦ |g r|) 0) 0]
  simp_rw [hfn]
  rw [integral_comp_of_measurePreserving (φ := fun x : ℝ ↦ x ^ 2)
    (measurePreserving_eval (fun _ : Fin 1 ↦ gaussianReal 0 1) 0) (continuous_pow 2).measurable]
  have hvar := variance_id_gaussianReal (μ := 0) (v := 1)
  have hid := integral_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_sub (memLp_id_gaussianReal 2)] at hvar
  simp only [Pi.pow_apply, id_eq, NNReal.coe_one] at hvar hid; rw [hid] at hvar; linarith
/-- At `d = 1` and `l = 1`, `phiOneIntegral 1 1 = 1`. -/
theorem phiOneIntegral_one_one : phiOneIntegral 1 1 = 1 := by
  rw [← orderStatSqMoment_eq_phiOneIntegral 1 1, orderStatSqMoment_one_one]
/-- Classical single-perceptron capacity specialization `rdtCapacityUpperBound 1 = 2`. -/
theorem rdtCapacityUpperBound_one : rdtCapacityUpperBound 1 = 2 := by
  rw [rdtCapacityUpperBound_def]; norm_num [phiOneIntegral_one_one]
private lemma phiOneIntegral_one_three : phiOneIntegral 1 3 = 2 * phiGOne := by
  rw [phiOneIntegral_def, phiTwo_def, phiGOne_def,
    show ((1 * Nat.choose (3 / 2 + 1) 1 : ℕ) : ℝ) = 2 by norm_num]
  have hint : ∫ g : ℝ,
      (((1 - 1 : ℕ) : ℝ) * phiThree g * phiFour g ^ (1 - 2) + g ^ 2 * phiFour g ^ (1 - 1)) *
        (1 - phiFour g) ^ (3 / 2) * Real.exp (-g ^ 2 / 2) =
      ∫ g : ℝ, g ^ 2 * TauCeti.Real.erfc (|g| / √2) * Real.exp (-g ^ 2 / 2) := by
    congr 1; ext g; rw [phiFour_def, ← TauCeti.Real.erfc_def]; norm_num
  rw [hint]; ring
private lemma phiOneIntegral_two_three : phiOneIntegral 2 3 = 6 * phiGTwo := by
  rw [phiOneIntegral_def, phiTwo_def, phiGTwo_def,
    show ((2 * Nat.choose (3 / 2 + 2) 2 : ℕ) : ℝ) = 6 by norm_num]
  have hint : ∫ g : ℝ,
      (((2 - 1 : ℕ) : ℝ) * phiThree g * phiFour g ^ (2 - 2) + g ^ 2 * phiFour g ^ (2 - 1)) *
        (1 - phiFour g) ^ (3 / 2) * Real.exp (-g ^ 2 / 2) =
      ∫ g : ℝ, (TauCeti.Real.erf (|g| / √2) - 2 * Real.exp (-|g| ^ 2 / 2) * |g| / √(2 * Real.pi) +
        g ^ 2 * TauCeti.Real.erf (|g| / √2)) * TauCeti.Real.erfc (|g| / √2) *
        Real.exp (-g ^ 2 / 2) := by
    congr 1; ext g; rw [phiThree_def, phiFour_def, ← TauCeti.Real.erfc_def]; norm_num
  rw [hint]; ring
/-- Two-variable minimum-of-squares Gaussian expectation `𝔼[min(g₀², g₁²)] = 2 * phiGOne`. -/
theorem integral_min_sq_eq_two_mul_phiGOne :
    ∫ g : Fin 3 → ℝ, min (g 0 ^ 2) (g 1 ^ 2) ∂(Measure.pi fun _ ↦ gaussianReal 0 1) =
      2 * phiGOne := by
  have heq : (∫ g : Fin 3 → ℝ, min (g 0 ^ 2) (g 1 ^ 2) ∂(Measure.pi fun _ ↦ gaussianReal 0 1)) =
      ∫ w : Fin 2 → ℝ, min (w 0 ^ 2) (w 1 ^ 2) ∂(Measure.pi fun _ ↦ gaussianReal 0 1) := by
    have hmp := TauCeti.measurePreserving_pi_comp_embedding (fun _ : Fin 3 ↦ gaussianReal 0 1)
      (Fin.castAddEmb 1 : Fin 2 ↪ Fin 3)
    exact integral_comp_of_measurePreserving (φ := fun w : Fin 2 → ℝ ↦ min (w 0 ^ 2) (w 1 ^ 2))
      hmp (by fun_prop)
  rw [heq]
  have hord : (fun w : Fin 2 → ℝ ↦ min (w 0 ^ 2) (w 1 ^ 2)) =
      fun w : Fin (3 / 2 + 1) → ℝ ↦ ∑ k : Fin 1, (TauCeti.orderStatistic
        ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.le_add_left 1 (3 / 2))⟩ (fun r ↦ |w r|)) ^ 2 := by
    ext w; rw [Finset.univ_unique, Finset.sum_singleton]
    change min (w 0 ^ 2) (w 1 ^ 2) = (TauCeti.orderStatistic 0 (fun r : Fin 2 ↦ |w r|)) ^ 2
    rw [TauCeti.orderStatistic_zero, show (Finset.univ : Finset (Fin 2)).inf' Finset.univ_nonempty
        (fun r ↦ |w r|) = min |w 0| |w 1| from le_antisymm
      (le_min (Finset.inf'_le _ (Finset.mem_univ 0)) (Finset.inf'_le _ (Finset.mem_univ 1)))
      (Finset.le_inf' _ _ fun i _ ↦ by fin_cases i <;> simp)]
    rcases le_total |w 0| |w 1| with h | h <;>
      [rw [min_eq_left h, sq_abs, min_eq_left]; rw [min_eq_right h, sq_abs, min_eq_right]] <;>
      nlinarith [abs_nonneg (w 0), abs_nonneg (w 1), sq_abs (w 0), sq_abs (w 1)]
  change ∫ w : Fin 2 → ℝ, min (w 0 ^ 2) (w 1 ^ 2) ∂(Measure.pi fun _ ↦ gaussianReal 0 1) = _
  rw [hord, ← orderStatSqMoment_def 1 3, orderStatSqMoment_eq_phiOneIntegral 1 3,
    phiOneIntegral_one_three]
/-- Three-variable pairwise-sum minimum Gaussian expectation `6 * phiGTwo`. -/
theorem integral_min_sum_two_sq_eq_six_mul_phiGTwo :
    ∫ g : Fin 3 → ℝ, min (g 1 ^ 2 + g 2 ^ 2) (min (g 0 ^ 2 + g 2 ^ 2) (g 0 ^ 2 + g 1 ^ 2))
      ∂(Measure.pi fun _ ↦ gaussianReal 0 1) = 6 * phiGTwo := by
  have hord : (fun g : Fin 3 → ℝ ↦
      min (g 1 ^ 2 + g 2 ^ 2) (min (g 0 ^ 2 + g 2 ^ 2) (g 0 ^ 2 + g 1 ^ 2))) =
      fun g : Fin (3 / 2 + 2) → ℝ ↦ ∑ k : Fin 2, (TauCeti.orderStatistic
        ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.le_add_left 2 (3 / 2))⟩ (fun r ↦ |g r|)) ^ 2 := by
    ext g; rw [Fin.sum_univ_two, TauCeti.orderStatistic_def, TauCeti.orderStatistic_def]
    let w : Fin 3 → ℝ := fun r ↦ |g r|; let π : Equiv.Perm (Fin 3) := Tuple.sort w
    have h01 : (g (π 0)) ^ 2 ≤ (g (π 1)) ^ 2 := by
      simpa [w, sq_abs] using pow_le_pow_left₀ (abs_nonneg (g (π 0)))
        (Tuple.monotone_sort w (by decide : (0 : Fin 3) ≤ 1)) 2
    have h12 : (g (π 1)) ^ 2 ≤ (g (π 2)) ^ 2 := by
      simpa [w, sq_abs] using pow_le_pow_left₀ (abs_nonneg (g (π 1)))
        (Tuple.monotone_sort w (by decide : (1 : Fin 3) ≤ 2)) 2
    have htot : (g (π 0)) ^ 2 + (g (π 1)) ^ 2 + (g (π 2)) ^ 2 = g 0 ^ 2 + g 1 ^ 2 + g 2 ^ 2 := by
      simpa [Fin.sum_univ_three, add_assoc] using Equiv.sum_comp π (fun r : Fin 3 ↦ (g r) ^ 2)
    change min (g 1 ^ 2 + g 2 ^ 2) (min (g 0 ^ 2 + g 2 ^ 2) (g 0 ^ 2 + g 1 ^ 2)) =
      w (π 0) ^ 2 + w (π 1) ^ 2
    simp only [w, sq_abs]; refine le_antisymm ?_ ?_
    · rcases (by generalize π 2 = u; fin_cases u <;> simp : π 2 = 0 ∨ π 2 = 1 ∨ π 2 = 2) with
        hp | hp | hp
      · exact (min_le_left _ _).trans_eq (by rw [hp] at htot; linarith)
      · exact (min_le_of_right_le (min_le_left _ _)).trans_eq (by rw [hp] at htot; linarith)
      · exact (min_le_of_right_le (min_le_right _ _)).trans_eq (by rw [hp] at htot; linarith)
    · have hle : ∀ r : Fin 3, (g r) ^ 2 ≤ (g (π 2)) ^ 2 := fun r ↦ by
        rw [(π.apply_symm_apply r).symm]
        rcases (by generalize π.symm r = u; fin_cases u <;> simp :
          π.symm r = 0 ∨ π.symm r = 1 ∨ π.symm r = 2) with h | h | h <;> rw [h] <;> linarith
      exact le_min (by linarith [hle 0]) (le_min (by linarith [hle 1]) (by linarith [hle 2]))
  change ∫ g : Fin 3 → ℝ, _ ∂(Measure.pi fun _ ↦ gaussianReal 0 1) = _
  rw [hord, ← orderStatSqMoment_def 2 3, orderStatSqMoment_eq_phiOneIntegral 2 3,
    phiOneIntegral_two_three]
private lemma integrable_mul_erfc_exp {f : ℝ → ℝ} (hf : Continuous f) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ g : ℝ, |f g| ≤ C * (1 + g ^ 2)) :
    Integrable (fun g : ℝ ↦ f g * TauCeti.Real.erfc (|g| / √2) * Real.exp (-g ^ 2 / 2)) := by
  have hcont_erfc : Continuous TauCeti.Real.erfc := funext TauCeti.Real.erfc_def ▸
    continuous_const.sub (continuous_iff_continuousAt.mpr fun x ↦
      (TauCeti.Real.hasDerivAt_erf x).continuousAt)
  refine ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul (8 * C)).mono'
    (((hf.mul (hcont_erfc.comp (continuous_abs.div_const √2))).mul
      (Real.continuous_exp.comp ((continuous_pow 2).neg.div_const 2))).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun g ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
  have herfc : |TauCeti.Real.erfc (|g| / √2)| ≤ 2 := by
    rw [TauCeti.Real.erfc_def]
    have h := abs_le.mp (TauCeti.Real.abs_erf_lt_one (|g| / √2)).le
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hpoly : (1 + g ^ 2) * Real.exp (-g ^ 2 / 2) ≤ 4 * Real.exp (-(1 / 4) * g ^ 2) :=
    (mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (g ^ 2 / 4), sq_nonneg g] :
      1 + g ^ 2 ≤ 4 * Real.exp (g ^ 2 / 4)) (Real.exp_pos _).le).trans_eq
      (by rw [mul_assoc, ← Real.exp_add]; congr 2; ring)
  have hmul : |f g| * |TauCeti.Real.erfc (|g| / √2)| * Real.exp (-g ^ 2 / 2) ≤
      (C * (1 + g ^ 2)) * 2 * Real.exp (-g ^ 2 / 2) := by gcongr; exact hbound g
  nlinarith
/-- Equivalence of the general `d = 3` capacity formula `rdtCapacityUpperBound 3` with the single
integral `rdtCapacityUpperBoundThree`. -/
theorem rdtCapacityUpperBound_three_eq :
    rdtCapacityUpperBound 3 = rdtCapacityUpperBoundThree := by
  have h_erf : Continuous (fun g : ℝ ↦ TauCeti.Real.erf (|g| / √2)) :=
    (continuous_iff_continuousAt.mpr fun x ↦ (TauCeti.Real.hasDerivAt_erf x).continuousAt).comp
      (continuous_abs.div_const √2)
  let f₁ : ℝ → ℝ := fun g ↦ g ^ 2 * TauCeti.Real.erfc (|g| / √2) * Real.exp (-g ^ 2 / 2)
  let f₂ : ℝ → ℝ := fun g ↦ (TauCeti.Real.erf (|g| / √2) - 2 * Real.exp (-|g| ^ 2 / 2) * |g| /
    √(2 * Real.pi) + g ^ 2 * TauCeti.Real.erf (|g| / √2)) *
      TauCeti.Real.erfc (|g| / √2) * Real.exp (-g ^ 2 / 2)
  have hf₁ : Integrable f₁ := integrable_mul_erfc_exp (continuous_pow 2) zero_le_one fun g ↦ by
    rw [abs_of_nonneg (sq_nonneg g)]; linarith
  have hf₂ : Integrable f₂ := integrable_mul_erfc_exp
    ((h_erf.sub (by fun_prop)).add ((continuous_pow 2).mul h_erf))
    (by positivity : 0 ≤ 1 + 2 / √(2 * Real.pi)) fun g ↦ by
      have herf := abs_le.mp (TauCeti.Real.abs_erf_lt_one (|g| / √2)).le
      have hexp1 : Real.exp (-|g| ^ 2 / 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg |g|])
      have habs : |g| ≤ 1 + g ^ 2 := by nlinarith [sq_nonneg (|g| - 1), sq_abs g]
      have hmid : 2 * Real.exp (-|g| ^ 2 / 2) * |g| / √(2 * Real.pi) ≤
          (2 / √(2 * Real.pi)) * (1 + g ^ 2) :=
        (div_le_div_of_nonneg_right (show 2 * Real.exp (-|g| ^ 2 / 2) * |g| ≤ 2 * (1 + g ^ 2) by
          nlinarith [abs_nonneg g]) (by positivity)).trans_eq (by ring)
      have hmid0 : 0 ≤ 2 * Real.exp (-|g| ^ 2 / 2) * |g| / √(2 * Real.pi) := by positivity
      exact abs_le.mpr ⟨by nlinarith [sq_nonneg g], by nlinarith [sq_nonneg g]⟩
  rw [rdtCapacityUpperBound_def, show Finset.Icc 1 ((3 + 1) / 2) = {1, 2} by decide,
    Finset.sum_pair (by decide), phiOneIntegral_one_three, phiOneIntegral_two_three,
    phiGOne_def, phiGTwo_def, rdtCapacityUpperBoundThree_def]
  change 1 / ((1 / (2 : ℝ) ^ 3) * ((Nat.choose 3 ((3 + 1) / 2 - 1) : ℝ) *
      (2 * ((1 / √(2 * Real.pi)) * ∫ g, f₁ g)) +
      (Nat.choose 3 ((3 + 1) / 2 - 2) : ℝ) * (6 * ((1 / √(2 * Real.pi)) * ∫ g, f₂ g)))) = _
  rw [show (Nat.choose 3 ((3 + 1) / 2 - 1) : ℝ) = 3 by norm_num,
    show (Nat.choose 3 ((3 + 1) / 2 - 2) : ℝ) = 1 by norm_num,
    show (1 / (2 : ℝ) ^ 3) * (3 * (2 * ((1 / √(2 * Real.pi)) * ∫ g, f₁ g)) +
      1 * (6 * ((1 / √(2 * Real.pi)) * ∫ g, f₂ g))) =
      (3 / (4 * √(2 * Real.pi))) * ((∫ g, f₁ g) + ∫ g, f₂ g) by ring,
    ← MeasureTheory.integral_add hf₁ hf₂,
    show (fun g : ℝ ↦ f₁ g + f₂ g) = fun g ↦ (g ^ 2 + (1 + g ^ 2) * TauCeti.Real.erf (|g| / √2) -
      2 * Real.exp (-|g| ^ 2 / 2) * |g| / √(2 * Real.pi)) *
      TauCeti.Real.erfc (|g| / √2) * Real.exp (-g ^ 2 / 2) by ext g; simp only [f₁, f₂]; ring]
  field_simp
/-- Strict positivity of the Gaussian expectation of `rowSignDistSq` for every odd width `d`. -/
theorem integral_rowSignDistSq_pos {d : ℕ} (hd : Odd d) :
    0 < ∫ g : Fin d → ℝ, rowSignDistSq g ∂(Measure.pi fun _ ↦ gaussianReal 0 1) := by
  have hd1 : 1 ≤ d := by obtain ⟨k, rfl⟩ := hd; omega
  let γ := gaussianReal 0 1; let μ := Measure.pi fun _ : Fin d ↦ γ
  let B : Set (Fin d → ℝ) := Set.univ.pi fun _ : Fin d ↦ Set.Iio (-1 : ℝ)
  have hBm : MeasurableSet B := MeasurableSet.univ_pi fun _ ↦ measurableSet_Iio
  have hle : B.indicator (fun _ ↦ (1 : ℝ)) ≤ rowSignDistSq := fun g ↦ by
    by_cases hg : g ∈ B
    · rw [Set.indicator_of_mem hg, rowSignDistSq_eq_inf_pm_one hd1 g]
      refine Finset.le_inf' _ _ fun s hs ↦ ?_
      have hex : ∃ j₀ : Fin d, s j₀ = true := by
        by_contra hall; push Not at hall
        have hs1 := (Finset.mem_filter.mp hs).2
        simp [hall] at hs1; linarith [(by exact_mod_cast hd1 : (1 : ℝ) ≤ d)]
      rcases hex with ⟨j₀, hj₀⟩
      have hj₀_lt : g j₀ < -1 := Set.mem_Iio.mp (hg j₀ (Set.mem_univ j₀))
      have hgt : 1 < -(if s j₀ then (1 : ℝ) else -1) * g j₀ := by rw [hj₀]; simp; linarith
      exact (by nlinarith [le_max_left (-(if s j₀ then (1 : ℝ) else -1) * g j₀) 0] :
        (1 : ℝ) ≤ (max (-(if s j₀ then (1 : ℝ) else -1) * g j₀) 0) ^ 2).trans
        (Finset.single_le_sum (f := fun j ↦ (max (-(if s j then (1 : ℝ) else -1) * g j) 0) ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j₀))
    · rw [Set.indicator_of_notMem hg]; exact rowSignDistSq_nonneg g
  have hint_le : μ.real B ≤ ∫ g, rowSignDistSq g ∂μ := by
    simpa [integral_indicator_const _ hBm] using
      integral_mono ((integrable_const (1 : ℝ)).indicator hBm) (integrable_rowSignDistSq d) hle
  have hB_eq : μ.real B = (γ.real (Set.Iio (-1 : ℝ))) ^ d := by
    simp [B, μ, Measure.real, Measure.pi_pi]
  have hIio_pos : 0 < γ.real (Set.Iio (-1 : ℝ)) := by
    have hsymm : γ (Set.Ioi (1 : ℝ)) = γ (Set.Iio (-1 : ℝ)) := by
      rw [← show Neg.neg ⁻¹' Set.Iio (-1 : ℝ) = Set.Ioi (1 : ℝ) by ext z; simp,
        ← Measure.map_apply measurable_neg measurableSet_Iio]
      simpa using congr_arg (· (Set.Iio (-1 : ℝ))) (gaussianReal_map_neg (μ := 0) (v := 1))
    have hsub_gt : {z : ℝ | |(1 : ℝ)| < |z|} ⊆ Set.Iio (-1 : ℝ) ∪ Set.Ioi (1 : ℝ) := fun z hz ↦ by
      rw [Set.mem_ofPred_eq, abs_one] at hz
      exact (lt_abs.mp hz).elim (fun h ↦ Or.inr (Set.mem_Ioi.mpr h))
        (fun h ↦ Or.inl (Set.mem_Iio.mpr (by linarith)))
    have hle2 : γ.real {z : ℝ | |(1 : ℝ)| < |z|} ≤ 2 * γ.real (Set.Iio (-1 : ℝ)) := by
      have hm_le := (measure_mono (μ := γ) hsub_gt).trans (measure_union_le _ _)
      rw [hsymm, ← two_mul] at hm_le
      have hfin : 2 * γ (Set.Iio (-1 : ℝ)) ≠ ⊤ :=
        ENNReal.mul_ne_top (by norm_num) (measure_ne_top γ _)
      simpa [Measure.real] using ENNReal.toReal_mono hfin hm_le
    rw [gaussianReal_real_abs_gt 1, phiFour_def, abs_one, ← TauCeti.Real.erfc_def] at hle2
    linarith [TauCeti.Real.erfc_pos (1 / √2)]
  exact lt_of_lt_of_le (hB_eq ▸ pow_pos hIio_pos d) hint_le
/-- Strict positivity of `rdtCapacityUpperBound d` for every odd hidden width `d`. -/
theorem rdtCapacityUpperBound_pos {d : ℕ} (hd : Odd d) : 0 < rdtCapacityUpperBound d :=
  (rdtCapacityUpperBound_eq_inv_integral_rowSignDistSq hd).symm ▸
    inv_pos.mpr (integral_rowSignDistSq_pos hd)
/-- Explicit lower bound `1 < rdtCapacityUpperBoundThree` (in fact `8 / 5 ≤ ...`). -/
theorem one_lt_rdtCapacityUpperBoundThree : 1 < rdtCapacityUpperBoundThree := by
  let γ := gaussianReal 0 1
  have hpi3_eq : ∀ n : ℕ, ∫ g : Fin n → ℝ, (∑ j : Fin n, (g j) ^ 2) ∂(Measure.pi fun _ ↦ γ) =
      (n : ℝ) := fun n ↦ by
    have hvar := variance_id_gaussianReal (μ := 0) (v := 1)
    have hid := integral_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_sub (memLp_id_gaussianReal 2)] at hvar
    simp only [Pi.pow_apply, id_eq, NNReal.coe_one] at hvar hid
    have heach : ∀ j : Fin n, ∫ g : Fin n → ℝ, (g j) ^ 2 ∂(Measure.pi fun _ ↦ γ) = 1 := fun j ↦ by
      rw [integral_comp_of_measurePreserving (φ := fun x : ℝ ↦ x ^ 2)
        (measurePreserving_eval (fun _ : Fin n ↦ γ) j) (continuous_pow 2).measurable]
      rw [hid] at hvar; linarith
    rw [integral_finset_sum_real Finset.univ fun j _ ↦
      (memLp_eval_sq_pi_gaussianReal n j).integrable one_le_two,
      Finset.sum_congr (g := fun _ ↦ (1 : ℝ)) rfl fun j _ ↦ heach j]
    simp
  have h13 : orderStatSqMoment 1 3 ≤ 1 := by
    rw [orderStatSqMoment_eq_phiOneIntegral 1 3, phiOneIntegral_one_three,
      ← integral_min_sq_eq_two_mul_phiGOne]
    have hmp := TauCeti.measurePreserving_pi_comp_embedding (fun _ : Fin 3 ↦ γ)
      (Fin.castAddEmb 1 : Fin 2 ↪ Fin 3)
    have hcomp := integral_comp_of_measurePreserving
      (φ := fun w : Fin 2 → ℝ ↦ min (w 0 ^ 2) (w 1 ^ 2)) hmp (by fun_prop)
    change ∫ g : Fin 3 → ℝ, min (g 0 ^ 2) (g 1 ^ 2) ∂(Measure.pi fun _ ↦ γ) ≤ 1
    rw [show (fun g : Fin 3 → ℝ ↦ min (g 0 ^ 2) (g 1 ^ 2)) =
      fun g : Fin 3 → ℝ ↦ min ((fun i ↦ g (Fin.castAddEmb 1 i)) 0 ^ 2)
        ((fun i ↦ g (Fin.castAddEmb 1 i)) 1 ^ 2) by rfl, hcomp]
    have hint_min : Integrable (fun w : Fin 2 → ℝ ↦ min (w 0 ^ 2) (w 1 ^ 2))
        (Measure.pi fun _ ↦ γ) :=
      (((memLp_eval_sq_pi_gaussianReal 2 0).integrable one_le_two).add
        ((memLp_eval_sq_pi_gaussianReal 2 1).integrable one_le_two)).mono' (by fun_prop)
        (Filter.Eventually.of_forall fun w ↦ by
          rw [Real.norm_of_nonneg (le_min (sq_nonneg _) (sq_nonneg _))]
          exact (min_le_left (w 0 ^ 2) (w 1 ^ 2)).trans (le_add_of_nonneg_right (sq_nonneg (w 1))))
    have hint_avg : Integrable (fun w : Fin 2 → ℝ ↦ (w 0 ^ 2 + w 1 ^ 2) / 2)
        (Measure.pi fun _ ↦ γ) :=
      (((memLp_eval_sq_pi_gaussianReal 2 0).integrable one_le_two).add
        ((memLp_eval_sq_pi_gaussianReal 2 1).integrable one_le_two)).div_const 2
    refine (integral_mono hint_min hint_avg fun w ↦ by
      linarith [min_le_left (w 0 ^ 2) (w 1 ^ 2), min_le_right (w 0 ^ 2) (w 1 ^ 2)]).trans_eq ?_
    rw [integral_div, show (fun w : Fin 2 → ℝ ↦ w 0 ^ 2 + w 1 ^ 2) = fun w ↦ ∑ j : Fin 2, w j ^ 2
      by ext w; simp [Fin.sum_univ_two], hpi3_eq 2]
    norm_num
  have h23 : orderStatSqMoment 2 3 ≤ 2 := by
    rw [orderStatSqMoment_eq_phiOneIntegral 2 3, phiOneIntegral_two_three,
      ← integral_min_sum_two_sq_eq_six_mul_phiGTwo]
    have hint_s : Integrable (fun g : Fin 3 → ℝ ↦ ∑ j : Fin 3, (g j) ^ 2)
        (Measure.pi fun _ ↦ γ) :=
      integrable_finset_sum_real Finset.univ fun j _ ↦
        (memLp_eval_sq_pi_gaussianReal 3 j).integrable one_le_two
    have hint_min : Integrable (fun g : Fin 3 → ℝ ↦
        min (g 1 ^ 2 + g 2 ^ 2) (min (g 0 ^ 2 + g 2 ^ 2) (g 0 ^ 2 + g 1 ^ 2)))
        (Measure.pi fun _ ↦ γ) :=
      hint_s.mono' (by fun_prop) (Filter.Eventually.of_forall fun g ↦ by
        rw [Real.norm_of_nonneg (le_min (add_nonneg (sq_nonneg _) (sq_nonneg _))
          (le_min (add_nonneg (sq_nonneg _) (sq_nonneg _))
            (add_nonneg (sq_nonneg _) (sq_nonneg _))))]
        simp only [Fin.sum_univ_three]
        linarith [min_le_left (g 1 ^ 2 + g 2 ^ 2) (min (g 0 ^ 2 + g 2 ^ 2) (g 0 ^ 2 + g 1 ^ 2)),
          sq_nonneg (g 0)])
    refine (integral_mono hint_min (hint_s.const_mul (2 / 3)) fun g ↦ ?_).trans_eq ?_
    · change min (g 1 ^ 2 + g 2 ^ 2) (min (g 0 ^ 2 + g 2 ^ 2) (g 0 ^ 2 + g 1 ^ 2)) ≤
        (2 / 3) * ∑ j : Fin 3, (g j) ^ 2
      rw [Fin.sum_univ_three]
      have hle1 : min (g 1 ^ 2 + g 2 ^ 2) (min (g 0 ^ 2 + g 2 ^ 2) (g 0 ^ 2 + g 1 ^ 2)) ≤
          g 1 ^ 2 + g 2 ^ 2 := min_le_left _ _
      have hle2 : min (g 1 ^ 2 + g 2 ^ 2) (min (g 0 ^ 2 + g 2 ^ 2) (g 0 ^ 2 + g 1 ^ 2)) ≤
          g 0 ^ 2 + g 2 ^ 2 := min_le_of_right_le (min_le_left _ _)
      have hle3 : min (g 1 ^ 2 + g 2 ^ 2) (min (g 0 ^ 2 + g 2 ^ 2) (g 0 ^ 2 + g 1 ^ 2)) ≤
          g 0 ^ 2 + g 1 ^ 2 := min_le_of_right_le (min_le_right _ _)
      linarith
    · rw [integral_const_mul, hpi3_eq 3]; norm_num
  have hrow_le : ∫ g : Fin 3 → ℝ, rowSignDistSq g ∂(Measure.pi fun _ ↦ γ) ≤ 5 / 8 := by
    rw [integral_rowSignDistSq_eq_sum_orderStatSqMoment (by decide : Odd 3),
      show Finset.Icc 1 ((3 + 1) / 2) = {1, 2} by decide, Finset.sum_pair (by decide)]
    norm_num; linarith
  have hrow_pos := integral_rowSignDistSq_pos (by decide : Odd 3)
  rw [← rdtCapacityUpperBound_three_eq,
    rdtCapacityUpperBound_eq_inv_integral_rowSignDistSq (by decide : Odd 3)]
  exact one_lt_inv_iff₀.mpr ⟨hrow_pos, by linarith⟩
/-- Explicit upper bound `rdtCapacityUpperBoundThree < 50`. -/
theorem rdtCapacityUpperBoundThree_lt_fifty : rdtCapacityUpperBoundThree < 50 := by
  let γ := gaussianReal 0 1; let μ := Measure.pi fun _ : Fin 3 ↦ γ
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  let E : Set (Fin 3 → ℝ) := Set.univ.pi fun j : Fin 3 ↦
    if j = 2 then Set.univ else Set.Iio (-1 / 2 : ℝ)
  have hEm : MeasurableSet E := MeasurableSet.univ_pi fun j ↦ by
    split_ifs <;> [exact MeasurableSet.univ; exact measurableSet_Iio]
  have hle : E.indicator (fun _ ↦ (1 / 4 : ℝ)) ≤ rowSignDistSq := fun g ↦ by
    by_cases hg : g ∈ E
    · rw [Set.indicator_of_mem hg, rowSignDistSq_eq_inf_pm_one (by decide : 1 ≤ 3) g]
      refine Finset.le_inf' _ _ fun s hs ↦ ?_
      have h0 : g 0 < -1 / 2 := by simpa [E] using hg 0 (Set.mem_univ 0)
      have h1 : g 1 < -1 / 2 := by simpa [E] using hg 1 (Set.mem_univ 1)
      have hs_or : s 0 = true ∨ s 1 = true := by
        by_contra hall; push Not at hall
        have hs1 := (Finset.mem_filter.mp hs).2
        rw [Fin.sum_univ_three] at hs1
        have h2le : (if s 2 then (1 : ℝ) else -1) ≤ 1 := by cases s 2 <;> norm_num
        simp [hall.1, hall.2] at hs1; linarith
      rcases hs_or with htrue | htrue
      · have hsq : (1 / 4 : ℝ) ≤ (max (-(if s 0 then (1 : ℝ) else -1) * g 0) 0) ^ 2 := by
          rw [htrue]; simp; nlinarith [le_max_left (-g 0) 0]
        exact hsq.trans (Finset.single_le_sum (f := fun j ↦
          (max (-(if s j then (1 : ℝ) else -1) * g j) 0) ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ 0))
      · have hsq : (1 / 4 : ℝ) ≤ (max (-(if s 1 then (1 : ℝ) else -1) * g 1) 0) ^ 2 := by
          rw [htrue]; simp; nlinarith [le_max_left (-g 1) 0]
        exact hsq.trans (Finset.single_le_sum (f := fun j ↦
          (max (-(if s j then (1 : ℝ) else -1) * g j) 0) ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ 1))
    · rw [Set.indicator_of_notMem hg]; exact rowSignDistSq_nonneg g
  have hint_le : (1 / 4 : ℝ) * μ.real E ≤ ∫ g, rowSignDistSq g ∂μ := by
    simpa [integral_indicator_const _ hEm, smul_eq_mul, mul_comm] using
      integral_mono ((integrable_const (1 / 4 : ℝ)).indicator hEm) (integrable_rowSignDistSq 3) hle
  have hhalf : γ.real (Set.Iio (0 : ℝ)) = 1 / 2 := by
    have hsymm : γ (Set.Ioi (0 : ℝ)) = γ (Set.Iio (0 : ℝ)) := by
      rw [← show Neg.neg ⁻¹' Set.Iio (0 : ℝ) = Set.Ioi (0 : ℝ) by ext z; simp,
        ← Measure.map_apply measurable_neg measurableSet_Iio]
      simpa using congr_arg (· (Set.Iio (0 : ℝ))) (gaussianReal_map_neg (μ := 0) (v := 1))
    have hcompl : (Set.Iio (0 : ℝ))ᶜ = Set.Ioi (0 : ℝ) ∪ {(0 : ℝ)} := by
      ext z; simp only [Set.mem_compl_iff, Set.mem_Iio, not_lt, Set.mem_union, Set.mem_Ioi,
        Set.mem_singleton_iff]
      exact ⟨fun h ↦ (lt_or_eq_of_le h).elim Or.inl fun e ↦ Or.inr e.symm,
        fun h ↦ h.elim le_of_lt fun e ↦ e ▸ le_rfl⟩
    have hc : γ (Set.Iio (0 : ℝ))ᶜ = γ (Set.Iio (0 : ℝ)) := by
      rw [hcompl]
      exact le_antisymm ((measure_union_le _ _).trans_eq
        (by rw [hsymm, measure_singleton 0, add_zero]))
        (hsymm.symm.trans_le (measure_mono Set.subset_union_left))
    have hsum : γ.real (Set.Iio (0 : ℝ)) + γ.real (Set.Iio (0 : ℝ))ᶜ = 1 := by
      rw [Measure.real, Measure.real,
        ← ENNReal.toReal_add (measure_ne_top γ _) (measure_ne_top γ _),
        measure_add_measure_compl measurableSet_Iio]; simp
    have hcreal : γ.real (Set.Iio (0 : ℝ))ᶜ = γ.real (Set.Iio (0 : ℝ)) := by
      rw [Measure.real, Measure.real, hc]
    linarith
  have hmid : γ.real (Set.Ico (-1 / 2 : ℝ) 0) < 1 / 5 := by
    have hle_i : γ.real (Set.Ico (-1 / 2 : ℝ) 0) ≤ (1 / 2) * (1 / √(2 * Real.pi)) := by
      rw [Measure.real, gaussianReal_apply_eq_integral 0 one_ne_zero,
        ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ico fun _ _ ↦
          gaussianPDFReal_nonneg 0 1 _)]
      have hbound : ∀ z ∈ Set.Ico (-1 / 2 : ℝ) 0,
          ‖gaussianPDFReal 0 1 z‖ ≤ 1 / √(2 * Real.pi) := fun z _ ↦ by
        rw [Real.norm_of_nonneg (gaussianPDFReal_nonneg 0 1 z), gaussianPDFReal_std]
        exact mul_le_of_le_one_right (by positivity)
          (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg z]))
      have hnorm := norm_setIntegral_le_of_norm_le_const (μ := volume)
        (s := Set.Ico (-1 / 2 : ℝ) 0) (by simp) hbound
      rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Ico fun _ _ ↦
        gaussianPDFReal_nonneg 0 1 _), Real.volume_real_Ico_of_le (by norm_num)] at hnorm
      nlinarith
    have hpi : (5 / 2 : ℝ) < √(2 * Real.pi) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by linarith [Real.pi_gt_d2])
    have hinv : 1 / √(2 * Real.pi) < 2 / 5 := by
      rw [one_div]; exact (inv_lt_inv₀ (by positivity) (by norm_num : (0 : ℝ) < 5 / 2)).mpr hpi
        |>.trans_eq (by norm_num)
    linarith
  have hlow : (3 / 10 : ℝ) ≤ γ.real (Set.Iio (-1 / 2 : ℝ)) := by
    have hunion : Set.Iio (0 : ℝ) = Set.Iio (-1 / 2 : ℝ) ∪ Set.Ico (-1 / 2 : ℝ) 0 := by
      ext z; simp only [Set.mem_Iio, Set.mem_union, Set.mem_Ico]
      exact ⟨fun hz ↦ (lt_or_ge z (-1 / 2)).elim Or.inl fun h ↦ Or.inr ⟨h, hz⟩,
        fun h ↦ h.elim (fun h1 ↦ by linarith) fun h2 ↦ h2.2⟩
    have hm := measure_union_le (μ := γ) (Set.Iio (-1 / 2 : ℝ)) (Set.Ico (-1 / 2 : ℝ) 0)
    rw [← hunion] at hm
    have hmr : γ.real (Set.Iio (0 : ℝ)) ≤
        γ.real (Set.Iio (-1 / 2 : ℝ)) + γ.real (Set.Ico (-1 / 2 : ℝ) 0) := by
      simpa [Measure.real, ENNReal.toReal_add (measure_ne_top γ _) (measure_ne_top γ _)] using
        ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top γ _, measure_ne_top γ _⟩) hm
    linarith
  have hE_eq : μ.real E = (γ.real (Set.Iio (-1 / 2 : ℝ))) ^ 2 := by
    simp [E, μ, Measure.real, Measure.pi_pi, Fin.prod_univ_three, sq]
  have hrow_pos := integral_rowSignDistSq_pos (by decide : Odd 3)
  have hrow_gt : (1 / 50 : ℝ) < ∫ g : Fin 3 → ℝ, rowSignDistSq g ∂μ := by
    have hE_ge : (9 / 100 : ℝ) ≤ μ.real E := hE_eq ▸ by nlinarith
    linarith
  rw [← rdtCapacityUpperBound_three_eq,
    rdtCapacityUpperBound_eq_inv_integral_rowSignDistSq (by decide : Odd 3)]
  exact inv_lt_of_inv_lt₀ (by norm_num : (0 : ℝ) < 50) (by norm_num; exact hrow_gt)

/-! ### Exact closed-form evaluations and tight Table 1 numerical bounds (d = 3, d = 5) -/

private lemma integrableOn_Ioi_phiThree_mul {q : ℝ → ℝ} (hq : Continuous q) {C : ℝ} (hC : 0 ≤ C)
    (hqb : ∀ g : ℝ, |q g| ≤ C) :
    IntegrableOn (fun g : ℝ ↦ phiThree g * q g * Real.exp (-g ^ 2 / 2)) (Set.Ioi 0) :=
  (integrable_poly_mul_exp_neg_sq (p := fun g ↦ phiThree g * q g)
    (continuous_phiThree.mul hq) (C := (1 + 2 / √(2 * Real.pi)) * C) (c := 1 / 2)
    (mul_nonneg (by positivity) hC) (by norm_num : (0 : ℝ) < 1 / 2) fun g ↦ by
      rw [abs_mul]
      calc |phiThree g| * |q g|
          ≤ ((1 + 2 / √(2 * Real.pi)) * (1 + g ^ 2)) * C :=
            mul_le_mul (abs_phiThree_le g) (hqb g) (abs_nonneg _) (by positivity)
        _ = ((1 + 2 / √(2 * Real.pi)) * C) * (1 + g ^ 2) := by ring).integrableOn.congr_fun
    (fun _ _ ↦ by ring_nf) (by simp)

private lemma continuous_phiFour : Continuous phiFour := by
  rw [show phiFour = fun g ↦ TauCeti.Real.erf (|g| / √2) from funext phiFour_def]
  exact TauCeti.Real.continuous_erf.comp (continuous_abs.div_const √2)

private lemma abs_erf_div_sqrt_two_le (g : ℝ) : |TauCeti.Real.erf (g / √2)| ≤ 1 :=
  (TauCeti.Real.abs_erf_lt_one _).le

private lemma abs_one_sub_erf_div_sqrt_two_le (g : ℝ) : |1 - TauCeti.Real.erf (g / √2)| ≤ 2 := by
  have h := abs_le.mp (abs_erf_div_sqrt_two_le g)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Closed-form evaluation `φ_g^{(1)} = 1 / 2 - 1 / π`. -/
theorem phiGOne_eq : phiGOne = 1 / 2 - 1 / Real.pi := by
  have heven : ∀ g : ℝ,
      (-g) ^ 2 * TauCeti.Real.erfc (|-g| / √2) * Real.exp (-(-g) ^ 2 / 2) =
        g ^ 2 * TauCeti.Real.erfc (|g| / √2) * Real.exp (-g ^ 2 / 2) := fun g ↦ by
    simp [abs_neg]
  have hint : Integrable (fun g : ℝ ↦
      g ^ 2 * TauCeti.Real.erfc (|g| / √2) * Real.exp (-g ^ 2 / 2)) :=
    integrable_mul_erfc_exp (continuous_pow 2) zero_le_one fun g ↦ by
      rw [abs_of_nonneg (sq_nonneg g)]; linarith
  rw [phiGOne_def, integral_even_eq_two_mul_Ioi hint heven]
  have h_eq : ∫ g in Set.Ioi (0 : ℝ),
      g ^ 2 * TauCeti.Real.erfc (|g| / √2) * Real.exp (-g ^ 2 / 2) =
      (∫ g in Set.Ioi (0 : ℝ), g ^ 2 * (TauCeti.Real.erf (g / √2)) ^ 0 * Real.exp (-g ^ 2 / 2)) -
      ∫ g in Set.Ioi (0 : ℝ),
        g ^ 2 * (TauCeti.Real.erf (g / √2)) ^ 1 * Real.exp (-g ^ 2 / 2) := by
    have hfun : Set.EqOn
        (fun g : ℝ ↦ g ^ 2 * TauCeti.Real.erfc (|g| / √2) * Real.exp (-g ^ 2 / 2))
        (fun g : ℝ ↦ g ^ 2 * (TauCeti.Real.erf (g / √2)) ^ 0 * Real.exp (-g ^ 2 / 2) -
          g ^ 2 * (TauCeti.Real.erf (g / √2)) ^ 1 * Real.exp (-g ^ 2 / 2)) (Set.Ioi 0) :=
      fun g hg ↦ by dsimp only; rw [abs_of_pos hg, TauCeti.Real.erfc_def]; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hfun,
      integral_sub (integrableOn_Ioi_g_sq_erf_pow 0) (integrableOn_Ioi_g_sq_erf_pow 1)]
  rw [h_eq, ← mul_assoc, show (1 / √(2 * Real.pi)) * 2 = 2 / √(2 * Real.pi) by ring,
    mul_sub, ← erfMoment_def, ← erfMoment_def, erfMoment_zero, erfMoment_one]
  ring

/-- Closed-form evaluation `φ_g^{(2)} = 1 / 3 - √3 / (3 * π)`. -/
theorem phiGTwo_eq : phiGTwo = 1 / 3 - √3 / (3 * Real.pi) := by
  have h_erf : Continuous (fun g : ℝ ↦ TauCeti.Real.erf (|g| / √2)) :=
    TauCeti.Real.continuous_erf.comp (continuous_abs.div_const √2)
  have heven : ∀ g : ℝ,
      (TauCeti.Real.erf (|-g| / √2) - 2 * Real.exp (-|-g| ^ 2 / 2) * |-g| / √(2 * Real.pi) +
          (-g) ^ 2 * TauCeti.Real.erf (|-g| / √2)) *
        TauCeti.Real.erfc (|-g| / √2) * Real.exp (-(-g) ^ 2 / 2) =
      (TauCeti.Real.erf (|g| / √2) - 2 * Real.exp (-|g| ^ 2 / 2) * |g| / √(2 * Real.pi) +
          g ^ 2 * TauCeti.Real.erf (|g| / √2)) *
        TauCeti.Real.erfc (|g| / √2) * Real.exp (-g ^ 2 / 2) := fun g ↦ by
    simp [abs_neg]
  have hint : Integrable (fun g : ℝ ↦
      (TauCeti.Real.erf (|g| / √2) - 2 * Real.exp (-|g| ^ 2 / 2) * |g| / √(2 * Real.pi) +
          g ^ 2 * TauCeti.Real.erf (|g| / √2)) *
        TauCeti.Real.erfc (|g| / √2) * Real.exp (-g ^ 2 / 2)) :=
    integrable_mul_erfc_exp ((h_erf.sub (by fun_prop)).add ((continuous_pow 2).mul h_erf))
      (by positivity : 0 ≤ 1 + 2 / √(2 * Real.pi)) fun g ↦ by
      have herf := abs_le.mp (TauCeti.Real.abs_erf_lt_one (|g| / √2)).le
      have hexp1 : Real.exp (-|g| ^ 2 / 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg |g|])
      have habs : |g| ≤ 1 + g ^ 2 := by nlinarith [sq_nonneg (|g| - 1), sq_abs g]
      have hmid2 : 2 * Real.exp (-|g| ^ 2 / 2) * |g| / √(2 * Real.pi) ≤
          (2 / √(2 * Real.pi)) * (1 + g ^ 2) :=
        (div_le_div_of_nonneg_right (show 2 * Real.exp (-|g| ^ 2 / 2) * |g| ≤ 2 * (1 + g ^ 2) by
          nlinarith [abs_nonneg g]) (by positivity)).trans_eq (by ring)
      have hmid0 : 0 ≤ 2 * Real.exp (-|g| ^ 2 / 2) * |g| / √(2 * Real.pi) := by positivity
      exact abs_le.mpr ⟨by nlinarith [sq_nonneg g], by nlinarith [sq_nonneg g]⟩
  rw [phiGTwo_def, integral_even_eq_two_mul_Ioi hint heven,
    ← mul_assoc, show (1 / √(2 * Real.pi)) * 2 = 2 / √(2 * Real.pi) by ring]
  have hi_phi3 : IntegrableOn (fun g : ℝ ↦
      phiThree g * (1 - TauCeti.Real.erf (g / √2)) * Real.exp (-g ^ 2 / 2)) (Set.Ioi 0) :=
    integrableOn_Ioi_phiThree_mul
      (continuous_const.sub (TauCeti.Real.continuous_erf.comp (continuous_id.div_const √2)))
      (by norm_num : (0 : ℝ) ≤ 2) abs_one_sub_erf_div_sqrt_two_le
  have hi_g0 := integrableOn_Ioi_g_sq_erf_pow 0
  have hi_g1 := integrableOn_Ioi_g_sq_erf_pow 1
  have hi_g2 := integrableOn_Ioi_g_sq_erf_pow 2
  have hsplit : ∫ g in Set.Ioi (0 : ℝ),
      (TauCeti.Real.erf (|g| / √2) - 2 * Real.exp (-|g| ^ 2 / 2) * |g| / √(2 * Real.pi) +
          g ^ 2 * TauCeti.Real.erf (|g| / √2)) *
        TauCeti.Real.erfc (|g| / √2) * Real.exp (-g ^ 2 / 2) =
      (∫ g in Set.Ioi (0 : ℝ),
        phiThree g * (1 - TauCeti.Real.erf (g / √2)) * Real.exp (-g ^ 2 / 2)) +
      (∫ g in Set.Ioi (0 : ℝ), g ^ 2 * (TauCeti.Real.erf (g / √2)) ^ 1 * Real.exp (-g ^ 2 / 2)) -
      ∫ g in Set.Ioi (0 : ℝ), g ^ 2 * (TauCeti.Real.erf (g / √2)) ^ 2 * Real.exp (-g ^ 2 / 2) := by
    have hfun : Set.EqOn
        (fun g : ℝ ↦ (TauCeti.Real.erf (|g| / √2) -
            2 * Real.exp (-|g| ^ 2 / 2) * |g| / √(2 * Real.pi) +
            g ^ 2 * TauCeti.Real.erf (|g| / √2)) *
          TauCeti.Real.erfc (|g| / √2) * Real.exp (-g ^ 2 / 2))
        (fun g : ℝ ↦ (phiThree g * (1 - TauCeti.Real.erf (g / √2)) * Real.exp (-g ^ 2 / 2) +
            g ^ 2 * (TauCeti.Real.erf (g / √2)) ^ 1 * Real.exp (-g ^ 2 / 2)) -
          g ^ 2 * (TauCeti.Real.erf (g / √2)) ^ 2 * Real.exp (-g ^ 2 / 2)) (Set.Ioi 0) :=
      fun g hg ↦ by dsimp only; rw [phiThree_def, abs_of_pos hg, TauCeti.Real.erfc_def]; ring
    have h1 := integral_add hi_phi3 hi_g1
    have h2 := integral_sub (hi_phi3.add hi_g1) hi_g2
    simp only [Pi.add_apply] at h2
    rw [setIntegral_congr_fun measurableSet_Ioi hfun, h2, h1]
  have hpart1 : (2 / √(2 * Real.pi)) * ∫ g in Set.Ioi (0 : ℝ),
      phiThree g * (1 - TauCeti.Real.erf (g / √2)) * Real.exp (-g ^ 2 / 2) =
      (1 / 2) * (erfMoment 0 - 2 * erfMoment 1 + erfMoment 2) := by
    have hRQ : ∀ p : ℝ, HasDerivAt (fun x : ℝ ↦ -(1 - x) ^ 2 / 2) (1 - p) p := fun p ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) p := by
        simpa using (hasDerivAt_id p).const_sub 1
      exact (((h1.pow 2).neg).div_const 2).congr_deriv (by ring)
    have hI := integral_phiThree_mul_eq (fun p ↦ 1 - p) (fun p ↦ -(1 - p) ^ 2 / 2)
      (by fun_prop) (by fun_prop) hRQ (by norm_num)
      ⟨2, by norm_num, fun p hp ↦ abs_le.mpr
        ⟨by linarith [abs_le.mp hp], by linarith [abs_le.mp hp]⟩⟩
      ⟨2, by norm_num, fun p hp ↦ abs_le.mpr
        ⟨by nlinarith [(abs_le.mp hp).1, (abs_le.mp hp).2, sq_nonneg (1 - p)],
         by nlinarith [sq_nonneg (1 - p)]⟩⟩
    rw [hI]
    have hrew : ∫ g in Set.Ioi (0 : ℝ),
        g ^ 2 * (-(1 - TauCeti.Real.erf (g / √2)) ^ 2 / 2) * Real.exp (-g ^ 2 / 2) =
        -(1 / 2) * ((∫ g in Set.Ioi (0 : ℝ),
            g ^ 2 * (TauCeti.Real.erf (g / √2)) ^ 0 * Real.exp (-g ^ 2 / 2)) -
          2 * (∫ g in Set.Ioi (0 : ℝ),
            g ^ 2 * (TauCeti.Real.erf (g / √2)) ^ 1 * Real.exp (-g ^ 2 / 2)) +
          (∫ g in Set.Ioi (0 : ℝ),
            g ^ 2 * (TauCeti.Real.erf (g / √2)) ^ 2 * Real.exp (-g ^ 2 / 2))) := by
      have hfun : Set.EqOn
          (fun g : ℝ ↦
            g ^ 2 * (-(1 - TauCeti.Real.erf (g / √2)) ^ 2 / 2) * Real.exp (-g ^ 2 / 2))
          (fun g : ℝ ↦ -(1 / 2) *
            ((g ^ 2 * (TauCeti.Real.erf (g / √2)) ^ 0 * Real.exp (-g ^ 2 / 2) -
              2 * (g ^ 2 * (TauCeti.Real.erf (g / √2)) ^ 1 * Real.exp (-g ^ 2 / 2))) +
              g ^ 2 * (TauCeti.Real.erf (g / √2)) ^ 2 * Real.exp (-g ^ 2 / 2))) (Set.Ioi 0) :=
        fun g _ ↦ by ring
      have h1 := integral_sub hi_g0 (hi_g1.const_mul 2)
      have h2 := integral_add (hi_g0.sub (hi_g1.const_mul 2)) hi_g2
      simp only [Pi.sub_apply] at h2
      rw [setIntegral_congr_fun measurableSet_Ioi hfun, integral_const_mul,
        h2, h1, integral_const_mul]
    rw [hrew]; simp only [erfMoment_def]; ring
  rw [hsplit, mul_sub, mul_add, hpart1, ← erfMoment_def, ← erfMoment_def,
    erfMoment_zero, erfMoment_two]
  have h3 : √3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp; ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring

/-- Exact closed-form expression for `rdtCapacityUpperBoundThree` in terms of `π` and `√3`. -/
theorem rdtCapacityUpperBoundThree_eq :
    rdtCapacityUpperBoundThree = 8 * Real.pi / (5 * Real.pi - 6 - 2 * √3) := by
  rw [← rdtCapacityUpperBound_three_eq, rdtCapacityUpperBound_def,
    show Finset.Icc 1 ((3 + 1) / 2) = {1, 2} by decide, Finset.sum_pair (by decide),
    phiOneIntegral_one_three, phiOneIntegral_two_three, phiGOne_eq, phiGTwo_eq]
  rw [show Nat.choose 3 ((3 + 1) / 2 - 1) = 3 by decide,
    show Nat.choose 3 ((3 + 1) / 2 - 2) = 1 by decide]
  rw [one_div, show 8 * Real.pi / (5 * Real.pi - 6 - 2 * √3) =
    ((5 * Real.pi - 6 - 2 * √3) / (8 * Real.pi))⁻¹ by rw [inv_div]]
  congr 1
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp; ring

/-- Tight Table 1 numerical bracket `4.025 < ĉ(3; sign) < 4.0255` (matching `≈ 4.025`). -/
theorem rdtCapacityUpperBoundThree_bounds :
    4.025 < rdtCapacityUpperBoundThree ∧ rdtCapacityUpperBoundThree < 4.0255 := by
  rw [rdtCapacityUpperBoundThree_eq]
  have hpi_lo : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpi_hi : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  have ⟨hs3_lo, hs3_hi⟩ := sqrt_three_bounds
  have hden_lo : (6.24384 : ℝ) < 5 * Real.pi - 6 - 2 * √3 := by linarith
  have hden_hi : 5 * Real.pi - 6 - 2 * √3 < (6.243865 : ℝ) := by linarith
  have hden_pos : 0 < 5 * Real.pi - 6 - 2 * √3 := by linarith
  constructor
  · rw [lt_div_iff₀ hden_pos]; nlinarith
  · rw [div_lt_iff₀ hden_pos]; nlinarith

/-- Table 1 improvement for `d = 3`: `ĉ(3; sign) < 5.421` (Mitchell–Durban bound). -/
theorem rdtCapacityUpperBoundThree_lt_mitchellDurban : rdtCapacityUpperBoundThree < 5.421 :=
  rdtCapacityUpperBoundThree_bounds.2.trans (by norm_num)

/-- Table 1 improvement for `d = 3` on `rdtCapacityUpperBound 3`: `ĉ(3; sign) < 5.421`. -/
theorem rdtCapacityUpperBound_three_lt_mitchellDurban : rdtCapacityUpperBound 3 < 5.421 :=
  rdtCapacityUpperBound_three_eq.symm ▸ rdtCapacityUpperBoundThree_lt_mitchellDurban

/-- Exact closed-form evaluation `φ₁(1; 5) = 1 - (6 - 2 * √3) / π`. -/
theorem phiOneIntegral_one_five : phiOneIntegral 1 5 = 1 - (6 - 2 * √3) / Real.pi := by
  rw [phiOneIntegral_def, phiTwo_def, show Nat.choose (5 / 2 + 1) 1 = 3 by decide,
    show ((1 * 3 : ℕ) : ℝ) = 3 by norm_num]
  have hint_eq : ∫ g : ℝ,
      (((1 - 1 : ℕ) : ℝ) * phiThree g * phiFour g ^ (1 - 2) + g ^ 2 * phiFour g ^ (1 - 1)) *
        (1 - phiFour g) ^ (5 / 2) * Real.exp (-g ^ 2 / 2) =
      ∫ g : ℝ, g ^ 2 * (1 - phiFour g) ^ 2 * Real.exp (-g ^ 2 / 2) := by
    congr 1; ext g; simp
  have heven : ∀ g : ℝ, (-g) ^ 2 * (1 - phiFour (-g)) ^ 2 * Real.exp (-(-g) ^ 2 / 2) =
      g ^ 2 * (1 - phiFour g) ^ 2 * Real.exp (-g ^ 2 / 2) := fun g ↦ by
    simp [phiFour_def, abs_neg]
  have hint : Integrable (fun g : ℝ ↦ g ^ 2 * (1 - phiFour g) ^ 2 * Real.exp (-g ^ 2 / 2)) := by
    refine (integrable_poly_mul_exp_neg_sq (p := fun g ↦ g ^ 2 * (1 - phiFour g) ^ 2)
      ((continuous_pow 2).mul ((continuous_const.sub continuous_phiFour).pow 2))
      (by norm_num : (0 : ℝ) ≤ 4) (by norm_num : (0 : ℝ) < 1 / 2) fun g ↦ ?_).congr
      (Filter.Eventually.of_forall fun g ↦ by
        dsimp only; rw [show -(1 / 2 : ℝ) * g ^ 2 = -g ^ 2 / 2 by ring])
    rw [abs_mul, abs_of_nonneg (sq_nonneg g), abs_pow]
    have h1 : |1 - phiFour g| ≤ 2 := by
      rw [phiFour_def]
      have h := abs_le.mp (TauCeti.Real.abs_erf_lt_one (|g| / √2)).le
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have h2 : |1 - phiFour g| ^ 2 ≤ 4 := by nlinarith [abs_nonneg (1 - phiFour g)]
    calc g ^ 2 * |1 - phiFour g| ^ 2 ≤ g ^ 2 * 4 := mul_le_mul_of_nonneg_left h2 (sq_nonneg g)
      _ ≤ 4 * (1 + g ^ 2) := by nlinarith
  rw [hint_eq, integral_even_eq_two_mul_Ioi hint heven]
  have hi0 := integrableOn_Ioi_g_sq_erf_pow 0
  have hi1 := integrableOn_Ioi_g_sq_erf_pow 1
  have hi2 := integrableOn_Ioi_g_sq_erf_pow 2
  have hsplit : ∫ g in Set.Ioi (0 : ℝ), g ^ 2 * (1 - phiFour g) ^ 2 * Real.exp (-g ^ 2 / 2) =
      (∫ g in Set.Ioi (0 : ℝ), g ^ 2 * (TauCeti.Real.erf (g / √2)) ^ 0 * Real.exp (-g ^ 2 / 2)) -
      2 * (∫ g in Set.Ioi (0 : ℝ),
        g ^ 2 * (TauCeti.Real.erf (g / √2)) ^ 1 * Real.exp (-g ^ 2 / 2)) +
      ∫ g in Set.Ioi (0 : ℝ), g ^ 2 * (TauCeti.Real.erf (g / √2)) ^ 2 * Real.exp (-g ^ 2 / 2) := by
    have hfun : Set.EqOn
        (fun g : ℝ ↦ g ^ 2 * (1 - phiFour g) ^ 2 * Real.exp (-g ^ 2 / 2))
        (fun g : ℝ ↦ (g ^ 2 * (TauCeti.Real.erf (g / √2)) ^ 0 * Real.exp (-g ^ 2 / 2) -
          2 * (g ^ 2 * (TauCeti.Real.erf (g / √2)) ^ 1 * Real.exp (-g ^ 2 / 2))) +
          g ^ 2 * (TauCeti.Real.erf (g / √2)) ^ 2 * Real.exp (-g ^ 2 / 2)) (Set.Ioi 0) :=
      fun g hg ↦ by dsimp only; rw [phiFour_def, abs_of_pos hg]; ring
    have h1 := integral_sub hi0 (hi1.const_mul 2)
    have h2 := integral_add (hi0.sub (hi1.const_mul 2)) hi2
    simp only [Pi.sub_apply] at h2
    rw [setIntegral_congr_fun measurableSet_Ioi hfun, h2, h1, integral_const_mul]
  rw [hsplit]
  have hrew : (3 : ℝ) * (1 / √(2 * Real.pi)) * (2 * ((∫ g in Set.Ioi (0 : ℝ),
      g ^ 2 * (TauCeti.Real.erf (g / √2)) ^ 0 * Real.exp (-g ^ 2 / 2)) -
    2 * (∫ g in Set.Ioi (0 : ℝ),
      g ^ 2 * (TauCeti.Real.erf (g / √2)) ^ 1 * Real.exp (-g ^ 2 / 2)) +
    ∫ g in Set.Ioi (0 : ℝ),
      g ^ 2 * (TauCeti.Real.erf (g / √2)) ^ 2 * Real.exp (-g ^ 2 / 2))) =
    3 * (erfMoment 0 - 2 * erfMoment 1 + erfMoment 2) := by simp only [erfMoment_def]; ring
  rw [hrew, erfMoment_zero, erfMoment_one, erfMoment_two]
  have h3 : √3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp; ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring

/-- Exact closed-form evaluation `φ₁(2; 5) = 2 - 8 / (π * √3)`. -/
theorem phiOneIntegral_two_five : phiOneIntegral 2 5 = 2 - 8 / (Real.pi * √3) := by
  rw [phiOneIntegral_def, phiTwo_def, show Nat.choose (5 / 2 + 2) 2 = 6 by decide,
    show ((2 * 6 : ℕ) : ℝ) = 12 by norm_num]
  have hint_eq : ∫ g : ℝ,
      (((2 - 1 : ℕ) : ℝ) * phiThree g * phiFour g ^ (2 - 2) + g ^ 2 * phiFour g ^ (2 - 1)) *
        (1 - phiFour g) ^ (5 / 2) * Real.exp (-g ^ 2 / 2) =
      ∫ g : ℝ, (phiThree g + g ^ 2 * phiFour g) * (1 - phiFour g) ^ 2 * Real.exp (-g ^ 2 / 2) := by
    congr 1; ext g; simp
  have heven : ∀ g : ℝ,
      (phiThree (-g) + (-g) ^ 2 * phiFour (-g)) * (1 - phiFour (-g)) ^ 2 *
          Real.exp (-(-g) ^ 2 / 2) =
      (phiThree g + g ^ 2 * phiFour g) * (1 - phiFour g) ^ 2 * Real.exp (-g ^ 2 / 2) := fun g ↦ by
    simp [phiThree_def, phiFour_def, abs_neg]
  have hint : Integrable (fun g : ℝ ↦
      (phiThree g + g ^ 2 * phiFour g) * (1 - phiFour g) ^ 2 * Real.exp (-g ^ 2 / 2)) := by
    refine (integrable_poly_mul_exp_neg_sq
      (p := fun g ↦ (phiThree g + g ^ 2 * phiFour g) * (1 - phiFour g) ^ 2)
      (((continuous_phiThree.add ((continuous_pow 2).mul continuous_phiFour))).mul
        ((continuous_const.sub continuous_phiFour).pow 2))
      (by positivity : 0 ≤ (1 + 2 / √(2 * Real.pi)) * 4) (by norm_num : (0 : ℝ) < 1 / 2)
      fun g ↦ ?_).congr (Filter.Eventually.of_forall fun g ↦ by
        dsimp only; rw [show -(1 / 2 : ℝ) * g ^ 2 = -g ^ 2 / 2 by ring])
    rw [abs_mul, abs_pow]
    have herf : |phiFour g| ≤ 1 := by
      rw [phiFour_def]; exact (TauCeti.Real.abs_erf_lt_one _).le
    have herf2 : |1 - phiFour g| ^ 2 ≤ 4 := by
      rw [phiFour_def]
      have h := abs_le.mp (TauCeti.Real.abs_erf_lt_one (|g| / √2)).le
      have h1 : |1 - TauCeti.Real.erf (|g| / √2)| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      nlinarith [abs_nonneg (1 - TauCeti.Real.erf (|g| / √2))]
    have hsum' : |phiThree g + g ^ 2 * phiFour g| ≤ (1 + 2 / √(2 * Real.pi)) * (1 + g ^ 2) := by
      calc |phiThree g + g ^ 2 * phiFour g|
          ≤ |phiThree g| + |g ^ 2 * phiFour g| := abs_add_le _ _
        _ ≤ (1 + 2 / √(2 * Real.pi)) * (1 + g ^ 2) := by
            rw [abs_mul, abs_of_nonneg (sq_nonneg g)]
            have hle : g ^ 2 * |phiFour g| ≤ g ^ 2 := by nlinarith [sq_nonneg g]
            have herf1 : |TauCeti.Real.erf (|g| / √2)| ≤ 1 := (TauCeti.Real.abs_erf_lt_one _).le
            have hexp1 : Real.exp (-|g| ^ 2 / 2) ≤ 1 :=
              Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg |g|])
            have habs : |g| ≤ 1 + g ^ 2 := by nlinarith [sq_nonneg (|g| - 1), sq_abs g]
            have hmid : |2 * Real.exp (-|g| ^ 2 / 2) * |g| / √(2 * Real.pi)| ≤
                (2 / √(2 * Real.pi)) * (1 + g ^ 2) := by
              rw [abs_div, abs_mul, abs_mul, abs_two, abs_of_pos (Real.exp_pos _), abs_abs,
                abs_of_pos (Real.sqrt_pos.mpr (by positivity))]
              exact (div_le_div_of_nonneg_right (show 2 * Real.exp (-|g| ^ 2 / 2) * |g| ≤
                2 * (1 + g ^ 2) by nlinarith [abs_nonneg g]) (by positivity)).trans_eq (by ring)
            calc |phiThree g| + g ^ 2 * |phiFour g|
                ≤ (1 + (2 / √(2 * Real.pi)) * (1 + g ^ 2)) + g ^ 2 := by
                  rw [phiThree_def]
                  linarith [abs_sub (TauCeti.Real.erf (|g| / √2))
                    (2 * Real.exp (-|g| ^ 2 / 2) * |g| / √(2 * Real.pi))]
              _ = (1 + 2 / √(2 * Real.pi)) * (1 + g ^ 2) := by ring
    calc |phiThree g + g ^ 2 * phiFour g| * |1 - phiFour g| ^ 2
        ≤ (1 + 2 / √(2 * Real.pi)) * (1 + g ^ 2) * 4 :=
          mul_le_mul hsum' herf2 (sq_nonneg _) (by positivity)
      _ = (1 + 2 / √(2 * Real.pi)) * 4 * (1 + g ^ 2) := by ring
  rw [hint_eq, integral_even_eq_two_mul_Ioi hint heven]
  have hi_phi3 : IntegrableOn (fun g : ℝ ↦
      phiThree g * (1 - TauCeti.Real.erf (g / √2)) ^ 2 * Real.exp (-g ^ 2 / 2)) (Set.Ioi 0) :=
    integrableOn_Ioi_phiThree_mul
      ((continuous_const.sub (TauCeti.Real.continuous_erf.comp (continuous_id.div_const √2))).pow 2)
      (by norm_num : (0 : ℝ) ≤ 4) fun g ↦ by
        rw [abs_pow]
        have h1 := abs_one_sub_erf_div_sqrt_two_le g
        nlinarith [abs_nonneg (1 - TauCeti.Real.erf (g / √2))]
  have hi_g0 := integrableOn_Ioi_g_sq_erf_pow 0
  have hi_g1 := integrableOn_Ioi_g_sq_erf_pow 1
  have hi_g2 := integrableOn_Ioi_g_sq_erf_pow 2
  have hi_g3 := integrableOn_Ioi_g_sq_erf_pow 3
  have hsplit : ∫ g in Set.Ioi (0 : ℝ),
      (phiThree g + g ^ 2 * phiFour g) * (1 - phiFour g) ^ 2 * Real.exp (-g ^ 2 / 2) =
      (∫ g in Set.Ioi (0 : ℝ),
        phiThree g * (1 - TauCeti.Real.erf (g / √2)) ^ 2 * Real.exp (-g ^ 2 / 2)) +
      (∫ g in Set.Ioi (0 : ℝ), g ^ 2 * (TauCeti.Real.erf (g / √2)) ^ 1 * Real.exp (-g ^ 2 / 2)) -
      2 * (∫ g in Set.Ioi (0 : ℝ),
        g ^ 2 * (TauCeti.Real.erf (g / √2)) ^ 2 * Real.exp (-g ^ 2 / 2)) +
      ∫ g in Set.Ioi (0 : ℝ), g ^ 2 * (TauCeti.Real.erf (g / √2)) ^ 3 * Real.exp (-g ^ 2 / 2) := by
    have hfun : Set.EqOn
        (fun g : ℝ ↦
          (phiThree g + g ^ 2 * phiFour g) * (1 - phiFour g) ^ 2 * Real.exp (-g ^ 2 / 2))
        (fun g : ℝ ↦
          ((phiThree g * (1 - TauCeti.Real.erf (g / √2)) ^ 2 * Real.exp (-g ^ 2 / 2) +
            g ^ 2 * (TauCeti.Real.erf (g / √2)) ^ 1 * Real.exp (-g ^ 2 / 2)) -
            2 * (g ^ 2 * (TauCeti.Real.erf (g / √2)) ^ 2 * Real.exp (-g ^ 2 / 2))) +
          g ^ 2 * (TauCeti.Real.erf (g / √2)) ^ 3 * Real.exp (-g ^ 2 / 2)) (Set.Ioi 0) :=
      fun g hg ↦ by dsimp only; rw [phiFour_def, abs_of_pos hg]; ring
    have h1 := integral_add hi_phi3 hi_g1
    have h2 := integral_sub (hi_phi3.add hi_g1) (hi_g2.const_mul 2)
    have h3 := integral_add ((hi_phi3.add hi_g1).sub (hi_g2.const_mul 2)) hi_g3
    simp only [Pi.add_apply, Pi.sub_apply] at h1 h2 h3
    rw [setIntegral_congr_fun measurableSet_Ioi hfun, h3, h2, h1, integral_const_mul]
  have hpart1 : (2 / √(2 * Real.pi)) * ∫ g in Set.Ioi (0 : ℝ),
      phiThree g * (1 - TauCeti.Real.erf (g / √2)) ^ 2 * Real.exp (-g ^ 2 / 2) =
      (1 / 3) * (erfMoment 0 - 3 * erfMoment 1 + 3 * erfMoment 2 - erfMoment 3) := by
    have hRQ : ∀ p : ℝ, HasDerivAt (fun x : ℝ ↦ -(1 - x) ^ 3 / 3) ((1 - p) ^ 2) p := fun p ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) p := by
        simpa using (hasDerivAt_id p).const_sub 1
      exact (((h1.pow 3).neg).div_const 3).congr_deriv (by ring)
    have hI := integral_phiThree_mul_eq (fun p ↦ (1 - p) ^ 2) (fun p ↦ -(1 - p) ^ 3 / 3)
      (by fun_prop) (by fun_prop) hRQ (by norm_num)
      ⟨4, by norm_num, fun p hp ↦ by
        have h1 := abs_le.mp hp
        exact abs_le.mpr ⟨by nlinarith [sq_nonneg (1 - p)], by nlinarith [h1.1, h1.2]⟩⟩
      ⟨4, by norm_num, fun p hp ↦ by
        have h1 := abs_le.mp hp
        have hb : |1 - p| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
        have hb2 : |1 - p| ^ 2 ≤ 4 := by nlinarith [abs_nonneg (1 - p)]
        have hb3 : |1 - p| ^ 3 ≤ 8 := by nlinarith [abs_nonneg (1 - p)]
        rw [abs_div, abs_neg, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
        linarith⟩
    rw [hI]
    have hrew : ∫ g in Set.Ioi (0 : ℝ),
        g ^ 2 * (-(1 - TauCeti.Real.erf (g / √2)) ^ 3 / 3) * Real.exp (-g ^ 2 / 2) =
        -(1 / 3) * ((∫ g in Set.Ioi (0 : ℝ),
            g ^ 2 * (TauCeti.Real.erf (g / √2)) ^ 0 * Real.exp (-g ^ 2 / 2)) -
          3 * (∫ g in Set.Ioi (0 : ℝ),
            g ^ 2 * (TauCeti.Real.erf (g / √2)) ^ 1 * Real.exp (-g ^ 2 / 2)) +
          3 * (∫ g in Set.Ioi (0 : ℝ),
            g ^ 2 * (TauCeti.Real.erf (g / √2)) ^ 2 * Real.exp (-g ^ 2 / 2)) -
          (∫ g in Set.Ioi (0 : ℝ),
            g ^ 2 * (TauCeti.Real.erf (g / √2)) ^ 3 * Real.exp (-g ^ 2 / 2))) := by
      have hfun : Set.EqOn
          (fun g : ℝ ↦
            g ^ 2 * (-(1 - TauCeti.Real.erf (g / √2)) ^ 3 / 3) * Real.exp (-g ^ 2 / 2))
          (fun g : ℝ ↦ -(1 / 3) *
            (((g ^ 2 * (TauCeti.Real.erf (g / √2)) ^ 0 * Real.exp (-g ^ 2 / 2) -
              3 * (g ^ 2 * (TauCeti.Real.erf (g / √2)) ^ 1 * Real.exp (-g ^ 2 / 2))) +
              3 * (g ^ 2 * (TauCeti.Real.erf (g / √2)) ^ 2 * Real.exp (-g ^ 2 / 2))) -
              g ^ 2 * (TauCeti.Real.erf (g / √2)) ^ 3 * Real.exp (-g ^ 2 / 2))) (Set.Ioi 0) :=
        fun g _ ↦ by ring
      have h1 := integral_sub hi_g0 (hi_g1.const_mul 3)
      have h2 := integral_add (hi_g0.sub (hi_g1.const_mul 3)) (hi_g2.const_mul 3)
      have h3 := integral_sub ((hi_g0.sub (hi_g1.const_mul 3)).add (hi_g2.const_mul 3)) hi_g3
      simp only [Pi.add_apply, Pi.sub_apply] at h1 h2 h3
      rw [setIntegral_congr_fun measurableSet_Ioi hfun, integral_const_mul,
        h3, h2, h1, integral_const_mul 3, integral_const_mul 3]
    rw [hrew]; simp only [erfMoment_def]; ring
  rw [hsplit, mul_assoc]
  have h12 : (1 / √(2 * Real.pi)) * (2 * ((∫ g in Set.Ioi (0 : ℝ),
        phiThree g * (1 - TauCeti.Real.erf (g / √2)) ^ 2 * Real.exp (-g ^ 2 / 2)) +
      (∫ g in Set.Ioi (0 : ℝ), g ^ 2 * (TauCeti.Real.erf (g / √2)) ^ 1 * Real.exp (-g ^ 2 / 2)) -
      2 * (∫ g in Set.Ioi (0 : ℝ),
        g ^ 2 * (TauCeti.Real.erf (g / √2)) ^ 2 * Real.exp (-g ^ 2 / 2)) +
      ∫ g in Set.Ioi (0 : ℝ), g ^ 2 * (TauCeti.Real.erf (g / √2)) ^ 3 * Real.exp (-g ^ 2 / 2))) =
      (1 / 3) * (erfMoment 0 - 3 * erfMoment 1 + 3 * erfMoment 2 - erfMoment 3) +
        erfMoment 1 - 2 * erfMoment 2 + erfMoment 3 := by
    have hp1 := hpart1
    simp only [erfMoment_def] at hp1 ⊢
    linear_combination hp1
  rw [h12, erfMoment_zero, erfMoment_two, erfMoment_three]
  have h3 : √3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp; ring

/-- Exact closed-form evaluation
`φ₁(3; 5) = 3 - 40 / (π * √3) + 720 / (π^2 * √3) * arctan (4 - √15)`. -/
theorem phiOneIntegral_three_five :
    phiOneIntegral 3 5 =
      3 - 40 / (Real.pi * √3) + 720 / (Real.pi ^ 2 * √3) * Real.arctan (4 - √15) := by
  rw [phiOneIntegral_def, phiTwo_def, show Nat.choose (5 / 2 + 3) 3 = 10 by decide,
    show ((3 * 10 : ℕ) : ℝ) = 30 by norm_num]
  have hint_eq : ∫ g : ℝ,
      (((3 - 1 : ℕ) : ℝ) * phiThree g * phiFour g ^ (3 - 2) + g ^ 2 * phiFour g ^ (3 - 1)) *
        (1 - phiFour g) ^ (5 / 2) * Real.exp (-g ^ 2 / 2) =
      ∫ g : ℝ, (2 * phiThree g * phiFour g + g ^ 2 * phiFour g ^ 2) *
        (1 - phiFour g) ^ 2 * Real.exp (-g ^ 2 / 2) := by
    congr 1; ext g; simp
  have heven : ∀ g : ℝ,
      (2 * phiThree (-g) * phiFour (-g) + (-g) ^ 2 * phiFour (-g) ^ 2) *
        (1 - phiFour (-g)) ^ 2 * Real.exp (-(-g) ^ 2 / 2) =
      (2 * phiThree g * phiFour g + g ^ 2 * phiFour g ^ 2) *
        (1 - phiFour g) ^ 2 * Real.exp (-g ^ 2 / 2) := fun g ↦ by
    simp [phiThree_def, phiFour_def, abs_neg]
  have hint : Integrable (fun g : ℝ ↦
      (2 * phiThree g * phiFour g + g ^ 2 * phiFour g ^ 2) *
        (1 - phiFour g) ^ 2 * Real.exp (-g ^ 2 / 2)) := by
    refine (integrable_poly_mul_exp_neg_sq
      (p := fun g ↦ (2 * phiThree g * phiFour g + g ^ 2 * phiFour g ^ 2) * (1 - phiFour g) ^ 2)
      ((((continuous_phiThree.const_mul 2).mul continuous_phiFour).add
        ((continuous_pow 2).mul (continuous_phiFour.pow 2))).mul
        ((continuous_const.sub continuous_phiFour).pow 2))
      (by positivity : 0 ≤ (2 * (1 + 2 / √(2 * Real.pi)) + 1) * 4)
      (by norm_num : (0 : ℝ) < 1 / 2) fun g ↦ ?_).congr
      (Filter.Eventually.of_forall fun g ↦ by
        dsimp only; rw [show -(1 / 2 : ℝ) * g ^ 2 = -g ^ 2 / 2 by ring])
    rw [abs_mul, abs_pow]
    have herf : |phiFour g| ≤ 1 := by
      rw [phiFour_def]; exact (TauCeti.Real.abs_erf_lt_one _).le
    have herf2 : |1 - phiFour g| ^ 2 ≤ 4 := by
      rw [phiFour_def]
      have h := abs_le.mp (TauCeti.Real.abs_erf_lt_one (|g| / √2)).le
      have h1 : |1 - TauCeti.Real.erf (|g| / √2)| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      nlinarith [abs_nonneg (1 - TauCeti.Real.erf (|g| / √2))]
    have h1 : |2 * phiThree g * phiFour g| ≤ 2 * (1 + 2 / √(2 * Real.pi)) * (1 + g ^ 2) := by
      rw [abs_mul, abs_mul, abs_two]
      calc 2 * |phiThree g| * |phiFour g|
          ≤ 2 * ((1 + 2 / √(2 * Real.pi)) * (1 + g ^ 2)) * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left (abs_phiThree_le g) zero_le_two) herf
              (abs_nonneg _) (by positivity)
        _ = 2 * (1 + 2 / √(2 * Real.pi)) * (1 + g ^ 2) := by ring
    have h2 : |g ^ 2 * phiFour g ^ 2| ≤ 1 + g ^ 2 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg g), abs_pow]
      have hsq1 : |phiFour g| ^ 2 ≤ 1 := pow_le_one₀ (abs_nonneg _) herf
      calc g ^ 2 * |phiFour g| ^ 2 ≤ g ^ 2 * 1 := mul_le_mul_of_nonneg_left hsq1 (sq_nonneg g)
        _ ≤ 1 + g ^ 2 := by linarith
    have hsum : |2 * phiThree g * phiFour g + g ^ 2 * phiFour g ^ 2| ≤
        (2 * (1 + 2 / √(2 * Real.pi)) + 1) * (1 + g ^ 2) := by
      calc |2 * phiThree g * phiFour g + g ^ 2 * phiFour g ^ 2|
          ≤ |2 * phiThree g * phiFour g| + |g ^ 2 * phiFour g ^ 2| := abs_add_le _ _
        _ ≤ 2 * (1 + 2 / √(2 * Real.pi)) * (1 + g ^ 2) + (1 + g ^ 2) := add_le_add h1 h2
        _ = (2 * (1 + 2 / √(2 * Real.pi)) + 1) * (1 + g ^ 2) := by ring
    calc |2 * phiThree g * phiFour g + g ^ 2 * phiFour g ^ 2| * |1 - phiFour g| ^ 2
        ≤ (2 * (1 + 2 / √(2 * Real.pi)) + 1) * (1 + g ^ 2) * 4 :=
          mul_le_mul hsum herf2 (sq_nonneg _) (by positivity)
      _ = (2 * (1 + 2 / √(2 * Real.pi)) + 1) * 4 * (1 + g ^ 2) := by ring
  rw [hint_eq, integral_even_eq_two_mul_Ioi hint heven]
  have hi_phi3 : IntegrableOn (fun g : ℝ ↦
      phiThree g * (TauCeti.Real.erf (g / √2) * (1 - TauCeti.Real.erf (g / √2)) ^ 2) *
        Real.exp (-g ^ 2 / 2)) (Set.Ioi 0) :=
    integrableOn_Ioi_phiThree_mul
      ((TauCeti.Real.continuous_erf.comp (continuous_id.div_const √2)).mul
        ((continuous_const.sub (TauCeti.Real.continuous_erf.comp
          (continuous_id.div_const √2))).pow 2))
      (by norm_num : (0 : ℝ) ≤ 4) fun g ↦ by
        rw [abs_mul, abs_pow]
        have h1 := abs_erf_div_sqrt_two_le g
        have h2 := abs_one_sub_erf_div_sqrt_two_le g
        have h2sq : |1 - TauCeti.Real.erf (g / √2)| ^ 2 ≤ 4 := by
          nlinarith [abs_nonneg (1 - TauCeti.Real.erf (g / √2))]
        nlinarith [abs_nonneg (TauCeti.Real.erf (g / √2))]
  have hi_g0 := integrableOn_Ioi_g_sq_erf_pow 0
  have hi_g2 := integrableOn_Ioi_g_sq_erf_pow 2
  have hi_g3 := integrableOn_Ioi_g_sq_erf_pow 3
  have hi_g4 := integrableOn_Ioi_g_sq_erf_pow 4
  have hsplit : ∫ g in Set.Ioi (0 : ℝ),
      (2 * phiThree g * phiFour g + g ^ 2 * phiFour g ^ 2) *
        (1 - phiFour g) ^ 2 * Real.exp (-g ^ 2 / 2) =
      2 * (∫ g in Set.Ioi (0 : ℝ),
        phiThree g * (TauCeti.Real.erf (g / √2) * (1 - TauCeti.Real.erf (g / √2)) ^ 2) *
          Real.exp (-g ^ 2 / 2)) +
      (∫ g in Set.Ioi (0 : ℝ), g ^ 2 * (TauCeti.Real.erf (g / √2)) ^ 2 * Real.exp (-g ^ 2 / 2)) -
      2 * (∫ g in Set.Ioi (0 : ℝ),
        g ^ 2 * (TauCeti.Real.erf (g / √2)) ^ 3 * Real.exp (-g ^ 2 / 2)) +
      ∫ g in Set.Ioi (0 : ℝ), g ^ 2 * (TauCeti.Real.erf (g / √2)) ^ 4 * Real.exp (-g ^ 2 / 2) := by
    have hfun : Set.EqOn
        (fun g : ℝ ↦
          (2 * phiThree g * phiFour g + g ^ 2 * phiFour g ^ 2) *
            (1 - phiFour g) ^ 2 * Real.exp (-g ^ 2 / 2))
        (fun g : ℝ ↦
          ((2 * (phiThree g *
              (TauCeti.Real.erf (g / √2) * (1 - TauCeti.Real.erf (g / √2)) ^ 2) *
              Real.exp (-g ^ 2 / 2)) +
            g ^ 2 * (TauCeti.Real.erf (g / √2)) ^ 2 * Real.exp (-g ^ 2 / 2)) -
            2 * (g ^ 2 * (TauCeti.Real.erf (g / √2)) ^ 3 * Real.exp (-g ^ 2 / 2))) +
          g ^ 2 * (TauCeti.Real.erf (g / √2)) ^ 4 * Real.exp (-g ^ 2 / 2)) (Set.Ioi 0) :=
      fun g hg ↦ by dsimp only; rw [phiFour_def, abs_of_pos hg]; ring
    have h1 := integral_add (hi_phi3.const_mul 2) hi_g2
    have h2 := integral_sub ((hi_phi3.const_mul 2).add hi_g2) (hi_g3.const_mul 2)
    have h3 := integral_add (((hi_phi3.const_mul 2).add hi_g2).sub (hi_g3.const_mul 2)) hi_g4
    simp only [Pi.add_apply, Pi.sub_apply] at h1 h2 h3
    rw [setIntegral_congr_fun measurableSet_Ioi hfun, h3, h2, h1,
      integral_const_mul, integral_const_mul]
  let R : ℝ → ℝ := fun p ↦ p ^ 2 / 2 - 2 * p ^ 3 / 3 + p ^ 4 / 4 - 1 / 12
  have hpart1 : (2 / √(2 * Real.pi)) * ∫ g in Set.Ioi (0 : ℝ),
      phiThree g * (TauCeti.Real.erf (g / √2) * (1 - TauCeti.Real.erf (g / √2)) ^ 2) *
        Real.exp (-g ^ 2 / 2) =
      (1 / 12) * erfMoment 0 - (1 / 2) * erfMoment 2 +
        (2 / 3) * erfMoment 3 - (1 / 4) * erfMoment 4 := by
    have hRQ : ∀ p : ℝ, HasDerivAt R (p * (1 - p) ^ 2) p := fun p ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) p p :=
        ((hasDerivAt_pow 2 p).div_const 2).congr_deriv (by ring)
      have h2 : HasDerivAt (fun x : ℝ ↦ 2 * x ^ 3 / 3) (2 * p ^ 2) p :=
        (((hasDerivAt_pow 3 p).const_mul 2).div_const 3).congr_deriv (by ring)
      have h3 : HasDerivAt (fun x : ℝ ↦ x ^ 4 / 4) (p ^ 3) p :=
        ((hasDerivAt_pow 4 p).div_const 4).congr_deriv (by ring)
      exact (((h1.sub h2).add h3).sub_const (1 / 12)).congr_deriv (by ring)
    have hI := integral_phiThree_mul_eq (fun p ↦ p * (1 - p) ^ 2) R
      (by fun_prop) (by fun_prop) hRQ (by norm_num [R])
      ⟨4, by norm_num, fun p hp ↦ by
        have h1 := abs_le.mp hp
        rw [abs_mul, abs_pow]
        have h1p : |1 - p| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
        nlinarith [abs_nonneg p, abs_nonneg (1 - p)]⟩
      ⟨4, by norm_num, fun p hp ↦ by
        have h1 := abs_le.mp hp
        have hp2 : p ^ 2 ≤ 1 := by nlinarith
        have hp3 := abs_le.mp (show |p ^ 3| ≤ 1 by
          rw [abs_pow]; exact pow_le_one₀ (abs_nonneg p) hp)
        have hp4 : p ^ 4 ≤ 1 := by nlinarith [sq_nonneg p]
        dsimp only [R]
        exact abs_le.mpr ⟨by linarith [sq_nonneg p, sq_nonneg (p ^ 2)],
          by linarith [sq_nonneg p, sq_nonneg (p ^ 2)]⟩⟩
    rw [hI]
    have hrew : ∫ g in Set.Ioi (0 : ℝ),
        g ^ 2 * R (TauCeti.Real.erf (g / √2)) * Real.exp (-g ^ 2 / 2) =
        (1 / 2) * (∫ g in Set.Ioi (0 : ℝ),
            g ^ 2 * (TauCeti.Real.erf (g / √2)) ^ 2 * Real.exp (-g ^ 2 / 2)) -
          (2 / 3) * (∫ g in Set.Ioi (0 : ℝ),
            g ^ 2 * (TauCeti.Real.erf (g / √2)) ^ 3 * Real.exp (-g ^ 2 / 2)) +
          (1 / 4) * (∫ g in Set.Ioi (0 : ℝ),
            g ^ 2 * (TauCeti.Real.erf (g / √2)) ^ 4 * Real.exp (-g ^ 2 / 2)) -
          (1 / 12) * (∫ g in Set.Ioi (0 : ℝ),
            g ^ 2 * (TauCeti.Real.erf (g / √2)) ^ 0 * Real.exp (-g ^ 2 / 2)) := by
      have hfun : Set.EqOn
          (fun g : ℝ ↦ g ^ 2 * R (TauCeti.Real.erf (g / √2)) * Real.exp (-g ^ 2 / 2))
          (fun g : ℝ ↦
            ((1 / 2 * (g ^ 2 * (TauCeti.Real.erf (g / √2)) ^ 2 * Real.exp (-g ^ 2 / 2)) -
              2 / 3 * (g ^ 2 * (TauCeti.Real.erf (g / √2)) ^ 3 * Real.exp (-g ^ 2 / 2))) +
              1 / 4 * (g ^ 2 * (TauCeti.Real.erf (g / √2)) ^ 4 * Real.exp (-g ^ 2 / 2))) -
              1 / 12 * (g ^ 2 * (TauCeti.Real.erf (g / √2)) ^ 0 * Real.exp (-g ^ 2 / 2)))
          (Set.Ioi 0) :=
        fun g _ ↦ by simp only [R]; ring
      have h1 := integral_sub (hi_g2.const_mul (1 / 2)) (hi_g3.const_mul (2 / 3))
      have h2 := integral_add ((hi_g2.const_mul (1 / 2)).sub (hi_g3.const_mul (2 / 3)))
        (hi_g4.const_mul (1 / 4))
      have h3 := integral_sub (((hi_g2.const_mul (1 / 2)).sub (hi_g3.const_mul (2 / 3))).add
        (hi_g4.const_mul (1 / 4))) (hi_g0.const_mul (1 / 12))
      simp only [Pi.add_apply, Pi.sub_apply] at h1 h2 h3
      rw [setIntegral_congr_fun measurableSet_Ioi hfun, h3, h2, h1,
        integral_const_mul (1 / 2), integral_const_mul (2 / 3),
        integral_const_mul (1 / 4), integral_const_mul (1 / 12)]
    rw [hrew]; simp only [erfMoment_def]; ring
  rw [hsplit, mul_assoc]
  have h12 : (1 / √(2 * Real.pi)) * (2 * (2 * (∫ g in Set.Ioi (0 : ℝ),
        phiThree g * (TauCeti.Real.erf (g / √2) * (1 - TauCeti.Real.erf (g / √2)) ^ 2) *
          Real.exp (-g ^ 2 / 2)) +
      (∫ g in Set.Ioi (0 : ℝ), g ^ 2 * (TauCeti.Real.erf (g / √2)) ^ 2 * Real.exp (-g ^ 2 / 2)) -
      2 * (∫ g in Set.Ioi (0 : ℝ),
        g ^ 2 * (TauCeti.Real.erf (g / √2)) ^ 3 * Real.exp (-g ^ 2 / 2)) +
      ∫ g in Set.Ioi (0 : ℝ), g ^ 2 * (TauCeti.Real.erf (g / √2)) ^ 4 * Real.exp (-g ^ 2 / 2))) =
      2 * ((1 / 12) * erfMoment 0 - (1 / 2) * erfMoment 2 +
          (2 / 3) * erfMoment 3 - (1 / 4) * erfMoment 4) +
        erfMoment 2 - 2 * erfMoment 3 + erfMoment 4 := by
    have hp1 := hpart1
    simp only [erfMoment_def] at hp1 ⊢
    linear_combination 2 * hp1
  rw [h12, erfMoment_zero, erfMoment_three, erfMoment_four]
  have h3 : √3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp; ring

/-- Exact closed-form expression for `rdtCapacityUpperBound 5` in terms of `π`, `√3`, and
`arctan (4 - √15)`. -/
theorem rdtCapacityUpperBound_five_eq :
    rdtCapacityUpperBound 5 = 32 / (23 - 60 / Real.pi - 20 / (Real.pi * √3) +
      720 / (Real.pi ^ 2 * √3) * Real.arctan (4 - √15)) := by
  rw [rdtCapacityUpperBound_def,
    show Finset.Icc 1 ((5 + 1) / 2) = {1, 2, 3} by decide,
    Finset.sum_insert (by decide), Finset.sum_pair (by decide),
    phiOneIntegral_one_five, phiOneIntegral_two_five, phiOneIntegral_three_five]
  rw [show Nat.choose 5 ((5 + 1) / 2 - 1) = 10 by decide,
    show Nat.choose 5 ((5 + 1) / 2 - 2) = 5 by decide,
    show Nat.choose 5 ((5 + 1) / 2 - 3) = 1 by decide]
  rw [one_div, show 32 / (23 - 60 / Real.pi - 20 / (Real.pi * √3) +
      720 / (Real.pi ^ 2 * √3) * Real.arctan (4 - √15)) =
    ((23 - 60 / Real.pi - 20 / (Real.pi * √3) +
      720 / (Real.pi ^ 2 * √3) * Real.arctan (4 - √15)) / 32)⁻¹ by rw [inv_div]]
  congr 1
  have h3 : √3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp; ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring

/-- Tight Table 1 numerical bracket `5.7685 < ĉ(5; sign) < 5.7695` (matching `≈ 5.769`). -/
theorem rdtCapacityUpperBound_five_bounds :
    5.7685 < rdtCapacityUpperBound 5 ∧ rdtCapacityUpperBound 5 < 5.7695 := by
  rw [rdtCapacityUpperBound_five_eq]
  have hpi_lo : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpi_hi : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  have ⟨hs3_lo, hs3_hi⟩ := sqrt_three_bounds
  have ⟨hs15_lo, hs15_hi⟩ := sqrt_fifteen_bounds
  have hu_lo : (0.12701 : ℝ) < 4 - √15 := by linarith
  have hu_hi : 4 - √15 < (0.12702 : ℝ) := by linarith
  have hu0 : 0 ≤ 4 - √15 := by linarith
  obtain ⟨hat_lo, hat_hi⟩ := arctan_taylor_bounds hu0
  have h_poly_lo : (0.12701 : ℝ) - (0.12701 : ℝ) ^ 3 / 3 < (4 - √15) - (4 - √15) ^ 3 / 3 := by
    have hdiff : ((4 - √15) - (4 - √15) ^ 3 / 3) - ((0.12701 : ℝ) - (0.12701 : ℝ) ^ 3 / 3) =
        ((4 - √15) - 0.12701) *
          (1 - ((4 - √15) ^ 2 + (4 - √15) * 0.12701 + 0.12701 ^ 2) / 3) := by ring
    have hpos1 : 0 < (4 - √15) - (0.12701 : ℝ) := by linarith
    have hpos2 : 0 < 1 - ((4 - √15) ^ 2 + (4 - √15) * 0.12701 + 0.12701 ^ 2) / 3 := by nlinarith
    linarith [mul_pos hpos1 hpos2]
  have h_poly_hi : (4 - √15) - (4 - √15) ^ 3 / 3 + (4 - √15) ^ 5 / 5 <
      (0.12702 : ℝ) - (0.12702 : ℝ) ^ 3 / 3 + (0.12702 : ℝ) ^ 5 / 5 := by
    have h1 : (4 - √15) - (4 - √15) ^ 3 / 3 < (0.12702 : ℝ) - (0.12702 : ℝ) ^ 3 / 3 := by
      have hdiff : ((0.12702 : ℝ) - (0.12702 : ℝ) ^ 3 / 3) - ((4 - √15) - (4 - √15) ^ 3 / 3) =
          (0.12702 - (4 - √15)) *
            (1 - (0.12702 ^ 2 + 0.12702 * (4 - √15) + (4 - √15) ^ 2) / 3) := by ring
      have hpos1 : 0 < (0.12702 : ℝ) - (4 - √15) := by linarith
      have hpos2 : 0 < 1 - (0.12702 ^ 2 + 0.12702 * (4 - √15) + (4 - √15) ^ 2) / 3 := by nlinarith
      linarith [mul_pos hpos1 hpos2]
    have h2 : (4 - √15) ^ 5 / 5 < (0.12702 : ℝ) ^ 5 / 5 := by gcongr
    linarith
  have hat_num_lo : (0.126327 : ℝ) < Real.arctan (4 - √15) := by
    have : (0.126327 : ℝ) < (0.12701 : ℝ) - (0.12701 : ℝ) ^ 3 / 3 := by norm_num
    linarith
  have hat_num_hi : Real.arctan (4 - √15) < (0.126344 : ℝ) := by
    have : (0.12702 : ℝ) - (0.12702 : ℝ) ^ 3 / 3 + (0.12702 : ℝ) ^ 5 / 5 < (0.126344 : ℝ) := by
      norm_num
    linarith
  have hpi_s3_lo : (5.44139 : ℝ) < Real.pi * √3 := by nlinarith
  have hpi_s3_hi : Real.pi * √3 < (5.44143 : ℝ) := by nlinarith
  have hpi2_s3_lo : (17.0946 : ℝ) < Real.pi ^ 2 * √3 := by nlinarith
  have hpi2_s3_hi : Real.pi ^ 2 * √3 < (17.09476 : ℝ) := by nlinarith
  have hinv_pi_lo : (60 / 3.141593 : ℝ) < 60 / Real.pi :=
    div_lt_div_of_pos_left (by norm_num) Real.pi_pos hpi_hi
  have hinv_pi_hi : 60 / Real.pi < (60 / 3.141592 : ℝ) :=
    div_lt_div_of_pos_left (by norm_num) (by norm_num) hpi_lo
  have hinv_pis3_lo : (20 / 5.44143 : ℝ) < 20 / (Real.pi * √3) :=
    div_lt_div_of_pos_left (by norm_num) (by positivity) hpi_s3_hi
  have hinv_pis3_hi : 20 / (Real.pi * √3) < (20 / 5.44139 : ℝ) :=
    div_lt_div_of_pos_left (by norm_num) (by norm_num) hpi_s3_lo
  have hinv_pi2s3_lo : (720 / 17.09476 : ℝ) < 720 / (Real.pi ^ 2 * √3) :=
    div_lt_div_of_pos_left (by norm_num) (by positivity) hpi2_s3_hi
  have hinv_pi2s3_hi : 720 / (Real.pi ^ 2 * √3) < (720 / 17.0946 : ℝ) :=
    div_lt_div_of_pos_left (by norm_num) (by norm_num) hpi2_s3_lo
  have hprod_lo : (720 / 17.09476 : ℝ) * 0.126327 <
      720 / (Real.pi ^ 2 * √3) * Real.arctan (4 - √15) :=
    mul_lt_mul' hinv_pi2s3_lo.le hat_num_lo (by norm_num) (by positivity)
  have hprod_hi : 720 / (Real.pi ^ 2 * √3) * Real.arctan (4 - √15) <
      (720 / 17.0946 : ℝ) * 0.126344 :=
    mul_lt_mul hinv_pi2s3_hi hat_num_hi.le (by linarith) (by positivity)
  let D : ℝ := 23 - 60 / Real.pi - 20 / (Real.pi * √3) +
    720 / (Real.pi ^ 2 * √3) * Real.arctan (4 - √15)
  have hD_lo : (5.5465 : ℝ) < D := by
    have hnum : (5.5465 : ℝ) <
        23 - 60 / 3.141592 - 20 / 5.44139 + (720 / 17.09476) * 0.126327 := by
      norm_num
    dsimp only [D]; linarith
  have hD_hi : D < (5.54735 : ℝ) := by
    have hnum :
        23 - 60 / 3.141593 - 20 / 5.44143 + (720 / 17.0946) * 0.126344 < (5.54735 : ℝ) := by
      norm_num
    dsimp only [D]; linarith
  have hD_pos : 0 < D := by linarith
  change 5.7685 < 32 / D ∧ 32 / D < 5.7695
  constructor
  · rw [lt_div_iff₀ hD_pos]; norm_num at *; linarith
  · rw [div_lt_iff₀ hD_pos]; norm_num at *; linarith

/-- Table 1 improvement for `d = 5`: `ĉ(5; sign) < 6.425` (Mitchell–Durban bound). -/
theorem rdtCapacityUpperBound_five_lt_mitchellDurban : rdtCapacityUpperBound 5 < 6.425 :=
  rdtCapacityUpperBound_five_bounds.2.trans (by norm_num)

end Papers.arxiv_2312_08244
