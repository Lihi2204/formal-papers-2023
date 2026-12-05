module

public import Papers.arxiv_2303_17134.LinearFormsTheorem
public import Papers.arxiv_2303_17134.MainTheorem

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Simultaneous Diophantine Approximation (Section 5 and Corollary 2.8)

This module formalizes Section 5 and Corollary 2.8 of Dmitry
Kleinbock and Baowei Wang, *Measure theoretic laws for limsup sets defined by rectangles*
(`arXiv:2303.17134`).

## Main declarations

- Section 5 WLOG reductions (`\eqref{f6}`, `\eqref{f8}`):
  `Papers.arxiv_2303_17134.volume_simApproxLimsupSet_eq_one_of_frequently_ge_one`,
  `Papers.arxiv_2303_17134.simApproxModFun`,
  `Papers.arxiv_2303_17134.simApproxModFun_def`,
  `Papers.arxiv_2303_17134.volume_simApproxLimsupSet_modFun_eq`.
- Simultaneous rational resonant system and Lemma 5.1 / Lemma 5.2 (repaired via
  water-filling):
  `Papers.arxiv_2303_17134.SimApproxResonantIdx`,
  `Papers.arxiv_2303_17134.simApproxResonantSet`,
  `Papers.arxiv_2303_17134.simApproxWeight`,
  `Papers.arxiv_2303_17134.simApproxPsi`,
  `Papers.arxiv_2303_17134.simApproxRho`,
  `Papers.arxiv_2303_17134.simApproxUncappedRho`,
  `Papers.arxiv_2303_17134.isRectUbiquitous_simApprox`,
  `Papers.arxiv_2303_17134.simApproxPsi_and_rho_properties`,
  `Papers.arxiv_2303_17134.simApproxUncappedRho_properties`.
- Corollary 2.8:
  `Papers.arxiv_2303_17134.volume_simApproxLimsupSet_eq_zero`,
  `Papers.arxiv_2303_17134.volume_simApproxLimsupSet_eq_one`,
  `Papers.arxiv_2303_17134.volume_simApproxLimsupSet_zero_or_one`.
- Sharpness counterexample for the uncapped ubiquity function (`\eqref{f7}` / `\eqref{f10}`):
  `Papers.arxiv_2303_17134.exists_counterexample_uncapped_simApprox_ubiquity`.

## Source correspondence

- `main.tex` (`arXiv:2303.17134`):
  - Section 2.2, Corollary 2.8 (, lines 469–481) and Section 5 (,
    lines 884–1004): WLOG reductions `\eqref{f6}` and `\eqref{f8}`, Lemma 5.1 (,
    lines 950–980), Lemma 5.2 (lines 982–994), and Corollary 2.8.

## Formalization Notes

In Section 5 (`\eqref{f7}`, Lemma 5.1 , lines 943–955) and Section 6 (`\eqref{f10}`,
line 1227, Lemma 6.2 ), the uncapped auxiliary radius
`ρ̃_i(q) = φ_i(q) (q ∏_j φ_j(q))^{-1/d}` can exceed `1` when `d ≥ 2` and the target functions `φ_i`
decay at different rates. In that regime `q ↦ q^{-1} ρ̃_i(q)` fails rectangular ubiquity: as
verified in `exists_counterexample_uncapped_simApprox_ubiquity`, taking `d = 2`,
`φ_0(q) = q^{-1/8}`, and `φ_1(q) = q^{-5/4}` satisfies all hypotheses of Section 5 (`\eqref{f6}`
and `\eqref{f8}`), yet for every `M > 1` the stage-`n` union of uncapped `ρ(M^n)`-neighborhoods
has Lebesgue measure tending to `0` as `n → ∞`, refuting `IsRectUbiquitous` for the uncapped
formula. Replacing `ρ̃_i` by the capped water-filling radius `waterFillVec` (`simApproxRho`,
`linearFormsRho`) restores rectangular ubiquity (`isRectUbiquitous_simApprox`,
`isRectUbiquitous_linearForms`) and establishes Corollary 2.8 and Theorem 2.7 verbatim.
-/

@[expose] public section

namespace Papers.arxiv_2303_17134

open Filter MeasureTheory Metric Real Set TopologicalSpace
open scoped ENNReal NNReal Topology

/-! ### Section 5 WLOG Reductions (`\eqref{f6}` and `\eqref{f8}`) -/

section SimApproxWLOG

private lemma volume_Icc_fin (d : ℕ) :
    volume (Set.Icc (0 : Fin d → ℝ) 1) = 1 := by
  have hIcc : Set.Icc (0 : Fin d → ℝ) 1 =
      Set.univ.pi fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1 := by
    ext x; simp [Set.mem_Icc, Pi.le_def]
  rw [hIcc, volume_pi_pi]
  simp [Real.volume_Icc]

/-- **Section 5 reduction (`\eqref{f6}`)**: if `1 ≤ q * ∏_i φ_i(q)` for infinitely many `q`,
then Minkowski's theorem forces `W(φ) = [0, 1]^d` and hence `volume (simApproxLimsupSet φ) = 1`. -/
theorem volume_simApproxLimsupSet_eq_one_of_frequently_ge_one {d : ℕ} (hd : 1 ≤ d)
    {φ : Fin d → ℕ → ℝ} (hφ_pos : ∀ i q, 0 < φ i q) (hφ_anti : ∀ i, Antitone (φ i))
    (hφ_zero : ∀ i, Tendsto (φ i) atTop (𝓝 0))
    (hfreq : ∃ᶠ q : ℕ in atTop, 1 ≤ (q : ℝ) * ∏ i : Fin d, φ i q) :
    volume (simApproxLimsupSet φ) = 1 := by
  rw [volume_simApproxLimsupSet_eq_linearFormsLimsupSet hd φ hφ_pos hφ_anti]
  have hfreq' : ∃ᶠ u : ℕ in atTop,
      1 ≤ (∏ i : Fin d, φ i u) * (∏ _k : Fin 1, (u : ℝ)) := by
    refine hfreq.mono fun u hu ↦ ?_
    simpa only [Fin.prod_univ_one, mul_comm] using hu
  have hφ_le1 : ∀ᶠ u in atTop, ∀ i : Fin d, φ i u ≤ 1 :=
    Filter.eventually_all.mpr fun i ↦ (hφ_zero i).eventually (ge_mem_nhds zero_lt_one)
  have hgood : ∃ᶠ u in atTop,
      1 ≤ u ∧ (∀ i : Fin d, φ i u ≤ 1) ∧ 1 ≤ (∏ i, φ i u) * (∏ _k : Fin 1, (u : ℝ)) :=
    (hfreq'.and_eventually ((eventually_ge_atTop 1).and hφ_le1)).mono fun _ h ↦
      ⟨h.2.1, h.2.2, h.1⟩
  have heq : linearFormsLimsupSet φ (fun _ : Fin 1 ↦ id) =
      Set.Icc (0 : Fin d → Fin 1 → ℝ) 1 := by
    refine Set.Subset.antisymm (fun _ hA ↦ hA.1) fun A hA ↦
      ⟨hA, nat_set_infinite_iff.mpr fun N ↦ ?_⟩
    obtain ⟨u, huN, hu1, hφ1, hprod⟩ := Filter.frequently_atTop.mp hgood N
    obtain ⟨q, p, hq0, hlin, hq_le⟩ := exists_ne_zero_int_linear_forms_lt
      (Nat.pos_of_ne_zero (by omega)) Nat.one_pos A
      (fun i ↦ φ i u) (fun _ ↦ (u : ℝ)) (fun i ↦ hφ_pos i u) hφ1
      (fun _ ↦ by exact_mod_cast hu1) hprod
    refine ⟨u, huN, hu1, q, hq0, fun i ↦ distToInt_lt_iff.mpr ⟨p i, hlin i⟩, fun k ↦ ?_⟩
    have hk := hq_le k
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast] at hk
    simpa only [id_eq] using Nat.cast_le.mp hk
  rw [heq]
  have hIcc : Set.Icc (0 : Fin d → Fin 1 → ℝ) 1 =
      Set.univ.pi fun _ : Fin d ↦ Set.Icc (0 : Fin 1 → ℝ) 1 := by
    ext A; simp [Set.mem_Icc, Pi.le_def]
  rw [hIcc, volume_pi_pi]
  simp [Real.volume_Icc_pi]

/-- Section 5 lower-truncated target function `\overline{φ}_i(q) = max(φ_i(q), q^{-1 - 1/(2d)})`
(with `q` clamped at `max 1 q` for `q = 0`) from `\eqref{f8}`. -/
noncomputable def simApproxModFun {d : ℕ} (φ : Fin d → ℕ → ℝ) (i : Fin d) (q : ℕ) : ℝ :=
  max (φ i q) (((max 1 q : ℕ) : ℝ) ^ (-(1 : ℝ) - 1 / (2 * (d : ℝ))))

/-- Definitional unfolding of `simApproxModFun`. -/
theorem simApproxModFun_def {d : ℕ} (φ : Fin d → ℕ → ℝ) (i : Fin d) (q : ℕ) :
    simApproxModFun φ i q =
      max (φ i q) (((max 1 q : ℕ) : ℝ) ^ (-(1 : ℝ) - 1 / (2 * (d : ℝ)))) := rfl

private lemma volume_unitInterval_distToInt_mul_lt {q : ℕ} (hq : 1 ≤ q) {δ : ℝ} (hδ : 0 ≤ δ) :
    volume {x ∈ Set.Icc (0 : ℝ) 1 | distToInt ((q : ℝ) * x) < δ} ≤ ENNReal.ofReal (2 * δ) := by
  let e : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
  have he : MeasurePreserving e volume volume := measurePreserving_funUnique volume (Fin 1)
  have hmeas : MeasurableSet {x ∈ Set.Icc (0 : ℝ) 1 | distToInt ((q : ℝ) * x) < δ} :=
    measurableSet_Icc.inter
      ((isOpen_Iio.preimage (continuous_distToInt.comp (by fun_prop))).measurableSet)
  rw [← he.measure_preimage hmeas.nullMeasurableSet]
  have hpre : e ⁻¹' {x ∈ Set.Icc (0 : ℝ) 1 | distToInt ((q : ℝ) * x) < δ} =
      {a ∈ Set.Icc (0 : Fin 1 → ℝ) 1 | distToInt (∑ k : Fin 1, a k * ((q : ℤ) : ℝ)) < δ} := by
    ext a
    simp only [Set.mem_preimage, Set.mem_Icc, Pi.le_def, Pi.zero_apply,
      Pi.one_apply, Fin.forall_fin_one, Fin.sum_univ_one, Int.cast_natCast, e,
      MeasurableEquiv.funUnique_apply, Fin.default_eq_zero, Set.mem_ofPred_eq, mul_comm (a 0)]
  rw [hpre]
  have hq_ne : (fun _ : Fin 1 ↦ (q : ℤ)) ≠ 0 := fun h0 ↦ by
    have : (q : ℤ) = 0 := congrFun h0 0
    omega
  exact volume_unitCube_inter_distToInt_dot_le (h := 1) Nat.one_pos hq_ne hδ

/-- **Section 5 reduction (`\eqref{f8}`)**: replacing `φ` by `simApproxModFun φ` preserves
positivity, antitonicity, convergence to `0`, enforces `φ̄_i(q) ≥ q^{-1 - 1/(2d)}` and
`q^{d+1} ∏_i φ̄_i(q) → ∞`, and leaves the Lebesgue measure of `W(φ)` unchanged. -/
theorem volume_simApproxLimsupSet_modFun_eq {d : ℕ} (hd : 1 ≤ d) {φ : Fin d → ℕ → ℝ}
    (hφ_pos : ∀ i q, 0 < φ i q) (hφ_anti : ∀ i, Antitone (φ i))
    (hφ_zero : ∀ i, Tendsto (φ i) atTop (𝓝 0)) :
    (∀ i q, 0 < simApproxModFun φ i q) ∧
    (∀ i, Antitone (simApproxModFun φ i)) ∧
    (∀ i, Tendsto (simApproxModFun φ i) atTop (𝓝 0)) ∧
    (∀ (i : Fin d) (q : ℕ), 1 ≤ q →
      (q : ℝ) ^ (-(1 : ℝ) - 1 / (2 * (d : ℝ))) ≤ simApproxModFun φ i q) ∧
    Tendsto (fun q : ℕ ↦ (q : ℝ) ^ (d + 1) * ∏ i : Fin d, simApproxModFun φ i q) atTop atTop ∧
    volume (simApproxLimsupSet (simApproxModFun φ)) = volume (simApproxLimsupSet φ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  let α : ℝ := 1 + 1 / (2 * (d : ℝ))
  have hα_gt1 : 1 < α := by
    dsimp only [α]; linarith [show (0 : ℝ) < 1 / (2 * (d : ℝ)) by positivity]
  have hnegα : -(1 : ℝ) - 1 / (2 * (d : ℝ)) = -α := by dsimp only [α]; ring
  have hmod_pos : ∀ i q, 0 < simApproxModFun φ i q := fun i q ↦
    lt_of_lt_of_le (hφ_pos i q) (le_max_left _ _)
  have hmod_anti : ∀ i, Antitone (simApproxModFun φ i) := fun i q₁ q₂ hle ↦ by
    rw [simApproxModFun_def, simApproxModFun_def, hnegα]
    refine max_le_max (hφ_anti i hle) (Real.rpow_le_rpow_of_nonpos ?_ ?_ (by linarith))
    · exact_mod_cast (le_max_left 1 q₁ : 1 ≤ max 1 q₁)
    · exact_mod_cast max_le_max_left 1 hle
  have hmod_zero : ∀ i, Tendsto (simApproxModFun φ i) atTop (𝓝 0) := fun i ↦ by
    have hpow0 : Tendsto (fun q : ℕ ↦ ((max 1 q : ℕ) : ℝ) ^ (-α)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (zero_lt_one.trans hα_gt1)).comp
        (tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (le_max_right 1) tendsto_id))
    refine squeeze_zero (fun q ↦ (hmod_pos i q).le) (fun q ↦ ?_)
      (by simpa only [add_zero] using (hφ_zero i).add hpow0)
    rw [simApproxModFun_def, hnegα]
    exact max_le (le_add_of_nonneg_right (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      (le_add_of_nonneg_left (hφ_pos i q).le)
  have hmod_lb : ∀ (i : Fin d) (q : ℕ), 1 ≤ q →
      (q : ℝ) ^ (-(1 : ℝ) - 1 / (2 * (d : ℝ))) ≤ simApproxModFun φ i q := fun i q hq ↦ by
    rw [simApproxModFun_def, max_eq_right hq]
    exact le_max_right _ _
  have hprod_top : Tendsto
      (fun q : ℕ ↦ (q : ℝ) ^ (d + 1) * ∏ i : Fin d, simApproxModFun φ i q) atTop atTop := by
    have hsqrt_top : Tendsto (fun q : ℕ ↦ (q : ℝ) ^ ((1 : ℝ) / 2)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
    refine tendsto_atTop_mono' atTop ?_ hsqrt_top
    filter_upwards [eventually_ge_atTop 1] with q hq
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    have hprod_lb : (q : ℝ) ^ (-(d : ℝ) - 1 / 2) ≤ ∏ i : Fin d, simApproxModFun φ i q := by
      calc (q : ℝ) ^ (-(d : ℝ) - 1 / 2)
          = ∏ _i : Fin d, (q : ℝ) ^ (-(1 : ℝ) - 1 / (2 * (d : ℝ))) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
              ← Real.rpow_natCast _ d, ← Real.rpow_mul hq_pos.le]
            congr 1
            field_simp [hd_pos.ne']
        _ ≤ ∏ i : Fin d, simApproxModFun φ i q :=
            Finset.prod_le_prod₀ (fun _ _ ↦ Real.rpow_nonneg hq_pos.le _)
              fun i _ ↦ hmod_lb i q hq
    calc (q : ℝ) ^ ((1 : ℝ) / 2)
        = (q : ℝ) ^ (d + 1) * (q : ℝ) ^ (-(d : ℝ) - 1 / 2) := by
          rw [← Real.rpow_natCast (q : ℝ) (d + 1), ← Real.rpow_add hq_pos]
          congr 1; push_cast; ring
      _ ≤ (q : ℝ) ^ (d + 1) * ∏ i : Fin d, simApproxModFun φ i q :=
          mul_le_mul_of_nonneg_left hprod_lb (by positivity)
  have hsub : simApproxLimsupSet φ ⊆ simApproxLimsupSet (simApproxModFun φ) := by
    rintro x ⟨hx_icc, hinf⟩
    refine ⟨hx_icc, hinf.mono ?_⟩
    rintro q ⟨hq1, hdist⟩
    exact ⟨hq1, fun i ↦ (hdist i).trans_le (le_max_left _ _)⟩
  have hdiff_null : volume (simApproxLimsupSet (simApproxModFun φ) \ simApproxLimsupSet φ) = 0 := by
    let Bad (i : Fin d) (q : ℕ) : Set (Fin d → ℝ) :=
      {x ∈ Set.Icc 0 1 | distToInt (((q + 1 : ℕ) : ℝ) * x i) < ((q + 1 : ℕ) : ℝ) ^ (-α)}
    have hdiff_sub : simApproxLimsupSet (simApproxModFun φ) \ simApproxLimsupSet φ ⊆
        ⋃ i : Fin d, Filter.limsup (Bad i) atTop := by
      rintro x ⟨⟨hx_icc, hinf_mod⟩, hnot_orig⟩
      have hfin_orig : {q : ℕ | 1 ≤ q ∧ ∀ i, distToInt ((q : ℝ) * x i) < φ i q}.Finite :=
        Set.not_infinite.mp fun hinf ↦ hnot_orig ⟨hx_icc, hinf⟩
      have hsub_union : {q : ℕ | 1 ≤ q ∧ ∀ i, distToInt ((q : ℝ) * x i) < simApproxModFun φ i q} \
          {q : ℕ | 1 ≤ q ∧ ∀ i, distToInt ((q : ℝ) * x i) < φ i q} ⊆
          ⋃ i : Fin d, {q : ℕ | 1 ≤ q ∧ distToInt ((q : ℝ) * x i) < (q : ℝ) ^ (-α)} := by
        rintro q ⟨⟨hq1, hmod_q⟩, hnot_q⟩
        have hex : ∃ i : Fin d, ¬ distToInt ((q : ℝ) * x i) < φ i q := by
          by_contra hall; push Not at hall; exact hnot_q ⟨hq1, hall⟩
        obtain ⟨i, hi_not⟩ := hex
        have hi_lt : distToInt ((q : ℝ) * x i) < simApproxModFun φ i q := hmod_q i
        rw [simApproxModFun_def, max_eq_right hq1, hnegα] at hi_lt
        refine Set.mem_iUnion.mpr ⟨i, hq1, ?_⟩
        rcases max_cases (φ i q) ((q : ℝ) ^ (-α)) with ⟨heq, _⟩ | ⟨heq, _⟩
        · exact (hi_not (heq ▸ hi_lt)).elim
        · exact heq ▸ hi_lt
      have hinf_diff : ({q : ℕ | 1 ≤ q ∧ ∀ i, distToInt ((q : ℝ) * x i) < simApproxModFun φ i q} \
          {q : ℕ | 1 ≤ q ∧ ∀ i, distToInt ((q : ℝ) * x i) < φ i q}).Infinite :=
        hinf_mod.sdiff hfin_orig
      have hinf_uni : (⋃ i : Fin d,
          {q : ℕ | 1 ≤ q ∧ distToInt ((q : ℝ) * x i) < (q : ℝ) ^ (-α)}).Infinite :=
        hinf_diff.mono hsub_union
      obtain ⟨i, hi_inf⟩ : ∃ i : Fin d,
          {q : ℕ | 1 ≤ q ∧ distToInt ((q : ℝ) * x i) < (q : ℝ) ^ (-α)}.Infinite := by
        by_contra hall; push Not at hall
        exact hinf_uni (Set.finite_iUnion hall)
      refine Set.mem_iUnion.mpr ⟨i, ?_⟩
      rw [Filter.mem_limsup_iff_frequently_mem, Nat.frequently_atTop_iff_infinite]
      have himg : {q : ℕ | 1 ≤ q ∧ distToInt ((q : ℝ) * x i) < (q : ℝ) ^ (-α)} ⊆
          Nat.succ '' {n : ℕ | x ∈ Bad i n} := by
        rintro q ⟨hq1, hlt⟩
        obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
        exact ⟨n, ⟨hx_icc, hlt⟩, rfl⟩
      by_contra hfin
      exact hi_inf ((Set.Finite.image Nat.succ (Set.not_infinite.mp hfin)).subset himg)
    refine measure_mono_null hdiff_sub (measure_iUnion_null fun i ↦ ?_)
    refine measure_limsup_atTop_eq_zero ?_
    have hvol_bad : ∀ q : ℕ, volume (Bad i q) ≤
        ENNReal.ofReal (2 * ((q + 1 : ℕ) : ℝ) ^ (-α)) := fun q ↦ by
      have hbad_eq : Bad i q = Set.univ.pi fun j : Fin d ↦
          if j = i then {t ∈ Set.Icc (0 : ℝ) 1 |
            distToInt (((q + 1 : ℕ) : ℝ) * t) < ((q + 1 : ℕ) : ℝ) ^ (-α)}
          else Set.Icc (0 : ℝ) 1 := by
        ext x
        simp only [Bad, Set.mem_Icc, Pi.le_def, Pi.zero_apply, Pi.one_apply, Set.mem_univ_pi,
          Set.mem_ofPred_eq]
        constructor
        · rintro ⟨⟨h0, h1⟩, hlt⟩ j
          split_ifs with hji
          · subst hji; exact ⟨⟨h0 j, h1 j⟩, hlt⟩
          · exact ⟨h0 j, h1 j⟩
        · intro hall
          have hi := hall i; simp only [↓reduceIte] at hi
          refine ⟨⟨fun j ↦ ?_, fun j ↦ ?_⟩, hi.2⟩
          · have hj := hall j
            by_cases hji : j = i
            · subst hji; simp only [↓reduceIte] at hj; exact hj.1.1
            · simp only [hji, ↓reduceIte] at hj; exact hj.1
          · have hj := hall j
            by_cases hji : j = i
            · subst hji; simp only [↓reduceIte] at hj; exact hj.1.2
            · simp only [hji, ↓reduceIte] at hj; exact hj.2
      rw [hbad_eq, volume_pi_pi, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [↓reduceIte]
      have herase : ∏ j ∈ Finset.univ.erase i,
          volume (if j = i then {t ∈ Set.Icc (0 : ℝ) 1 |
              distToInt (((q + 1 : ℕ) : ℝ) * t) < ((q + 1 : ℕ) : ℝ) ^ (-α)}
            else Set.Icc (0 : ℝ) 1) = 1 := by
        refine (Finset.prod_congr rfl fun j hj ↦ ?_).trans Finset.prod_const_one
        simp [Finset.ne_of_mem_erase hj, Real.volume_Icc]
      rw [herase, mul_one]
      exact volume_unitInterval_distToInt_mul_lt (Nat.succ_pos q)
        (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have hsumm : Summable fun q : ℕ ↦ 2 * ((q + 1 : ℕ) : ℝ) ^ (-α) := by
      have h1 : Summable fun n : ℕ ↦ ((n : ℝ) ^ α)⁻¹ :=
        Real.summable_nat_rpow_inv.mpr hα_gt1
      have h2 : Summable fun q : ℕ ↦ (((q + 1 : ℕ) : ℝ) ^ α)⁻¹ :=
        (summable_nat_add_iff 1 (f := fun n : ℕ ↦ ((n : ℝ) ^ α)⁻¹)).mpr h1
      refine (h2.mul_left 2).congr fun q ↦ ?_
      rw [Real.rpow_neg (Nat.cast_nonneg _)]
    have htsum_lt : (∑' q : ℕ, volume (Bad i q)) < ⊤ := by
      calc ∑' q : ℕ, volume (Bad i q)
          ≤ ∑' q : ℕ, ENNReal.ofReal (2 * ((q + 1 : ℕ) : ℝ) ^ (-α)) := tsum_le_tsum hvol_bad
        _ = ENNReal.ofReal (∑' q : ℕ, 2 * ((q + 1 : ℕ) : ℝ) ^ (-α)) :=
            (ENNReal.ofReal_tsum_of_nonneg (fun q ↦ mul_nonneg zero_le_two
              (Real.rpow_nonneg (Nat.cast_nonneg _) _)) hsumm).symm
        _ < ⊤ := ENNReal.ofReal_lt_top
    exact htsum_lt.ne
  have hvol_eq :
      volume (simApproxLimsupSet (simApproxModFun φ)) = volume (simApproxLimsupSet φ) := by
    refine le_antisymm ?_ (measure_mono hsub)
    have hcov : simApproxLimsupSet (simApproxModFun φ) ⊆
        simApproxLimsupSet φ ∪ (simApproxLimsupSet (simApproxModFun φ) \ simApproxLimsupSet φ) :=
      fun x hx ↦ (em (x ∈ simApproxLimsupSet φ)).elim Or.inl fun hn ↦ Or.inr ⟨hx, hn⟩
    calc volume (simApproxLimsupSet (simApproxModFun φ))
        ≤ volume (simApproxLimsupSet φ) +
            volume (simApproxLimsupSet (simApproxModFun φ) \ simApproxLimsupSet φ) :=
          (measure_mono hcov).trans (measure_union_le _ _)
      _ = volume (simApproxLimsupSet φ) := by rw [hdiff_null, add_zero]
  exact ⟨hmod_pos, hmod_anti, hmod_zero, hmod_lb, hprod_top, hvol_eq⟩

end SimApproxWLOG

/-! ### Section 5 Simultaneous Rational Resonant System, Lemma 5.1, Lemma 5.2 -/

section SimApproxUbiquity

/-- Resonant index set `J = {(q, p) ∈ ℕ × (Fin d → ℕ) | 1 ≤ q ∧ ∀ i, p i ≤ q}` for simultaneous
Diophantine approximation on `[0, 1]^d` (Section 5, lines 935–936). -/
abbrev SimApproxResonantIdx (d : ℕ) : Type :=
  {qp : ℕ × (Fin d → ℕ) // 1 ≤ qp.1 ∧ ∀ i : Fin d, qp.2 i ≤ qp.1}

/-- Singleton rational resonant set `R_α = {(p_1/q, …, p_d/q)}` inside `Fin d → UnitCube 1`. -/
noncomputable def simApproxResonantSet (d : ℕ) (α : SimApproxResonantIdx d) (i : Fin d) :
    Set (UnitCube 1) :=
  {⟨fun _ ↦ (α.1.2 i : ℝ) / (α.1.1 : ℝ),
    ⟨fun _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
     fun _ ↦ (div_le_one (by exact_mod_cast α.2.1)).mpr (Nat.cast_le.mpr (α.2.2 i))⟩⟩}

/-- Definitional unfolding of `simApproxResonantSet`. -/
theorem simApproxResonantSet_def (d : ℕ) (α : SimApproxResonantIdx d) (i : Fin d) :
    simApproxResonantSet d α i =
      {⟨fun _ ↦ (α.1.2 i : ℝ) / (α.1.1 : ℝ),
        ⟨fun _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
         fun _ ↦ (div_le_one (by exact_mod_cast α.2.1)).mpr (Nat.cast_le.mpr (α.2.2 i))⟩⟩} := rfl

/-- Weight `β_α = q` of a simultaneous resonant index `α = (q, p)`. -/
def simApproxWeight {d : ℕ} (α : SimApproxResonantIdx d) : ℝ := (α.1.1 : ℝ)

/-- Definitional unfolding of `simApproxWeight`. -/
theorem simApproxWeight_def {d : ℕ} (α : SimApproxResonantIdx d) :
    simApproxWeight α = (α.1.1 : ℝ) := rfl

/-- Approximating radius `ψ_i(t) = φ_i(max 1 ⌊t⌋₊) / max 1 ⌊t⌋₊` from Section 5 (line 941). -/
noncomputable def simApproxPsi {d : ℕ} (φ : Fin d → ℕ → ℝ) (i : Fin d) (t : ℝ) : ℝ :=
  φ i (max 1 ⌊t⌋₊) / ((max 1 ⌊t⌋₊ : ℕ) : ℝ)

/-- Definitional unfolding of `simApproxPsi`. -/
theorem simApproxPsi_def {d : ℕ} (φ : Fin d → ℕ → ℝ) (i : Fin d) (t : ℝ) :
    simApproxPsi φ i t = φ i (max 1 ⌊t⌋₊) / ((max 1 ⌊t⌋₊ : ℕ) : ℝ) := rfl

/-- Repaired water-filled ubiquity radius `ρ_i` for simultaneous Diophantine approximation,
specializing `linearFormsRho` to `h = 1` and `Φ_1 = id`. -/
noncomputable def simApproxRho {d : ℕ} (φ : Fin d → ℕ → ℝ) (i : Fin d) (t : ℝ) : ℝ :=
  linearFormsRho φ (fun _ : Fin 1 ↦ id) i t

/-- Definitional unfolding of `simApproxRho`. -/
theorem simApproxRho_def {d : ℕ} (φ : Fin d → ℕ → ℝ) (i : Fin d) (t : ℝ) :
    simApproxRho φ i t = linearFormsRho φ (fun _ : Fin 1 ↦ id) i t := rfl

/-- Uncapped Section 5 ubiquity formula `\eqref{f7}`:
`ρ_i^{\text{orig}}(q) = (φ_i(q) / q) · (q ∏_j φ_j(q))^{-1/d}` (for `q ≥ 1`). -/
noncomputable def simApproxUncappedRho {d : ℕ} (φ : Fin d → ℕ → ℝ) (i : Fin d) (t : ℝ) : ℝ :=
  let q : ℕ := max 1 ⌊t⌋₊
  (φ i q / (q : ℝ)) * (((q : ℝ) * ∏ j : Fin d, φ j q) ^ (-(1 : ℝ) / (d : ℝ)))

/-- Definitional unfolding of `simApproxUncappedRho`. -/
theorem simApproxUncappedRho_def {d : ℕ} (φ : Fin d → ℕ → ℝ) (i : Fin d) (t : ℝ) :
    simApproxUncappedRho φ i t =
      let q : ℕ := max 1 ⌊t⌋₊
      (φ i q / (q : ℝ)) * (((q : ℝ) * ∏ j : Fin d, φ j q) ^ (-(1 : ℝ) / (d : ℝ))) := rfl

/-- **Lemma 5.2 (original uncapped formula `\eqref{f7}`)**: under `\eqref{f6}` and `\eqref{f8}`,
the uncapped formula `simApproxUncappedRho` satisfies `ψ_i(q) ≤ ρ_i(q)` eventually,
`ρ_i(q) → 0` as `q → ∞`, and `ψ_i` is `M⁻¹`-regular along `u_n = M^n`. -/
theorem simApproxUncappedRho_properties {d : ℕ} (hd : 1 ≤ d) {φ : Fin d → ℕ → ℝ}
    (hφ_pos : ∀ i q, 0 < φ i q) (hφ_anti : ∀ i, Antitone (φ i))
    (hφ_le1 : ∀ᶠ q in atTop, ∀ i, φ i q ≤ 1)
    (hf6 : ∀ᶠ q : ℕ in atTop, (q : ℝ) * ∏ i : Fin d, φ i q ≤ 1)
    (hf8 : Tendsto (fun q : ℕ ↦ (q : ℝ) ^ (d + 1) * ∏ i : Fin d, φ i q) atTop atTop)
    {M : ℕ} (hM : 1 < M) :
    (∀ᶠ q : ℕ in atTop, ∀ i : Fin d,
      simApproxPsi φ i (q : ℝ) ≤ simApproxUncappedRho φ i (q : ℝ)) ∧
    (∀ i : Fin d, Tendsto (fun q : ℕ ↦ simApproxUncappedRho φ i (q : ℝ)) atTop (𝓝 0)) ∧
    IsTupleLambdaRegular ((M : ℝ)⁻¹) (simApproxPsi φ) (fun n : ℕ ↦ ((M ^ n : ℕ) : ℝ)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hM_gt1 : (1 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  refine ⟨?_, fun i ↦ ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop 1, hf6] with q hq1 hprod i
    rw [simApproxPsi_def, simApproxUncappedRho_def, Nat.floor_natCast, max_eq_right hq1]
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
    have hP_pos : 0 < (q : ℝ) * ∏ j : Fin d, φ j q :=
      mul_pos hq_pos (Finset.prod_pos fun j _ ↦ hφ_pos j q)
    have hge1 : 1 ≤ ((q : ℝ) * ∏ j : Fin d, φ j q) ^ (-(1 : ℝ) / (d : ℝ)) := by
      have hexp : -(1 : ℝ) / (d : ℝ) ≤ 0 := by
        rw [neg_div]; exact neg_nonpos.mpr (by positivity)
      exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hP_pos hprod hexp
    exact le_mul_of_one_le_right (div_nonneg (hφ_pos i q).le hq_pos.le) hge1
  · have hbound_zero : Tendsto (fun q : ℕ ↦
        ((q : ℝ) ^ (d + 1) * ∏ j : Fin d, φ j q) ^ (-(1 : ℝ) / (d : ℝ))) atTop (𝓝 0) := by
      have hrew : -(1 : ℝ) / (d : ℝ) = -(1 / (d : ℝ)) := neg_div (d : ℝ) 1
      rw [hrew]
      exact (tendsto_rpow_neg_atTop (div_pos zero_lt_one hd_pos)).comp hf8
    refine squeeze_zero' ?_ ?_ hbound_zero
    · filter_upwards [eventually_ge_atTop 1] with q hq1
      rw [simApproxUncappedRho_def, Nat.floor_natCast, max_eq_right hq1]
      exact mul_nonneg (div_nonneg (hφ_pos i q).le (Nat.cast_nonneg q))
        (Real.rpow_nonneg (mul_nonneg (Nat.cast_nonneg q)
          (Finset.prod_nonneg fun j _ ↦ (hφ_pos j q).le)) _)
    · filter_upwards [eventually_ge_atTop 1, hφ_le1] with q hq1 hle1
      rw [simApproxUncappedRho_def, Nat.floor_natCast, max_eq_right hq1]
      have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
      have hprod_pos : 0 < ∏ j : Fin d, φ j q := Finset.prod_pos fun j _ ↦ hφ_pos j q
      have h1 : φ i q / (q : ℝ) ≤ (q : ℝ)⁻¹ := by
        rw [div_eq_mul_inv]
        exact mul_le_of_le_one_left (inv_nonneg.mpr hq_pos.le) (hle1 i)
      have hqinv : (q : ℝ)⁻¹ = ((q : ℝ) ^ d) ^ (-(1 : ℝ) / (d : ℝ)) := by
        rw [← Real.rpow_natCast (q : ℝ) d, ← Real.rpow_mul hq_pos.le,
          mul_div_cancel₀ _ hd_pos.ne', Real.rpow_neg_one]
      calc (φ i q / (q : ℝ)) * ((q : ℝ) * ∏ j : Fin d, φ j q) ^ (-(1 : ℝ) / (d : ℝ))
          ≤ (q : ℝ)⁻¹ * ((q : ℝ) * ∏ j : Fin d, φ j q) ^ (-(1 : ℝ) / (d : ℝ)) :=
            mul_le_mul_of_nonneg_right h1
              (Real.rpow_nonneg (mul_nonneg hq_pos.le hprod_pos.le) _)
        _ = ((q : ℝ) ^ d * ((q : ℝ) * ∏ j : Fin d, φ j q)) ^ (-(1 : ℝ) / (d : ℝ)) := by
            rw [hqinv, ← Real.mul_rpow (pow_nonneg hq_pos.le d) (mul_nonneg hq_pos.le hprod_pos.le)]
        _ = ((q : ℝ) ^ (d + 1) * ∏ j : Fin d, φ j q) ^ (-(1 : ℝ) / (d : ℝ)) := by
            rw [pow_succ, mul_assoc]
  · refine ⟨inv_pos.mpr (zero_lt_one.trans hM_gt1), inv_lt_one_of_one_lt₀ hM_gt1, fun i ↦ ⟨0, ?_⟩⟩
    intro n _
    have hMn : 1 ≤ M ^ n := Nat.one_le_pow n M (by omega)
    have hMn1 : 1 ≤ M ^ (n + 1) := Nat.one_le_pow (n + 1) M (by omega)
    rw [simApproxPsi_def, simApproxPsi_def, Nat.floor_natCast, Nat.floor_natCast,
      max_eq_right hMn, max_eq_right hMn1]
    have hφ_le : φ i (M ^ (n + 1)) ≤ φ i (M ^ n) :=
      hφ_anti i (Nat.pow_le_pow_right (by omega) (Nat.le_succ n))
    have hMn_pos : (0 : ℝ) < ((M ^ n : ℕ) : ℝ) := by exact_mod_cast hMn
    calc φ i (M ^ (n + 1)) / ((M ^ (n + 1) : ℕ) : ℝ)
        = φ i (M ^ (n + 1)) / ((M : ℝ) * ((M ^ n : ℕ) : ℝ)) := by rw [pow_succ', Nat.cast_mul]
      _ ≤ φ i (M ^ n) / ((M : ℝ) * ((M ^ n : ℕ) : ℝ)) :=
          div_le_div_of_nonneg_right hφ_le (by positivity)
      _ = (M : ℝ)⁻¹ * (φ i (M ^ n) / ((M ^ n : ℕ) : ℝ)) := by
          field_simp [hMn_pos.ne', (zero_lt_one.trans hM_gt1).ne']

/-- **Lemma 5.1 (, repaired via capped water-filling)**: for `1 ≤ d`, positive
`φ_i → 0`, `M > 1`, and `∀ᶠ q, q ∏_i φ_i(q) ≤ 1`, there exists `s ≥ 1` such that with
`ℓ_n = M^{n - s}` and `u_n = M^n`, the rational-point resonant system `simApproxResonantSet d`
forms a ubiquitous system for rectangles with respect to the water-filled radius `simApproxRho φ`.
(This specializes Lemma 6.2  to `h = 1`, `Φ_1(q) = q`.) -/
theorem isRectUbiquitous_simApprox {d : ℕ} (hd : 1 ≤ d) {φ : Fin d → ℕ → ℝ}
    (hφ_pos : ∀ i q, 0 < φ i q) (hφ_zero : ∀ i, Tendsto (φ i) atTop (𝓝 0))
    {M : ℕ} (hM : 1 < M) (hf6 : ∀ᶠ q : ℕ in atTop, (q : ℝ) * ∏ i : Fin d, φ i q ≤ 1) :
    ∃ s : ℕ, 1 ≤ s ∧
      let ℓ : ℕ → ℝ := fun n ↦ ((M ^ (n - s) : ℕ) : ℝ)
      let u : ℕ → ℝ := fun n ↦ ((M ^ n : ℕ) : ℝ)
      Tendsto ℓ atTop atTop ∧ (∀ n, ℓ n ≤ u n) ∧
        IsRectUbiquitous (fun _ : Fin d ↦ unitCubeSubtypeMeasure 1)
          (simApproxResonantSet d) simApproxWeight (simApproxRho φ) ℓ u := by
  have hg2 : ∀ᶠ u : ℕ in atTop, (∏ i : Fin d, φ i u) * (∏ _k : Fin 1, (u : ℝ)) ≤ 1 := by
    refine hf6.mono fun u hu ↦ ?_
    simpa only [Fin.prod_univ_one, mul_comm] using hu
  have hΦ_low : ∀ᶠ n : ℕ in atTop, ∀ _k : Fin 1,
      (M : ℝ) * ((M ^ n : ℕ) : ℝ) ≤ ((M ^ (n + 1) : ℕ) : ℝ) :=
    Filter.Eventually.of_forall fun n _ ↦ by rw [pow_succ', Nat.cast_mul]
  obtain ⟨s, hs1, hℓ_top, hℓ_le, hUb_lin⟩ := isRectUbiquitous_linearForms
    (Φ := fun _ : Fin 1 ↦ id) hd le_rfl
    hφ_pos hφ_zero (fun _ _ hu ↦ hu) (fun _ _ _ _ _ hle ↦ hle) hM
    (by exact_mod_cast hM : (1 : ℝ) < (M : ℝ)) hΦ_low hg2
  refine ⟨s, hs1, hℓ_top, hℓ_le, ?_⟩
  obtain ⟨c_ub, hc_ub, hUb'⟩ := isRectUbiquitous_iff.mp hUb_lin
  refine isRectUbiquitous_iff.mpr ⟨c_ub, hc_ub, fun x r hr ↦ ?_⟩
  obtain ⟨n₀, hn₀⟩ := hUb' x r hr
  refine ⟨n₀, fun n hn ↦ (hn₀ n hn).trans (measure_mono (Set.inter_subset_inter_right _ ?_))⟩
  intro y hy
  simp only [Set.mem_iUnion, exists_prop, mem_rectStageIndex_iff, mem_rectNeighborhood_iff,
    Metric.mem_thickening_iff] at hy ⊢
  obtain ⟨α, ⟨hα_lo, hα_hi⟩, hyα⟩ := hy
  let q_nat : ℕ := (α.1.1 0).natAbs
  have hq0_ne : α.1.1 0 ≠ 0 := fun h0 ↦ α.2.1 (funext fun k ↦ by fin_cases k; exact h0)
  have hq_ge1 : 1 ≤ q_nat := Int.natAbs_pos.mpr hq0_ne
  have hq_pos : (0 : ℝ) < (q_nat : ℝ) := by exact_mod_cast hq_ge1
  have hwt_eq : linearFormsWeight (fun _ : Fin 1 ↦ id) α = (q_nat : ℝ) := by
    rw [linearFormsWeight_def]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sup_singleton]
    have hpos_eq : posIntAbs (α.1.1 0) = q_nat := by
      rw [posIntAbs_def, max_eq_right hq_ge1]
    rw [hpos_eq, phiGenInv_def]
    simp only [id_eq]
    have hinf : sInf {u : ℕ | 1 ≤ u ∧ q_nat ≤ u} = q_nat :=
      le_antisymm (Nat.sInf_le ⟨hq_ge1, le_rfl⟩) (le_csInf ⟨q_nat, hq_ge1, le_rfl⟩ fun _ hu ↦ hu.2)
    rw [hinf]
  have hcoord : ∀ i : Fin d, ∃ (p_i : ℕ) (hp_le : p_i ≤ q_nat),
      dist (y i) ⟨fun _ ↦ (p_i : ℝ) / (q_nat : ℝ),
        ⟨fun _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
         fun _ ↦ (div_le_one hq_pos).mpr (Nat.cast_le.mpr hp_le)⟩⟩ <
      simApproxRho φ i ((M ^ n : ℕ) : ℝ) := by
    intro i
    obtain ⟨b, hb_hyp, hby⟩ := hyα i
    rw [mem_linearFormsResonantSet_iff, mem_affineHyperplane_iff, Fin.sum_univ_one] at hb_hyp
    have hq_val : (b.1 0) * (α.1.1 0 : ℝ) = (α.1.2 i : ℝ) := hb_hyp
    have hdiv_eq : b.1 0 = (α.1.2 i : ℝ) / (α.1.1 0 : ℝ) := by
      rw [eq_div_iff (Int.cast_ne_zero.mpr hq0_ne)]; exact hq_val
    have hb0 : 0 ≤ b.1 0 := b.2.1 0
    have hb1 : b.1 0 ≤ 1 := b.2.2 0
    have hp_nat : ∃ p_i : ℕ, p_i ≤ q_nat ∧ b.1 0 = (p_i : ℝ) / (q_nat : ℝ) := by
      rcases Int.natAbs_eq (α.1.1 0) with hpos | hneg
      · have hq_cast : (α.1.1 0 : ℝ) = (q_nat : ℝ) := by rw [hpos, Int.cast_natCast]
        rw [hq_cast] at hq_val
        have hp_nn : 0 ≤ α.1.2 i := by
          have : (0 : ℝ) ≤ (α.1.2 i : ℝ) := hq_val ▸ mul_nonneg hb0 hq_pos.le
          exact_mod_cast this
        have hp_le : α.1.2 i ≤ (q_nat : ℤ) := by
          have : (α.1.2 i : ℝ) ≤ (q_nat : ℝ) := by
            rw [← hq_val]; exact mul_le_of_le_one_left hq_pos.le hb1
          exact_mod_cast this
        refine ⟨(α.1.2 i).toNat, by omega, ?_⟩
        have htoNat : (((α.1.2 i).toNat : ℕ) : ℝ) = (α.1.2 i : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg hp_nn
        rw [hdiv_eq, hq_cast, htoNat]
      · have hq_cast : (α.1.1 0 : ℝ) = -(q_nat : ℝ) := by rw [hneg, Int.cast_neg, Int.cast_natCast]
        rw [hq_cast] at hq_val
        have hp_np : α.1.2 i ≤ 0 := by
          have : (α.1.2 i : ℝ) ≤ 0 := by
            rw [← hq_val]; nlinarith [hb0, hq_pos]
          exact_mod_cast this
        have hp_ge : -(q_nat : ℤ) ≤ α.1.2 i := by
          have : -(q_nat : ℝ) ≤ (α.1.2 i : ℝ) := by
            rw [← hq_val]; nlinarith [hb1, hq_pos]
          exact_mod_cast this
        refine ⟨(-α.1.2 i).toNat, by omega, ?_⟩
        have htoNat : (((-α.1.2 i).toNat : ℕ) : ℝ) = -(α.1.2 i : ℝ) := by
          have h1 : ((-α.1.2 i).toNat : ℤ) = -α.1.2 i :=
            Int.toNat_of_nonneg (by omega : 0 ≤ -α.1.2 i)
          exact_mod_cast h1
        rw [hdiv_eq, hq_cast, htoNat]; ring
    obtain ⟨p_i, hp_le, hb_eq⟩ := hp_nat
    refine ⟨p_i, hp_le, ?_⟩
    have hb_pt : b = ⟨fun _ ↦ (p_i : ℝ) / (q_nat : ℝ),
        ⟨fun _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
         fun _ ↦ (div_le_one hq_pos).mpr (Nat.cast_le.mpr hp_le)⟩⟩ := by
      ext k; fin_cases k; exact hb_eq
    simpa only [simApproxRho_def, hb_pt] using hby
  choose p hp_le hdist using hcoord
  refine ⟨⟨(q_nat, p), hq_ge1, hp_le⟩, ⟨?_, ?_⟩, fun i ↦ ?_⟩
  · simpa only [simApproxWeight_def, hwt_eq] using hα_lo
  · simpa only [simApproxWeight_def, hwt_eq] using hα_hi
  · refine ⟨⟨fun _ ↦ (p i : ℝ) / (q_nat : ℝ), _⟩, rfl, hdist i⟩

/-- **Lemma 5.2 (repaired water-filled version)**: for `1 ≤ d`, positive antitone `φ_i → 0`,
`M > 1`, and `∀ᶠ q, q ∏_i φ_i(q) ≤ 1`, the repaired functions `simApproxPsi φ` and
`simApproxRho φ` satisfy `ψ_i(q) ≤ ρ_i(q)` eventually, `ρ_i(t) → 0`, `ψ_i` is `M⁻¹`-regular
along `u_n = M^n`, and `∏_i (ψ_i(q) / ρ_i(q)) = (K(d, 1))^{-d} · q · ∏_i φ_i(q)`. -/
theorem simApproxPsi_and_rho_properties {d : ℕ} (hd : 1 ≤ d) {φ : Fin d → ℕ → ℝ}
    (hφ_pos : ∀ i q, 0 < φ i q) (hφ_anti : ∀ i, Antitone (φ i))
    (hφ_zero : ∀ i, Tendsto (φ i) atTop (𝓝 0)) {M : ℕ} (hM : 1 < M)
    (hf6 : ∀ᶠ q : ℕ in atTop, (q : ℝ) * ∏ i : Fin d, φ i q ≤ 1) :
    (∀ᶠ q : ℕ in atTop, ∀ i : Fin d, simApproxPsi φ i (q : ℝ) ≤ simApproxRho φ i (q : ℝ)) ∧
    (∀ i : Fin d, Tendsto (simApproxRho φ i) atTop (𝓝 0)) ∧
    IsTupleLambdaRegular ((M : ℝ)⁻¹) (simApproxPsi φ) (fun n : ℕ ↦ ((M ^ n : ℕ) : ℝ)) ∧
    (∀ᶠ q : ℕ in atTop,
      ∏ i : Fin d, (simApproxPsi φ i (q : ℝ) / simApproxRho φ i (q : ℝ)) =
        (linearFormsCutoff d 1 : ℝ) ^ (-(d : ℤ)) * (q : ℝ) * ∏ i : Fin d, φ i q) := by
  have hlin := linearFormsPsi_and_rho_properties (Φ := fun _ : Fin 1 ↦ id) hd le_rfl
    hφ_pos hφ_anti (fun _ _ hu ↦ hu) (fun _ _ _ _ _ hle ↦ hle) (fun _ ↦ tendsto_id)
  have hpsi_eq : ∀ i t, simApproxPsi φ i t = linearFormsPsi φ (fun _ : Fin 1 ↦ id) i t := by
    intro i t
    rw [simApproxPsi_def, linearFormsPsi_def]
    simp only [Nat.cast_one, div_one, one_mul, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sup_singleton, id_eq]
  have hφ_le1 : ∀ᶠ q : ℕ in atTop, ∀ i : Fin d, φ i q ≤ 1 :=
    Filter.eventually_all.mpr fun i ↦ (hφ_zero i).eventually (ge_mem_nhds zero_lt_one)
  have hM_gt1 : (1 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  refine ⟨?_, hlin.2.2.1, ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop 1, hφ_le1, hf6] with q hq1 hle1 hprod i
    rw [hpsi_eq, simApproxRho_def]
    exact (hlin.2.2.2.1 hq1 hle1
      (by simpa only [Fin.prod_univ_one, id_eq, mul_comm] using hprod)).1 i
  · refine ⟨inv_pos.mpr (zero_lt_one.trans hM_gt1), inv_lt_one_of_one_lt₀ hM_gt1, fun i ↦ ⟨0, ?_⟩⟩
    intro n _
    have hMn : 1 ≤ M ^ n := Nat.one_le_pow n M (by omega)
    have hMn1 : 1 ≤ M ^ (n + 1) := Nat.one_le_pow (n + 1) M (by omega)
    rw [simApproxPsi_def, simApproxPsi_def, Nat.floor_natCast, Nat.floor_natCast,
      max_eq_right hMn, max_eq_right hMn1]
    have hφ_le : φ i (M ^ (n + 1)) ≤ φ i (M ^ n) :=
      hφ_anti i (Nat.pow_le_pow_right (by omega) (Nat.le_succ n))
    have hMn_pos : (0 : ℝ) < ((M ^ n : ℕ) : ℝ) := by exact_mod_cast hMn
    calc φ i (M ^ (n + 1)) / ((M ^ (n + 1) : ℕ) : ℝ)
        = φ i (M ^ (n + 1)) / ((M : ℝ) * ((M ^ n : ℕ) : ℝ)) := by rw [pow_succ', Nat.cast_mul]
      _ ≤ φ i (M ^ n) / ((M : ℝ) * ((M ^ n : ℕ) : ℝ)) :=
          div_le_div_of_nonneg_right hφ_le (by positivity)
      _ = (M : ℝ)⁻¹ * (φ i (M ^ n) / ((M ^ n : ℕ) : ℝ)) := by
          field_simp [hMn_pos.ne', (zero_lt_one.trans hM_gt1).ne']
  · filter_upwards [eventually_ge_atTop 1, hφ_le1, hf6] with q hq1 hle1 hprod
    simp_rw [hpsi_eq, simApproxRho_def]
    have hEq := (hlin.2.2.2.1 hq1 hle1
      (by simpa only [Fin.prod_univ_one, id_eq, mul_comm] using hprod)).2
    simpa only [Nat.cast_one, one_mul, Fin.prod_univ_one, id_eq, mul_right_comm] using hEq

end SimApproxUbiquity

/-! ### Corollary 2.8: Weighted Simultaneous Diophantine Approximation -/

section SimultaneousApproxTheorem

/-- **Corollary 2.8, convergence half**: for `1 ≤ d` and positive non-increasing
`φ_i`, if `∑_{q ≥ 1} ∏_i φ_i(q) < ∞`, then `W(φ)` has Lebesgue measure `0`. -/
theorem volume_simApproxLimsupSet_eq_zero {d : ℕ} (hd : 1 ≤ d) {φ : Fin d → ℕ → ℝ}
    (hφ_pos : ∀ i q, 0 < φ i q) (hφ_anti : ∀ i, Antitone (φ i))
    (hsumm : Summable fun q : ℕ ↦ ∏ i : Fin d, φ i (q + 1)) :
    volume (simApproxLimsupSet φ) = 0 := by
  rw [volume_simApproxLimsupSet_eq_linearFormsLimsupSet hd φ hφ_pos hφ_anti]
  refine volume_linearFormsLimsupSet_eq_zero (h := 1) le_rfl hφ_pos hφ_anti
    (fun _ _ hu ↦ hu) (fun _ _ _ _ _ hle ↦ hle)
    ⟨2, by norm_num, 2, by norm_num, Filter.Eventually.of_forall fun n _ ↦ ?_⟩ ?_
  · simp only [id_eq, pow_succ', Nat.cast_mul, Nat.cast_ofNat, le_rfl]
  · refine hsumm.congr fun q ↦ ?_
    have hq_ne : ((q + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    simp only [Fin.prod_univ_one, id_eq]
    field_simp [hq_ne]

/-- **Corollary 2.8, divergence half**: for `1 ≤ d` and positive non-increasing
`φ_i` with `φ_i(q) → 0`, if `∑_{q ≥ 1} ∏_i φ_i(q) = ∞`, then `W(φ)` has Lebesgue measure `1`. -/
theorem volume_simApproxLimsupSet_eq_one {d : ℕ} (hd : 1 ≤ d) {φ : Fin d → ℕ → ℝ}
    (hφ_pos : ∀ i q, 0 < φ i q) (hφ_anti : ∀ i, Antitone (φ i))
    (hφ_zero : ∀ i, Tendsto (φ i) atTop (𝓝 0))
    (hdiv : ¬ Summable fun q : ℕ ↦ ∏ i : Fin d, φ i (q + 1)) :
    volume (simApproxLimsupSet φ) = 1 := by
  rw [volume_simApproxLimsupSet_eq_linearFormsLimsupSet hd φ hφ_pos hφ_anti]
  refine volume_linearFormsLimsupSet_eq_one (h := 1) hd le_rfl hφ_pos hφ_anti hφ_zero
    (fun _ _ hu ↦ hu) (fun _ _ _ _ _ hle ↦ hle)
    ⟨2, by norm_num, 2, 2, by norm_num, by norm_num, Filter.Eventually.of_forall fun n _ ↦ ?_⟩ ?_
  · simp only [id_eq, pow_succ', Nat.cast_mul, Nat.cast_ofNat, le_rfl, and_self]
  · intro hs
    apply hdiv
    refine hs.congr fun q ↦ ?_
    have hq_ne : ((q + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    simp only [Fin.prod_univ_one, id_eq]
    field_simp [hq_ne]

/-- **Corollary 2.8, full zero-one dichotomy**: for `1 ≤ d` and positive
non-increasing `φ_i` with `φ_i(q) → 0`, the Lebesgue measure of `W(φ)` is `0` or `1` according to
whether `∑_{q ≥ 1} ∏_i φ_i(q)` converges or diverges. -/
theorem volume_simApproxLimsupSet_zero_or_one {d : ℕ} (hd : 1 ≤ d) {φ : Fin d → ℕ → ℝ}
    (hφ_pos : ∀ i q, 0 < φ i q) (hφ_anti : ∀ i, Antitone (φ i))
    (hφ_zero : ∀ i, Tendsto (φ i) atTop (𝓝 0)) :
    (volume (simApproxLimsupSet φ) = 0 ↔ Summable fun q : ℕ ↦ ∏ i : Fin d, φ i (q + 1)) ∧
    (volume (simApproxLimsupSet φ) = 1 ↔ ¬ Summable fun q : ℕ ↦ ∏ i : Fin d, φ i (q + 1)) := by
  have h0 := volume_simApproxLimsupSet_eq_zero hd hφ_pos hφ_anti
  have h1 := volume_simApproxLimsupSet_eq_one hd hφ_pos hφ_anti hφ_zero
  refine ⟨⟨fun hv ↦ by_contra fun hns ↦ by rw [h1 hns] at hv; exact one_ne_zero hv, h0⟩,
    ⟨fun hv hs ↦ by rw [h0 hs] at hv; exact zero_ne_one hv, h1⟩⟩

end SimultaneousApproxTheorem

/-! ### Counterexample to Uncapped Ubiquity (`\eqref{f7}`, , `\eqref{f10}`) -/

section UncappedUbiquityCounterexample

private noncomputable def ratUnitCube1 (p q : ℕ) : UnitCube 1 :=
  ⟨fun _ ↦ min ((p : ℝ) / (q : ℝ)) 1,
    ⟨fun _ ↦ le_min (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) zero_le_one,
     fun _ ↦ min_le_right _ _⟩⟩

private lemma ratUnitCube1_eq {p q : ℕ} (hq : 1 ≤ q) (hpq : p ≤ q) :
    (ratUnitCube1 p q).1 = fun _ ↦ (p : ℝ) / (q : ℝ) := by
  ext _
  dsimp only [ratUnitCube1]
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  exact min_eq_left ((div_le_one hq_pos).mpr (Nat.cast_le.mpr hpq))

private lemma volume_unitCube1_thickening_singleton_le (p : UnitCube 1) {r : ℝ} (hr : 0 < r) :
    unitCubeSubtypeMeasure 1 (Metric.thickening r ({p} : Set (UnitCube 1))) ≤
      ENNReal.ofReal (2 * r) := by
  rw [Metric.thickening_singleton, unitCubeSubtypeMeasure_def]
  have heq : (Subtype.val : UnitCube 1 → Fin 1 → ℝ) '' Metric.ball p r ⊆ Metric.ball p.1 r := by
    rintro x ⟨y, hy, rfl⟩
    exact Metric.mem_ball.mpr (Metric.mem_ball.mp hy)
  have hcomap : Measure.comap (Subtype.val : UnitCube 1 → Fin 1 → ℝ)
      (volume.restrict (Set.Icc (0 : Fin 1 → ℝ) 1)) (Metric.ball p r) =
      volume.restrict (Set.Icc (0 : Fin 1 → ℝ) 1)
        ((Subtype.val : UnitCube 1 → Fin 1 → ℝ) '' Metric.ball p r) :=
    Measure.comap_apply Subtype.val Subtype.val_injective
      (fun s hs ↦ (MeasurableEmbedding.subtype_coe measurableSet_Icc).measurableSet_image.mpr hs)
      (volume.restrict (Set.Icc (0 : Fin 1 → ℝ) 1)) Metric.isOpen_ball.measurableSet
  rw [hcomap]
  refine (Measure.restrict_apply_le _ _).trans ((measure_mono heq).trans_eq ?_)
  rw [Real.volume_pi_ball p.1 hr, Fintype.card_fin, pow_one]

/-- **Counterexample to Lemma 5.1 and Lemma 6.2 for the uncapped
ubiquity formula (`\eqref{f7}`, `\eqref{f10}`)**: in dimension `d = 2` (with `h = 1`, `Φ_1(q) = q`),
the functions `φ 0 q = q^{-1/8}` and `φ 1 q = q^{-5/4}` (`q ≥ 1`) are positive, antitone, tend to
`0`, and satisfy both Section 5 WLOG conditions `\eqref{f6}` (`q · φ_0(q) · φ_1(q) = q^{-3/8} ≤ 1`)
and `\eqref{f8}` (`φ_i(q) ≥ q^{-5/4} = q^{-1 - 1/(2d)}`), as well as `\eqref{e6}` of Lemma 6.1.
Nevertheless, for every `C > 0` and every `M > 1`:
1. the uncapped auxiliary radius `φ_0(q) (q φ_0(q) φ_1(q))^{-1/2} = q^{1/16} → ∞` exceeds `1` for
   all `q ≥ 2`, breaking the `ρ̃_i ≤ 1` hypothesis of Minkowski's theorem;
2. the second coordinate satisfies `simApproxUncappedRho φ 1 q = q^{-33/16}`, so the total product
   measure of the stage-`n` union `⋃_{q ≤ M^n} ⋃_{p ≤ q} Δ(R_{(q,p)}, C · ρ^{\text{orig}}(M^n))`
   is at most `6 C M^{-n/16} → 0` as `n → ∞`, refuting `IsRectUbiquitous` for every scaling
   constant `C > 0` (including `C = 1` in `\eqref{f7}` and `C = M` in `\eqref{f10}`). -/
theorem exists_counterexample_uncapped_simApprox_ubiquity :
    ∃ (φ : Fin 2 → ℕ → ℝ),
      (∀ i q, 0 < φ i q) ∧
      (∀ i, Antitone (φ i)) ∧
      (∀ i, Tendsto (φ i) atTop (𝓝 0)) ∧
      (∀ q : ℕ, 1 ≤ q → (q : ℝ) * ∏ i : Fin 2, φ i q ≤ 1) ∧
      (∀ (i : Fin 2) (q : ℕ), 1 ≤ q → (q : ℝ) ^ (-(1 : ℝ) - 1 / (2 * (2 : ℝ))) ≤ φ i q) ∧
      (∀ q : ℕ, 2 ≤ q → 1 < φ 0 q * (((q : ℝ) * ∏ j : Fin 2, φ j q) ^ (-(1 : ℝ) / (2 : ℝ)))) ∧
      (∀ (C : ℝ) (M : ℕ) (ℓ : ℕ → ℝ), 0 < C → 1 < M →
        ¬ IsRectUbiquitous (fun _ : Fin 2 ↦ unitCubeSubtypeMeasure 1)
            (simApproxResonantSet 2) simApproxWeight
            (fun i t ↦ C * simApproxUncappedRho φ i t) ℓ (fun n ↦ ((M ^ n : ℕ) : ℝ))) := by
  let φ : Fin 2 → ℕ → ℝ := fun i q ↦
    let m : ℝ := ((max 1 q : ℕ) : ℝ)
    if i = 0 then m ^ (-(1 : ℝ) / 8) else m ^ (-(5 : ℝ) / 4)
  have hm_pos : ∀ q : ℕ, (0 : ℝ) < ((max 1 q : ℕ) : ℝ) := fun q ↦ by
    exact_mod_cast (le_max_left 1 q : 1 ≤ max 1 q)
  have hφ_pos : ∀ i q, 0 < φ i q := fun i q ↦ by
    fin_cases i <;> dsimp only [φ] <;> exact Real.rpow_pos_of_pos (hm_pos q) _
  have hφ_anti : ∀ i, Antitone (φ i) := fun i q₁ q₂ hle ↦ by
    fin_cases i <;> dsimp only [φ]
    · exact Real.rpow_le_rpow_of_nonpos (hm_pos q₁)
        (by exact_mod_cast max_le_max_left 1 hle) (by norm_num)
    · exact Real.rpow_le_rpow_of_nonpos (hm_pos q₁)
        (by exact_mod_cast max_le_max_left 1 hle) (by norm_num)
  have hφ_zero : ∀ i, Tendsto (φ i) atTop (𝓝 0) := fun i ↦ by
    have hm_top : Tendsto (fun q : ℕ ↦ ((max 1 q : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (le_max_right 1) tendsto_id)
    fin_cases i
    · refine ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp hm_top).congr fun q ↦ ?_
      change ((max 1 q : ℕ) : ℝ) ^ (-(1 / 8 : ℝ)) = φ 0 q
      simp [φ, neg_div]
    · refine ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 5 / 4)).comp hm_top).congr fun q ↦ ?_
      change ((max 1 q : ℕ) : ℝ) ^ (-(5 / 4 : ℝ)) = φ 1 q
      simp [φ, neg_div]
  have hprod_eq : ∀ q : ℕ, 1 ≤ q → (q : ℝ) * ∏ j : Fin 2, φ j q = (q : ℝ) ^ (-(3 : ℝ) / 8) := by
    intro q hq
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    rw [Fin.prod_univ_two]
    dsimp only [φ]
    simp only [↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, max_eq_right hq]
    rw [← mul_assoc]
    nth_rw 1 [← Real.rpow_one (q : ℝ)]
    rw [← Real.rpow_add hq_pos, ← Real.rpow_add hq_pos]
    congr 1; norm_num
  have hf6 : ∀ q : ℕ, 1 ≤ q → (q : ℝ) * ∏ i : Fin 2, φ i q ≤ 1 := fun q hq ↦ by
    rw [hprod_eq q hq]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hq) (by norm_num)
  have hf8 : ∀ (i : Fin 2) (q : ℕ), 1 ≤ q →
      (q : ℝ) ^ (-(1 : ℝ) - 1 / (2 * (2 : ℝ))) ≤ φ i q := fun i q hq ↦ by
    have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    fin_cases i
    · change (q : ℝ) ^ (-(1 : ℝ) - 1 / (2 * (2 : ℝ))) ≤
        ((max 1 q : ℕ) : ℝ) ^ (-(1 : ℝ) / 8)
      rw [max_eq_right hq]
      exact Real.rpow_le_rpow_of_exponent_le hq_ge1 (by norm_num)
    · change (q : ℝ) ^ (-(1 : ℝ) - 1 / (2 * (2 : ℝ))) ≤
        ((max 1 q : ℕ) : ℝ) ^ (-(5 : ℝ) / 4)
      rw [max_eq_right hq]
      exact Real.rpow_le_rpow_of_exponent_le hq_ge1 (by norm_num)
  have hgt1 : ∀ q : ℕ, 2 ≤ q →
      1 < φ 0 q * (((q : ℝ) * ∏ j : Fin 2, φ j q) ^ (-(1 : ℝ) / (2 : ℝ))) := fun q hq ↦ by
    have hq1 : 1 ≤ q := by omega
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
    have hq_gt1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
    rw [hprod_eq q hq1]
    dsimp only [φ]
    simp only [↓reduceIte, max_eq_right hq1]
    rw [← Real.rpow_mul hq_pos.le, ← Real.rpow_add hq_pos]
    exact Real.one_lt_rpow hq_gt1 (by norm_num)
  have hrho1_eq : ∀ q : ℕ, 1 ≤ q →
      simApproxUncappedRho φ 1 (q : ℝ) = (q : ℝ) ^ (-(33 : ℝ) / 16) := fun q hq ↦ by
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    rw [simApproxUncappedRho_def]
    dsimp only
    rw [Nat.floor_natCast, max_eq_right hq, hprod_eq q hq]
    dsimp only [φ]
    simp only [Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte, max_eq_right hq]
    rw [div_eq_mul_inv, ← Real.rpow_neg_one (q : ℝ), ← Real.rpow_add hq_pos,
      ← Real.rpow_mul hq_pos.le, ← Real.rpow_add hq_pos]
    congr 1; norm_num
  refine ⟨φ, hφ_pos, hφ_anti, hφ_zero, hf6, hf8, hgt1, fun C M ℓ hC hM hUb ↦ ?_⟩
  obtain ⟨c_ub, hc_ub, hUb'⟩ := isRectUbiquitous_iff.mp hUb
  let x₀ : Fin 2 → UnitCube 1 := fun _ ↦ ⟨fun _ ↦ 0, ⟨fun _ ↦ le_rfl, fun _ ↦ zero_le_one⟩⟩
  obtain ⟨n₀, hn₀⟩ := hUb' x₀ 2 (by norm_num)
  have hB_univ : Metric.ball x₀ 2 = Set.univ := by
    ext y
    simp only [Metric.mem_ball, Set.mem_univ, iff_true, dist_pi_lt_iff (by norm_num : (0 : ℝ) < 2)]
    intro i
    change dist (y i).1 (x₀ i).1 < 2
    rw [dist_pi_lt_iff (by norm_num : (0 : ℝ) < 2)]
    intro k; fin_cases k
    change |(y i).1 0 - (x₀ i).1 0| < 2
    have h0 : 0 ≤ (y i).1 0 := (y i).2.1 0
    have h1 : (y i).1 0 ≤ 1 := (y i).2.2 0
    dsimp only [x₀]
    rw [sub_zero, abs_of_nonneg h0]
    linarith
  have hmu_univ : Measure.pi (fun _ : Fin 2 ↦ unitCubeSubtypeMeasure 1) (Metric.ball x₀ 2) = 1 := by
    have _ := isProbabilityMeasure_unitCubeSubtypeMeasure 1
    rw [hB_univ, measure_univ]
  have htend_zero : Tendsto (fun n : ℕ ↦ 6 * C * (((M ^ n : ℕ) : ℝ) ^ (-(1 : ℝ) / 16)))
      atTop (𝓝 0) := by
    have hMn_top : Tendsto (fun n : ℕ ↦ ((M ^ n : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt hM)
    have h1 : Tendsto (fun n : ℕ ↦ ((M ^ n : ℕ) : ℝ) ^ (-(1 : ℝ) / 16)) atTop (𝓝 0) :=
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 16)).comp hMn_top).congr fun n ↦ by
        dsimp only [Function.comp_apply]; rw [neg_div]
    simpa only [mul_zero] using h1.const_mul (6 * C)
  obtain ⟨n₁, hn₁⟩ := Filter.eventually_atTop.mp (htend_zero.eventually (gt_mem_nhds hc_ub))
  let n : ℕ := max n₀ n₁
  have hlb : ENNReal.ofReal c_ub ≤ Measure.pi (fun _ : Fin 2 ↦ unitCubeSubtypeMeasure 1)
      (⋃ α ∈ rectStageIndex simApproxWeight ℓ (fun m ↦ ((M ^ m : ℕ) : ℝ)) n,
        rectNeighborhood (simApproxResonantSet 2 α)
          (fun i ↦ C * simApproxUncappedRho φ i ((M ^ n : ℕ) : ℝ))) := by
    have h := hn₀ n (le_max_left n₀ n₁)
    rwa [hmu_univ, mul_one, hB_univ, Set.univ_inter] at h
  -- Bound the measure of the stage-`n` union via projection onto coordinate `1`.
  let Q : ℕ := M ^ n
  have hQ1 : 1 ≤ Q := Nat.one_le_pow n M (by omega)
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ1
  let r₁ : ℝ := C * simApproxUncappedRho φ 1 (Q : ℝ)
  have hr₁_eq : r₁ = C * (Q : ℝ) ^ (-(33 : ℝ) / 16) := by dsimp only [r₁]; rw [hrho1_eq Q hQ1]
  have hr₁_pos : 0 < r₁ := by rw [hr₁_eq]; exact mul_pos hC (Real.rpow_pos_of_pos hQ_pos _)
  let S₁ : Set (UnitCube 1) :=
    ⋃ q ∈ Finset.Icc 1 Q, ⋃ p ∈ Finset.Icc 0 q,
      Metric.thickening r₁ ({ratUnitCube1 p q} : Set (UnitCube 1))
  have hproj_sub :
      (⋃ α ∈ rectStageIndex simApproxWeight ℓ (fun m ↦ ((M ^ m : ℕ) : ℝ)) n,
        rectNeighborhood (simApproxResonantSet 2 α)
          (fun i ↦ C * simApproxUncappedRho φ i ((M ^ n : ℕ) : ℝ))) ⊆
      Set.univ.pi (fun i : Fin 2 ↦ if i = 1 then S₁ else Set.univ) := by
    rintro y hy i _
    dsimp only
    split_ifs with hi
    · subst hi
      simp only [Set.mem_iUnion, exists_prop, mem_rectStageIndex_iff,
        mem_rectNeighborhood_iff] at hy
      obtain ⟨α, ⟨_, hα_hi⟩, hyα⟩ := hy
      have hq_le : α.1.1 ≤ Q := Nat.cast_le.mp (by simpa only [simApproxWeight_def] using hα_hi)
      have hy1 := hyα 1
      have hpt_eq : simApproxResonantSet 2 α 1 = {ratUnitCube1 (α.1.2 1) α.1.1} := by
        rw [simApproxResonantSet_def]
        congr 1
        exact Subtype.ext (ratUnitCube1_eq α.2.1 (α.2.2 1)).symm
      rw [hpt_eq] at hy1
      exact Set.mem_biUnion (Finset.mem_Icc.mpr ⟨α.2.1, hq_le⟩)
        (Set.mem_biUnion (Finset.mem_Icc.mpr ⟨Nat.zero_le _, α.2.2 1⟩) hy1)
    · trivial
  have hS₁_le : unitCubeSubtypeMeasure 1 S₁ ≤
      ENNReal.ofReal (6 * C * (Q : ℝ) ^ (-(1 : ℝ) / 16)) := by
    calc unitCubeSubtypeMeasure 1 S₁
        ≤ ∑ q ∈ Finset.Icc 1 Q, unitCubeSubtypeMeasure 1 (⋃ p ∈ Finset.Icc 0 q,
            Metric.thickening r₁ ({ratUnitCube1 p q} : Set (UnitCube 1))) :=
          measure_biUnion_finset_le _ _
      _ ≤ ∑ q ∈ Finset.Icc 1 Q, ∑ _p ∈ Finset.Icc 0 q, ENNReal.ofReal (2 * r₁) := by
          refine Finset.sum_le_sum fun q _ ↦ (measure_biUnion_finset_le _ _).trans ?_
          exact Finset.sum_le_sum fun p _ ↦ volume_unitCube1_thickening_singleton_le _ hr₁_pos
      _ = ENNReal.ofReal (∑ q ∈ Finset.Icc 1 Q, ((q + 1 : ℕ) : ℝ) * (2 * r₁)) := by
          have hinner : ∀ q : ℕ,
              (∑ _p ∈ Finset.Icc 0 q, ENNReal.ofReal (2 * r₁)) =
                ENNReal.ofReal (((q + 1 : ℕ) : ℝ) * (2 * r₁)) := fun q ↦ by
            rw [Finset.sum_const, Nat.card_Icc, Nat.sub_zero, nsmul_eq_mul,
              ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          simp_rw [hinner]
          rw [ENNReal.ofReal_sum_of_nonneg fun q _ ↦ mul_nonneg (Nat.cast_nonneg _) (by positivity)]
      _ ≤ ENNReal.ofReal (6 * C * (Q : ℝ) ^ (-(1 : ℝ) / 16)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hterm : ∀ q ∈ Finset.Icc 1 Q,
              ((q + 1 : ℕ) : ℝ) * (2 * r₁) ≤ 2 * (Q : ℝ) * (2 * r₁) := fun q hq ↦ by
            have hq_le : q ≤ Q := (Finset.mem_Icc.mp hq).2
            have hq1_le : ((q + 1 : ℕ) : ℝ) ≤ 2 * (Q : ℝ) := by
              exact_mod_cast (by omega : q + 1 ≤ 2 * Q)
            exact mul_le_mul_of_nonneg_right hq1_le (by positivity)
          calc (∑ q ∈ Finset.Icc 1 Q, ((q + 1 : ℕ) : ℝ) * (2 * r₁))
              ≤ ∑ _q ∈ Finset.Icc 1 Q, (2 * (Q : ℝ) * (2 * r₁)) := Finset.sum_le_sum hterm
            _ = (Q : ℝ) * (2 * (Q : ℝ) * (2 * r₁)) := by
                rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
            _ = 4 * C * ((Q : ℝ) ^ (2 : ℝ) * (Q : ℝ) ^ (-(33 : ℝ) / 16)) := by
                rw [hr₁_eq, Real.rpow_two]; ring
            _ = 4 * C * (Q : ℝ) ^ (-(1 : ℝ) / 16) := by
                rw [← Real.rpow_add hQ_pos]; congr 2; norm_num
            _ ≤ 6 * C * (Q : ℝ) ^ (-(1 : ℝ) / 16) := by
                have hpow_nn : 0 ≤ (Q : ℝ) ^ (-(1 : ℝ) / 16) := Real.rpow_nonneg hQ_pos.le _
                nlinarith [mul_nonneg hC.le hpow_nn]
  have hub : Measure.pi (fun _ : Fin 2 ↦ unitCubeSubtypeMeasure 1)
      (⋃ α ∈ rectStageIndex simApproxWeight ℓ (fun m ↦ ((M ^ m : ℕ) : ℝ)) n,
        rectNeighborhood (simApproxResonantSet 2 α)
          (fun i ↦ C * simApproxUncappedRho φ i ((M ^ n : ℕ) : ℝ))) ≤
      ENNReal.ofReal (6 * C * (Q : ℝ) ^ (-(1 : ℝ) / 16)) := by
    have _ := isProbabilityMeasure_unitCubeSubtypeMeasure 1
    refine (measure_mono hproj_sub).trans ?_
    rw [Measure.pi_pi, Fin.prod_univ_two]
    simp only [Fin.zero_ne_one, ↓reduceIte, measure_univ, one_mul]
    exact hS₁_le
  have hle_real : c_ub ≤ 6 * C * (Q : ℝ) ^ (-(1 : ℝ) / 16) :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (hlb.trans hub)
  have hlt_real : 6 * C * (Q : ℝ) ^ (-(1 : ℝ) / 16) < c_ub := hn₁ n (le_max_right n₀ n₁)
  linarith

end UncappedUbiquityCounterexample

end Papers.arxiv_2303_17134
