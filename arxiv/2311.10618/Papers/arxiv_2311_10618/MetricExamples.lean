module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huajian Jiang, Xiaojun Cui, "Metric
   viscosity solutions and distance-like functions on the Wasserstein space", arXiv:2311.10618,
   https://arxiv.org/abs/2311.10618, DOI: https://doi.org/10.1016/j.difgeo.2026.102387. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Papers.arxiv_2311_10618.MetricProperties

import Mathlib.Analysis.Convex.PathConnected

/-!
# Metric-Space Examples, Counterexamples, and Non-Vacuity Witnesses

Concrete metric-space examples, disproofs of unguarded statements, and non-vacuity checks for
Huajian Jiang and Xiaojun Cui (`arXiv:2311.10618`), Sections 1 and 3:
- `Ex L617` (`exL617Fun` vs `repairedExL617Fun`): `max x 0` has global slope `0` for `x ≤ 0`,
  whereas `-max x 0` satisfies `globalSlopeOn = 1` everywhere on `ℝ` while failing to be a metric
  viscosity solution at `x = -1`.
- Disconnected bounded open counterexample (`disconnectedOpenInterval`, `disconnectedViscosityFun`)
  and exterior-sphere counterexample (`exteriorSpikeFun`) for `Lemma \ref{local}` and
  `Proposition \ref{slope1}`.
- Connected bounded open slit-square counterexample in `WithLp 1 (ℝ × ℝ)` (`slitSquare`,
  `slitSquareFun`) showing that metric viscosity solutions on bounded connected open sets need not
  be globally `1`-Lipschitz, need not have global slope `1`, and can fail the unlocalized
  sphere-infimum identity at interior spheres crossing the boundary slit.
- Non-vacuity witness for pointwise infimum stability (`isMetricViscositySolution_neg_abs`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2311_10618

open Filter Set Topology
open scoped ENNReal NNReal

private lemma ennrealLocalSlopeOn_eq_one_of_ball {Y : Type*} [MetricSpace Y]
    {u : Y → ℝ} {Ω U : Set Y} {y : Y} (hlip : LipschitzOnWith 1 u U)
    (hU : U ∈ 𝓝[Ω] y) (hyU : y ∈ U)
    (hfreq : ∀ r > 0, ∃ x ∈ Ω \ {y}, dist x y < r ∧ dist y x ≤ u y - u x) :
    ennrealLocalSlopeOn u Ω y = 1 := by
  refine le_antisymm (ennrealLocalSlopeOn_le_of_lipschitzOnWith hlip hU hyU) ?_
  rw [ennrealLocalSlopeOn_def]
  refine le_limsup_of_frequently_le ?_ (by isBoundedDefault)
  rw [Filter.frequently_iff]
  intro V hV
  obtain ⟨r, hr, hr_sub⟩ := (Metric.nhds_basis_ball.inf_principal (Ω \ {y})).mem_iff.1 hV
  obtain ⟨x, hxΩ, hx_ball, hx_drop⟩ := hfreq r hr
  refine ⟨x, hr_sub ⟨hx_ball, hxΩ⟩, ?_⟩
  have hd_pos : 0 < dist y x := dist_pos.2 (Ne.symm hxΩ.2)
  rw [edist_dist, ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 hd_pos).ne')
    (Or.inl ENNReal.ofReal_ne_top), one_mul]
  exact ENNReal.ofReal_le_ofReal hx_drop

/-! ### Unbounded Global-Slope Example (`Ex L617` and Sign-Flipped Repair) -/

section ExL617

/-- The positive-part function `x ↦ max x 0` on `ℝ`. -/
def exL617Fun (x : ℝ) : ℝ := max x 0

/-- Definitional unfolding of `exL617Fun`. -/
theorem exL617Fun_def (x : ℝ) : exL617Fun x = max x 0 := rfl

/-- On `(-∞, 0]`, `exL617Fun` has global slope `0` rather than `1`. -/
theorem globalSlopeOn_exL617Fun_eq_zero {x : ℝ} (hx : x ≤ 0) :
    globalSlopeOn exL617Fun Set.univ x = 0 := by
  have henn : ennrealGlobalSlopeOn exL617Fun Set.univ x = 0 := by
    rw [ennrealGlobalSlopeOn_def]
    refine le_antisymm (iSup₂_le fun y _ ↦ ?_) bot_le
    have hx0 : exL617Fun x = 0 := max_eq_right hx
    have hy0 : 0 ≤ exL617Fun y := le_max_right y 0
    rw [ENNReal.ofReal_eq_zero.2 (by linarith), ENNReal.zero_div]
  rw [globalSlopeOn_def, henn, ENNReal.toReal_zero]

/-- The function `exL617Fun` fails to be a metric viscosity solution on `ℝ`. -/
theorem not_isMetricViscositySolution_exL617Fun : ¬ IsMetricViscositySolution exL617Fun := by
  intro h
  have h0 : ennrealLocalSlopeOn exL617Fun Set.univ 0 = 1 := h.2 0 (mem_univ 0)
  have hle := ennrealLocalSlopeOn_le_ennrealGlobalSlopeOn exL617Fun Set.univ 0
  have hglob : ennrealGlobalSlopeOn exL617Fun Set.univ 0 = 0 := by
    rw [ennrealGlobalSlopeOn_def]
    refine le_antisymm (iSup₂_le fun y _ ↦ ?_) bot_le
    rw [ENNReal.ofReal_eq_zero.2 (by simp [exL617Fun_def]), ENNReal.zero_div]
  rw [h0, hglob] at hle
  exact zero_lt_one.not_ge hle

/-- The sign-flipped function `x ↦ -max x 0` on `ℝ`. -/
def repairedExL617Fun (x : ℝ) : ℝ := -max x 0

/-- Definitional unfolding of `repairedExL617Fun`. -/
theorem repairedExL617Fun_def (x : ℝ) : repairedExL617Fun x = -max x 0 := rfl

private lemma lipschitzWith_repairedExL617Fun : LipschitzWith 1 repairedExL617Fun :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [NNReal.coe_one, one_mul, Real.dist_eq, repairedExL617Fun_def, repairedExL617Fun_def,
      neg_sub_neg, abs_sub_comm]
    simpa [Real.dist_eq] using
      (LipschitzWith.id.max (LipschitzWith.const (0 : ℝ))).dist_le_mul x y

/-- At every point `x : ℝ`, `repairedExL617Fun` has global slope `1`. -/
theorem globalSlopeOn_repairedExL617Fun_eq_one (x : ℝ) :
    globalSlopeOn repairedExL617Fun Set.univ x = 1 := by
  rw [globalSlopeOn_eq_one_iff]
  refine le_antisymm (ennrealGlobalSlopeOn_le_of_lipschitzOnWith
    lipschitzWith_repairedExL617Fun.lipschitzOnWith (mem_univ x)) ?_
  rcases le_or_gt x 0 with hx | hx
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    set δ : ℝ := min (ε : ℝ) (1 / 2)
    have hδ0 : 0 < δ := lt_min hε (by norm_num)
    have hδ_le : δ ≤ (ε : ℝ) := min_le_left _ _
    obtain ⟨n, hn⟩ := exists_nat_gt ((1 - x) / δ)
    let y : ℝ := (n : ℝ) + 1
    have hy0 : 0 < y := by positivity
    have hxy : y ∈ (Set.univ : Set ℝ) \ {x} := ⟨mem_univ y, ne_of_gt (by dsimp [y]; linarith)⟩
    have hd_pos : 0 < y - x := by dsimp [y]; linarith
    have hstep : 1 - δ ≤ y / (y - x) := by
      have hn1 : 1 - x < δ * (n : ℝ) := (div_lt_iff₀' hδ0).1 hn
      have h1 : -x ≤ δ * (y - x) := by
        dsimp [y]
        have hδy : δ * (n : ℝ) ≤ δ * (n + 1 - x) :=
          mul_le_mul_of_nonneg_left (by linarith) hδ0.le
        linarith
      exact (le_div_iff₀ hd_pos).2 (by linarith)
    have hquot : ENNReal.ofReal (1 - δ) ≤
        ENNReal.ofReal (repairedExL617Fun x - repairedExL617Fun y) / edist x y := by
      rw [repairedExL617Fun_def, repairedExL617Fun_def, max_eq_right hx, max_eq_left hy0.le,
        neg_zero, zero_sub, neg_neg, edist_dist, Real.dist_eq, abs_of_neg (sub_neg.2 (by
          dsimp [y]; linarith)), neg_sub, ← ENNReal.ofReal_div_of_pos hd_pos]
      exact ENNReal.ofReal_le_ofReal hstep
    have h1_le : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (1 - δ) + ε := by
      calc (1 : ℝ≥0∞) = ENNReal.ofReal ((1 - δ) + δ) := by rw [sub_add_cancel, ENNReal.ofReal_one]
        _ ≤ ENNReal.ofReal (1 - δ) + ENNReal.ofReal δ := ENNReal.ofReal_add_le
        _ ≤ ENNReal.ofReal (1 - δ) + ε :=
          add_le_add le_rfl (by simpa using ENNReal.ofReal_le_ofReal hδ_le)
    refine h1_le.trans (add_le_add (hquot.trans ?_) le_rfl)
    rw [ennrealGlobalSlopeOn_def]
    exact le_biSup (fun z ↦ ENNReal.ofReal (repairedExL617Fun x - repairedExL617Fun z) / edist x z)
      hxy
  · have hxy : x + 1 ∈ (Set.univ : Set ℝ) \ {x} := ⟨mem_univ _, by norm_num⟩
    have hval : ENNReal.ofReal (repairedExL617Fun x - repairedExL617Fun (x + 1)) / edist x (x + 1) =
        1 := by
      rw [repairedExL617Fun_def, repairedExL617Fun_def, max_eq_left hx.le,
        max_eq_left (by linarith : (0 : ℝ) ≤ x + 1), edist_dist, Real.dist_eq]
      norm_num
    rw [ennrealGlobalSlopeOn_def]
    exact hval ▸ le_biSup (fun z ↦ ENNReal.ofReal (repairedExL617Fun x - repairedExL617Fun z) /
      edist x z) hxy

/-- The local slope of `repairedExL617Fun` vanishes at `-1`. -/
theorem ennrealLocalSlopeOn_repairedExL617Fun_neg_one :
    ennrealLocalSlopeOn repairedExL617Fun Set.univ (-1) = 0 := by
  rw [ennrealLocalSlopeOn_def]
  refine le_antisymm (limsup_le_of_le (h := ?_)) bot_le
  filter_upwards [nhdsWithin_le_nhds (isOpen_Iio.mem_nhds (by norm_num : (-1 : ℝ) ∈ Iio 0))]
    with y hy
  rw [repairedExL617Fun_def, repairedExL617Fun_def, max_eq_right (by norm_num : (-1 : ℝ) ≤ 0),
    max_eq_right (le_of_lt hy), sub_self, ENNReal.ofReal_zero, ENNReal.zero_div]

/-- At the origin `0`, the local slope of `repairedExL617Fun` equals `1`. -/
theorem ennrealLocalSlopeOn_repairedExL617Fun_zero :
    ennrealLocalSlopeOn repairedExL617Fun Set.univ 0 = 1 := by
  refine ennrealLocalSlopeOn_eq_one_of_ball lipschitzWith_repairedExL617Fun.lipschitzOnWith
    (nhdsWithin_le_nhds univ_mem) (mem_univ 0) fun r hr ↦ ?_
  refine ⟨r / 2, ⟨mem_univ _, ne_of_gt (half_pos hr)⟩, ?_, ?_⟩
  · rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hr)]; exact half_lt_self hr
  · rw [repairedExL617Fun_def, repairedExL617Fun_def, Real.dist_eq, zero_sub,
      abs_neg, abs_of_pos (half_pos hr), max_eq_right le_rfl, max_eq_left (half_pos hr).le]
    ring_nf; exact le_rfl

/-- Despite having global slope `1` everywhere, `repairedExL617Fun` is not a metric viscosity
solution on `ℝ`. -/
theorem not_isMetricViscositySolution_repairedExL617Fun :
    ¬ IsMetricViscositySolution repairedExL617Fun := fun h ↦ by
  have h1 := h.2 (-1) (mem_univ (-1))
  rw [ennrealLocalSlopeOn_repairedExL617Fun_neg_one] at h1
  exact zero_ne_one h1

end ExL617

/-! ### Disconnected and Exterior-Sphere Counterexamples -/

section DisconnectedAndExterior

/-- The bounded disconnected open set `(0, 1) ∪ (2, 3) ⊂ ℝ`. -/
def disconnectedOpenInterval : Set ℝ := Ioo 0 1 ∪ Ioo 2 3

/-- Definitional unfolding of `disconnectedOpenInterval`. -/
theorem disconnectedOpenInterval_def :
    disconnectedOpenInterval = Ioo (0 : ℝ) 1 ∪ Ioo 2 3 := rfl

/-- Function on `(0, 1) ∪ (2, 3)` given by `x` on `(0, 1)` and `x + 10` on `(2, 3)`. -/
def disconnectedViscosityFun (x : ℝ) : ℝ := if x < 3 / 2 then x else x + 10

/-- Definitional unfolding of `disconnectedViscosityFun`. -/
theorem disconnectedViscosityFun_def (x : ℝ) :
    disconnectedViscosityFun x = if x < 3 / 2 then x else x + 10 := rfl

/-- `disconnectedOpenInterval` is open in `ℝ`. -/
theorem isOpen_disconnectedOpenInterval : IsOpen disconnectedOpenInterval :=
  isOpen_Ioo.union isOpen_Ioo

/-- `disconnectedOpenInterval` is bounded in `ℝ`. -/
theorem isBounded_disconnectedOpenInterval : Bornology.IsBounded disconnectedOpenInterval :=
  Metric.isBounded_Ioo 0 1 |>.union (Metric.isBounded_Ioo 2 3)

/-- `disconnectedViscosityFun` is a metric viscosity solution on `disconnectedOpenInterval`. -/
theorem isMetricViscositySolutionOn_disconnectedViscosityFun :
    IsMetricViscositySolutionOn disconnectedViscosityFun disconnectedOpenInterval := by
  have hloc : LocallyLipschitzOn disconnectedOpenInterval disconnectedViscosityFun := by
    intro y hy
    rcases hy with hy1 | hy2
    · refine ⟨1, Ioo 0 1, nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds hy1), ?_⟩
      refine LipschitzOnWith.mk_one fun a ha b hb ↦ ?_
      dsimp only [disconnectedViscosityFun]
      simp only [show a < 3 / 2 by linarith [ha.2], show b < 3 / 2 by linarith [hb.2], ↓reduceIte]
      rfl
    · refine ⟨1, Ioo 2 3, nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds hy2), ?_⟩
      refine LipschitzOnWith.mk_one fun a ha b hb ↦ ?_
      dsimp only [disconnectedViscosityFun]
      simp only [not_lt_of_ge (by linarith [ha.1] : 3 / 2 ≤ a),
        not_lt_of_ge (by linarith [hb.1] : 3 / 2 ≤ b), ↓reduceIte]
      rw [Real.dist_eq, Real.dist_eq, add_sub_add_right_eq_sub]
  refine ⟨hloc, fun y hy ↦ ?_⟩
  rcases hy with hy1 | hy2
  · have hU : Ioo (0 : ℝ) 1 ∈ 𝓝[disconnectedOpenInterval] y :=
      nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds hy1)
    have hlip : LipschitzOnWith 1 disconnectedViscosityFun (Ioo 0 1) :=
      LipschitzOnWith.mk_one fun a ha b hb ↦ by
        dsimp only [disconnectedViscosityFun]
        simp only [show a < 3 / 2 by linarith [ha.2], show b < 3 / 2 by linarith [hb.2],
          ↓reduceIte]
        rfl
    refine ennrealLocalSlopeOn_eq_one_of_ball hlip hU hy1 fun r hr ↦ ?_
    set t : ℝ := min (r / 2) (y / 2)
    have ht0 : 0 < t := lt_min (half_pos hr) (half_pos hy1.1)
    have hyt_mem : y - t ∈ Ioo 0 1 := ⟨by linarith [min_le_right (r / 2) (y / 2)],
      by linarith [hy1.2]⟩
    refine ⟨y - t, ⟨Or.inl hyt_mem, ne_of_lt (by linarith)⟩, ?_, ?_⟩
    · rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos ht0]
      exact (min_le_left _ _).trans_lt (half_lt_self hr)
    · dsimp only [disconnectedViscosityFun]
      simp only [show y < 3 / 2 by linarith [hy1.2], show y - t < 3 / 2 by linarith [hyt_mem.2],
        ↓reduceIte]
      rw [Real.dist_eq, sub_sub_cancel, abs_of_pos ht0]
  · have hU : Ioo (2 : ℝ) 3 ∈ 𝓝[disconnectedOpenInterval] y :=
      nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds hy2)
    have hlip : LipschitzOnWith 1 disconnectedViscosityFun (Ioo 2 3) :=
      LipschitzOnWith.mk_one fun a ha b hb ↦ by
        dsimp only [disconnectedViscosityFun]
        simp only [not_lt_of_ge (by linarith [ha.1] : 3 / 2 ≤ a),
          not_lt_of_ge (by linarith [hb.1] : 3 / 2 ≤ b), ↓reduceIte]
        rw [Real.dist_eq, Real.dist_eq, add_sub_add_right_eq_sub]
    refine ennrealLocalSlopeOn_eq_one_of_ball hlip hU hy2 fun r hr ↦ ?_
    set t : ℝ := min (r / 2) ((y - 2) / 2)
    have ht0 : 0 < t := lt_min (half_pos hr) (half_pos (sub_pos.2 hy2.1))
    have hyt_mem : y - t ∈ Ioo 2 3 := ⟨by linarith [min_le_right (r / 2) ((y - 2) / 2)],
      by linarith [hy2.2]⟩
    refine ⟨y - t, ⟨Or.inr hyt_mem, ne_of_lt (by linarith)⟩, ?_, ?_⟩
    · rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos ht0]
      exact (min_le_left _ _).trans_lt (half_lt_self hr)
    · dsimp only [disconnectedViscosityFun]
      simp only [not_lt_of_ge (by linarith [hy2.1] : 3 / 2 ≤ y),
        not_lt_of_ge (by linarith [hyt_mem.1] : 3 / 2 ≤ y - t), ↓reduceIte]
      rw [Real.dist_eq, sub_sub_cancel, abs_of_pos ht0]
      linarith

/-- `disconnectedViscosityFun` is not globally `1`-Lipschitz on `disconnectedOpenInterval`. -/
theorem not_lipschitzOnWith_disconnectedViscosityFun :
    ¬ LipschitzOnWith 1 disconnectedViscosityFun disconnectedOpenInterval := by
  intro hlip
  have h1 : (1 / 2 : ℝ) ∈ disconnectedOpenInterval := Or.inl ⟨by norm_num, by norm_num⟩
  have h2 : (5 / 2 : ℝ) ∈ disconnectedOpenInterval := Or.inr ⟨by norm_num, by norm_num⟩
  have hd := hlip.dist_le_mul (5 / 2) h2 (1 / 2) h1
  norm_num [disconnectedViscosityFun, Real.dist_eq] at hd

/-- The global slope of `disconnectedViscosityFun` at `5 / 2` on `disconnectedOpenInterval` is
strictly larger than `1`. -/
theorem globalSlopeOn_disconnectedViscosityFun_ne_one :
    globalSlopeOn disconnectedViscosityFun disconnectedOpenInterval (5 / 2) ≠ 1 := by
  rw [ne_eq, globalSlopeOn_eq_one_iff]
  intro heq
  have hmem : (1 / 2 : ℝ) ∈ disconnectedOpenInterval \ {5 / 2} :=
    ⟨Or.inl ⟨by norm_num, by norm_num⟩, by norm_num⟩
  have hle := (le_biSup (fun x ↦ ENNReal.ofReal (disconnectedViscosityFun (5 / 2) -
    disconnectedViscosityFun x) / edist (5 / 2) x) hmem).trans_eq
    (ennrealGlobalSlopeOn_def disconnectedViscosityFun disconnectedOpenInterval (5 / 2) ▸ heq)
  rw [disconnectedViscosityFun, disconnectedViscosityFun, edist_dist, Real.dist_eq] at hle
  norm_num at hle
  have h12 : (12 : ℝ≥0∞) ≤ 1 * 2 :=
    (ENNReal.div_le_iff_le_mul (Or.inr ENNReal.one_ne_top) (Or.inl (by norm_num))).1 hle
  have h12r := ENNReal.toReal_mono (by norm_num) h12
  norm_num at h12r

/-- The function equal to `x` on `(0, 1)` and `100` outside `(0, 1)`. -/
def exteriorSpikeFun (x : ℝ) : ℝ := if x ∈ Ioo 0 1 then x else 100

/-- Definitional unfolding of `exteriorSpikeFun`. -/
theorem exteriorSpikeFun_def (x : ℝ) :
    exteriorSpikeFun x = if x ∈ Ioo (0 : ℝ) 1 then x else 100 := rfl

/-- `exteriorSpikeFun` is `1`-Lipschitz on `(0, 1)`. -/
theorem lipschitzOnWith_exteriorSpikeFun : LipschitzOnWith 1 exteriorSpikeFun (Ioo 0 1) :=
  LipschitzOnWith.mk_one fun a ha b hb ↦ by
    simp only [exteriorSpikeFun, ha, hb, ↓reduceIte]; rfl

/-- `exteriorSpikeFun` is a metric viscosity solution on `(0, 1)`. -/
theorem isMetricViscositySolutionOn_exteriorSpikeFun :
    IsMetricViscositySolutionOn exteriorSpikeFun (Ioo 0 1) := by
  refine ⟨(locallyLipschitzWithOneOn_of_lipschitzOnWith isOpen_Ioo
    lipschitzOnWith_exteriorSpikeFun).locallyLipschitzOn, fun y hy ↦ ?_⟩
  refine ennrealLocalSlopeOn_eq_one_of_ball lipschitzOnWith_exteriorSpikeFun
    (nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds hy)) hy fun r hr ↦ ?_
  set t : ℝ := min (r / 2) (y / 2)
  have ht0 : 0 < t := lt_min (half_pos hr) (half_pos hy.1)
  have hyt_mem : y - t ∈ Ioo 0 1 := ⟨by linarith [min_le_right (r / 2) (y / 2)],
    by linarith [hy.2]⟩
  refine ⟨y - t, ⟨hyt_mem, ne_of_lt (by linarith)⟩, ?_, ?_⟩
  · rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos ht0]
    exact (min_le_left _ _).trans_lt (half_lt_self hr)
  · simp only [exteriorSpikeFun, hy, hyt_mem, ↓reduceIte]
    rw [Real.dist_eq, sub_sub_cancel, abs_of_pos ht0]

/-- When a sphere centered in `(0, 1)` exits `(0, 1)`, the unlocalized sphere-infimum equality can
fail even for a globally `1`-Lipschitz metric viscosity solution on `(0, 1)`. -/
theorem exteriorSpikeFun_sphere_ne :
    exteriorSpikeFun (1 / 2) ≠
      ⨅ x : Metric.sphere (1 / 2 : ℝ) 2, exteriorSpikeFun x.1 + dist x.1 (1 / 2) := by
  have hs_eq :
      ∀ x : Metric.sphere (1 / 2 : ℝ) 2, exteriorSpikeFun x.1 + dist x.1 (1 / 2) = 102 := by
    rintro ⟨x, hx⟩
    have hxm : dist x (1 / 2) = 2 := Metric.mem_sphere.1 hx
    have hx_not : x ∉ Ioo (0 : ℝ) 1 := by
      rintro ⟨h0, h1⟩
      rw [Real.dist_eq] at hxm
      have : |x - 1 / 2| < 1 / 2 := abs_lt.2 ⟨by linarith, by linarith⟩
      linarith
    simp only [exteriorSpikeFun, hx_not, ↓reduceIte, hxm]
    norm_num
  have hne : Nonempty (Metric.sphere (1 / 2 : ℝ) 2) :=
    ⟨⟨5 / 2, Metric.mem_sphere.2 (by norm_num [Real.dist_eq])⟩⟩
  rw [show (fun x : Metric.sphere (1 / 2 : ℝ) 2 ↦ exteriorSpikeFun x.1 + dist x.1 (1 / 2)) =
    fun _ ↦ 102 from funext hs_eq, ciInf_const]
  norm_num [exteriorSpikeFun]

end DisconnectedAndExterior

/-! ### Connected Slit-Square Counterexample in `ℓ¹(ℝ²)` -/

section SlitSquare

/-- Bounded connected open slit square `(-2, 2)² \ ([0, 2) × {0})` in `WithLp 1 (ℝ × ℝ)`. -/
def slitSquare : Set (WithLp 1 (ℝ × ℝ)) :=
  {p | p.fst ∈ Ioo (-2) 2 ∧ p.snd ∈ Ioo (-2) 2 ∧ ¬ (0 ≤ p.fst ∧ p.snd = 0)}

/-- Definitional unfolding of `slitSquare`. -/
theorem slitSquare_def :
    slitSquare = {p : WithLp 1 (ℝ × ℝ) | p.fst ∈ Ioo (-2) 2 ∧ p.snd ∈ Ioo (-2) 2 ∧
      ¬ (0 ≤ p.fst ∧ p.snd = 0)} := rfl

/-- A metric viscosity solution on `slitSquare` that is not globally `1`-Lipschitz across the
horizontal slit `[0, 2) × {0}`. -/
def slitSquareFun (p : WithLp 1 (ℝ × ℝ)) : ℝ :=
  if 0 < p.snd then |p.fst - 1| + p.snd
  else if p.fst < 0 then 1 - p.fst + |p.snd|
  else 1 + |p.fst| - p.snd

/-- Definitional unfolding of `slitSquareFun`. -/
theorem slitSquareFun_def (p : WithLp 1 (ℝ × ℝ)) :
    slitSquareFun p = if 0 < p.snd then |p.fst - 1| + p.snd
      else if p.fst < 0 then 1 - p.fst + |p.snd| else 1 + |p.fst| - p.snd := rfl

private def slitTop : Set (WithLp 1 (ℝ × ℝ)) :=
  {p | p.fst ∈ Ioo (-2) 2 ∧ p.snd ∈ Ioo 0 2}

private def slitLeft : Set (WithLp 1 (ℝ × ℝ)) :=
  {p | p.fst ∈ Ioo (-2) 0 ∧ p.snd ∈ Ioo (-2) 2}

private def slitBot : Set (WithLp 1 (ℝ × ℝ)) :=
  {p | p.fst ∈ Ioo (-2) 2 ∧ p.snd ∈ Ioo (-2) 0}

private lemma slitSquare_eq_union : slitSquare = slitTop ∪ slitLeft ∪ slitBot := by
  ext p
  simp only [slitSquare, slitTop, slitLeft, slitBot, mem_union, mem_ofPred_eq, mem_Ioo]
  constructor
  · rintro ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩, hnot⟩
    rcases lt_trichotomy p.snd 0 with hy_neg | hy_zero | hy_pos
    · exact Or.inr ⟨⟨hx0, hx1⟩, ⟨hy0, hy_neg⟩⟩
    · refine Or.inl (Or.inr ⟨⟨hx0, ?_⟩, ⟨hy0, hy1⟩⟩)
      by_contra hx_nonneg
      exact hnot ⟨not_lt.1 hx_nonneg, hy_zero⟩
    · exact Or.inl (Or.inl ⟨⟨hx0, hx1⟩, ⟨hy_pos, hy1⟩⟩)
  · rintro ((⟨hx, hy⟩ | ⟨hx, hy⟩) | ⟨hx, hy⟩)
    · exact ⟨hx, ⟨by linarith [hy.1], hy.2⟩, fun h ↦ by linarith [hy.1, h.2]⟩
    · exact ⟨⟨hx.1, by linarith [hx.2]⟩, hy, fun h ↦ by linarith [hx.2, h.1]⟩
    · exact ⟨hx, ⟨hy.1, by linarith [hy.2]⟩, fun h ↦ by linarith [hy.2, h.2]⟩

private lemma isOpen_slitTop : IsOpen slitTop :=
  (isOpen_Ioo.preimage (WithLp.continuous_fst 1 ℝ ℝ)).inter
    (isOpen_Ioo.preimage (WithLp.continuous_snd 1 ℝ ℝ))

private lemma isOpen_slitLeft : IsOpen slitLeft :=
  (isOpen_Ioo.preimage (WithLp.continuous_fst 1 ℝ ℝ)).inter
    (isOpen_Ioo.preimage (WithLp.continuous_snd 1 ℝ ℝ))

private lemma isOpen_slitBot : IsOpen slitBot :=
  (isOpen_Ioo.preimage (WithLp.continuous_fst 1 ℝ ℝ)).inter
    (isOpen_Ioo.preimage (WithLp.continuous_snd 1 ℝ ℝ))

/-- `slitSquare` is an open subset of `WithLp 1 (ℝ × ℝ)`. -/
theorem isOpen_slitSquare : IsOpen slitSquare := by
  rw [slitSquare_eq_union]
  exact (isOpen_slitTop.union isOpen_slitLeft).union isOpen_slitBot

/-- `slitSquare` is bounded in `WithLp 1 (ℝ × ℝ)`. -/
theorem isBounded_slitSquare : Bornology.IsBounded slitSquare := by
  refine (Metric.isBounded_closedBall :
    Bornology.IsBounded (Metric.closedBall (0 : WithLp 1 (ℝ × ℝ)) 4)).subset fun p hp ↦ ?_
  rw [Metric.mem_closedBall, WithLp.prod_dist_eq_add (by norm_num)]
  have hx : |p.fst| ≤ 2 := abs_le.2 ⟨hp.1.1.le, hp.1.2.le⟩
  have hy : |p.snd| ≤ 2 := abs_le.2 ⟨hp.2.1.1.le, hp.2.1.2.le⟩
  norm_num [Real.dist_eq]
  linarith

private lemma convex_slitRect {a b c d : ℝ} :
    Convex ℝ {p : WithLp 1 (ℝ × ℝ) | p.fst ∈ Ioo a b ∧ p.snd ∈ Ioo c d} :=
  ((convex_Ioo a b).linear_preimage (WithLp.fstL 1 ℝ ℝ ℝ).toLinearMap).inter
    ((convex_Ioo c d).linear_preimage (WithLp.sndL 1 ℝ ℝ ℝ).toLinearMap)

/-- `slitSquare` is connected (and in fact path-connected) in `WithLp 1 (ℝ × ℝ)`. -/
theorem isConnected_slitSquare : IsConnected slitSquare := by
  rw [slitSquare_eq_union]
  have h1 : IsPathConnected slitTop := convex_slitRect.isPathConnected
    ⟨WithLp.toLp 1 (-1, 1), by norm_num [slitTop]⟩
  have h2 : IsPathConnected slitLeft := convex_slitRect.isPathConnected
    ⟨WithLp.toLp 1 (-1, 1), by norm_num [slitLeft]⟩
  have h3 : IsPathConnected slitBot := convex_slitRect.isPathConnected
    ⟨WithLp.toLp 1 (-1, -1), by norm_num [slitBot]⟩
  have h12 : IsPathConnected (slitTop ∪ slitLeft) :=
    h1.union h2 ⟨WithLp.toLp 1 (-1, 1), by norm_num [slitTop], by norm_num [slitLeft]⟩
  exact (h12.union h3 ⟨WithLp.toLp 1 (-1, -1), Or.inr (by norm_num [slitLeft]),
    by norm_num [slitBot]⟩).isConnected

private lemma slitSquareFun_eq_top {p : WithLp 1 (ℝ × ℝ)} (hp : 0 < p.snd) :
    slitSquareFun p = |p.fst - 1| + p.snd := by
  simp only [slitSquareFun, hp, ↓reduceIte]

private lemma slitSquareFun_eq_left {p : WithLp 1 (ℝ × ℝ)} (hp : p.fst < 0) :
    slitSquareFun p = 1 - p.fst + |p.snd| := by
  by_cases h1 : 0 < p.snd
  · simp only [slitSquareFun, h1, ↓reduceIte, abs_of_neg (by linarith : p.fst - 1 < 0),
      abs_of_pos h1]
    ring
  · simp only [slitSquareFun, h1, hp, ↓reduceIte]

private lemma slitSquareFun_eq_bot {p : WithLp 1 (ℝ × ℝ)} (hp : p.snd < 0) :
    slitSquareFun p = 1 + |p.fst| - p.snd := by
  by_cases h2 : p.fst < 0
  · simp only [slitSquareFun, not_lt.2 hp.le, h2, ↓reduceIte, abs_of_neg h2, abs_of_neg hp]
    ring
  · simp only [slitSquareFun, not_lt.2 hp.le, h2, ↓reduceIte, abs_of_nonneg (not_lt.1 h2)]

private lemma dist_l1_eq {p q : WithLp 1 (ℝ × ℝ)} :
    dist p q = |p.fst - q.fst| + |p.snd - q.snd| := by
  rw [WithLp.prod_dist_eq_add (by norm_num)]
  norm_num [Real.dist_eq]

private lemma lipschitzOnWith_slitTop : LipschitzOnWith 1 slitSquareFun slitTop :=
  LipschitzOnWith.mk_one fun a ha b hb ↦ by
    rw [Real.dist_eq, slitSquareFun_eq_top ha.2.1, slitSquareFun_eq_top hb.2.1, dist_l1_eq]
    have hx : |(|a.fst - 1| - |b.fst - 1|)| ≤ |a.fst - b.fst| := by
      simpa [sub_sub_sub_cancel_right] using abs_abs_sub_abs_le_abs_sub (a.fst - 1) (b.fst - 1)
    calc |(|a.fst - 1| + a.snd) - (|b.fst - 1| + b.snd)|
        = |(|a.fst - 1| - |b.fst - 1|) + (a.snd - b.snd)| := by ring_nf
      _ ≤ |(|a.fst - 1| - |b.fst - 1|)| + |a.snd - b.snd| := abs_add_le _ _
      _ ≤ |a.fst - b.fst| + |a.snd - b.snd| := add_le_add hx le_rfl

private lemma lipschitzOnWith_slitLeft : LipschitzOnWith 1 slitSquareFun slitLeft :=
  LipschitzOnWith.mk_one fun a ha b hb ↦ by
    rw [Real.dist_eq, slitSquareFun_eq_left ha.1.2, slitSquareFun_eq_left hb.1.2, dist_l1_eq]
    have hy : |(|a.snd| - |b.snd|)| ≤ |a.snd - b.snd| := abs_abs_sub_abs_le_abs_sub a.snd b.snd
    calc |(1 - a.fst + |a.snd|) - (1 - b.fst + |b.snd|)|
        = |(b.fst - a.fst) + (|a.snd| - |b.snd|)| := by ring_nf
      _ ≤ |b.fst - a.fst| + |(|a.snd| - |b.snd|)| := abs_add_le _ _
      _ ≤ |a.fst - b.fst| + |a.snd - b.snd| := add_le_add (abs_sub_comm b.fst a.fst).le hy

private lemma lipschitzOnWith_slitBot : LipschitzOnWith 1 slitSquareFun slitBot :=
  LipschitzOnWith.mk_one fun a ha b hb ↦ by
    rw [Real.dist_eq, slitSquareFun_eq_bot ha.2.2, slitSquareFun_eq_bot hb.2.2, dist_l1_eq]
    have hx : |(|a.fst| - |b.fst|)| ≤ |a.fst - b.fst| := abs_abs_sub_abs_le_abs_sub a.fst b.fst
    calc |(1 + |a.fst| - a.snd) - (1 + |b.fst| - b.snd)|
        = |(|a.fst| - |b.fst|) + (b.snd - a.snd)| := by ring_nf
      _ ≤ |(|a.fst| - |b.fst|)| + |b.snd - a.snd| := abs_add_le _ _
      _ ≤ |a.fst - b.fst| + |a.snd - b.snd| := add_le_add hx (abs_sub_comm b.snd a.snd).le

/-- `slitSquareFun` is a metric viscosity solution on the connected bounded open set `slitSquare`.
-/
theorem isMetricViscositySolutionOn_slitSquareFun :
    IsMetricViscositySolutionOn slitSquareFun slitSquare := by
  have hsub_top : slitTop ⊆ slitSquare := by
    rw [slitSquare_eq_union]; exact subset_union_left.trans subset_union_left
  have hsub_left : slitLeft ⊆ slitSquare := by
    rw [slitSquare_eq_union]; exact subset_union_right.trans subset_union_left
  have hsub_bot : slitBot ⊆ slitSquare := by rw [slitSquare_eq_union]; exact subset_union_right
  refine ⟨fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · rw [slitSquare_eq_union] at hp
    rcases hp with (hp | hp) | hp
    · exact ⟨1, slitTop, nhdsWithin_le_nhds (isOpen_slitTop.mem_nhds hp), lipschitzOnWith_slitTop⟩
    · exact ⟨1, slitLeft, nhdsWithin_le_nhds (isOpen_slitLeft.mem_nhds hp),
        lipschitzOnWith_slitLeft⟩
    · exact ⟨1, slitBot, nhdsWithin_le_nhds (isOpen_slitBot.mem_nhds hp), lipschitzOnWith_slitBot⟩
  · rw [slitSquare_eq_union] at hp
    rcases hp with (hp | hp) | hp
    · refine ennrealLocalSlopeOn_eq_one_of_ball lipschitzOnWith_slitTop
        (nhdsWithin_le_nhds (isOpen_slitTop.mem_nhds hp)) hp fun r hr ↦ ?_
      set t : ℝ := min (r / 2) (p.snd / 2)
      have ht0 : 0 < t := lt_min (half_pos hr) (half_pos hp.2.1)
      set q : WithLp 1 (ℝ × ℝ) := WithLp.toLp 1 (p.fst, p.snd - t)
      have hq_mem : q ∈ slitTop := by
        refine ⟨hp.1, ?_, ?_⟩
        · change 0 < p.snd - t; linarith [min_le_right (r / 2) (p.snd / 2)]
        · change p.snd - t < 2; linarith [hp.2.2]
      have hqp : q ≠ p := fun h ↦ by
        have hsnd : p.snd - t = p.snd := congrArg WithLp.snd h
        linarith
      refine ⟨q, ⟨hsub_top hq_mem, hqp⟩, ?_, ?_⟩
      · rw [dist_l1_eq]
        norm_num [q, abs_of_pos ht0]
        exact (min_le_left _ _).trans_lt (half_lt_self hr)
      · rw [dist_l1_eq, slitSquareFun_eq_top hp.2.1, slitSquareFun_eq_top hq_mem.2.1]
        norm_num [q, abs_of_pos ht0]
    · refine ennrealLocalSlopeOn_eq_one_of_ball lipschitzOnWith_slitLeft
        (nhdsWithin_le_nhds (isOpen_slitLeft.mem_nhds hp)) hp fun r hr ↦ ?_
      set t : ℝ := min (r / 2) ((-p.fst) / 2)
      have ht0 : 0 < t := lt_min (half_pos hr) (half_pos (neg_pos.2 hp.1.2))
      set q : WithLp 1 (ℝ × ℝ) := WithLp.toLp 1 (p.fst + t, p.snd)
      have hq_mem : q ∈ slitLeft := by
        refine ⟨⟨?_, ?_⟩, hp.2⟩
        · change -2 < p.fst + t; linarith [hp.1.1]
        · change p.fst + t < 0; linarith [min_le_right (r / 2) ((-p.fst) / 2)]
      have hqp : q ≠ p := fun h ↦ by
        have hfst : p.fst + t = p.fst := congrArg WithLp.fst h
        linarith
      refine ⟨q, ⟨hsub_left hq_mem, hqp⟩, ?_, ?_⟩
      · rw [dist_l1_eq]
        norm_num [q, abs_of_pos ht0]
        exact (min_le_left _ _).trans_lt (half_lt_self hr)
      · rw [dist_l1_eq, slitSquareFun_eq_left hp.1.2, slitSquareFun_eq_left hq_mem.1.2]
        norm_num [q, abs_of_pos ht0]
    · refine ennrealLocalSlopeOn_eq_one_of_ball lipschitzOnWith_slitBot
        (nhdsWithin_le_nhds (isOpen_slitBot.mem_nhds hp)) hp fun r hr ↦ ?_
      set t : ℝ := min (r / 2) ((-p.snd) / 2)
      have ht0 : 0 < t := lt_min (half_pos hr) (half_pos (neg_pos.2 hp.2.2))
      set q : WithLp 1 (ℝ × ℝ) := WithLp.toLp 1 (p.fst, p.snd + t)
      have hq_mem : q ∈ slitBot := by
        refine ⟨hp.1, ?_, ?_⟩
        · change -2 < p.snd + t; linarith [hp.2.1]
        · change p.snd + t < 0; linarith [min_le_right (r / 2) ((-p.snd) / 2)]
      have hqp : q ≠ p := fun h ↦ by
        have hsnd : p.snd + t = p.snd := congrArg WithLp.snd h
        linarith
      refine ⟨q, ⟨hsub_bot hq_mem, hqp⟩, ?_, ?_⟩
      · rw [dist_l1_eq]
        norm_num [q, abs_of_pos ht0]
        exact (min_le_left _ _).trans_lt (half_lt_self hr)
      · rw [dist_l1_eq, slitSquareFun_eq_bot hp.2.2, slitSquareFun_eq_bot hq_mem.2.2]
        norm_num [q, abs_of_pos ht0]

/-- Across the slit, `slitSquareFun` violates global `1`-Lipschitz continuity on `slitSquare`. -/
theorem not_lipschitzOnWith_slitSquareFun :
    ¬ LipschitzOnWith 1 slitSquareFun slitSquare := by
  intro hlip
  let a : WithLp 1 (ℝ × ℝ) := WithLp.toLp 1 (1, -1 / 2)
  let b : WithLp 1 (ℝ × ℝ) := WithLp.toLp 1 (1, 1 / 2)
  have ha : a ∈ slitSquare := by norm_num [slitSquare, a]
  have hb : b ∈ slitSquare := by norm_num [slitSquare, b]
  have hd := hlip.dist_le_mul a ha b hb
  rw [NNReal.coe_one, one_mul, dist_l1_eq, Real.dist_eq, slitSquareFun_eq_bot (by norm_num [a]),
    slitSquareFun_eq_top (by norm_num [b])] at hd
  norm_num [a, b] at hd

/-- The global slope of `slitSquareFun` at `(1, -1 / 2)` exceeds `1` across the slit. -/
theorem globalSlopeOn_slitSquareFun_ne_one :
    globalSlopeOn slitSquareFun slitSquare (WithLp.toLp 1 (1, -1 / 2)) ≠ 1 := by
  rw [ne_eq, globalSlopeOn_eq_one_iff]
  intro heq
  let a : WithLp 1 (ℝ × ℝ) := WithLp.toLp 1 (1, -1 / 2)
  let b : WithLp 1 (ℝ × ℝ) := WithLp.toLp 1 (1, 1 / 2)
  have hb_mem : b ∈ slitSquare \ {a} := ⟨by norm_num [slitSquare, b], fun h ↦ by
    have := congrArg WithLp.snd h; norm_num [a, b] at this⟩
  have hle := (le_biSup (fun x ↦ ENNReal.ofReal (slitSquareFun a - slitSquareFun x) / edist a x)
    hb_mem).trans_eq (ennrealGlobalSlopeOn_def slitSquareFun slitSquare a ▸ heq)
  rw [slitSquareFun_eq_bot (by norm_num [a]), slitSquareFun_eq_top (by norm_num [b]), edist_dist,
    dist_l1_eq] at hle
  norm_num [a, b] at hle

/-- At `(1, -1 / 2) ∈ slitSquare`, the unit sphere meets `(1, 1 / 2) ∈ slitSquare` across the slit
and violates the unlocalized sphere-infimum identity. -/
theorem slitSquareFun_sphere_ne :
    slitSquareFun (WithLp.toLp 1 (1, -1 / 2)) ≠
      ⨅ x : Metric.sphere (WithLp.toLp 1 (1, -1 / 2)) 1,
        slitSquareFun x.1 + dist x.1 (WithLp.toLp 1 (1, -1 / 2)) := by
  let a : WithLp 1 (ℝ × ℝ) := WithLp.toLp 1 (1, -1 / 2)
  let b : WithLp 1 (ℝ × ℝ) := WithLp.toLp 1 (1, 1 / 2)
  have hb_sph : b ∈ Metric.sphere a 1 := by
    rw [Metric.mem_sphere, dist_l1_eq]; norm_num [a, b]
  have hbdd : BddBelow (Set.range fun x : Metric.sphere a 1 ↦ slitSquareFun x.1 + dist x.1 a) := by
    refine ⟨-3 / 2, fun _ ⟨⟨x, hx⟩, heq⟩ ↦ heq ▸ ?_⟩
    have hdx : dist x a = 1 := Metric.mem_sphere.1 hx
    have hl1 : |x.fst - 1| + |x.snd + 1 / 2| = 1 := by
      have h1 := hdx
      rw [dist_l1_eq] at h1
      simpa [a, show x.snd - (-1 / 2 : ℝ) = x.snd + 1 / 2 by ring] using h1
    have hx_le : |x.fst| ≤ 2 := by
      have : |x.fst - 1| ≤ 1 := by linarith [abs_nonneg (x.snd + 1 / 2)]
      linarith [abs_sub_abs_le_abs_sub x.fst 1, show |(1 : ℝ)| = 1 by norm_num]
    have hy_le : |x.snd| ≤ 3 / 2 := by
      have : |x.snd + 1 / 2| ≤ 1 := by linarith [abs_nonneg (x.fst - 1)]
      rw [abs_le]
      exact ⟨by linarith [(abs_le.1 this).1], by linarith [(abs_le.1 this).2]⟩
    dsimp only
    rw [hdx]
    dsimp only [slitSquareFun]
    split_ifs <;> linarith [abs_nonneg (x.fst - 1), abs_nonneg x.fst, abs_nonneg x.snd,
      (abs_le.1 hx_le).1, (abs_le.1 hx_le).2, (abs_le.1 hy_le).1, (abs_le.1 hy_le).2]
  have hci := ciInf_le hbdd ⟨b, hb_sph⟩
  dsimp only at hci
  rw [Metric.mem_sphere.1 hb_sph, slitSquareFun_eq_top (by norm_num [b])] at hci
  rw [slitSquareFun_eq_bot (by norm_num [a])]
  norm_num [a, b] at hci ⊢
  linarith

end SlitSquare

/-! ### Non-Vacuity Witness for Pointwise Infimum Stability -/

section NonVacuity

private lemma isMetricViscositySolution_linear_neg :
    IsMetricViscositySolution (fun x : ℝ ↦ -x) := by
  have hlip : LipschitzWith 1 (fun x : ℝ ↦ -x) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by simp [Real.dist_eq]
  refine ⟨(locallyLipschitzWithOneOn_of_lipschitzOnWith isOpen_univ
    hlip.lipschitzOnWith).locallyLipschitzOn, fun y _ ↦ ?_⟩
  refine ennrealLocalSlopeOn_eq_one_of_ball hlip.lipschitzOnWith
    (nhdsWithin_le_nhds univ_mem) (mem_univ y) fun r hr ↦ ?_
  refine ⟨y + r / 2, ⟨mem_univ _, ne_of_gt (by linarith)⟩, ?_, ?_⟩
  · rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hr)]; exact half_lt_self hr
  · rw [Real.dist_eq, sub_add_cancel_left, abs_neg, abs_of_pos (half_pos hr)]; linarith

private lemma isMetricViscositySolution_linear_pos :
    IsMetricViscositySolution (fun x : ℝ ↦ x) := by
  have hlip : LipschitzWith 1 (fun x : ℝ ↦ x) := LipschitzWith.id
  refine ⟨(locallyLipschitzWithOneOn_of_lipschitzOnWith isOpen_univ
    hlip.lipschitzOnWith).locallyLipschitzOn, fun y _ ↦ ?_⟩
  refine ennrealLocalSlopeOn_eq_one_of_ball hlip.lipschitzOnWith
    (nhdsWithin_le_nhds univ_mem) (mem_univ y) fun r hr ↦ ?_
  refine ⟨y - r / 2, ⟨mem_univ _, ne_of_lt (by linarith)⟩, ?_, ?_⟩
  · rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hr)]; exact half_lt_self hr
  · rw [Real.dist_eq, sub_sub_cancel, abs_of_pos (half_pos hr)]

/-- Concrete non-vacuity witness on `ℝ`: the non-smooth function `x ↦ -|x|` is the pointwise
infimum of `x ↦ x` and `x ↦ -x`, and is a metric viscosity solution on `ℝ`. -/
theorem isMetricViscositySolution_neg_abs : IsMetricViscositySolution (fun x : ℝ ↦ -|x|) := by
  let S : Set (ℝ → ℝ) := {fun x : ℝ ↦ x, fun x : ℝ ↦ -x}
  refine isMetricViscositySolutionOn_iInf isOpen_univ (S := S)
    ⟨fun x ↦ x, mem_insert _ _⟩ ?_ ?_ ?_
  · rintro f (rfl | rfl)
    · exact isMetricViscositySolution_linear_pos
    · exact isMetricViscositySolution_linear_neg
  · intro y _
    refine ⟨-|y|, by
      rintro _ ⟨f, (rfl | rfl), rfl⟩; exacts [neg_abs_le y, neg_le_neg (le_abs_self y)]⟩
  · intro y _
    have : Nonempty S := ⟨⟨fun x ↦ x, mem_insert _ _⟩⟩
    have hbdd : BddBelow (Set.range fun f : S ↦ f.1 y) := by
      refine ⟨-|y|, ?_⟩
      rintro _ ⟨f, rfl⟩
      dsimp only
      rcases mem_insert_iff.1 f.2 with h | h
      · rw [h]; exact neg_abs_le y
      · rw [mem_singleton_iff.1 h]; exact neg_le_neg (le_abs_self y)
    refine le_antisymm (le_ciInf fun f ↦ ?_) ?_
    · rcases mem_insert_iff.1 f.2 with h | h
      · rw [h]; exact neg_abs_le y
      · rw [mem_singleton_iff.1 h]; exact neg_le_neg (le_abs_self y)
    · rcases le_total y 0 with hy0 | hy0
      · rw [abs_of_nonpos hy0, neg_neg]
        exact ciInf_le hbdd ⟨fun x ↦ x, mem_insert _ _⟩
      · rw [abs_of_nonneg hy0]
        exact ciInf_le hbdd ⟨fun x ↦ -x, mem_insert_of_mem _ (mem_singleton _)⟩

end NonVacuity

end Papers.arxiv_2311_10618
