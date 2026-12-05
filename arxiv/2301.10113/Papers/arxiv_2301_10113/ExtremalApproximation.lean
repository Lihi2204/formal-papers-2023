module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mads Stehr, Anders Rønn-Nielsen, "Extremes
   of regularly varying stochastic volatility fields", arXiv:2301.10113v1,
   https://arxiv.org/abs/2301.10113v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_10113.ModelAssumptions

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# Extremal Tail, Exponential, and Mixing Approximations (Appendix C, Lemmas 12–14)

Formalizes Appendix C Lemmas 12–14 (`\label{lem:tailapprox}`, and
`\label{lem:approxmixing}`) of Mads Stehr and Anders Rønn-Nielsen, *Extremes of regularly varying
stochastic volatility fields* (`arXiv:2301.10113v1`).
-/

public section

open Filter Function MeasureTheory PaperLib.MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Pointwise symmDiff Topology

namespace Papers.arxiv_2301_10113

/-! ### 1. Model Functoriality and Enclosing Averaging Box -/

section EnclosingBox

variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}

private lemma measureReal_le_one_prob {P : Measure Ω} [IsProbabilityMeasure P] (E : Set Ω) :
    P.real E ≤ 1 :=
  (measureReal_mono (Set.subset_univ E) (measure_ne_top P _)).trans_eq (by simp)

private lemma eventually_pos_rightTail_Z {P : Measure Ω} {D : ℕ → Finset (Fin d → ℤ)}
    {Z : (Fin d → ℤ) → Ω → ℝ} {a : ℕ → ℝ} {α x : ℝ} (hx : 0 < x)
    (ha_x : Tendsto (fun n ↦ ((D n).card : ℝ) * P.real {ω | a n * x < Z 0 ω})
      atTop (𝓝 (x ^ (-α)))) :
    ∀ᶠ n in atTop, 0 < P.real {ω | a n * x < Z 0 ω} :=
  (ha_x.eventually (Ioi_mem_nhds (Real.rpow_pos_of_pos hx (-α)))).mono fun _ hn ↦
    by_contra fun hle ↦ by
      rw [le_antisymm (not_lt.mp hle) measureReal_nonneg, mul_zero] at hn; exact lt_irrefl 0 hn

/-- Composing the volatility field `Y` with a measurable function `g` of linear growth preserves
`SatisfiesSVFieldAssumptions`. -/
theorem SatisfiesSVFieldAssumptions.comp_Y {P : Measure Ω} {D : ℕ → Finset (Fin d → ℤ)}
    {t_seq : ℕ → Fin d → ℕ} {lo : LinearOrder (Fin d → ℤ)} {Y Z : (Fin d → ℤ) → Ω → ℝ}
    {Zt : ℕ → (Fin d → ℤ) → Ω → ℝ} {α p : ℝ} {Θt : ℕ → ∀ m : ℕ, Measure (CubeSphere d m)}
    {Cplus Cminus : ℕ → ℝ}
    (h : SatisfiesSVFieldAssumptions P D t_seq lo Y Z Zt α p Θt Cplus Cminus)
    {g : ℝ → ℝ} (hg : Measurable g) {C : ℝ} (hC : 0 ≤ C) (hbd : ∀ r, |g r| ≤ C * |r|) :
    SatisfiesSVFieldAssumptions P D t_seq lo (fun v ω ↦ g (Y v ω)) Z Zt α p Θt Cplus Cminus := by
  obtain ⟨γ, hαγ, hYγ⟩ := h.exists_moment_Y
  have hmom : Integrable (fun ω ↦ |g (Y 0 ω)| ^ γ) P :=
    (hYγ.const_mul (C ^ γ)).mono'
      ((hg.comp_aemeasurable (h.stationary_Y.aemeasurable 0)).norm.pow_const γ).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
          ← Real.mul_rpow hC (abs_nonneg _)]
        exact Real.rpow_le_rpow (abs_nonneg _) (hbd _) (h.pos_alpha.trans hαγ).le)
  have hfm : fieldMap (fun v ω ↦ g (Y v ω)) = (fun x v ↦ g (x v)) ∘ fieldMap Y := by
    ext ω v; simp [fieldMap_apply]
  exact { h with
    stationary_Y := h.stationary_Y.comp_measurable hg
    indep_Y := hfm ▸ h.indep_Y.comp
      (measurable_pi_iff.mpr fun v ↦ hg.comp (measurable_pi_apply v)) measurable_id
    exists_moment_Y := ⟨γ, hαγ, hmom⟩ }

private lemma card_Icc_symmDiff_single_le {a b : Fin d → ℤ} (hab : a ≤ b) (l₀ : Fin d) :
    ((Finset.Icc a b ∆ ((Pi.single l₀ (1 : ℤ) : Fin d → ℤ) +ᵥ Finset.Icc a b)).card : ℝ) ≤
      2 * ((Finset.Icc a b).card : ℝ) / ((b l₀ + 1 - a l₀ : ℤ) : ℝ) := by
  classical
  let s := Finset.Icc a b; let sv := (Pi.single l₀ (1 : ℤ) : Fin d → ℤ) +ᵥ s
  have hmem_sv (u : Fin d → ℤ) : u ∈ sv ↔ u - Pi.single l₀ 1 ∈ s := by
    simp only [sv, Finset.mem_vadd_finset, vadd_eq_add]
    exact ⟨fun ⟨w, hw, hwu⟩ ↦ by simpa [← hwu] using hw, fun hu ↦ ⟨u - Pi.single l₀ 1, hu, by abel⟩⟩
  let F₁ := Finset.Icc a (Function.update b l₀ (a l₀))
  let F₂ := Finset.Icc (Function.update a l₀ (b l₀ + 1)) (Function.update b l₀ (b l₀ + 1))
  have hsub1 : s \ sv ⊆ F₁ := fun u hu ↦ by
    obtain ⟨hus, hunsv⟩ := Finset.mem_sdiff.mp hu; obtain ⟨ha, hb⟩ := Finset.mem_Icc.mp hus
    refine Finset.mem_Icc.mpr ⟨ha, fun l ↦ ?_⟩
    by_cases hl : l = l₀
    · subst hl; rw [Function.update_self]; by_contra hgt; have hgt' : a l < u l := not_le.mp hgt
      apply hunsv; rw [hmem_sv]; refine Finset.mem_Icc.mpr ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;>
        (by_cases hi : i = l
         · subst hi; simp only [Pi.sub_apply, Pi.single_apply, ↓reduceIte]
           have hbi := Pi.le_def.mp hb i; omega
         · simp only [Pi.sub_apply, Pi.single_apply, hi, ↓reduceIte, sub_zero]
           first | exact Pi.le_def.mp ha i | exact Pi.le_def.mp hb i)
    · rw [Function.update_of_ne hl]; exact Pi.le_def.mp hb l
  have hsub2 : sv \ s ⊆ F₂ := fun u hu ↦ by
    obtain ⟨husv, huns⟩ := Finset.mem_sdiff.mp hu
    obtain ⟨ha, hb⟩ := Finset.mem_Icc.mp ((hmem_sv u).mp husv)
    have ha' := Pi.le_def.mp ha; have hb' := Pi.le_def.mp hb
    have hu_eq : u l₀ = b l₀ + 1 := by
      have ha₀ : a l₀ ≤ u l₀ - 1 := by simpa [Pi.sub_apply, Pi.single_apply] using ha' l₀
      have hb₀ : u l₀ - 1 ≤ b l₀ := by simpa [Pi.sub_apply, Pi.single_apply] using hb' l₀
      by_contra hne; apply huns; refine Finset.mem_Icc.mpr ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;>
        (by_cases hi : i = l₀
         · subst hi; dsimp only; omega
         · first | simpa [Pi.sub_apply, Pi.single_apply, hi] using ha' i
                 | simpa [Pi.sub_apply, Pi.single_apply, hi] using hb' i)
    refine Finset.mem_Icc.mpr ⟨fun l ↦ ?_, fun l ↦ ?_⟩ <;>
      (by_cases hl : l = l₀
       · subst hl; simp [hu_eq]
       · rw [Function.update_of_ne hl]
         first | simpa [Pi.sub_apply, Pi.single_apply, hl] using ha' l
               | simpa [Pi.sub_apply, Pi.single_apply, hl] using hb' l)
  have hlen_pos : (0 : ℤ) < b l₀ + 1 - a l₀ := by have := Pi.le_def.mp hab l₀; omega
  have hcard_face {a' b' : Fin d → ℤ} (h0 : b' l₀ + 1 - a' l₀ = 1)
      (hother : ∀ l ≠ l₀, b' l + 1 - a' l = b l + 1 - a l) :
      ((Finset.Icc a' b').card : ℝ) * ((b l₀ + 1 - a l₀ : ℤ) : ℝ) = (s.card : ℝ) := by
    have hnat : (Finset.Icc a' b').card * (b l₀ + 1 - a l₀).toNat = s.card := by
      rw [Pi.card_Icc, Pi.card_Icc, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l₀),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l₀), Int.card_Icc, Int.card_Icc,
        h0, show (1 : ℤ).toNat = 1 by rfl, one_mul, mul_comm]
      exact congrArg _ (Finset.prod_congr rfl fun l hl ↦ by
        rw [Int.card_Icc, Int.card_Icc, hother l (Finset.mem_erase.mp hl).1])
    have hcast := congrArg (Nat.cast (R := ℝ)) hnat
    rwa [Nat.cast_mul, show ((b l₀ + 1 - a l₀).toNat : ℝ) = ((b l₀ + 1 - a l₀ : ℤ) : ℝ) by
      exact_mod_cast Int.toNat_of_nonneg hlen_pos.le] at hcast
  have hF1 := hcard_face (a' := a) (b' := Function.update b l₀ (a l₀)) (by simp)
    fun l hl ↦ by simp [Function.update_of_ne hl]
  have hF2 := hcard_face (a' := Function.update a l₀ (b l₀ + 1))
    (b' := Function.update b l₀ (b l₀ + 1)) (by simp) fun l hl ↦ by simp [Function.update_of_ne hl]
  have hlenR : (0 : ℝ) < ((b l₀ + 1 - a l₀ : ℤ) : ℝ) := by exact_mod_cast hlen_pos
  have hsd : (s ∆ sv).card ≤ F₁.card + F₂.card := by
    rw [symmDiff_def]; exact (Finset.card_union_le _ _).trans
      (Nat.add_le_add (Finset.card_le_card hsub1) (Finset.card_le_card hsub2))
  rw [le_div_iff₀ hlenR]
  have hsdR : ((s ∆ sv).card : ℝ) ≤ F₁.card + F₂.card := by exact_mod_cast hsd
  nlinarith

/-- Under `IsBoxApproxGeometry`, there exists a sequence of monotone lattice rectangles `B n`
which is a pointwise averaging sequence, satisfies `|B n| ≤ C * |D n|`, and eventually contains
both `gridBox z` and `neighborBoxUnion z` for every `z ∈ outerBoxIndices (t_seq n) (x_seq n) (D n)`.
-/
theorem exists_enclosing_averagingBox [NeZero d] {D : ℕ → Finset (Fin d → ℤ)}
    {t_seq : ℕ → Fin d → ℕ} {x_seq : ℕ → Fin d → ℝ}
    (hgeom : IsBoxApproxGeometry D t_seq x_seq) :
    ∃ (B : ℕ → Finset (Fin d → ℤ)) (C : ℝ), 0 < C ∧
      IsPointwiseAveragingSetSeq.{0, 0} Measure.count (fun n ↦ (B n : Set (Fin d → ℤ))) ∧
      (∀ n, ((B n).card : ℝ) ≤ C * ((D n).card : ℝ)) ∧
      (∀ᶠ n in atTop, ∀ z ∈ outerBoxIndices (t_seq n) (x_seq n) (D n),
        gridBox (t_seq n) (x_seq n) z ⊆ B n ∧ neighborBoxUnion (t_seq n) (x_seq n) z ⊆ B n) := by
  have ht_pos := (isBoxApproxGeometry_iff.mp hgeom).2.1
  have ht_top := tendstoCoordAtTop_iff.mp (isBoxApproxGeometry_iff.mp hgeom).2.2.2.1
  rcases isRegularLatticeSeq_iff.mp (isBoxApproxGeometry_iff.mp hgeom).1 with
    ⟨a, b, c, hc_pos, hab, hmono, hsub, hreg, _⟩
  let a' (n : ℕ) (l : Fin d) : ℤ := 3 * a n l - 2 * b n l - 2
  let b' (n : ℕ) (l : Fin d) : ℤ := 3 * b n l - 2 * a n l + 2
  let B (n : ℕ) : Finset (Fin d → ℤ) := Finset.Icc (a' n) (b' n)
  have hab' : ∀ n, a' n ≤ b' n := fun n l ↦ by have := Pi.le_def.mp (hab n) l; dsimp [a', b']; omega
  have hmono' : Monotone B := fun m n hmn u hu ↦ by
    have ham := Pi.le_def.mp (Finset.mem_Icc.mp (hmono hmn (Finset.left_mem_Icc.mpr (hab m)))).1
    have hbm := Pi.le_def.mp (Finset.mem_Icc.mp (hmono hmn (Finset.right_mem_Icc.mpr (hab m)))).2
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hu
    refine Finset.mem_Icc.mpr ⟨fun l ↦ ?_, fun l ↦ ?_⟩ <;>
      (have := ham l; have := hbm l; have := Pi.le_def.mp h1 l; have := Pi.le_def.mp h2 l
       dsimp [a', b'] at *; omega)
  have hlen_ge : ∀ᶠ n in atTop, ∀ l, (t_seq n l : ℤ) - 1 ≤ b n l - a n l := by
    filter_upwards [hgeom.tendsto_card_atTop.eventually_gt_atTop 0,
      hgeom.tendsto_card_innerApprox_div.eventually (Ioi_mem_nhds zero_lt_one)] with n hD hgt l
    obtain ⟨_, hv₀⟩ := Finset.card_pos.mp (Nat.cast_pos.mp ((div_pos_iff_of_pos_right hD).mp hgt))
    rcases mem_innerApprox_iff.mp hv₀ with ⟨z₀, hz₀, _⟩
    have hz₀_sub := ((mem_innerBoxIndices_iff (ht_pos n)).mp hz₀).trans (hsub n)
    have hle_ep i : ⌈x_seq n i⌉ + (t_seq n i : ℤ) * z₀ i ≤
        ⌈x_seq n i⌉ + (t_seq n i : ℤ) * (z₀ i + 1) - 1 := by have := ht_pos n i; nlinarith
    have h1 := Pi.le_def.mp
      (Finset.mem_Icc.mp (hz₀_sub (gridBox_def .. ▸ Finset.left_mem_Icc.mpr hle_ep))).1 l
    have h2 := Pi.le_def.mp
      (Finset.mem_Icc.mp (hz₀_sub (gridBox_def .. ▸ Finset.right_mem_Icc.mpr hle_ep))).2 l
    nlinarith
  have hfoelner : IsAddFoelner (Fin d → ℤ) Measure.count atTop (fun n ↦ (B n : Set (Fin d → ℤ))) :=
    isAddFoelner_fin_int_of_tendsto_single_finset B
      (Eventually.of_forall fun n ↦ ⟨a' n, Finset.left_mem_Icc.mpr (hab' n)⟩) fun l ↦ by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop
          ((ht_top l).const_mul_atTop (by norm_num : (0 : ℝ) < 5)))
        (Eventually.of_forall fun _ ↦ by positivity) ?_
      filter_upwards [hlen_ge] with n hln
      have hBpos : (0 : ℝ) < (B n).card := Nat.cast_pos.mpr
        (Finset.card_pos.mpr ⟨a' n, Finset.left_mem_Icc.mpr (hab' n)⟩)
      have hlen_eq : ((b' n l + 1 - a' n l : ℤ) : ℝ) = 5 * ((b n l + 1 - a n l : ℤ) : ℝ) := by
        dsimp [a', b']; push_cast; ring
      have ht_le : (t_seq n l : ℝ) ≤ ((b n l + 1 - a n l : ℤ) : ℝ) := by
        exact_mod_cast (show (t_seq n l : ℤ) ≤ b n l + 1 - a n l by have := hln l; omega)
      have h5t : (0 : ℝ) < 5 * (t_seq n l : ℝ) := by have := ht_pos n l; positivity
      rw [div_le_iff₀ hBpos]; refine (card_Icc_symmDiff_single_le (hab' n) l).trans ?_
      rw [hlen_eq, mul_div_right_comm]
      exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left zero_le_two h5t
        (by linarith)) hBpos.le).trans_eq (by rw [div_mul_eq_mul_div])
  refine ⟨B, (5 : ℝ) ^ d * c, by positivity,
    isPointwiseAveragingSetSeq_of_regular_isAddFoelner B hab' hmono' (fun _ ↦ Subset.rfl)
      (fun _ ↦ by rw [one_mul]) hfoelner, fun n ↦ ?_, ?_⟩
  · have hcardB : (B n).card = 5 ^ d * (Finset.Icc (a n) (b n)).card := by
      rw [Pi.card_Icc, Pi.card_Icc, show (5 : ℕ) ^ d = ∏ _ : Fin d, 5 by simp,
        ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun l _ ↦ by
        have := Pi.le_def.mp (hab n) l; rw [Int.card_Icc, Int.card_Icc,
          show b' n l + 1 - a' n l = 5 * (b n l + 1 - a n l) by dsimp [a', b']; omega,
          Int.toNat_mul (by norm_num) (by omega)]; rfl
    rw [hcardB, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hreg n) (by positivity)
  · filter_upwards [hlen_ge] with n hln z hz
    obtain ⟨w, hw⟩ := mem_outerBoxIndices_iff.mp hz; obtain ⟨hwJ, hwD⟩ := Finset.mem_inter.mp hw
    have hw_ab := Finset.mem_Icc.mp (hsub n hwD)
    have hbox_sub (z' : Fin d → ℤ) (hzz' : ∀ l, |z' l - z l| ≤ 1) :
        gridBox (t_seq n) (x_seq n) z' ⊆ B n := fun u hu ↦ by
      have huJ := mem_gridBox_iff_int.mp hu; have hwJ' := mem_gridBox_iff_int.mp hwJ
      refine Finset.mem_Icc.mpr ⟨fun l ↦ ?_, fun l ↦ ?_⟩ <;>
        (have := hzz' l; rw [abs_le] at this; have := huJ l; have := hwJ' l
         have := Pi.le_def.mp hw_ab.1 l; have := Pi.le_def.mp hw_ab.2 l; have := hln l
         have := Pi.le_def.mp (hab n) l; have := ht_pos n l; dsimp [a', b']; nlinarith)
    exact ⟨hbox_sub z fun l ↦ by simp, fun u hu ↦
      let ⟨w', hw', huw'⟩ := mem_neighborBoxUnion_iff.mp hu
      hbox_sub w' (mem_neighborBoxIndices_iff.mp hw').2 huw'⟩

/-- Summing a nonnegative function over `B z ⊆ neighborBoxUnion t x z` across `z ∈ S` is bounded
by `(3^d - 1)` times the sum over any enclosing finset `Benc` containing all `neighborBoxUnion z`.
-/
theorem sum_neighborBoxUnion_le_enclosing (t : Fin d → ℕ) (x : Fin d → ℝ)
    (S Benc : Finset (Fin d → ℤ)) (B : (Fin d → ℤ) → Finset (Fin d → ℤ))
    (hB : ∀ z ∈ S, B z ⊆ neighborBoxUnion t x z)
    (hBenc : ∀ z ∈ S, neighborBoxUnion t x z ⊆ Benc)
    {f : (Fin d → ℤ) → ℝ} (hf : ∀ v, 0 ≤ f v) :
    ∑ z ∈ S, ∑ v ∈ B z, f v ≤ ((3 : ℝ) ^ d - 1) * ∑ v ∈ Benc, f v := by
  classical
  have hdisj := pairwise_disjoint_gridBox t x
  have h1 : ∑ z ∈ S, ∑ v ∈ B z, f v ≤
      ∑ e ∈ neighborBoxIndices (0 : Fin d → ℤ), ∑ z ∈ S, ∑ v ∈ gridBox t x (z + e), f v := by
    rw [Finset.sum_comm]; refine Finset.sum_le_sum fun z hz ↦ ?_
    refine (Finset.sum_le_sum_of_subset_of_nonneg (hB z hz) fun _ _ _ ↦ hf _).trans_eq ?_
    rw [neighborBoxUnion_def, Finset.sum_biUnion fun _ _ _ _ hne ↦ hdisj hne]
    have hbij : neighborBoxIndices z = (neighborBoxIndices (0 : Fin d → ℤ)).image (z + ·) := by
      ext w; simp only [mem_neighborBoxIndices_iff, Finset.mem_image]
      exact ⟨fun ⟨hne, hle⟩ ↦ ⟨w - z, ⟨sub_ne_zero.mpr hne, fun l ↦ by simpa using hle l⟩,
        add_sub_cancel z w⟩, fun ⟨e, ⟨hne, hle⟩, h⟩ ↦ h ▸ ⟨by simpa using hne,
          fun l ↦ by simpa using hle l⟩⟩
    rw [hbij, Finset.sum_image fun _ _ _ _ heq ↦ add_left_cancel heq]
  refine h1.trans ?_
  calc _ ≤ ∑ _e ∈ neighborBoxIndices (0 : Fin d → ℤ), ∑ v ∈ Benc, f v :=
        Finset.sum_le_sum fun e he ↦ by
          have hbiU : S.biUnion (fun z ↦ gridBox t x (z + e)) ⊆ Benc := fun u hu ↦ by
            obtain ⟨z, hz, huz⟩ := Finset.mem_biUnion.mp hu
            have hze : z + e ∈ neighborBoxIndices z := by
              rw [mem_neighborBoxIndices_iff] at he ⊢
              exact ⟨by simpa using he.1, fun l ↦ by simpa using he.2 l⟩
            exact hBenc z hz (mem_neighborBoxUnion_iff.mpr ⟨z + e, hze, huz⟩)
          rw [← Finset.sum_biUnion fun _ _ _ _ hne ↦ hdisj fun heq ↦ hne (add_right_cancel heq)]
          exact Finset.sum_le_sum_of_subset_of_nonneg hbiU fun _ _ _ ↦ hf _
    _ = ((3 : ℝ) ^ d - 1) * ∑ v ∈ Benc, f v := by
        rw [Finset.sum_const, nsmul_eq_mul, card_neighborBoxIndices,
          Nat.cast_sub (Nat.one_le_pow d 3 (by norm_num))]; push_cast; rfl

private lemma integrable_abs_pow_add_one {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : (Fin d → ℤ) → Ω → ℝ} {γ : ℝ} (hY : IsStationaryField P Y)
    (hYγ : Integrable (fun ω ↦ |Y 0 ω| ^ γ) P) :
    Integrable (fun y : (Fin d → ℤ) → ℝ ↦ |y 0| ^ γ + 1) (fieldLaw P Y) := by
  rw [fieldLaw_def]
  exact (integrable_map_measure
    (((measurable_pi_apply 0).norm.pow_const γ).add measurable_const).aestronglyMeasurable
    hY.aemeasurable_fieldMap).mpr ((hYγ.add (integrable_const 1)).congr
      (Eventually.of_forall fun _ ↦ by simp [fieldMap_apply]))

private lemma mul_sum_le_avg_bound {ι : Type*} {B : Finset ι} {C Dcard p coeff : ℝ}
    (hBp : (0 : ℝ) < B.card) (hB_card : (B.card : ℝ) ≤ C * Dcard)
    (hp : 0 ≤ p) (hcoeff : 0 ≤ coeff) {f : ι → ℝ} (hf : ∀ v ∈ B, 0 ≤ f v) :
    p * (coeff * ∑ v ∈ B, f v) ≤
      coeff * C * (Dcard * p) * ((B.card : ℝ)⁻¹ * ∑ v ∈ B, f v) := by
  have hS : 0 ≤ (B.card : ℝ)⁻¹ * ∑ v ∈ B, f v := mul_nonneg (by positivity) (Finset.sum_nonneg hf)
  calc _ = coeff * ((B.card : ℝ) * p) * ((B.card : ℝ)⁻¹ * ∑ v ∈ B, f v) := by field_simp [hBp.ne']
    _ ≤ coeff * (C * Dcard * p) * ((B.card : ℝ)⁻¹ * ∑ v ∈ B, f v) := by gcongr
    _ = _ := by ring

/-- For a stationary field `R` with a Potter tail-ratio bound and an enclosing averaging box `B`,
the sum `∑ v ∈ B n, P(y_v R_v > a_n x)` is eventually bounded for almost all `y` and all `x > 0`.
-/
theorem lem_enclosingBox_sum_bounded {P : Measure Ω} [IsProbabilityMeasure P]
    {D B : ℕ → Finset (Fin d → ℤ)} {C : ℝ} (_hC : 0 < C)
    (hB_avg : IsPointwiseAveragingSetSeq.{0, 0} Measure.count (fun n ↦ (B n : Set (Fin d → ℤ))))
    (hB_card : ∀ n, ((B n).card : ℝ) ≤ C * ((D n).card : ℝ))
    {Y Z R : (Fin d → ℤ) → Ω → ℝ} {a : ℕ → ℝ} {α γ : ℝ}
    (hY : IsStationaryField P Y) (hYγ : Integrable (fun ω ↦ |Y 0 ω| ^ γ) P)
    (hR : IsStationaryField P R)
    (hR_ratio : ∃ c > 0, ∃ x₀ > 0, ∀ x ≥ x₀, ∀ y : ℝ,
      P.real {ω | x < y * R 0 ω} / P.real {ω | x < Z 0 ω} ≤
        c * (|y| ^ γ + if |y| ≤ 1 then 1 else 0))
    (ha_top : Tendsto a atTop atTop)
    (ha_x : ∀ x > 0, Tendsto (fun n ↦ ((D n).card : ℝ) * P.real {ω | a n * x < Z 0 ω})
      atTop (𝓝 (x ^ (-α)))) :
    ∀ᵐ y ∂(fieldLaw P Y), ∀ x > 0,
      IsBoundedUnder (· ≤ ·) atTop
        (fun n ↦ ∑ v ∈ B n, P.real {ω | a n * x < y v * R v ω}) := by
  let _ := hY.isProbabilityMeasure_fieldLaw; obtain ⟨c, hc, x₀, _, hbd⟩ := hR_ratio
  let g₀ (y : (Fin d → ℤ) → ℝ) : ℝ := |y 0| ^ γ + 1
  filter_upwards [hB_avg.ae_tendsto_fieldShift_avg_condExp hY.isMeasurePreservingAddAction
      (integrable_abs_pow_add_one hY hYγ)] with y hy x hx
  let ub n := c * C * (((D n).card : ℝ) * P.real {ω | a n * x < Z 0 ω}) *
    (((B n).card : ℝ)⁻¹ * ∑ v ∈ B n, g₀ (fieldShift d v y))
  obtain ⟨M, hM⟩ :=
    ((tendsto_const_nhds.mul (ha_x x hx)).mul hy : Tendsto ub atTop _).isBoundedUnder_le
  refine ⟨max M 0, eventually_map.mpr ?_⟩
  filter_upwards [eventually_map.mp hM, (ha_top.atTop_mul_const hx).eventually_ge_atTop x₀,
    eventually_pos_rightTail_Z hx (ha_x x hx)] with n hMn hge hZp
  by_cases hB0 : (B n).card = 0
  · rw [Finset.card_eq_zero.mp hB0, Finset.sum_empty]; exact le_max_right M 0
  · have hBp : (0 : ℝ) < (B n).card := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hB0)
    have hsum : ∑ v ∈ B n, P.real {ω | a n * x < y v * R v ω} ≤
        P.real {ω | a n * x < Z 0 ω} * (c * ∑ v ∈ B n, g₀ (fieldShift d v y)) := by
      rw [← mul_assoc, Finset.mul_sum]; refine Finset.sum_le_sum fun v _ ↦ ?_
      rw [hR.measureReal_mul_gt_eq v (y v) (a n * x)]
      have h1 := (div_le_iff₀ hZp).mp (hbd (a n * x) hge (y v))
      have h2 : |y v| ^ γ + (if |y v| ≤ 1 then 1 else 0) ≤ g₀ (fieldShift d v y) := by
        simp only [g₀, fieldShift_apply, zero_add]; split_ifs <;> linarith
      nlinarith [mul_le_mul_of_nonneg_left h2 hc.le]
    exact (hsum.trans (mul_sum_le_avg_bound hBp (hB_card n) hZp.le hc.le
      fun _ _ ↦ by dsimp [g₀]; positivity)).trans (hMn.trans (le_max_left M 0))

end EnclosingBox

/-! ### 2. Appendix C, Lemmas 12 & 13 -/

section TailAndExpApprox

variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}

private noncomputable def tailMomentFn (γ : ℝ) (b : ℕ) (y : (Fin d → ℤ) → ℝ) : ℝ :=
  if (b : ℝ) < |y 0| then |y 0| ^ γ else 0

private lemma measurable_tailMomentFn (γ : ℝ) (b : ℕ) :
    Measurable (tailMomentFn (d := d) γ b) :=
  Measurable.ite (measurableSet_lt measurable_const (measurable_pi_apply 0).norm)
    ((measurable_pi_apply 0).norm.pow_const γ) measurable_const

private lemma tailMomentFn_nonneg (γ : ℝ) (b : ℕ) (y : (Fin d → ℤ) → ℝ) :
    0 ≤ tailMomentFn γ b y := by dsimp [tailMomentFn]; split_ifs <;> positivity

private lemma integrable_tailMomentFn {P : Measure Ω} {Y : (Fin d → ℤ) → Ω → ℝ} {γ : ℝ}
    (hY : IsStationaryField P Y) (hYγ : Integrable (fun ω ↦ |Y 0 ω| ^ γ) P) (b : ℕ) :
    Integrable (tailMomentFn (d := d) γ b) (fieldLaw P Y) := by
  rw [fieldLaw_def]
  refine (integrable_map_measure (measurable_tailMomentFn γ b).aestronglyMeasurable
    hY.aemeasurable_fieldMap).mpr (hYγ.mono'
      ((measurable_tailMomentFn γ b).comp_aemeasurable
        hY.aemeasurable_fieldMap).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_))
  rw [Function.comp_def, Real.norm_of_nonneg (tailMomentFn_nonneg γ b _)]
  dsimp [tailMomentFn]; rw [fieldMap_apply]
  split_ifs; exacts [le_rfl, Real.rpow_nonneg (abs_nonneg _) _]

private lemma ae_condExp_tailMomentFn_zero {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : (Fin d → ℤ) → Ω → ℝ} {γ : ℝ} (hY : IsStationaryField P Y)
    (hYγ : Integrable (fun ω ↦ |Y 0 ω| ^ γ) P) :
    ∀ᵐ y ∂(fieldLaw P Y), Tendsto (fun b : ℕ ↦
      (fieldLaw P Y)[tailMomentFn (d := d) γ b | strictFieldInvariantSigma d] y) atTop (𝓝 0) :=
  let _ := hY.isProbabilityMeasure_fieldLaw
  ae_tendsto_condExp_zero_of_antitone (f := tailMomentFn γ) (strictFieldInvariantSigma_le d)
    (integrable_tailMomentFn hY hYγ) (fun b ↦ Eventually.of_forall (tailMomentFn_nonneg γ b))
    (fun b ↦ Eventually.of_forall fun _ ↦ by
      dsimp [tailMomentFn]; split_ifs with h1 h2 h2
      exacts [le_rfl, (h2 (by push_cast at h1; linarith)).elim,
        Real.rpow_nonneg (abs_nonneg _) _, le_rfl])
    (Eventually.of_forall fun y ↦ let ⟨B, hB⟩ := exists_nat_gt |y 0|
      tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨B, fun b hb ↦ by
        simp [tailMomentFn, not_lt.mpr (hB.le.trans (Nat.cast_le.mpr hb))]⟩))

private lemma sum_split_abs_le {ι : Type*} (S : Finset ι) (y : ι → ℝ) (f : ι → ℝ) (b : ℝ) :
    ∑ v ∈ S, f v = (∑ v ∈ S, if |y v| ≤ b then f v else 0) +
      (∑ v ∈ S, if b < |y v| then f v else 0) := by
  rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases hle : |y v| ≤ b <;> simp [hle, not_lt.mpr, not_le.mp]

private lemma sum_le_card_mul_abs_tail {P : Measure Ω} [IsFiniteMeasure P]
    {R : (Fin d → ℤ) → Ω → ℝ} (hR : IsStationaryField P R) (S : Finset (Fin d → ℤ))
    (y : (Fin d → ℤ) → ℝ) {r b : ℝ} (hb : 0 < b) :
    ∑ v ∈ S, (if |y v| ≤ b then P.real {ω | r < y v * R v ω} else 0) ≤
      (S.card : ℝ) * P.real {ω | r / b < |R 0 ω|} := by
  rw [← nsmul_eq_mul, ← Finset.sum_const]; refine Finset.sum_le_sum fun v _ ↦ ?_
  split_ifs with hyb
  · rw [← hR.measureReal_abs_gt_eq v (r / b)]
    refine measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top P _)
    rw [Set.mem_ofPred_eq] at hω ⊢; rw [div_lt_iff₀ hb]
    calc r < y v * R v ω := hω
      _ ≤ |y v * R v ω| := le_abs_self _
      _ = |y v| * |R v ω| := abs_mul _ _
      _ ≤ b * |R v ω| := mul_le_mul_of_nonneg_right hyb (abs_nonneg _)
      _ = |R v ω| * b := mul_comm _ _
  · exact measureReal_nonneg

private lemma tsum_pow_div_le_sq {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    ∑' j : ℕ, ((j + 2 : ℕ) : ℝ)⁻¹ * u ^ (j + 2) ≤ u ^ 2 := by
  have hgeom : HasSum (fun j : ℕ ↦ (1 / 2 : ℝ) * u ^ 2 * u ^ j)
      ((1 / 2 : ℝ) * u ^ 2 * (1 - u)⁻¹) :=
    (hasSum_geometric_of_lt_one hu0 (hu1.trans_lt (by norm_num))).mul_left _
  have hle (j : ℕ) : ((j + 2 : ℕ) : ℝ)⁻¹ * u ^ (j + 2) ≤ (1 / 2 : ℝ) * u ^ 2 * u ^ j := by
    rw [pow_add, mul_comm (u ^ j) (u ^ 2), ← mul_assoc]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (sq_nonneg u))
      (pow_nonneg hu0 j)
    rw [one_div]; exact inv_anti₀ two_pos (by exact_mod_cast (show 2 ≤ j + 2 by omega))
  calc _ ≤ ∑' j : ℕ, (1 / 2 : ℝ) * u ^ 2 * u ^ j :=
        (Summable.of_nonneg_of_le (fun _ ↦ by positivity) hle hgeom.summable).tsum_le_tsum
          hle hgeom.summable
    _ = (1 / 2 : ℝ) * u ^ 2 * (1 - u)⁻¹ := hgeom.tsum_eq
    _ ≤ (1 / 2 : ℝ) * u ^ 2 * 2 := by gcongr; rw [inv_le_comm₀ (by linarith) two_pos]; linarith
    _ = u ^ 2 := by ring

section UnifiedR

variable [NeZero d] {P : Measure Ω} [IsProbabilityMeasure P]
  {D : ℕ → Finset (Fin d → ℤ)} {t_seq : ℕ → Fin d → ℕ} {x_seq : ℕ → Fin d → ℝ}
  (hgeom : IsBoxApproxGeometry D t_seq x_seq)
  {Y Z R : (Fin d → ℤ) → Ω → ℝ} {a : ℕ → ℝ} {α γ : ℝ}
  (hY : IsStationaryField P Y) (hYγ : Integrable (fun ω ↦ |Y 0 ω| ^ γ) P)
  (hR : IsStationaryField P R)
  (hR_ratio : ∃ c > 0, ∃ x₀ > 0, ∀ x ≥ x₀, ∀ y : ℝ,
    P.real {ω | x < y * R 0 ω} / P.real {ω | x < Z 0 ω} ≤
      c * (|y| ^ γ + if |y| ≤ 1 then 1 else 0))
  (hR_abs : ∀ x > 0, IsBoundedUnder (· ≤ ·) atTop
    (fun n ↦ ((D n).card : ℝ) * P.real {ω | a n * x < |R 0 ω|}))
  (ha_top : Tendsto a atTop atTop)
  (ha_x : ∀ x > 0, Tendsto (fun n ↦ ((D n).card : ℝ) * P.real {ω | a n * x < Z 0 ω})
    atTop (𝓝 (x ^ (-α))))
include hgeom hY hYγ hR hR_ratio ha_top ha_x

private lemma ae_tail_large_y_eventually_lt :
    ∀ᵐ y ∂(fieldLaw P Y), ∀ x > 0, ∀ η > 0, ∃ b : ℕ, 1 ≤ b ∧ ∀ᶠ n in atTop,
      ∑ v ∈ outerApprox (t_seq n) (x_seq n) (D n),
        (if (b : ℝ) < |y v| then P.real {ω | a n * x < y v * R v ω} else 0) < η := by
  let _ := hY.isProbabilityMeasure_fieldLaw; obtain ⟨c, _, x₀, _, hbd⟩ := hR_ratio
  filter_upwards [ae_all_iff.mpr fun b ↦
      hgeom.isPointwiseAveragingSetSeq_outerApprox.ae_tendsto_fieldShift_avg_condExp
        hY.isMeasurePreservingAddAction (integrable_tailMomentFn hY hYγ b),
    ae_condExp_tailMomentFn_zero hY hYγ] with y hy_avg hy_ce0 x hx η hη
  obtain ⟨b₀, hb₀⟩ := eventually_atTop.mp
    ((by simpa using hy_ce0.const_mul (c * x ^ (-α)) : Tendsto (fun b ↦ c * x ^ (-α) *
      (fieldLaw P Y)[tailMomentFn γ b | strictFieldInvariantSigma d] y) atTop (𝓝 0)).eventually
      (Iio_mem_nhds hη))
  let b : ℕ := max b₀ 1; have hb1 : 1 ≤ b := le_max_right _ _
  have hDp_x : Tendsto (fun n ↦ ((outerApprox (t_seq n) (x_seq n) (D n)).card : ℝ) *
      P.real {ω | a n * x < Z 0 ω}) atTop (𝓝 (x ^ (-α))) := by
    simpa using (hgeom.tendsto_card_outerApprox_div.mul (ha_x x hx)).congr'
      (hgeom.tendsto_card_atTop.eventually_gt_atTop 0 |>.mono fun n hD ↦ by field_simp [hD.ne'])
  have hB_lim : Tendsto (fun n ↦ c * (((outerApprox (t_seq n) (x_seq n) (D n)).card : ℝ) *
      P.real {ω | a n * x < Z 0 ω}) *
      (((outerApprox (t_seq n) (x_seq n) (D n)).card : ℝ)⁻¹ *
        ∑ v ∈ outerApprox (t_seq n) (x_seq n) (D n), tailMomentFn γ b (fieldShift d v y)))
      atTop (𝓝 (c * x ^ (-α) *
        (fieldLaw P Y)[tailMomentFn γ b | strictFieldInvariantSigma d] y)) :=
    (tendsto_const_nhds.mul hDp_x).mul (hy_avg b)
  refine ⟨b, hb1, ?_⟩
  filter_upwards [hgeom.tendsto_card_atTop.eventually_gt_atTop 0,
    hgeom.tendsto_card_outerApprox_div.eventually (Ioi_mem_nhds zero_lt_one),
    (ha_top.atTop_mul_const hx).eventually_ge_atTop x₀, eventually_pos_rightTail_Z hx (ha_x x hx),
    hB_lim.eventually (Iio_mem_nhds (hb₀ b (le_max_left _ _)))] with n hD_pos hDp_gt hanx hZp hB
  have hDp_pos : (0 : ℝ) < (outerApprox (t_seq n) (x_seq n) (D n)).card :=
    (div_pos_iff_of_pos_right hD_pos).mp hDp_gt
  have hle : ∑ v ∈ outerApprox (t_seq n) (x_seq n) (D n),
      (if (b : ℝ) < |y v| then P.real {ω | a n * x < y v * R v ω} else 0) ≤
      c * P.real {ω | a n * x < Z 0 ω} *
        ∑ v ∈ outerApprox (t_seq n) (x_seq n) (D n), tailMomentFn γ b (fieldShift d v y) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun v _ ↦ ?_
    simp only [tailMomentFn, fieldShift_apply, zero_add]
    split_ifs with hbv
    · rw [hR.measureReal_mul_gt_eq v (y v) (a n * x)]
      have h1 := (div_le_iff₀ hZp).mp (hbd (a n * x) hanx (y v))
      simp only [not_le.mpr ((Nat.one_le_cast.mpr hb1).trans_lt hbv), ↓reduceIte, add_zero] at h1
      linarith
    · simp
  exact (hle.trans_eq (by field_simp [hDp_pos.ne'])).trans_lt hB

include hR_abs

/-- Unified Appendix C Lemma 12 for `Q_n = outerBoxIndices`,
quantified over all asymptotically full subset families `H` inside the almost-sure event. -/
theorem lem_tailApprox_subset_outer_uniform :
    ∀ᵐ y ∂(fieldLaw P Y), ∀ x > 0, ∀ H : ℕ → (Fin d → ℤ) → Finset (Fin d → ℤ),
      (∀ n z, H n z ⊆ gridBox (t_seq n) (x_seq n) z) →
      (∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ n in atTop, ∀ z,
        ((gridBox (t_seq n) (x_seq n) z \ H n z).card : ℝ) / (coordProdNat (t_seq n) : ℝ) ≤ ε n) →
      Tendsto (fun n ↦ ∑ z ∈ outerBoxIndices (t_seq n) (x_seq n) (D n), P.real (fieldMaxGt
        (fun v ω ↦ y v * R v ω) (gridBox (t_seq n) (x_seq n) z \ H n z) (a n * x)))
        atTop (𝓝 0) := by
  have ht_pos := (isBoxApproxGeometry_iff.mp hgeom).2.1
  filter_upwards [ae_tail_large_y_eventually_lt hgeom hY hYγ hR hR_ratio ha_top ha_x]
    with y hy x hx H _ ⟨ε, hε0, hε_bd⟩
  rw [Metric.tendsto_nhds]; intro δ hδ; obtain ⟨b, _, hlarge⟩ := hy x hx (δ / 2) (half_pos hδ)
  have hb_pos : (0 : ℝ) < b := by positivity
  obtain ⟨M, hM⟩ := hR_abs (x / b) (div_pos hx hb_pos)
  have ht1_lim : Tendsto (fun n ↦ ε n * (((outerApprox (t_seq n) (x_seq n) (D n)).card : ℝ) /
      ((D n).card : ℝ)) * max M 0) atTop (𝓝 0) := by
    simpa using (hε0.mul hgeom.tendsto_card_outerApprox_div).mul_const (max M 0)
  filter_upwards [hgeom.tendsto_card_atTop.eventually_gt_atTop 0, eventually_map.mp hM,
    ht1_lim.eventually (Iio_mem_nhds (half_pos hδ)), hlarge, hε_bd]
    with n hD_pos hMn ht1 ht2 hεn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg)]
  have htp : (0 : ℝ) < coordProdNat (t_seq n) := Nat.cast_pos.mpr (coordProdNat_pos (ht_pos n))
  have hsplit : ∑ z ∈ outerBoxIndices (t_seq n) (x_seq n) (D n), P.real (fieldMaxGt
      (fun v ω ↦ y v * R v ω) (gridBox (t_seq n) (x_seq n) z \ H n z) (a n * x)) ≤
      (∑ z ∈ outerBoxIndices (t_seq n) (x_seq n) (D n), ∑ v ∈ gridBox (t_seq n) (x_seq n) z \
        H n z, if |y v| ≤ (b : ℝ) then P.real {ω | a n * x < y v * R v ω} else 0) +
      (∑ z ∈ outerBoxIndices (t_seq n) (x_seq n) (D n), ∑ v ∈ gridBox (t_seq n) (x_seq n) z \
        H n z, if (b : ℝ) < |y v| then P.real {ω | a n * x < y v * R v ω} else 0) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun _ _ ↦ (measureReal_fieldMaxGt_le P _ _ _).trans_eq
      (sum_split_abs_le _ y _ (b : ℝ))
  have hp1 : ∑ z ∈ outerBoxIndices (t_seq n) (x_seq n) (D n),
      ∑ v ∈ gridBox (t_seq n) (x_seq n) z \ H n z,
        (if |y v| ≤ (b : ℝ) then P.real {ω | a n * x < y v * R v ω} else 0) ≤
      ε n * (((outerApprox (t_seq n) (x_seq n) (D n)).card : ℝ) / ((D n).card : ℝ)) * max M 0 := by
    have hε_nn : 0 ≤ ε n := (div_nonneg (Nat.cast_nonneg _) htp.le).trans (hεn 0)
    calc _ ≤ ((outerBoxIndices (t_seq n) (x_seq n) (D n)).card : ℝ) *
            (ε n * (coordProdNat (t_seq n) : ℝ) * P.real {ω | a n * (x / b) < |R 0 ω|}) := by
          rw [← nsmul_eq_mul, ← Finset.sum_const]; refine Finset.sum_le_sum fun z _ ↦ ?_
          refine (sum_le_card_mul_abs_tail hR _ y hb_pos).trans ?_; rw [mul_div_assoc]
          exact mul_le_mul_of_nonneg_right ((div_le_iff₀ htp).mp (hεn z)) measureReal_nonneg
      _ = ε n * (((outerApprox (t_seq n) (x_seq n) (D n)).card : ℝ) / ((D n).card : ℝ)) *
            (((D n).card : ℝ) * P.real {ω | a n * (x / b) < |R 0 ω|}) := by
          rw [card_outerApprox, Nat.cast_mul]; field_simp [hD_pos.ne']
      _ ≤ _ := by gcongr; exact hMn.trans (le_max_left M 0)
  have hp2 : ∑ z ∈ outerBoxIndices (t_seq n) (x_seq n) (D n),
      ∑ v ∈ gridBox (t_seq n) (x_seq n) z \ H n z,
        (if (b : ℝ) < |y v| then P.real {ω | a n * x < y v * R v ω} else 0) ≤
      ∑ v ∈ outerApprox (t_seq n) (x_seq n) (D n),
        (if (b : ℝ) < |y v| then P.real {ω | a n * x < y v * R v ω} else 0) := by
    rw [outerApprox_def, Finset.sum_biUnion fun _ _ _ _ hne ↦
      pairwise_disjoint_gridBox (t_seq n) (x_seq n) hne]
    exact Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum_of_subset_of_nonneg
      Finset.sdiff_subset fun _ _ _ ↦ by split_ifs <;> [exact measureReal_nonneg; exact le_rfl]
  linarith

/-- Appendix C Lemma 12 for `Q_n = outerBoxIndices` and a fixed `H`. -/
theorem lem_tailApprox_subset_outer (H : ℕ → (Fin d → ℤ) → Finset (Fin d → ℤ))
    (hH : ∀ n z, H n z ⊆ gridBox (t_seq n) (x_seq n) z)
    (hε : ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ n in atTop, ∀ z,
      ((gridBox (t_seq n) (x_seq n) z \ H n z).card : ℝ) / (coordProdNat (t_seq n) : ℝ) ≤ ε n) :
    ∀ᵐ y ∂(fieldLaw P Y), ∀ x > 0, Tendsto (fun n ↦ ∑ z ∈ outerBoxIndices (t_seq n) (x_seq n) (D n),
      P.real (fieldMaxGt (fun v ω ↦ y v * R v ω) (gridBox (t_seq n) (x_seq n) z \ H n z)
        (a n * x))) atTop (𝓝 0) :=
  (lem_tailApprox_subset_outer_uniform hgeom hY hYγ hR hR_ratio hR_abs ha_top ha_x).mono
    fun _ hy x hx ↦ hy x hx H hH hε

/-- Appendix C Lemma 12 for `P_n = innerBoxIndices` and a fixed `H`. -/
theorem lem_tailApprox_subset_inner (H : ℕ → (Fin d → ℤ) → Finset (Fin d → ℤ))
    (hH : ∀ n z, H n z ⊆ gridBox (t_seq n) (x_seq n) z)
    (hε : ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ n in atTop, ∀ z,
      ((gridBox (t_seq n) (x_seq n) z \ H n z).card : ℝ) / (coordProdNat (t_seq n) : ℝ) ≤ ε n) :
    ∀ᵐ y ∂(fieldLaw P Y), ∀ x > 0, Tendsto (fun n ↦ ∑ z ∈ innerBoxIndices (t_seq n) (x_seq n) (D n),
      P.real (fieldMaxGt (fun v ω ↦ y v * R v ω) (gridBox (t_seq n) (x_seq n) z \ H n z)
        (a n * x))) atTop (𝓝 0) :=
  (lem_tailApprox_subset_outer hgeom hY hYγ hR hR_ratio hR_abs ha_top ha_x H hH hε).mono
    fun _ hy x hx ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hy x hx)
      (Eventually.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg)
      (Eventually.of_forall fun _ ↦ Finset.sum_le_sum_of_subset_of_nonneg
        (innerBoxIndices_subset_outerBoxIndices _ _ _) fun _ _ _ ↦ measureReal_nonneg)

/-- Unified Appendix C Lemma 12: boundary-shell exceedance sum
`∑_{v ∈ D_n^+ \ D_n^-} P(y_v R_v > a_n x) → 0`. -/
theorem lem_tailApprox_sdiff_sum :
    ∀ᵐ y ∂(fieldLaw P Y), ∀ x > 0, Tendsto (fun n ↦
      ∑ v ∈ outerApprox (t_seq n) (x_seq n) (D n) \ innerApprox (t_seq n) (x_seq n) (D n),
        P.real {ω | a n * x < y v * R v ω}) atTop (𝓝 0) := by
  have hdiff0 := (isBoxApproxGeometry_iff.mp hgeom).2.2.2.2.2
  filter_upwards [ae_tail_large_y_eventually_lt hgeom hY hYγ hR hR_ratio ha_top ha_x]
    with y hy x hx
  rw [Metric.tendsto_nhds]; intro δ hδ; obtain ⟨b, _, hlarge⟩ := hy x hx (δ / 2) (half_pos hδ)
  have hb_pos : (0 : ℝ) < b := by positivity
  obtain ⟨M, hM⟩ := hR_abs (x / b) (div_pos hx hb_pos)
  have ht1_lim : Tendsto (fun n ↦ ((((outerApprox (t_seq n) (x_seq n) (D n)).card : ℝ) -
      ((innerApprox (t_seq n) (x_seq n) (D n)).card : ℝ)) / ((D n).card : ℝ)) * max M 0)
      atTop (𝓝 0) := by simpa using hdiff0.mul_const (max M 0)
  filter_upwards [hgeom.tendsto_card_atTop.eventually_gt_atTop 0, eventually_map.mp hM,
    ht1_lim.eventually (Iio_mem_nhds (half_pos hδ)), hlarge] with n hD_pos hMn ht1 ht2
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg)]
  let S := outerApprox (t_seq n) (x_seq n) (D n) \ innerApprox (t_seq n) (x_seq n) (D n)
  have hS_card : (S.card : ℝ) = ((outerApprox (t_seq n) (x_seq n) (D n)).card : ℝ) -
      ((innerApprox (t_seq n) (x_seq n) (D n)).card : ℝ) := by
    rw [Finset.card_sdiff_of_subset (innerApprox_subset_outerApprox _ _ _),
      Nat.cast_sub (Finset.card_le_card (innerApprox_subset_outerApprox _ _ _))]
  have hsplit := sum_split_abs_le S y (fun v ↦ P.real {ω | a n * x < y v * R v ω}) (b : ℝ)
  have hp1 : ∑ v ∈ S, (if |y v| ≤ (b : ℝ) then P.real {ω | a n * x < y v * R v ω} else 0) ≤
      ((((outerApprox (t_seq n) (x_seq n) (D n)).card : ℝ) -
        ((innerApprox (t_seq n) (x_seq n) (D n)).card : ℝ)) / ((D n).card : ℝ)) * max M 0 := by
    rw [← hS_card]
    calc _ ≤ (S.card : ℝ) * P.real {ω | a n * (x / b) < |R 0 ω|} := by
          rw [← mul_div_assoc]; exact sum_le_card_mul_abs_tail hR S y hb_pos
      _ = ((S.card : ℝ) / ((D n).card : ℝ)) *
            (((D n).card : ℝ) * P.real {ω | a n * (x / b) < |R 0 ω|}) := by field_simp [hD_pos.ne']
      _ ≤ _ := by gcongr; exact hMn.trans (le_max_left M 0)
  have hp2 : ∑ v ∈ S, (if (b : ℝ) < |y v| then P.real {ω | a n * x < y v * R v ω} else 0) ≤
      ∑ v ∈ outerApprox (t_seq n) (x_seq n) (D n),
        (if (b : ℝ) < |y v| then P.real {ω | a n * x < y v * R v ω} else 0) :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ ↦ by
      split_ifs <;> [exact measureReal_nonneg; exact le_rfl]
  linarith

/-- Unified Appendix C Lemma 12. -/
theorem lem_tailApprox_sumDiff :
    ∀ᵐ y ∂(fieldLaw P Y), ∀ x > 0, Tendsto (fun n ↦
      (∑ v ∈ outerApprox (t_seq n) (x_seq n) (D n), P.real {ω | a n * x < y v * R v ω}) -
      (∑ v ∈ innerApprox (t_seq n) (x_seq n) (D n), P.real {ω | a n * x < y v * R v ω}))
      atTop (𝓝 0) :=
  (lem_tailApprox_sdiff_sum hgeom hY hYγ hR hR_ratio hR_abs ha_top ha_x).mono fun _ hy x hx ↦
    (hy x hx).congr fun n ↦ by
      rw [← Finset.sum_sdiff (innerApprox_subset_outerApprox (t_seq n) (x_seq n) (D n)),
        add_sub_cancel_right]

/-- Unified Appendix C Lemma 12. -/
theorem lem_tailApprox_boxSumDiff :
    ∀ᵐ y ∂(fieldLaw P Y), ∀ x > 0, Tendsto (fun n ↦
      (∑ z ∈ outerBoxIndices (t_seq n) (x_seq n) (D n), P.real (fieldMaxGt
        (fun v ω ↦ y v * R v ω) (gridBox (t_seq n) (x_seq n) z) (a n * x))) -
      (∑ z ∈ innerBoxIndices (t_seq n) (x_seq n) (D n), P.real (fieldMaxGt
        (fun v ω ↦ y v * R v ω) (gridBox (t_seq n) (x_seq n) z) (a n * x)))) atTop (𝓝 0) :=
  (lem_tailApprox_sdiff_sum hgeom hY hYγ hR hR_ratio hR_abs ha_top ha_x).mono fun _ hy x hx ↦
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hy x hx)
      (Eventually.of_forall fun _ ↦ sub_nonneg.mpr (Finset.sum_le_sum_of_subset_of_nonneg
        (innerBoxIndices_subset_outerBoxIndices _ _ _) fun _ _ _ ↦ measureReal_nonneg))
      (Eventually.of_forall fun n ↦ by
        rw [← Finset.sum_sdiff (innerBoxIndices_subset_outerBoxIndices (t_seq n) (x_seq n) (D n)),
          add_sub_cancel_right, outerApprox_sdiff_innerApprox,
          Finset.sum_biUnion fun _ _ _ _ hne ↦ pairwise_disjoint_gridBox (t_seq n) (x_seq n) hne]
        exact Finset.sum_le_sum fun _ _ ↦ measureReal_fieldMaxGt_le P _ _ _)

/-- Uniform vanishing of per-box exceedance sums across `z ∈ Q_n` (prerequisite & corollary of
Appendix C Lemma 13). -/
theorem lem_boxSum_uniform_tendsto_zero :
    ∀ᵐ y ∂(fieldLaw P Y), ∀ x > 0, ∀ ε > 0, ∀ᶠ n in atTop,
      ∀ z ∈ outerBoxIndices (t_seq n) (x_seq n) (D n),
        ∑ v ∈ gridBox (t_seq n) (x_seq n) z, P.real {ω | a n * x < y v * R v ω} < ε := by
  have htD0 := (isBoxApproxGeometry_iff.mp hgeom).2.2.2.2.1
  filter_upwards [ae_tail_large_y_eventually_lt hgeom hY hYγ hR hR_ratio ha_top ha_x]
    with y hy x hx ε hε
  obtain ⟨b, _, hlarge⟩ := hy x hx (ε / 2) (half_pos hε); have hb_pos : (0 : ℝ) < b := by positivity
  obtain ⟨M, hM⟩ := hR_abs (x / b) (div_pos hx hb_pos)
  have hA_lim : Tendsto (fun n ↦ ((coordProdNat (t_seq n) : ℝ) / ((D n).card : ℝ)) * max M 0)
      atTop (𝓝 0) := by simpa using htD0.mul_const (max M 0)
  filter_upwards [hgeom.tendsto_card_atTop.eventually_gt_atTop 0, eventually_map.mp hM,
    hA_lim.eventually (Iio_mem_nhds (half_pos hε)), hlarge] with n hD_pos hMn hA hB z hz
  have hsplit := sum_split_abs_le (gridBox (t_seq n) (x_seq n) z) y
    (fun v ↦ P.real {ω | a n * x < y v * R v ω}) (b : ℝ)
  have hp1 : ∑ v ∈ gridBox (t_seq n) (x_seq n) z,
      (if |y v| ≤ (b : ℝ) then P.real {ω | a n * x < y v * R v ω} else 0) ≤
      ((coordProdNat (t_seq n) : ℝ) / ((D n).card : ℝ)) * max M 0 := by
    calc _ ≤ (coordProdNat (t_seq n) : ℝ) * P.real {ω | a n * (x / b) < |R 0 ω|} := by
          rw [← card_gridBox (t_seq n) (x_seq n) z, ← mul_div_assoc]
          exact sum_le_card_mul_abs_tail hR _ y hb_pos
      _ = ((coordProdNat (t_seq n) : ℝ) / ((D n).card : ℝ)) *
            (((D n).card : ℝ) * P.real {ω | a n * (x / b) < |R 0 ω|}) := by field_simp [hD_pos.ne']
      _ ≤ _ := by gcongr; exact hMn.trans (le_max_left M 0)
  have hp2 : ∑ v ∈ gridBox (t_seq n) (x_seq n) z,
      (if (b : ℝ) < |y v| then P.real {ω | a n * x < y v * R v ω} else 0) ≤
      ∑ v ∈ outerApprox (t_seq n) (x_seq n) (D n),
        (if (b : ℝ) < |y v| then P.real {ω | a n * x < y v * R v ω} else 0) :=
    Finset.sum_le_sum_of_subset_of_nonneg (fun _ hv ↦ mem_outerApprox_iff.mpr ⟨z, hz, hv⟩)
      fun _ _ _ ↦ by split_ifs <;> [exact measureReal_nonneg; exact le_rfl]
  linarith

/-- Unified Appendix C Lemma 13 for `Q_n = outerBoxIndices`. -/
theorem lem_expAppr0_outer :
    ∀ᵐ y ∂(fieldLaw P Y), ∀ x > 0, Tendsto (fun n ↦
      ∑ z ∈ outerBoxIndices (t_seq n) (x_seq n) (D n), ∑' j : ℕ, ((j + 2 : ℕ) : ℝ)⁻¹ *
        (∑ v ∈ gridBox (t_seq n) (x_seq n) z, P.real {ω | a n * x < y v * R v ω}) ^ (j + 2))
      atTop (𝓝 0) := by
  have htD0 := (isBoxApproxGeometry_iff.mp hgeom).2.2.2.2.1
  filter_upwards [ae_tail_large_y_eventually_lt hgeom hY hYγ hR hR_ratio ha_top ha_x,
    lem_boxSum_uniform_tendsto_zero hgeom hY hYγ hR hR_ratio hR_abs ha_top ha_x]
    with y hy hy_unif x hx
  rw [Metric.tendsto_nhds]; intro δ hδ; let η := Real.sqrt (δ / 4)
  obtain ⟨b, _, hlarge⟩ := hy x hx η (Real.sqrt_pos.mpr (by linarith))
  have hb_pos : (0 : ℝ) < b := by positivity
  obtain ⟨M, hM⟩ := hR_abs (x / b) (div_pos hx hb_pos)
  have ht1_lim : Tendsto (fun n ↦ 2 * (((outerApprox (t_seq n) (x_seq n) (D n)).card : ℝ) /
      ((D n).card : ℝ)) * ((coordProdNat (t_seq n) : ℝ) / ((D n).card : ℝ)) * (max M 0) ^ 2)
      atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds.mul hgeom.tendsto_card_outerApprox_div).mul htD0).mul_const _
  filter_upwards [hy_unif x hx (1 / 2) (by norm_num),
    hgeom.tendsto_card_atTop.eventually_gt_atTop 0, eventually_map.mp hM,
    ht1_lim.eventually (Iio_mem_nhds (half_pos hδ)), hlarge] with n hunif hD_pos hMn ht1 hB
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ tsum_nonneg fun _ ↦
    mul_nonneg (by positivity) (pow_nonneg (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg) _))]
  let An := (coordProdNat (t_seq n) : ℝ) * P.real {ω | a n * (x / b) < |R 0 ω|}
  let Bn (z : Fin d → ℤ) := ∑ v ∈ gridBox (t_seq n) (x_seq n) z,
    if (b : ℝ) < |y v| then P.real {ω | a n * x < y v * R v ω} else 0
  have hBn_nn z : 0 ≤ Bn z :=
    Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> [exact measureReal_nonneg; exact le_rfl]
  have hstep1 : ∑ z ∈ outerBoxIndices (t_seq n) (x_seq n) (D n), ∑' j : ℕ, ((j + 2 : ℕ) : ℝ)⁻¹ *
        (∑ v ∈ gridBox (t_seq n) (x_seq n) z, P.real {ω | a n * x < y v * R v ω}) ^ (j + 2) ≤
      2 * ((outerBoxIndices (t_seq n) (x_seq n) (D n)).card : ℝ) * An ^ 2 +
        2 * ∑ z ∈ outerBoxIndices (t_seq n) (x_seq n) (D n), (Bn z) ^ 2 := by
    rw [mul_assoc 2, ← nsmul_eq_mul, ← Finset.sum_const, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun z hz ↦ ?_
    have huz_nn : 0 ≤ ∑ v ∈ gridBox (t_seq n) (x_seq n) z, P.real {ω | a n * x < y v * R v ω} :=
      Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg
    refine (tsum_pow_div_le_sq huz_nn (hunif z hz).le).trans ?_
    have huz_le : ∑ v ∈ gridBox (t_seq n) (x_seq n) z, P.real {ω | a n * x < y v * R v ω} ≤
        An + Bn z := by
      rw [sum_split_abs_le (gridBox (t_seq n) (x_seq n) z) y _ (b : ℝ)]; gcongr
      dsimp [An]; rw [← card_gridBox (t_seq n) (x_seq n) z, ← mul_div_assoc]
      exact sum_le_card_mul_abs_tail hR _ y hb_pos
    nlinarith [pow_le_pow_left₀ huz_nn huz_le 2, sq_nonneg (An - Bn z)]
  have hsum_Bn_sq : ∑ z ∈ outerBoxIndices (t_seq n) (x_seq n) (D n), (Bn z) ^ 2 ≤
      (∑ z ∈ outerBoxIndices (t_seq n) (x_seq n) (D n), Bn z) ^ 2 := by
    calc _ ≤ ∑ z ∈ outerBoxIndices (t_seq n) (x_seq n) (D n),
            Bn z * ∑ w ∈ outerBoxIndices (t_seq n) (x_seq n) (D n), Bn w :=
          Finset.sum_le_sum fun z hz ↦ by
            rw [sq]; exact mul_le_mul_of_nonneg_left
              (Finset.single_le_sum (fun w _ ↦ hBn_nn w) hz) (hBn_nn z)
      _ = _ := by rw [← Finset.sum_mul, sq]
  have hsum_Bn_eq : ∑ z ∈ outerBoxIndices (t_seq n) (x_seq n) (D n), Bn z =
      ∑ v ∈ outerApprox (t_seq n) (x_seq n) (D n),
        if (b : ℝ) < |y v| then P.real {ω | a n * x < y v * R v ω} else 0 := by
    rw [outerApprox_def, Finset.sum_biUnion fun _ _ _ _ hne ↦
      pairwise_disjoint_gridBox (t_seq n) (x_seq n) hne]
  have hA_term : 2 * ((outerBoxIndices (t_seq n) (x_seq n) (D n)).card : ℝ) * An ^ 2 ≤
      2 * (((outerApprox (t_seq n) (x_seq n) (D n)).card : ℝ) / ((D n).card : ℝ)) *
        ((coordProdNat (t_seq n) : ℝ) / ((D n).card : ℝ)) * (max M 0) ^ 2 := by
    have hD_P_nn : 0 ≤ ((D n).card : ℝ) * P.real {ω | a n * (x / b) < |R 0 ω|} := by positivity
    calc _ = 2 * (((outerApprox (t_seq n) (x_seq n) (D n)).card : ℝ) / ((D n).card : ℝ)) *
            ((coordProdNat (t_seq n) : ℝ) / ((D n).card : ℝ)) *
            (((D n).card : ℝ) * P.real {ω | a n * (x / b) < |R 0 ω|}) ^ 2 := by
          dsimp [An]; rw [card_outerApprox, Nat.cast_mul]; field_simp [hD_pos.ne']
      _ ≤ _ := by gcongr; exact hMn.trans (le_max_left M 0)
  have hB_term : 2 * (∑ z ∈ outerBoxIndices (t_seq n) (x_seq n) (D n), Bn z) ^ 2 < δ / 2 := by
    have hlt := pow_lt_pow_left₀ (hsum_Bn_eq.trans_lt hB)
      (Finset.sum_nonneg fun z _ ↦ hBn_nn z) two_ne_zero
    rw [Real.sq_sqrt (by linarith)] at hlt; linarith
  linarith

/-- Unified Appendix C Lemma 13 for `P_n = innerBoxIndices`. -/
theorem lem_expAppr0_inner :
    ∀ᵐ y ∂(fieldLaw P Y), ∀ x > 0, Tendsto (fun n ↦
      ∑ z ∈ innerBoxIndices (t_seq n) (x_seq n) (D n), ∑' j : ℕ, ((j + 2 : ℕ) : ℝ)⁻¹ *
        (∑ v ∈ gridBox (t_seq n) (x_seq n) z, P.real {ω | a n * x < y v * R v ω}) ^ (j + 2))
      atTop (𝓝 0) :=
  (lem_expAppr0_outer hgeom hY hYγ hR hR_ratio hR_abs ha_top ha_x).mono fun _ hy x hx ↦
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hy x hx)
      (Eventually.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦ tsum_nonneg fun _ ↦
        mul_nonneg (by positivity) (pow_nonneg (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg) _))
      (Eventually.of_forall fun _ ↦ Finset.sum_le_sum_of_subset_of_nonneg
        (innerBoxIndices_subset_outerBoxIndices _ _ _) fun _ _ _ ↦ tsum_nonneg fun _ ↦
          mul_nonneg (by positivity)
            (pow_nonneg (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg) _))

end UnifiedR

section Specializations12_13

variable {P : Measure Ω} [IsProbabilityMeasure P] {D : ℕ → Finset (Fin d → ℤ)}
  {t_seq : ℕ → Fin d → ℕ} {x_seq : ℕ → Fin d → ℝ} {lo : LinearOrder (Fin d → ℤ)}
  {Y Z : (Fin d → ℤ) → Ω → ℝ} {Zt : ℕ → (Fin d → ℤ) → Ω → ℝ} {α p : ℝ}
  {Θt : ℕ → ∀ m : ℕ, Measure (CubeSphere d m)} {Cplus Cminus : ℕ → ℝ} {a : ℕ → ℝ}
  (h : SatisfiesSVFieldAssumptions P D t_seq lo Y Z Zt α p Θt Cplus Cminus)

include h in
/-- Potter tail-ratio bound for `Zt t` at a fixed truncation level `t`. -/
theorem lem_ratioBound_Zt_at {γ : ℝ} (hαγ : α < γ) (t : ℕ) :
    ∃ c > 0, ∃ x₀ > 0, ∀ x ≥ x₀, ∀ y : ℝ,
      P.real {ω | x < y * Zt t 0 ω} / P.real {ω | x < Z 0 ω} ≤
        c * (|y| ^ γ + if |y| ≤ 1 then 1 else 0) :=
  let ⟨x₀, hx₀, hbt⟩ := lem_ratioBound_Zt h hαγ
  let ⟨ct, hct, hbd⟩ := hbt t; ⟨ct, hct, x₀, hx₀, hbd⟩

end Specializations12_13

end TailAndExpApprox

/-! ### 3. Appendix C, Lemma 14 -/

section Lemma14ApproxMixing

variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}

private lemma abs_sub_le_three (a b c d : ℝ) : |a - d| ≤ |a - b| + |b - c| + |c - d| := by
  have := abs_sub_le a b d; have := abs_sub_le b c d; linarith

/-- Telescoping bound `|∏ f - ∏ g| ≤ ∑ |f - g|` for `[0, 1]`-valued functions on a finset. -/
theorem abs_prod_sub_prod_le_sum {ι : Type*} (S : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ S, 0 ≤ f i ∧ f i ≤ 1) (hg : ∀ i ∈ S, 0 ≤ g i ∧ g i ≤ 1) :
    |∏ i ∈ S, f i - ∏ i ∈ S, g i| ≤ ∑ i ∈ S, |f i - g i| := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
    have hfa := hf a (Finset.mem_insert_self a s)
    have hgs : 0 ≤ ∏ i ∈ s, g i ∧ ∏ i ∈ s, g i ≤ 1 :=
      Finset.prod_induction g (fun x ↦ 0 ≤ x ∧ x ≤ 1)
        (fun _ _ ⟨hx0, hx1⟩ ⟨hy0, hy1⟩ ↦ ⟨mul_nonneg hx0 hy0, by nlinarith⟩)
        ⟨zero_le_one, le_rfl⟩ (fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))
    have htri : |f a * ∏ i ∈ s, f i - g a * ∏ i ∈ s, g i| ≤
        |f a| * |∏ i ∈ s, f i - ∏ i ∈ s, g i| + |f a - g a| * |∏ i ∈ s, g i| := by
      rw [show f a * ∏ i ∈ s, f i - g a * ∏ i ∈ s, g i =
        f a * (∏ i ∈ s, f i - ∏ i ∈ s, g i) + (f a - g a) * ∏ i ∈ s, g i by ring,
        ← abs_mul, ← abs_mul]; exact abs_add_le _ _
    have hih := ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))
    rw [abs_of_nonneg hfa.1, abs_of_nonneg hgs.1] at htri
    nlinarith [abs_nonneg (f a - g a), abs_nonneg (∏ i ∈ s, f i - ∏ i ∈ s, g i)]

/-- Recursive box-separated strong-mixing bound for products of block non-exceedance probabilities.
-/
theorem abs_measureReal_biInter_fieldMaxLe_sub_prod_le {P : Measure Ω} [IsProbabilityMeasure P]
    {R : (Fin d → ℤ) → Ω → ℝ} {αMix : (Fin d → ℝ) → ℝ}
    (hmix : IsBoxSeparatedStrongMixing P R αMix)
    (t : Fin d → ℕ) (x γ : Fin d → ℝ) (hγ : ∀ l, 0 < γ l)
    (S : Finset (Fin d → ℤ)) (H : (Fin d → ℤ) → Finset (Fin d → ℤ))
    (hH_sub : ∀ z ∈ S, H z ⊆ gridBox t x z)
    (hH_sep : ∀ z₁ ∈ S, ∀ z₂ ∈ S, z₁ ≠ z₂ →
      AreCoordSeparated γ (H z₁ : Set (Fin d → ℤ)) (H z₂ : Set (Fin d → ℤ)))
    (y : (Fin d → ℤ) → ℝ) (r : ℝ) :
    |P.real (⋂ z ∈ S, fieldMaxLe (fun v ω ↦ y v * R v ω) (H z) r) -
      ∏ z ∈ S, P.real (fieldMaxLe (fun v ω ↦ y v * R v ω) (H z) r)| ≤
      (S.card : ℝ) * αMix γ := by
  classical
  have hmix_bd := (isBoxSeparatedStrongMixing_iff.mp hmix).2.1 γ hγ
  induction S using Finset.induction_on with
  | empty => simp
  | insert z₀ s hz₀ ih =>
    rw [Finset.prod_insert hz₀, Finset.card_insert_of_notMem hz₀, Nat.cast_add, Nat.cast_one,
      add_mul, one_mul, show (⋂ z ∈ insert z₀ s, fieldMaxLe (fun v ω ↦ y v * R v ω) (H z) r) =
        fieldMaxLe (fun v ω ↦ y v * R v ω) (H z₀) r ∩
          ⋂ z ∈ s, fieldMaxLe (fun v ω ↦ y v * R v ω) (H z) r by ext ω; simp]
    let E₁ := fieldMaxLe (fun v ω ↦ y v * R v ω) (H z₀) r
    let E₂ := ⋂ z ∈ s, fieldMaxLe (fun v ω ↦ y v * R v ω) (H z) r
    have hE₂_eq : E₂ = fieldMaxLe (fun v ω ↦ y v * R v ω) (s.biUnion H) r := by
      ext ω; simp only [E₂, Set.mem_iInter, mem_fieldMaxLe_iff, Finset.mem_biUnion]
      exact ⟨fun h v ⟨z, hz, hv⟩ ↦ h z hz v hv, fun h z hz v hv ↦ h v ⟨z, hz, hv⟩⟩
    have hA_sub : (H z₀ : Set (Fin d → ℤ)) ⊆ (Finset.Icc (fun l ↦ ⌈x l⌉ + (t l : ℤ) * z₀ l)
        (fun l ↦ ⌈x l⌉ + (t l : ℤ) * (z₀ l + 1) - 1) : Set (Fin d → ℤ)) := by
      rw [← gridBox_def]; exact_mod_cast hH_sub z₀ (Finset.mem_insert_self z₀ s)
    have hB_sub : ((s.biUnion H : Finset (Fin d → ℤ)) : Set (Fin d → ℤ)) ⊆
        ((Finset.Icc (fun l ↦ ⌈x l⌉ + (t l : ℤ) * z₀ l)
          (fun l ↦ ⌈x l⌉ + (t l : ℤ) * (z₀ l + 1) - 1) : Set (Fin d → ℤ))ᶜ) := by
      intro u hu huJ; rw [← gridBox_def] at huJ
      obtain ⟨z, hz, huz⟩ := Finset.mem_biUnion.mp (by exact_mod_cast hu)
      exact Finset.disjoint_left.mp (pairwise_disjoint_gridBox t x fun (h : z₀ = z) ↦ hz₀ (h ▸ hz))
        (by exact_mod_cast huJ) (hH_sub z (Finset.mem_insert_of_mem hz) huz)
    have hsep_AB : AreCoordSeparated γ (H z₀ : Set (Fin d → ℤ))
        ((s.biUnion H : Finset (Fin d → ℤ)) : Set (Fin d → ℤ)) := by
      rw [areCoordSeparated_iff]; intro a ha b hb
      obtain ⟨z, hz, hbz⟩ := Finset.mem_biUnion.mp (by exact_mod_cast hb)
      exact areCoordSeparated_iff.mp (hH_sep z₀ (Finset.mem_insert_self z₀ s) z
        (Finset.mem_insert_of_mem hz) fun h ↦ hz₀ (h ▸ hz)) a ha b hbz
    have hstep := hmix_bd _ _ _ _ hA_sub hB_sub hsep_AB E₁ E₂
      (measurableSet_fieldSigma_fieldMaxLe R y Subset.rfl r)
      (hE₂_eq ▸ measurableSet_fieldSigma_fieldMaxLe R y Subset.rfl r)
    have hih := ih (fun z hz ↦ hH_sub z (Finset.mem_insert_of_mem hz))
      (fun z₁ hz₁ z₂ hz₂ hne ↦
        hH_sep z₁ (Finset.mem_insert_of_mem hz₁) z₂ (Finset.mem_insert_of_mem hz₂) hne)
    have htri : |P.real (E₁ ∩ E₂) - P.real E₁ * ∏ z ∈ s, P.real
        (fieldMaxLe (fun v ω ↦ y v * R v ω) (H z) r)| ≤
        |P.real (E₁ ∩ E₂) - P.real E₁ * P.real E₂| + P.real E₁ *
          |P.real E₂ - ∏ z ∈ s, P.real (fieldMaxLe (fun v ω ↦ y v * R v ω) (H z) r)| := by
      rw [show P.real (E₁ ∩ E₂) - P.real E₁ * ∏ z ∈ s, P.real
          (fieldMaxLe (fun v ω ↦ y v * R v ω) (H z) r) = (P.real (E₁ ∩ E₂) - P.real E₁ * P.real E₂)
          + P.real E₁ * (P.real E₂ - ∏ z ∈ s, P.real
            (fieldMaxLe (fun v ω ↦ y v * R v ω) (H z) r)) by ring]
      refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_of_nonneg measureReal_nonneg]
    nlinarith [measureReal_le_one_prob (P := P) E₁,
      abs_nonneg (P.real E₂ - ∏ z ∈ s, P.real (fieldMaxLe (fun v ω ↦ y v * R v ω) (H z) r))]

/-- Box-separated strong-mixing bound for pairwise box-and-neighbor exceedance sums. -/
theorem abs_sum_measureReal_inter_fieldMaxGt_sub_mul_le {P : Measure Ω}
    {R : (Fin d → ℤ) → Ω → ℝ} {αMix : (Fin d → ℝ) → ℝ}
    (hmix : IsBoxSeparatedStrongMixing P R αMix)
    (t : Fin d → ℕ) (x γ : Fin d → ℝ) (hγ : ∀ l, 0 < γ l)
    (S : Finset (Fin d → ℤ)) (H B : (Fin d → ℤ) → Finset (Fin d → ℤ))
    (hH_sub : ∀ z ∈ S, H z ⊆ gridBox t x z)
    (hB_sub : ∀ z ∈ S, B z ⊆ neighborBoxUnion t x z)
    (hsep : ∀ z ∈ S, AreCoordSeparated γ (H z : Set (Fin d → ℤ)) (B z : Set (Fin d → ℤ)))
    (y : (Fin d → ℤ) → ℝ) (r : ℝ) :
    |(∑ z ∈ S, P.real (fieldMaxGt (fun v ω ↦ y v * R v ω) (H z) r ∩
        fieldMaxGt (fun v ω ↦ y v * R v ω) (B z) r)) -
      (∑ z ∈ S, P.real (fieldMaxGt (fun v ω ↦ y v * R v ω) (H z) r) *
        P.real (fieldMaxGt (fun v ω ↦ y v * R v ω) (B z) r))| ≤
      (S.card : ℝ) * αMix γ := by
  have hmix_bd := (isBoxSeparatedStrongMixing_iff.mp hmix).2.1 γ hγ
  rw [← Finset.sum_sub_distrib]; refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ _z ∈ S, αMix γ := Finset.sum_le_sum fun z hz ↦ by
        have hA_sub : (H z : Set (Fin d → ℤ)) ⊆ (Finset.Icc (fun l ↦ ⌈x l⌉ + (t l : ℤ) * z l)
            (fun l ↦ ⌈x l⌉ + (t l : ℤ) * (z l + 1) - 1) : Set (Fin d → ℤ)) := by
          rw [← gridBox_def]; exact_mod_cast hH_sub z hz
        have hB_sub' : (B z : Set (Fin d → ℤ)) ⊆ ((Finset.Icc (fun l ↦ ⌈x l⌉ + (t l : ℤ) * z l)
            (fun l ↦ ⌈x l⌉ + (t l : ℤ) * (z l + 1) - 1) : Set (Fin d → ℤ))ᶜ) := by
          intro u hu huJ; rw [← gridBox_def] at huJ
          exact Finset.disjoint_left.mp (disjoint_gridBox_neighborBoxUnion t x z)
            (by exact_mod_cast huJ) (hB_sub z hz (by exact_mod_cast hu))
        exact hmix_bd _ _ _ _ hA_sub hB_sub' (hsep z hz) _ _
          (measurableSet_fieldSigma_fieldMaxGt R y Subset.rfl r)
          (measurableSet_fieldSigma_fieldMaxGt R y Subset.rfl r)
    _ = (S.card : ℝ) * αMix γ := by simp

/-- Appendix C Lemma 14 for `Zt t` (all deterministic `y`, `x > 0`,
and any subcollection `S n ⊆ outerBoxIndices`, covering both `P_n` and `Q_n`). -/
theorem lem_approxMixing_Zt [NeZero d] {P : Measure Ω} [IsProbabilityMeasure P]
    {D : ℕ → Finset (Fin d → ℤ)} {t_seq : ℕ → Fin d → ℕ} {x_seq : ℕ → Fin d → ℝ}
    {lo : LinearOrder (Fin d → ℤ)} {Y Z : (Fin d → ℤ) → Ω → ℝ}
    {Zt : ℕ → (Fin d → ℤ) → Ω → ℝ} {α p : ℝ}
    {Θt : ℕ → ∀ m : ℕ, Measure (CubeSphere d m)} {Cplus Cminus : ℕ → ℝ}
    (h : SatisfiesSVFieldAssumptions P D t_seq lo Y Z Zt α p Θt Cplus Cminus)
    (hgeom : IsBoxApproxGeometry D t_seq x_seq) (t : ℕ) :
    ∃ γ : ℕ → Fin d → ℝ, (∀ n l, 0 < γ n l) ∧ TendstoCoordAtTop γ ∧
      IsLittleOCoord γ (fun n l ↦ (t_seq n l : ℝ)) ∧
      (∀ (y : (Fin d → ℤ) → ℝ) (a : ℕ → ℝ) (x : ℝ) (S : ℕ → Finset (Fin d → ℤ)),
        (∀ n, S n ⊆ outerBoxIndices (t_seq n) (x_seq n) (D n)) →
        (∀ (H : ℕ → (Fin d → ℤ) → Finset (Fin d → ℤ)),
          (∀ n, ∀ z ∈ S n, H n z ⊆ gridBox (t_seq n) (x_seq n) z) →
          (∀ n, ∀ z₁ ∈ S n, ∀ z₂ ∈ S n, z₁ ≠ z₂ →
            AreCoordSeparated (γ n) (H n z₁ : Set (Fin d → ℤ)) (H n z₂ : Set (Fin d → ℤ))) →
          Tendsto (fun n ↦
            |P.real (⋂ z ∈ S n, fieldMaxLe (fun v ω ↦ y v * Zt t v ω) (H n z) (a n * x)) -
              ∏ z ∈ S n, P.real (fieldMaxLe (fun v ω ↦ y v * Zt t v ω) (H n z) (a n * x))|)
            atTop (𝓝 0)) ∧
        (∀ (H B : ℕ → (Fin d → ℤ) → Finset (Fin d → ℤ)),
          (∀ n, ∀ z ∈ S n, H n z ⊆ gridBox (t_seq n) (x_seq n) z) →
          (∀ n, ∀ z ∈ S n, B n z ⊆ neighborBoxUnion (t_seq n) (x_seq n) z) →
          (∀ n, ∀ z ∈ S n,
            AreCoordSeparated (γ n) (H n z : Set (Fin d → ℤ)) (B n z : Set (Fin d → ℤ))) →
          Tendsto (fun n ↦
            |(∑ z ∈ S n, P.real (fieldMaxGt (fun v ω ↦ y v * Zt t v ω) (H n z) (a n * x) ∩
                fieldMaxGt (fun v ω ↦ y v * Zt t v ω) (B n z) (a n * x))) -
              (∑ z ∈ S n, P.real (fieldMaxGt (fun v ω ↦ y v * Zt t v ω) (H n z) (a n * x)) *
                P.real (fieldMaxGt (fun v ω ↦ y v * Zt t v ω) (B n z) (a n * x)))|)
            atTop (𝓝 0))) := by
  obtain ⟨αMix, γ, hγ_pos, hmix, hγ_top, hγ_o, hα_lim⟩ := h.exists_pos_mixingScale t
  have ht_pos := (isBoxApproxGeometry_iff.mp hgeom).2.1
  have hQα : Tendsto (fun n ↦ ((outerBoxIndices (t_seq n) (x_seq n) (D n)).card : ℝ) * αMix (γ n))
      atTop (𝓝 0) := by
    have hmul := hgeom.tendsto_card_outerBoxIndices_div.mul hα_lim; rw [one_mul] at hmul
    refine hmul.congr' (hgeom.tendsto_card_atTop.eventually_gt_atTop 0 |>.mono fun n hD ↦ ?_)
    have htp : (0 : ℝ) < coordProdNat (t_seq n) := Nat.cast_pos.mpr (coordProdNat_pos (ht_pos n))
    field_simp [hD.ne', htp.ne']
  refine ⟨γ, hγ_pos, hγ_top, hγ_o, fun y a x S hS ↦ ⟨fun H hH hsep ↦ ?_, fun H B hH hB hsep ↦ ?_⟩⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hQα
      (Eventually.of_forall fun _ ↦ abs_nonneg _) (Eventually.of_forall fun n ↦
        (abs_measureReal_biInter_fieldMaxLe_sub_prod_le hmix (t_seq n) (x_seq n) (γ n)
          (hγ_pos n) (S n) (H n) (hH n) (hsep n) y (a n * x)).trans
          (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card (hS n)))
            ((isBoxSeparatedStrongMixing_iff.mp hmix).1 (γ n) (hγ_pos n))))
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hQα
      (Eventually.of_forall fun _ ↦ abs_nonneg _) (Eventually.of_forall fun n ↦
        (abs_sum_measureReal_inter_fieldMaxGt_sub_mul_le hmix (t_seq n) (x_seq n) (γ n)
          (hγ_pos n) (S n) (H n) (B n) (hH n) (hB n) (hsep n) y (a n * x)).trans
          (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card (hS n)))
            ((isBoxSeparatedStrongMixing_iff.mp hmix).1 (γ n) (hγ_pos n))))

private lemma abs_measureReal_fieldMaxGt_sub_le_approxDiffSum {P : Measure Ω} [IsFiniteMeasure P]
    {Z : (Fin d → ℤ) → Ω → ℝ} {Zt : ℕ → (Fin d → ℤ) → Ω → ℝ}
    (A : Finset (Fin d → ℤ)) (y : (Fin d → ℤ) → ℝ) (t : ℕ) (r : ℝ)
    (hZ : IsStationaryField P Z) (hZt : IsStationaryField P (Zt t)) :
    |P.real (fieldMaxGt (fun v ω ↦ y v * Z v ω) A r) -
      P.real (fieldMaxGt (fun v ω ↦ y v * Zt t v ω) A r)| ≤ approxDiffSum P Z Zt A y t r := by
  have hm (R : (Fin d → ℤ) → Ω → ℝ) (hR : IsStationaryField P R) :
      P.real (fieldMaxLe (fun v ω ↦ y v * R v ω) A r) =
        P.real Set.univ - P.real (fieldMaxGt (fun v ω ↦ y v * R v ω) A r) := by
    rw [← compl_fieldMaxGt, measureReal_compl₀]
    rw [show fieldMaxGt (fun v ω ↦ y v * R v ω) A r = ⋃ v ∈ A, {ω | r < y v * R v ω} by
      ext ω; simp [mem_fieldMaxGt_iff]]
    exact Finset.nullMeasurableSet_biUnion A fun v _ ↦
      nullMeasurableSet_lt aemeasurable_const (aemeasurable_const.mul (hR.aemeasurable v))
  rw [show |P.real (fieldMaxGt (fun v ω ↦ y v * Z v ω) A r) -
      P.real (fieldMaxGt (fun v ω ↦ y v * Zt t v ω) A r)| =
      |P.real (fieldMaxLe (fun v ω ↦ y v * Z v ω) A r) -
        P.real (fieldMaxLe (fun v ω ↦ y v * Zt t v ω) A r)| by
    rw [hm Z hZ, hm (Zt t) hZt, ← abs_neg]; congr 1; ring]
  exact abs_measureReal_fieldMaxLe_sub_le_approxDiffSum P Z Zt A y t r

private lemma abs_measureReal_inter_fieldMaxGt_sub_le_approxDiffSum {P : Measure Ω}
    [IsFiniteMeasure P] {Z : (Fin d → ℤ) → Ω → ℝ} {Zt : ℕ → (Fin d → ℤ) → Ω → ℝ}
    (A B : Finset (Fin d → ℤ)) (y : (Fin d → ℤ) → ℝ) (t : ℕ) (r : ℝ) :
    |P.real (fieldMaxGt (fun v ω ↦ y v * Z v ω) A r ∩
        fieldMaxGt (fun v ω ↦ y v * Z v ω) B r) -
      P.real (fieldMaxGt (fun v ω ↦ y v * Zt t v ω) A r ∩
        fieldMaxGt (fun v ω ↦ y v * Zt t v ω) B r)| ≤
      approxDiffSum P Z Zt A y t r + approxDiffSum P Z Zt B y t r := by
  have hbound (R₁ R₂ : (Fin d → ℤ) → Ω → ℝ) :
      P.real (fieldMaxGt (fun v ω ↦ y v * R₁ v ω) A r ∩
          fieldMaxGt (fun v ω ↦ y v * R₁ v ω) B r) -
        P.real (fieldMaxGt (fun v ω ↦ y v * R₂ v ω) A r ∩
          fieldMaxGt (fun v ω ↦ y v * R₂ v ω) B r) ≤
        (∑ v ∈ A, P.real {ω | r < y v * R₁ v ω ∧ y v * R₂ v ω ≤ r}) +
          (∑ v ∈ B, P.real {ω | r < y v * R₁ v ω ∧ y v * R₂ v ω ≤ r}) := by
    let sA := ⋃ v ∈ A, {ω | r < y v * R₁ v ω ∧ y v * R₂ v ω ≤ r}
    let sB := ⋃ v ∈ B, {ω | r < y v * R₁ v ω ∧ y v * R₂ v ω ≤ r}
    have hsub : fieldMaxGt (fun v ω ↦ y v * R₁ v ω) A r ∩
        fieldMaxGt (fun v ω ↦ y v * R₁ v ω) B r ⊆
        (fieldMaxGt (fun v ω ↦ y v * R₂ v ω) A r ∩
          fieldMaxGt (fun v ω ↦ y v * R₂ v ω) B r) ∪ (sA ∪ sB) := by
      intro ω ⟨h1A, h1B⟩
      obtain ⟨vA, hvA, hltA⟩ := mem_fieldMaxGt_iff.mp h1A
      obtain ⟨vB, hvB, hltB⟩ := mem_fieldMaxGt_iff.mp h1B
      by_cases h2A : ∃ u ∈ A, r < y u * R₂ u ω
      · by_cases h2B : ∃ u ∈ B, r < y u * R₂ u ω
        · exact Or.inl ⟨mem_fieldMaxGt_iff.mpr h2A, mem_fieldMaxGt_iff.mpr h2B⟩
        · push Not at h2B; exact Or.inr (Or.inr (Set.mem_biUnion hvB ⟨hltB, h2B vB hvB⟩))
      · push Not at h2A; exact Or.inr (Or.inl (Set.mem_biUnion hvA ⟨hltA, h2A vA hvA⟩))
    have := measureReal_mono hsub (measure_ne_top P _)
    have := measureReal_union_le (μ := P)
      (s₁ := fieldMaxGt (fun v ω ↦ y v * R₂ v ω) A r ∩ fieldMaxGt (fun v ω ↦ y v * R₂ v ω) B r)
      (s₂ := sA ∪ sB)
    have := measureReal_union_le (μ := P) (s₁ := sA) (s₂ := sB)
    have := measureReal_biUnion_finset_le (μ := P) A
      fun v ↦ {ω | r < y v * R₁ v ω ∧ y v * R₂ v ω ≤ r}
    have := measureReal_biUnion_finset_le (μ := P) B
      fun v ↦ {ω | r < y v * R₁ v ω ∧ y v * R₂ v ω ≤ r}
    linarith
  have hL S : ∑ v ∈ S, P.real {ω | r < y v * Z v ω ∧ y v * Zt t v ω ≤ r} ≤
      approxDiffSum P Z Zt S y t r := by
    rw [approxDiffSum_def]
    exact Finset.sum_le_sum fun _ _ ↦ le_add_of_nonneg_left measureReal_nonneg
  have hR S : ∑ v ∈ S, P.real {ω | r < y v * Zt t v ω ∧ y v * Z v ω ≤ r} ≤
      approxDiffSum P Z Zt S y t r := by
    rw [approxDiffSum_def]
    exact Finset.sum_le_sum fun _ _ ↦ le_add_of_nonneg_right measureReal_nonneg
  exact abs_le.mpr
    ⟨by linarith [hbound (Zt t) Z, hR A, hR B], by linarith [hbound Z (Zt t), hL A, hL B]⟩

private lemma lem_extremalApprox_diffSum_of_enclosingBox [NeZero d] {P : Measure Ω}
    [IsProbabilityMeasure P] {D B : ℕ → Finset (Fin d → ℤ)} {C : ℝ} (_hC : 0 < C)
    {t_seq : ℕ → Fin d → ℕ} {x_seq : ℕ → Fin d → ℝ} {lo : LinearOrder (Fin d → ℤ)}
    {Y Z : (Fin d → ℤ) → Ω → ℝ} {Zt : ℕ → (Fin d → ℤ) → Ω → ℝ} {α p : ℝ}
    {Θt : ℕ → ∀ m : ℕ, Measure (CubeSphere d m)} {Cplus Cminus : ℕ → ℝ} {a : ℕ → ℝ}
    (h : SatisfiesSVFieldAssumptions P D t_seq lo Y Z Zt α p Θt Cplus Cminus)
    (hgeom : IsBoxApproxGeometry D t_seq x_seq)
    (ha : Tendsto (fun n ↦ ((D n).card : ℝ) * P.real {ω | a n < Z 0 ω}) atTop (𝓝 1))
    (hB_avg : IsPointwiseAveragingSetSeq.{0, 0} Measure.count (fun n ↦ (B n : Set (Fin d → ℤ))))
    (hB_card : ∀ n, ((B n).card : ℝ) ≤ C * ((D n).card : ℝ)) :
    ∀ᵐ y ∂(fieldLaw P Y), ∀ x > 0,
      (∀ t : ℕ, IsBoundedUnder (· ≤ ·) atTop
        (fun n : ℕ ↦ approxDiffSum P Z Zt (B n) y t (a n * x))) ∧
      Tendsto (fun t : ℕ ↦ limsup (fun n : ℕ ↦
        approxDiffSum P Z Zt (B n) y t (a n * x)) atTop) atTop (𝓝 0) := by
  classical
  obtain ⟨γ, hαγ, hYγ⟩ := h.exists_moment_Y; let _ := h.stationary_Y.isProbabilityMeasure_fieldLaw
  let g₀ (y : (Fin d → ℤ) → ℝ) : ℝ := |y 0| ^ γ + 1
  obtain ⟨c, hc, x₀Z, _, hboundZ⟩ := lem_ratioBound_Z h hαγ
  obtain ⟨x₀Zt, _, hboundZt⟩ := lem_ratioBound_Zt h hαγ
  choose c_t hc_t hZt_bd using hboundZt
  obtain ⟨K, x_t, hK_pos, _, hK_lim, hxt_pos, hdiff_bd⟩ := lem_ratioBound_diff h hαγ
  have hpair_eq t v yv r : P.real {ω | r < yv * Zt t v ω ∧ yv * Z v ω ≤ r} +
      P.real {ω | r < yv * Z v ω ∧ yv * Zt t v ω ≤ r} =
      P.real {ω | r < yv * Zt t 0 ω ∧ yv * Z 0 ω ≤ r} +
        P.real {ω | r < yv * Z 0 ω ∧ yv * Zt t 0 ω ≤ r} :=
    have hm {f₁ f₂ : ℝ × ℝ → ℝ} (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) :
        MeasurableSet {q : ℝ × ℝ | r < yv * f₁ q ∧ yv * f₂ q ≤ r} :=
      (measurableSet_Ioi.preimage ((measurable_const_mul yv).comp hf₁)).inter
        (measurableSet_Iic.preimage ((measurable_const_mul yv).comp hf₂))
    congrArg₂ (· + ·) (congrArg ENNReal.toReal ((h.identDistrib_pair t v).measure_mem_eq
        (hm measurable_snd measurable_fst)))
      (congrArg ENNReal.toReal ((h.identDistrib_pair t v).measure_mem_eq
        (hm measurable_fst measurable_snd)))
  filter_upwards [hB_avg.ae_tendsto_fieldShift_avg_condExp
      h.stationary_Y.isMeasurePreservingAddAction (integrable_abs_pow_add_one h.stationary_Y hYγ),
    ae_all_iff.mpr fun b ↦ hB_avg.ae_tendsto_fieldShift_avg_condExp
      h.stationary_Y.isMeasurePreservingAddAction (integrable_tailMomentFn h.stationary_Y hYγ b),
    ae_condExp_tailMomentFn_zero h.stationary_Y hYγ] with y hy0 hy_tail hy_ce0 x hx
  obtain ⟨ha_top, ha_x⟩ := h.tendsto_normingSeq hgeom ha; have hanx_top := ha_top.atTop_mul_const hx
  let Δ t n := approxDiffSum P Z Zt (B n) y t (a n * x)
  let CE (f : ((Fin d → ℤ) → ℝ) → ℝ) : ℝ := (fieldLaw P Y)[f | strictFieldInvariantSigma d] y
  let U t b := 2 * K t * C * x ^ (-α) * CE g₀ + (c_t t + c) * C * x ^ (-α) * CE (tailMomentFn γ b)
  have hub_step (t b : ℕ) (hb1 : 1 ≤ b) :
      IsBoundedUnder (· ≤ ·) atTop (Δ t) ∧ limsup (Δ t) atTop ≤ U t b := by
    let ub n := 2 * K t * C * (((D n).card : ℝ) * P.real {ω | a n * x < Z 0 ω}) *
        (((B n).card : ℝ)⁻¹ * ∑ v ∈ B n, g₀ (fieldShift d v y)) +
      (c_t t + c) * C * (((D n).card : ℝ) * P.real {ω | a n * x < Z 0 ω}) *
        (((B n).card : ℝ)⁻¹ * ∑ v ∈ B n, tailMomentFn γ b (fieldShift d v y))
    have hub_lim : Tendsto ub atTop (𝓝 (U t b)) :=
      ((tendsto_const_nhds.mul (ha_x x hx)).mul hy0).add
        ((tendsto_const_nhds.mul (ha_x x hx)).mul (hy_tail b))
    have hev_le : ∀ᶠ n in atTop, Δ t n ≤ ub n := by
      filter_upwards [eventually_pos_rightTail_Z hx (ha_x x hx),
        hanx_top.eventually_ge_atTop (max (max (x_t t) x₀Z) x₀Zt),
        (hanx_top.atTop_mul_const (inv_pos.mpr (hxt_pos t))).eventually_ge_atTop (b : ℝ)]
        with n hZp hge_m hge_b
      by_cases hB0 : (B n).card = 0
      · dsimp [Δ, ub]; rw [approxDiffSum_def, Finset.card_eq_zero.mp hB0]; simp
      · have hBp : (0 : ℝ) < (B n).card := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hB0)
        have hsum_le : Δ t n ≤ ∑ v ∈ B n, P.real {ω | a n * x < Z 0 ω} *
            (2 * K t * g₀ (fieldShift d v y) +
              (c_t t + c) * tailMomentFn γ b (fieldShift d v y)) := by
          dsimp [Δ]; rw [approxDiffSum_def]; refine Finset.sum_le_sum fun v _ ↦ ?_; rw [hpair_eq]
          by_cases hsm : |y v| ≤ a n * x / x_t t
          · obtain ⟨hd1, hd2⟩ := hdiff_bd t (a n * x)
              ((le_max_left _ _).trans ((le_max_left _ _).trans hge_m)) (y v) hsm
            have h1 := ((div_le_iff₀ hZp).mp hd1).trans_eq (mul_comm _ _)
            have h2 := ((div_le_iff₀ hZp).mp hd2).trans_eq (mul_comm _ _)
            have hite : |y v| ^ γ + (if |y v| ≤ 1 then 1 else 0) ≤ g₀ (fieldShift d v y) := by
              simp only [g₀, fieldShift_apply, zero_add]; split_ifs <;> linarith
            nlinarith [mul_le_mul_of_nonneg_left hite (mul_nonneg zero_le_two (hK_pos t).le),
              mul_nonneg (add_nonneg (hc_t t).le hc.le)
                (tailMomentFn_nonneg γ b (fieldShift d v y))]
          · have hb_lt : (b : ℝ) < |y v| := hge_b.trans_lt (not_le.mp hsm)
            have hite0 : |y v| ^ γ + (if |y v| ≤ 1 then 1 else 0) = |y v| ^ γ := by
              simp [not_le.mpr ((Nat.one_le_cast.mpr hb1).trans_lt hb_lt)]
            have hdrop {p₁ p₂ : Ω → Prop} {C₀ : ℝ}
                (hbd : P.real {ω | p₁ ω} / P.real {ω | a n * x < Z 0 ω} ≤
                  C₀ * (|y v| ^ γ + if |y v| ≤ 1 then 1 else 0)) :
                P.real {ω | p₁ ω ∧ p₂ ω} ≤ P.real {ω | a n * x < Z 0 ω} * (C₀ * |y v| ^ γ) :=
              (measureReal_mono (s₁ := {ω | p₁ ω ∧ p₂ ω}) (fun _ hω ↦ hω.1)
                (measure_ne_top P _)).trans
                (((div_le_iff₀ hZp).mp (hite0 ▸ hbd)).trans_eq (mul_comm _ _))
            have h1 := hdrop (p₂ := fun ω ↦ y v * Z 0 ω ≤ a n * x)
              (hZt_bd t (a n * x) ((le_max_right _ _).trans hge_m) (y v))
            have h2 := hdrop (p₂ := fun ω ↦ y v * Zt t 0 ω ≤ a n * x)
              (hboundZ (a n * x) ((le_max_right _ _).trans ((le_max_left _ _).trans hge_m)) (y v))
            rw [show tailMomentFn γ b (fieldShift d v y) = |y v| ^ γ by
                simp [tailMomentFn, fieldShift_apply, hb_lt],
              show g₀ (fieldShift d v y) = |y v| ^ γ + 1 by simp [g₀, fieldShift_apply]]
            nlinarith [mul_nonneg (mul_nonneg zero_le_two (hK_pos t).le)
              (add_nonneg (Real.rpow_nonneg (abs_nonneg (y v)) γ) zero_le_one)]
        refine hsum_le.trans ?_
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, mul_add]
        exact add_le_add
          (mul_sum_le_avg_bound hBp (hB_card n) hZp.le (mul_nonneg zero_le_two (hK_pos t).le)
            fun _ _ ↦ by dsimp [g₀]; positivity)
          (mul_sum_le_avg_bound hBp (hB_card n) hZp.le (add_nonneg (hc_t t).le hc.le)
            fun _ _ ↦ tailMomentFn_nonneg γ b _)
    obtain ⟨M, hM⟩ := hub_lim.isBoundedUnder_le
    exact ⟨⟨M, eventually_map.mpr
        ((eventually_map.mp hM).and hev_le |>.mono fun _ h ↦ h.2.trans h.1)⟩,
      (limsup_le_limsup hev_le (Filter.isCoboundedUnder_le_of_le atTop fun n ↦
        approxDiffSum_nonneg P Z Zt (B n) y t (a n * x)) hub_lim.isBoundedUnder_le).trans_eq
        hub_lim.limsup_eq⟩
  refine ⟨fun t ↦ (hub_step t 1 le_rfl).1, tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds
    (by simpa [mul_assoc] using (hK_lim.const_mul 2).mul_const (C * (x ^ (-α) * CE g₀)))
    (Eventually.of_forall fun t ↦ le_limsup_of_frequently_le
      (Frequently.of_forall fun n ↦ approxDiffSum_nonneg P Z Zt (B n) y t (a n * x))
      (hub_step t 1 le_rfl).1)
    (Eventually.of_forall fun t ↦ ge_of_tendsto
      (show Tendsto (fun b : ℕ ↦ U t (b + 1)) atTop
          (𝓝 (2 * (K t * (C * (x ^ (-α) * CE g₀))))) by
        simpa [U, mul_assoc] using (tendsto_const_nhds (x := 2 * (K t * (C * (x ^ (-α) * CE g₀)))))
          |>.add ((hy_ce0.comp (tendsto_add_atTop_nat 1)).const_mul
            ((c_t t + c) * (C * x ^ (-α)))))
      (Eventually.of_forall fun b ↦ (hub_step t (b + 1) (Nat.succ_pos b)).2))⟩

/-- Appendix C Lemma 14 for `Z` (diagonalized mixing scale `γ_n`
giving both `eq:approxmixing1` and `eq:approxmixing2` for any `S n ⊆ outerBoxIndices`, covering
both `P_n` and `Q_n`). -/
theorem lem_approxMixing_Z [NeZero d] {P : Measure Ω} [IsProbabilityMeasure P]
    {D : ℕ → Finset (Fin d → ℤ)} {t_seq : ℕ → Fin d → ℕ} {x_seq : ℕ → Fin d → ℝ}
    {lo : LinearOrder (Fin d → ℤ)} {Y Z : (Fin d → ℤ) → Ω → ℝ}
    {Zt : ℕ → (Fin d → ℤ) → Ω → ℝ} {α p : ℝ}
    {Θt : ℕ → ∀ m : ℕ, Measure (CubeSphere d m)} {Cplus Cminus : ℕ → ℝ} {a : ℕ → ℝ}
    (h : SatisfiesSVFieldAssumptions P D t_seq lo Y Z Zt α p Θt Cplus Cminus)
    (hgeom : IsBoxApproxGeometry D t_seq x_seq)
    (ha : Tendsto (fun n ↦ ((D n).card : ℝ) * P.real {ω | a n < Z 0 ω}) atTop (𝓝 1)) :
    ∀ᵐ y ∂(fieldLaw P Y), ∀ x > 0,
      ∃ γ : ℕ → Fin d → ℝ, (∀ n l, 0 < γ n l) ∧ TendstoCoordAtTop γ ∧
        IsLittleOCoord γ (fun n l ↦ (t_seq n l : ℝ)) ∧
        (∀ S : ℕ → Finset (Fin d → ℤ),
          (∀ n, S n ⊆ outerBoxIndices (t_seq n) (x_seq n) (D n)) →
          (∀ (H : ℕ → (Fin d → ℤ) → Finset (Fin d → ℤ)),
            (∀ n, ∀ z ∈ S n, H n z ⊆ gridBox (t_seq n) (x_seq n) z) →
            (∀ n, ∀ z₁ ∈ S n, ∀ z₂ ∈ S n, z₁ ≠ z₂ →
              AreCoordSeparated (γ n) (H n z₁ : Set (Fin d → ℤ)) (H n z₂ : Set (Fin d → ℤ))) →
            Tendsto (fun n ↦
              |P.real (⋂ z ∈ S n, fieldMaxLe (fun v ω ↦ y v * Z v ω) (H n z) (a n * x)) -
                ∏ z ∈ S n, P.real (fieldMaxLe (fun v ω ↦ y v * Z v ω) (H n z) (a n * x))|)
              atTop (𝓝 0)) ∧
          (∀ (H B : ℕ → (Fin d → ℤ) → Finset (Fin d → ℤ)),
            (∀ n, ∀ z ∈ S n, H n z ⊆ gridBox (t_seq n) (x_seq n) z) →
            (∀ n, ∀ z ∈ S n, B n z ⊆ neighborBoxUnion (t_seq n) (x_seq n) z) →
            (∀ n, ∀ z ∈ S n,
              AreCoordSeparated (γ n) (H n z : Set (Fin d → ℤ)) (B n z : Set (Fin d → ℤ))) →
            Tendsto (fun n ↦
              |(∑ z ∈ S n, P.real (fieldMaxGt (fun v ω ↦ y v * Z v ω) (H n z) (a n * x) ∩
                  fieldMaxGt (fun v ω ↦ y v * Z v ω) (B n z) (a n * x))) -
                (∑ z ∈ S n, P.real (fieldMaxGt (fun v ω ↦ y v * Z v ω) (H n z) (a n * x)) *
                  P.real (fieldMaxGt (fun v ω ↦ y v * Z v ω) (B n z) (a n * x)))|)
              atTop (𝓝 0))) := by
  obtain ⟨Benc, Cenc, hCenc, hBenc_avg, hBenc_card, hBenc_sub⟩ :=
    exists_enclosing_averagingBox hgeom
  have ht_pos := (isBoxApproxGeometry_iff.mp hgeom).2.1
  choose αMix γt hγt_pos hmix_t hγt_top hγt_o hαt_lim using fun t ↦ h.exists_pos_mixingScale t
  have hQα (t : ℕ) : Tendsto (fun n ↦ ((outerBoxIndices (t_seq n) (x_seq n) (D n)).card : ℝ) *
      αMix t (γt t n)) atTop (𝓝 0) := by
    have hmul := hgeom.tendsto_card_outerBoxIndices_div.mul (hαt_lim t); rw [one_mul] at hmul
    refine hmul.congr' (hgeom.tendsto_card_atTop.eventually_gt_atTop 0 |>.mono fun n hD ↦ ?_)
    have htp : (0 : ℝ) < coordProdNat (t_seq n) := Nat.cast_pos.mpr (coordProdNat_pos (ht_pos n))
    field_simp [hD.ne', htp.ne']
  filter_upwards [lem_extremalApprox_diffSum_of_enclosingBox hCenc h hgeom ha hBenc_avg hBenc_card]
    with y hy x hx
  obtain ⟨hδ_bdd, hδ_lim⟩ := hy x hx; let δ t n := approxDiffSum P Z Zt (Benc n) y t (a n * x)
  choose τ hτ using fun k : ℕ ↦
    (hδ_lim.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < ((k : ℝ) + 1)⁻¹))).exists
  choose M hM using fun k : ℕ ↦ eventually_atTop.mp <|
    (eventually_all.mpr fun l ↦ (isLittleOCoord_iff.mp (hγt_o (τ k)) l).eventually
      (Iio_mem_nhds (by positivity : (0 : ℝ) < ((k : ℝ) + 1)⁻¹))).and <|
    ((hQα (τ k)).eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < ((k : ℝ) + 1)⁻¹))).and <|
    (eventually_lt_of_limsup_lt (hτ k) (hδ_bdd (τ k))).and <|
    (eventually_all.mpr fun l ↦ (tendstoCoordAtTop_iff.mp (hγt_top (τ k)) l).eventually_gt_atTop k)
  let N : ℕ → ℕ := Nat.rec (M 0) fun k prev ↦ max (prev + 1) (M (k + 1))
  have hN_mono k : N k < N (k + 1) := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hN_ge_M k : M k ≤ N k := by cases k <;> [exact le_rfl; exact le_max_right _ _]
  have hN_ge_id k : k ≤ N k := by
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih => exact Nat.succ_le_of_lt (ih.trans_lt (hN_mono k))
  have hex (n : ℕ) : ∃ m, n < N m := ⟨n + 1, (Nat.lt_succ_self n).trans_le (hN_ge_id (n + 1))⟩
  let m_of (n : ℕ) : ℕ := @Nat.find (fun m ↦ n < N m) (fun _ ↦ Nat.decLt _ _) (hex n)
  let k_of (n : ℕ) : ℕ := @ite _ (N 0 ≤ n) (Nat.decLe _ _) (m_of n - 1) 0
  have hk_spec : ∀ n ≥ N 0, M (k_of n) ≤ n := fun n hn ↦ by
    have hspec : n < N (m_of n) := @Nat.find_spec (fun m ↦ n < N m) (fun _ ↦ Nat.decLt _ _) (hex n)
    have hm_pos : 0 < m_of n := Nat.pos_of_ne_zero fun hm0 ↦ by rw [hm0] at hspec; omega
    have := @Nat.find_min (fun m ↦ n < N m) (fun _ ↦ Nat.decLt _ _) (hex n)
      (m_of n - 1) (Nat.sub_lt hm_pos zero_lt_one)
    simpa [k_of, hn] using (hN_ge_M (m_of n - 1)).trans (by omega)
  have hk_top : Tendsto k_of atTop atTop := by
    rw [tendsto_atTop_atTop]; intro K; refine ⟨N K, fun n hn ↦ ?_⟩
    have hmon : Monotone N := monotone_nat_of_le_succ fun j ↦ (hN_mono j).le
    have hn0 : N 0 ≤ n := (hmon (Nat.zero_le K)).trans hn
    have hspec : n < N (m_of n) := @Nat.find_spec (fun m ↦ n < N m) (fun _ ↦ Nat.decLt _ _) (hex n)
    have hK_lt_m : K < m_of n := by by_contra hle; have := hmon (not_lt.mp hle); omega
    simpa [k_of, hn0] using Nat.le_sub_one_of_lt hK_lt_m
  let t_n (n : ℕ) : ℕ := τ (k_of n); let γ (n : ℕ) : Fin d → ℝ := γt (t_n n) n
  have hinv_k : Tendsto (fun n ↦ ((k_of n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hk_top).congr fun _ ↦ by simp [one_div]
  have hγ_pos n l : 0 < γ n l := hγt_pos (t_n n) n l
  have hQα_n : Tendsto (fun n ↦ ((outerBoxIndices (t_seq n) (x_seq n) (D n)).card : ℝ) *
      αMix (t_n n) (γ n)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv_k
      (Eventually.of_forall fun n ↦ mul_nonneg (Nat.cast_nonneg _)
        ((isBoxSeparatedStrongMixing_iff.mp (hmix_t (t_n n))).1 (γ n) (hγ_pos n)))
      (eventually_atTop.mpr ⟨N 0, fun n hn ↦ (hM (k_of n) n (hk_spec n hn)).2.1.le⟩)
  have hδ_n : Tendsto (fun n ↦ δ (t_n n) n) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv_k
      (Eventually.of_forall fun n ↦ approxDiffSum_nonneg P Z Zt (Benc n) y (t_n n) (a n * x))
      (eventually_atTop.mpr ⟨N 0, fun n hn ↦ (hM (k_of n) n (hk_spec n hn)).2.2.1.le⟩)
  refine ⟨γ, hγ_pos, tendstoCoordAtTop_iff.mpr fun l ↦ tendsto_atTop_mono' atTop
      (eventually_atTop.mpr ⟨N 0, fun n hn ↦ (hM (k_of n) n (hk_spec n hn)).2.2.2 l |>.le⟩)
      (tendsto_natCast_atTop_atTop.comp hk_top),
    isLittleOCoord_iff.mpr fun l ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      hinv_k (Eventually.of_forall fun n ↦ div_nonneg (hγ_pos n l).le (Nat.cast_nonneg _))
      (eventually_atTop.mpr ⟨N 0, fun n hn ↦ (hM (k_of n) n (hk_spec n hn)).1 l |>.le⟩),
    fun S hS ↦ ⟨fun H hH hsep ↦ ?_, fun H B hH hB hsep ↦ ?_⟩⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using (hδ_n.const_mul 2).add hQα_n) (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_
    filter_upwards [hBenc_sub] with n hsubB
    have hdisj := pairwise_disjoint_gridBox (t_seq n) (x_seq n)
    have hbiU_sub : (S n).biUnion (H n) ⊆ Benc n := fun u hu ↦
      let ⟨z, hz, huz⟩ := Finset.mem_biUnion.mp hu; (hsubB z (hS n hz)).1 (hH n z hz huz)
    have hinter_eq (R' : (Fin d → ℤ) → Ω → ℝ) :
        (⋂ z ∈ S n, fieldMaxLe (fun v ω ↦ y v * R' v ω) (H n z) (a n * x)) =
          fieldMaxLe (fun v ω ↦ y v * R' v ω) ((S n).biUnion (H n)) (a n * x) := by
      ext ω; simp only [Set.mem_iInter, mem_fieldMaxLe_iff, Finset.mem_biUnion]
      exact ⟨fun h v ⟨z, hz, hv⟩ ↦ h z hz v hv, fun h z hz v hv ↦ h v ⟨z, hz, hv⟩⟩
    have hbiU_le :
        approxDiffSum P Z Zt ((S n).biUnion (H n)) y (t_n n) (a n * x) ≤ δ (t_n n) n := by
      dsimp [δ]; rw [approxDiffSum_def, approxDiffSum_def]
      exact Finset.sum_le_sum_of_subset_of_nonneg hbiU_sub fun _ _ _ ↦
        add_nonneg measureReal_nonneg measureReal_nonneg
    have ht1 : |P.real (⋂ z ∈ S n, fieldMaxLe (fun v ω ↦ y v * Z v ω) (H n z) (a n * x)) -
        P.real (⋂ z ∈ S n, fieldMaxLe (fun v ω ↦ y v * Zt (t_n n) v ω) (H n z) (a n * x))| ≤
        δ (t_n n) n := by
      rw [hinter_eq Z, hinter_eq (Zt (t_n n))]
      exact (abs_measureReal_fieldMaxLe_sub_le_approxDiffSum P Z Zt _ y (t_n n) (a n * x)).trans
        hbiU_le
    have ht2 : |∏ z ∈ S n, P.real (fieldMaxLe (fun v ω ↦ y v * Zt (t_n n) v ω) (H n z) (a n * x)) -
        ∏ z ∈ S n, P.real (fieldMaxLe (fun v ω ↦ y v * Z v ω) (H n z) (a n * x))| ≤
        δ (t_n n) n := by
      rw [abs_sub_comm]
      refine (abs_prod_sub_prod_le_sum (S n)
        (fun _ _ ↦ ⟨measureReal_nonneg, measureReal_le_one_prob _⟩)
        (fun _ _ ↦ ⟨measureReal_nonneg, measureReal_le_one_prob _⟩)).trans ?_
      refine (Finset.sum_le_sum fun _ _ ↦
        abs_measureReal_fieldMaxLe_sub_le_approxDiffSum P Z Zt _ y (t_n n) (a n * x)).trans ?_
      have hpw : (S n : Set (Fin d → ℤ)).PairwiseDisjoint (H n) :=
        fun z₁ hz₁ z₂ hz₂ hne ↦ (hdisj hne).mono (hH n z₁ hz₁) (hH n z₂ hz₂)
      rwa [show (∑ z ∈ S n, approxDiffSum P Z Zt (H n z) y (t_n n) (a n * x)) =
          approxDiffSum P Z Zt ((S n).biUnion (H n)) y (t_n n) (a n * x) by
        simp only [approxDiffSum_def]; rw [Finset.sum_biUnion hpw]]
    have ht3 := (abs_measureReal_biInter_fieldMaxLe_sub_prod_le (hmix_t (t_n n)) (t_seq n) (x_seq n)
        (γ n) (hγ_pos n) (S n) (H n) (hH n) (hsep n) y (a n * x)).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card (hS n)))
        ((isBoxSeparatedStrongMixing_iff.mp (hmix_t (t_n n))).1 (γ n) (hγ_pos n)))
    exact (abs_sub_le_three _ _ _ _).trans (by linarith)
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using (hδ_n.const_mul (2 * (3 : ℝ) ^ d)).add hQα_n)
      (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_
    filter_upwards [hBenc_sub] with n hsubB
    have hdisj := pairwise_disjoint_gridBox (t_seq n) (x_seq n)
    have hsum_H : ∑ z ∈ S n, approxDiffSum P Z Zt (H n z) y (t_n n) (a n * x) ≤ δ (t_n n) n := by
      have hbiU : (S n).biUnion (H n) ⊆ Benc n := fun u hu ↦
        let ⟨z, hz, huz⟩ := Finset.mem_biUnion.mp hu; (hsubB z (hS n hz)).1 (hH n z hz huz)
      have hpw : (S n : Set (Fin d → ℤ)).PairwiseDisjoint (H n) :=
        fun z₁ hz₁ z₂ hz₂ hne ↦ (hdisj hne).mono (hH n z₁ hz₁) (hH n z₂ hz₂)
      simp only [approxDiffSum_def, δ]; rw [← Finset.sum_biUnion hpw]
      exact Finset.sum_le_sum_of_subset_of_nonneg hbiU fun _ _ _ ↦
        add_nonneg measureReal_nonneg measureReal_nonneg
    have hsum_B : ∑ z ∈ S n, approxDiffSum P Z Zt (B n z) y (t_n n) (a n * x) ≤
        ((3 : ℝ) ^ d - 1) * δ (t_n n) n := by
      simp only [approxDiffSum_def, δ]
      exact sum_neighborBoxUnion_le_enclosing (t_seq n) (x_seq n) (S n) (Benc n) (B n) (hB n)
        (fun z hz ↦ (hsubB z (hS n hz)).2) fun _ ↦ add_nonneg measureReal_nonneg measureReal_nonneg
    have ht1 : |(∑ z ∈ S n, P.real (fieldMaxGt (fun v ω ↦ y v * Z v ω) (H n z) (a n * x) ∩
          fieldMaxGt (fun v ω ↦ y v * Z v ω) (B n z) (a n * x))) -
        (∑ z ∈ S n, P.real (fieldMaxGt (fun v ω ↦ y v * Zt (t_n n) v ω) (H n z) (a n * x) ∩
          fieldMaxGt (fun v ω ↦ y v * Zt (t_n n) v ω) (B n z) (a n * x)))| ≤
        (3 : ℝ) ^ d * δ (t_n n) n := by
      rw [← Finset.sum_sub_distrib]; refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hle := Finset.sum_le_sum fun z (_ : z ∈ S n) ↦
        abs_measureReal_inter_fieldMaxGt_sub_le_approxDiffSum (P := P) (Z := Z) (Zt := Zt)
          (H n z) (B n z) y (t_n n) (a n * x)
      rw [Finset.sum_add_distrib] at hle; linarith
    have ht2 : |(∑ z ∈ S n, P.real (fieldMaxGt (fun v ω ↦ y v * Zt (t_n n) v ω) (H n z) (a n * x)) *
          P.real (fieldMaxGt (fun v ω ↦ y v * Zt (t_n n) v ω) (B n z) (a n * x))) -
        (∑ z ∈ S n, P.real (fieldMaxGt (fun v ω ↦ y v * Z v ω) (H n z) (a n * x)) *
          P.real (fieldMaxGt (fun v ω ↦ y v * Z v ω) (B n z) (a n * x)))| ≤
        (3 : ℝ) ^ d * δ (t_n n) n := by
      rw [abs_sub_comm, ← Finset.sum_sub_distrib]; refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have htri_mul (u₁ v₁ u₂ v₂ : ℝ) (hu₂ : 0 ≤ u₂) (hu₂1 : u₂ ≤ 1) (hv₁ : 0 ≤ v₁)
          (hv₁1 : v₁ ≤ 1) : |u₁ * v₁ - u₂ * v₂| ≤ |u₁ - u₂| + |v₁ - v₂| := by
        rw [show u₁ * v₁ - u₂ * v₂ = (u₁ - u₂) * v₁ + u₂ * (v₁ - v₂) by ring]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg hv₁, abs_of_nonneg hu₂]
        nlinarith [abs_nonneg (u₁ - u₂), abs_nonneg (v₁ - v₂)]
      have hle := Finset.sum_le_sum fun z (_ : z ∈ S n) ↦
        (htri_mul _ _ _ _ measureReal_nonneg (measureReal_le_one_prob _)
          measureReal_nonneg (measureReal_le_one_prob _)).trans
          (add_le_add (abs_measureReal_fieldMaxGt_sub_le_approxDiffSum (H n z) y (t_n n) (a n * x)
              h.stationary_Z (h.stationary_Zt (t_n n)))
            (abs_measureReal_fieldMaxGt_sub_le_approxDiffSum (B n z) y (t_n n) (a n * x)
              h.stationary_Z (h.stationary_Zt (t_n n))))
      rw [Finset.sum_add_distrib] at hle; linarith
    have ht3 := (abs_sum_measureReal_inter_fieldMaxGt_sub_mul_le (hmix_t (t_n n)) (t_seq n)
        (x_seq n) (γ n) (hγ_pos n) (S n) (H n) (B n) (hH n) (hB n) (hsep n) y (a n * x)).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card (hS n)))
        ((isBoxSeparatedStrongMixing_iff.mp (hmix_t (t_n n))).1 (γ n) (hγ_pos n)))
    exact (abs_sub_le_three _ _ _ _).trans (by linarith)

end Lemma14ApproxMixing

end Papers.arxiv_2301_10113
