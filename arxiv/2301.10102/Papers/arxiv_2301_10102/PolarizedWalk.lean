module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin Lyu, "Improved Pseudorandom Generators
   for $\mathsf{AC}^0$ Circuits", arXiv:2301.10102, https://arxiv.org/abs/2301.10102. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_10102.FourierCriticality
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# CHHL19 Polarized Random-Walk Fractional-to-Boolean PRG

Formalizes the CHHL19 polarized random-walk step `polarStep`, the exact subcube-restriction
expectation identity (`multilinearExt_polarStep_eq_restr_avg`), single-step small-bias error and
`√(1 - z_i^2)` potential contraction, deterministic sign rounding `roundToAssign`, and the
Boolean PRG `polarizedWalkPRG` fooling hereditarily half-point critical functions.
-/

public section

namespace Papers.arxiv_2301_10102

open scoped BigOperators

/-! ### CHHL19 Polarized Random-Walk Fractional-to-Boolean PRG -/

/-- Sign contributed by coordinates in `S` fixed by `ρ`. -/
@[expose] noncomputable def restrSign {n : ℕ} (ρ : Restriction n) (S : Finset (Fin n)) : ℝ :=
  ∏ i ∈ S \ ρ.free, match ρ i with
    | none => 1
    | some b => boolToSign b

/-- Fourier coefficients of a restricted Boolean function `restrictFunc f ρ`. -/
theorem fourierCoeff_restrict_eq {n : ℕ} (f : BoolFunc n) (ρ : Restriction n)
    (S : Finset (Fin n)) :
    fourierCoeff (boolToSign ∘ restrictFunc f ρ) S =
      ∑ U : Finset (Fin n),
        if U ∩ ρ.free = S then fourierCoeff (boolToSign ∘ f) U * restrSign ρ U else 0 := by
  have hfn : (boolToSign ∘ restrictFunc f ρ) = fun x =>
      ∑ U : Finset (Fin n),
        (fourierCoeff (boolToSign ∘ f) U * restrSign ρ U) * walshChar (U ∩ ρ.free) x := by
    funext x
    change (boolToSign ∘ f) (ρ.fill x) = _
    rw [← Cslib.BitString.sum_fourierCoeff_mul_chi (boolToSign ∘ f) (ρ.fill x)]
    refine Finset.sum_congr rfl fun U _ => ?_
    rw [mul_assoc]
    congr 1
    rw [Cslib.BitString.chi_eq_prod_signVal]
    unfold restrSign
    rw [walshChar_eq_chi, Cslib.BitString.chi_eq_prod_signVal]
    have hpart : U = (U \ ρ.free) ∪ (U ∩ ρ.free) := (Finset.sdiff_union_inter U _).symm
    conv_lhs => rw [hpart]
    rw [Finset.prod_union (Finset.disjoint_sdiff_inter U _)]
    congr 1
    · refine Finset.prod_congr rfl fun i hi => ?_
      have hnf : i ∉ ρ.free := (Finset.mem_sdiff.mp hi).2
      have hne : ρ i ≠ none := fun h => hnf (by simp [Cslib.BitString.PartialAssignment.free, h])
      cases hρ : ρ i with
      | none => exact absurd hρ hne
      | some b => simp [Cslib.BitString.PartialAssignment.fill, hρ]
    · refine Finset.prod_congr rfl fun i hi => ?_
      have hf : i ∈ ρ.free := (Finset.mem_inter.mp hi).2
      have hnone : ρ i = none := by simpa [Cslib.BitString.PartialAssignment.free] using hf
      simp [Cslib.BitString.PartialAssignment.fill, hnone]
  rw [hfn, fourierCoeff_eq_cslib]
  simp_rw [walshChar_eq_chi]
  rw [Cslib.BitString.fourierCoeff_sum_mul]
  refine Finset.sum_congr rfl fun U _ => ?_
  rw [Cslib.BitString.fourierCoeff_chi]
  split_ifs <;> simp

/-- Single polarized fractional walk step `z_i + (1 - z_i ^ 2) * p * x_i` on `[-1, 1]^n`. -/
@[expose] noncomputable def polarStep {n : ℕ} (p : ℝ) (z x : Fin n → ℝ) : Fin n → ℝ :=
  fun i => z i + (1 - (z i) ^ 2) * p * x i

/-- `polarStep p z x` stays inside `[-1, 1]^n` whenever `0 ≤ p ≤ 1 / 2` and `z, x ∈ [-1, 1]^n`. -/
theorem abs_polarStep_le_one {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp_half : p ≤ 1 / 2)
    {z x : Fin n → ℝ} (hz : ∀ i : Fin n, |z i| ≤ 1) (hx : ∀ i : Fin n, |x i| ≤ 1) :
    ∀ i : Fin n, |polarStep p z x i| ≤ 1 := by
  intro i
  unfold polarStep
  obtain ⟨hzl, hzu⟩ := abs_le.mp (hz i)
  obtain ⟨hxl, hxu⟩ := abs_le.mp (hx i)
  have hb_lo : -(1 / 2 : ℝ) ≤ p * x i := by nlinarith
  have hb_hi : p * x i ≤ 1 / 2 := by nlinarith
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · have hid : (z i + (1 - (z i) ^ 2) * p * x i) - (-1) =
        (1 + z i) * (1 + (1 - z i) * (p * x i)) := by ring
    have h1 : 0 ≤ 1 + z i := by linarith
    have h2 : 0 ≤ 1 + (1 - z i) * (p * x i) := by nlinarith
    nlinarith
  · have hid : 1 - (z i + (1 - (z i) ^ 2) * p * x i) =
        (1 - z i) * (1 - (1 + z i) * (p * x i)) := by ring
    have h1 : 0 ≤ 1 - z i := by linarith
    have h2 : 0 ≤ 1 - (1 + z i) * (p * x i) := by nlinarith
    nlinarith

/-- Single-coordinate probability weights generating `polarStep p z x`. -/
@[expose] noncomputable def polarRestrCoordWeight (u : ℝ) (o : Option Bool) : ℝ :=
  match o with
  | none => (1 - u ^ 2) / 2
  | some false => (u + 1) ^ 2 / 4
  | some true => (u - 1) ^ 2 / 4

/-- Product subcube-restriction distribution `polarRestrDist z` associated with `z ∈ [-1, 1]^n`. -/
@[expose] noncomputable def polarRestrDist {n : ℕ} (z : Fin n → ℝ) (ρ : Restriction n) : ℝ :=
  ∏ i : Fin n, polarRestrCoordWeight (z i) (ρ i)

/-- `polarRestrDist z` is a valid probability distribution for `z ∈ [-1, 1]^n`. -/
theorem polarRestrDist_isProbDist {n : ℕ} {z : Fin n → ℝ} (hz : ∀ i : Fin n, |z i| ≤ 1) :
    IsProbDist (polarRestrDist z) := by
  have huniv : (Finset.univ : Finset (Option Bool)) = {none, some false, some true} := by
    ext o; cases o with | none => simp | some b => cases b <;> simp
  refine ⟨fun ρ => ?_, ?_⟩
  · unfold polarRestrDist
    refine Finset.prod_nonneg fun i _ => ?_
    obtain ⟨hl, hu⟩ := abs_le.mp (hz i)
    cases ρ i with
    | none => dsimp only [polarRestrCoordWeight]; nlinarith
    | some b => cases b <;> dsimp only [polarRestrCoordWeight] <;> positivity
  · unfold polarRestrDist
    rw [(Fintype.prod_sum fun (i : Fin n) (o : Option Bool) =>
      polarRestrCoordWeight (z i) o).symm]
    refine Finset.prod_eq_one fun i _ => ?_
    rw [huniv, Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
    dsimp only [polarRestrCoordWeight]
    ring

/-- **Exact Polarized Step Restriction Identity**:
`multilinearExt f (polarStep p z w) = ∑_ρ polarRestrDist z ρ * multilinearExt (f|_ρ) (2 p w)`. -/
theorem multilinearExt_polarStep_eq_restr_avg {n : ℕ} (f : BoolFunc n) (p : ℝ)
    (z w : Fin n → ℝ) :
    multilinearExt f (polarStep p z w) =
      ∑ ρ : Restriction n, polarRestrDist z ρ *
        multilinearExt (restrictFunc f ρ) (fun i => 2 * p * w i) := by
  have hrestr_ext : ∀ ρ : Restriction n,
      multilinearExt (restrictFunc f ρ) (fun i => 2 * p * w i) =
        ∑ S : Finset (Fin n), fourierCoeff (boolToSign ∘ f) S *
          ∏ i ∈ S, (match ρ i with | none => 2 * p * w i | some b => boolToSign b) := by
    intro ρ
    rw [multilinearExt_eq_sum]
    simp_rw [fourierCoeff_restrict_eq, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ => ?_
    have hcollapse :
        (∑ U : Finset (Fin n),
          (if S ∩ ρ.free = U then fourierCoeff (boolToSign ∘ f) S * restrSign ρ S else 0) *
            ∏ i ∈ U, (2 * p * w i)) =
        (fourierCoeff (boolToSign ∘ f) S * restrSign ρ S) *
          ∏ i ∈ S ∩ ρ.free, (2 * p * w i) := by
      have hite : ∀ U : Finset (Fin n),
          (if S ∩ ρ.free = U then fourierCoeff (boolToSign ∘ f) S * restrSign ρ S else 0) *
              (∏ i ∈ U, (2 * p * w i)) =
            if U = S ∩ ρ.free then
              (fourierCoeff (boolToSign ∘ f) S * restrSign ρ S) * ∏ i ∈ U, (2 * p * w i)
            else 0 := by
        intro U
        by_cases hU : U = S ∩ ρ.free
        · subst hU; simp
        · have hne : S ∩ ρ.free ≠ U := Ne.symm hU
          simp [hU, hne]
      simp_rw [hite]
      rw [Finset.sum_ite_eq']
      simp
    rw [hcollapse, mul_assoc]
    congr 1
    have hpart : S = (S \ ρ.free) ∪ (S ∩ ρ.free) := (Finset.sdiff_union_inter S _).symm
    conv_rhs => rw [hpart]
    rw [Finset.prod_union (Finset.disjoint_sdiff_inter S _)]
    congr 1
    · unfold restrSign
      refine Finset.prod_congr rfl fun i hi => ?_
      have hnot : i ∉ ρ.free := (Finset.mem_sdiff.mp hi).2
      have hne : ρ i ≠ none := fun h =>
        hnot (by simp [Cslib.BitString.PartialAssignment.free, h])
      cases hρ : ρ i with
      | none => exact absurd hρ hne
      | some b => rfl
    · refine Finset.prod_congr rfl fun i hi => ?_
      have hnone : ρ i = none := by
        simpa [Cslib.BitString.PartialAssignment.free] using (Finset.mem_inter.mp hi).2
      rw [hnone]
  simp_rw [hrestr_ext, Finset.mul_sum]
  rw [Finset.sum_comm, multilinearExt_eq_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  have hpull :
      (∑ ρ : Restriction n, polarRestrDist z ρ *
        (fourierCoeff (boolToSign ∘ f) S *
          ∏ i ∈ S, (match ρ i with | none => 2 * p * w i | some b => boolToSign b))) =
      fourierCoeff (boolToSign ∘ f) S *
        ∑ ρ : Restriction n, polarRestrDist z ρ *
          ∏ i ∈ S, (match ρ i with | none => 2 * p * w i | some b => boolToSign b) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ρ _ => by ring
  rw [hpull]
  congr 1
  let factor (i : Fin n) (o : Option Bool) : ℝ :=
    polarRestrCoordWeight (z i) o *
      (if i ∈ S then (match o with | none => 2 * p * w i | some b => boolToSign b) else 1)
  have hprod_pt : ∀ ρ : Restriction n,
      polarRestrDist z ρ *
        (∏ i ∈ S, (match ρ i with | none => 2 * p * w i | some b => boolToSign b)) =
      ∏ i : Fin n, factor i (ρ i) := by
    intro ρ
    unfold polarRestrDist
    have hw_S :
        (∏ i ∈ S, (match ρ i with | none => 2 * p * w i | some b => boolToSign b)) =
        ∏ i : Fin n,
          (if i ∈ S then (match ρ i with | none => 2 * p * w i | some b => boolToSign b)
           else 1) := by
      rw [← Finset.prod_filter]
      congr 1
      ext i
      simp
    rw [hw_S, ← Finset.prod_mul_distrib]
  simp_rw [hprod_pt]
  rw [(Fintype.prod_sum factor).symm]
  have huniv : (Finset.univ : Finset (Option Bool)) = {none, some false, some true} := by
    ext o; cases o with | none => simp | some b => cases b <;> simp
  have hcoord : ∀ i : Fin n, (∑ o : Option Bool, factor i o) =
      if i ∈ S then polarStep p z w i else 1 := by
    intro i
    rw [huniv, Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
    by_cases hi : i ∈ S <;>
      simp [factor, hi, polarRestrCoordWeight, polarStep,
        Cslib.BitString.signVal_true, Cslib.BitString.signVal_false] <;> ring
  simp_rw [hcoord]
  rw [← Finset.prod_filter]
  congr 1
  ext i
  simp

/-- Single-step small-bias error bound for a polarized step on hereditarily half-point
`lam`-critical `f`. -/
theorem polarStep_smallBias_error {s n : ℕ} {f : BoolFunc n} {lam p delta : ℝ}
    (hlam1 : 1 ≤ lam) (hcrit : IsHereditarilyCriticalAtHalf f lam)
    (hp0 : 0 ≤ p) (hplam : p ≤ 1 / (8 * lam)) (hdelta : 0 ≤ delta)
    {z : Fin n → ℝ} (hz : ∀ i : Fin n, |z i| ≤ 1)
    {G : Assignment s → Assignment n} (hG : IsSmallBias G delta) :
    |((1 / (2 ^ s : ℝ)) *
        ∑ u : Assignment s,
          multilinearExt f (polarStep p z (fun i => boolToSign (G u i)))) -
      multilinearExt f z| ≤ delta := by
  have hz_zero : multilinearExt f z =
      ∑ ρ : Restriction n,
        polarRestrDist z ρ * fourierCoeff (boolToSign ∘ restrictFunc f ρ) ∅ := by
    have h0 := multilinearExt_polarStep_eq_restr_avg f 0 z (fun _ => 0)
    have hps0 : polarStep 0 z (fun _ => 0) = z := by funext i; simp [polarStep]
    rw [hps0] at h0
    rw [h0]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    simp [multilinearExt_zero]
  have hpDist := polarRestrDist_isProbDist hz
  have hper_ρ : ∀ ρ : Restriction n,
      |((1 / (2 ^ s : ℝ)) *
          ∑ u : Assignment s,
            multilinearExt (restrictFunc f ρ) (fun i => 2 * p * boolToSign (G u i))) -
        fourierCoeff (boolToSign ∘ restrictFunc f ρ) ∅| ≤ delta := by
    intro ρ
    let g_ρ := restrictFunc f ρ
    let H_ρ (x : Assignment n) : ℝ := multilinearExt g_ρ (fun i => 2 * p * boolToSign (x i))
    have hH_fc : ∀ S : Finset (Fin n),
        fourierCoeff H_ρ S = fourierCoeff (boolToSign ∘ g_ρ) S * (2 * p) ^ S.card := by
      intro S
      have hH_walsh : H_ρ = fun x => ∑ T : Finset (Fin n),
          (fourierCoeff (boolToSign ∘ g_ρ) T * (2 * p) ^ T.card) * walshChar T x := by
        funext x
        dsimp only [H_ρ]
        rw [multilinearExt_eq_sum]
        refine Finset.sum_congr rfl fun T _ => ?_
        rw [Finset.prod_mul_distrib, Finset.prod_const, walshChar_eq_chi,
          Cslib.BitString.chi_eq_prod_signVal]
        ring
      rw [hH_walsh, fourierCoeff_eq_cslib]
      simp_rw [walshChar_eq_chi]
      rw [Cslib.BitString.fourierCoeff_sum_mul_chi]
    have hsb := smallBias_real_fourier_l1_bound hG H_ρ
    have hfc0 : fourierCoeff H_ρ ∅ = fourierCoeff (boolToSign ∘ g_ρ) ∅ := by
      rw [hH_fc ∅, Finset.card_empty, pow_zero, mul_one]
    rw [hfc0] at hsb
    have hl1_le_one :
        (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.Nonempty),
          |fourierCoeff H_ρ S|) ≤ 1 := by
      have hbiU : Finset.univ.filter (fun S : Finset (Fin n) => S.Nonempty) =
          (Finset.Icc 1 n).biUnion (fun k => (Finset.univ : Finset (Fin n)).powersetCard k) := by
        ext S
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_Icc, Finset.mem_powersetCard, Finset.subset_univ]
        constructor
        · intro hne
          exact ⟨S.card, ⟨hne.card_pos, by simpa using S.card_le_univ⟩, rfl⟩
        · rintro ⟨k, ⟨hk1, _⟩, rfl⟩
          exact Finset.card_pos.mp hk1
      have hdisj : ((Finset.Icc 1 n : Set ℕ)).PairwiseDisjoint
          (fun k => (Finset.univ : Finset (Fin n)).powersetCard k) := by
        intro k₁ _ k₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro S h1 h2
        exact hne (((Finset.mem_powersetCard.mp h1).2).symm.trans (Finset.mem_powersetCard.mp h2).2)
      rw [hbiU, Finset.sum_biUnion hdisj]
      have h2p_nn : 0 ≤ 2 * p := mul_nonneg (by norm_num) hp0
      have hlevel : ∀ k ∈ Finset.Icc 1 n,
          (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k, |fourierCoeff H_ρ S|) ≤
            (1 / 2 : ℝ) ^ k := by
        intro k hk
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have hterm_k : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
            |fourierCoeff H_ρ S| = (2 * p) ^ k * |fourierCoeff (boolToSign ∘ g_ρ) S| := by
          intro S hS
          rw [hH_fc S, (Finset.mem_powersetCard.mp hS).2, abs_mul,
            abs_of_nonneg (pow_nonneg h2p_nn k), mul_comm]
        rw [Finset.sum_congr rfl hterm_k, ← Finset.mul_sum]
        have htal := criticalityAtHalf_level_l1_fourier_bound hlam1 (hcrit ρ) hk1
        have hprod_le : (2 * p) * (2 * lam) ≤ 1 / 2 := by
          have h1 : 4 * p * lam ≤ 4 * (1 / (8 * lam)) * lam :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hplam (by norm_num)) (by linarith)
          have h2 : 4 * (1 / (8 * lam)) * lam = 1 / 2 := by
            field_simp [(by linarith : lam ≠ 0)]
            ring
          linarith
        calc
          (2 * p) ^ k *
              (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
                |fourierCoeff (boolToSign ∘ g_ρ) S|)
            ≤ (2 * p) ^ k * (2 * lam) ^ k :=
              mul_le_mul_of_nonneg_left htal (pow_nonneg h2p_nn k)
          _ = ((2 * p) * (2 * lam)) ^ k := (mul_pow _ _ k).symm
          _ ≤ (1 / 2 : ℝ) ^ k := pow_le_pow_left₀ (by positivity) hprod_le k
      exact le_trans (Finset.sum_le_sum hlevel) (sum_half_pow_Icc_le_one n)
    calc
      |((1 / (2 ^ s : ℝ)) * ∑ u : Assignment s, H_ρ (G u)) -
          fourierCoeff (boolToSign ∘ g_ρ) ∅|
        ≤ delta * ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.Nonempty),
            |fourierCoeff H_ρ S| := hsb
      _ ≤ delta * 1 := mul_le_mul_of_nonneg_left hl1_le_one hdelta
      _ = delta := mul_one delta
  have hlhs_eq :
      ((1 / (2 ^ s : ℝ)) *
          ∑ u : Assignment s,
            multilinearExt f (polarStep p z (fun i => boolToSign (G u i)))) -
        multilinearExt f z =
      ∑ ρ : Restriction n, polarRestrDist z ρ *
        (((1 / (2 ^ s : ℝ)) *
            ∑ u : Assignment s,
              multilinearExt (restrictFunc f ρ) (fun i => 2 * p * boolToSign (G u i))) -
          fourierCoeff (boolToSign ∘ restrictFunc f ρ) ∅) := by
    have hsum1 :
        (1 / (2 ^ s : ℝ)) *
            (∑ u : Assignment s,
              multilinearExt f (polarStep p z (fun i => boolToSign (G u i)))) =
          ∑ ρ : Restriction n, polarRestrDist z ρ *
            ((1 / (2 ^ s : ℝ)) *
              ∑ u : Assignment s,
                multilinearExt (restrictFunc f ρ) (fun i => 2 * p * boolToSign (G u i))) := by
      simp_rw [multilinearExt_polarStep_eq_restr_avg f p z]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [← Finset.mul_sum]
      ring
    rw [hsum1, hz_zero, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ρ _ => by ring
  rw [hlhs_eq]
  calc
    |∑ ρ : Restriction n, polarRestrDist z ρ *
        (((1 / (2 ^ s : ℝ)) *
            ∑ u : Assignment s,
              multilinearExt (restrictFunc f ρ) (fun i => 2 * p * boolToSign (G u i))) -
          fourierCoeff (boolToSign ∘ restrictFunc f ρ) ∅)|
      ≤ ∑ ρ : Restriction n,
          |polarRestrDist z ρ *
            (((1 / (2 ^ s : ℝ)) *
                ∑ u : Assignment s,
                  multilinearExt (restrictFunc f ρ) (fun i => 2 * p * boolToSign (G u i))) -
              fourierCoeff (boolToSign ∘ restrictFunc f ρ) ∅)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ ρ : Restriction n, polarRestrDist z ρ *
          |((1 / (2 ^ s : ℝ)) *
              ∑ u : Assignment s,
                multilinearExt (restrictFunc f ρ) (fun i => 2 * p * boolToSign (G u i))) -
            fourierCoeff (boolToSign ∘ restrictFunc f ρ) ∅| := by
        refine Finset.sum_congr rfl fun ρ _ => ?_
        rw [abs_mul, abs_of_nonneg (hpDist.1 ρ)]
    _ ≤ ∑ ρ : Restriction n, polarRestrDist z ρ * delta :=
        Finset.sum_le_sum fun ρ _ => mul_le_mul_of_nonneg_left (hper_ρ ρ) (hpDist.1 ρ)
    _ = (∑ ρ : Restriction n, polarRestrDist z ρ) * delta := (Finset.sum_mul _ _ _).symm
    _ = delta := by rw [hpDist.2, one_mul]

/-- Concave quadratic upper bound `√(1 + α) ≤ 1 + α / 2 - α ^ 2 / 16` for all `α ∈ [-1, 1]`. -/
theorem sqrt_one_add_quad_upper {α : ℝ} (hlo : -1 ≤ α) (hhi : α ≤ 1) :
    Real.sqrt (1 + α) ≤ 1 + α / 2 - α ^ 2 / 16 := by
  rw [Real.sqrt_le_iff]
  refine ⟨by nlinarith, ?_⟩
  have hid : (1 + α / 2 - α ^ 2 / 16) ^ 2 - (1 + α) =
      (α ^ 2 / 16) * (2 - α + α ^ 2 / 16) := by ring
  have h1 : 0 ≤ α ^ 2 / 16 := by positivity
  have h2 : 0 ≤ 2 - α + α ^ 2 / 16 := by nlinarith
  nlinarith

/-- Single-step polarization potential contraction:
under a `delta`-small-bias step `G` with `0 ≤ p ≤ 1 / 4` and `delta ≤ p / 16`,
each coordinate potential `√(1 - z_i^2)` contracts in expectation by `(1 - p ^ 2 / 8)`. -/
theorem polarStep_sqrt_contraction {s n : ℕ} {p delta : ℝ}
    (hp0 : 0 ≤ p) (hp4 : p ≤ 1 / 4) (hdelta_p : delta ≤ p / 16)
    {z : Fin n → ℝ} (hz : ∀ j : Fin n, |z j| ≤ 1)
    {G : Assignment s → Assignment n} (hG : IsSmallBias G delta) (i : Fin n) :
    (1 / (2 ^ s : ℝ)) *
        (∑ u : Assignment s,
          Real.sqrt (1 - (polarStep p z (fun j => boolToSign (G u j)) i) ^ 2)) ≤
      (1 - p ^ 2 / 8) * Real.sqrt (1 - (z i) ^ 2) := by
  obtain ⟨hzl, hzu⟩ := abs_le.mp (hz i)
  have hz2_nn : 0 ≤ 1 - (z i) ^ 2 := by nlinarith
  have hz2_le : 1 - (z i) ^ 2 ≤ 1 := by nlinarith
  let c_const : ℝ := 1 - (1 - (z i) ^ 2) * p ^ 2 / 2 - (z i) ^ 2 * p ^ 2 / 4 -
    (1 - (z i) ^ 2) ^ 2 * p ^ 4 / 16
  let c_lin : ℝ := -(z i * p + z i * (1 - (z i) ^ 2) * p ^ 3 / 4)
  have hpt : ∀ u : Assignment s,
      Real.sqrt (1 - (polarStep p z (fun j => boolToSign (G u j)) i) ^ 2) ≤
        Real.sqrt (1 - (z i) ^ 2) * (c_const + c_lin * boolToSign (G u i)) := by
    intro u
    set x : ℝ := boolToSign (G u i)
    have hx_abs : |x| = 1 := by
      dsimp only [x]; exact Cslib.BitString.abs_signVal (G u i)
    have hx2 : x ^ 2 = 1 := by
      dsimp only [x]
      cases G u i <;> norm_num [Cslib.BitString.signVal_true, Cslib.BitString.signVal_false]
    obtain ⟨hxl, hxu⟩ := abs_le.mp (le_of_eq hx_abs)
    let α : ℝ := -2 * z i * p * x - (1 - (z i) ^ 2) * p ^ 2
    have hα_lo : -1 ≤ α := by
      dsimp only [α]
      have h1 : -1 ≤ z i * x := by nlinarith
      have h2 : z i * x ≤ 1 := by nlinarith
      nlinarith
    have hα_hi : α ≤ 1 := by
      dsimp only [α]
      have h1 : -1 ≤ z i * x := by nlinarith
      have h2 : z i * x ≤ 1 := by nlinarith
      nlinarith
    have hstep_sq : 1 - (polarStep p z (fun j => boolToSign (G u j)) i) ^ 2 =
        (1 - (z i) ^ 2) * (1 + α) := by
      unfold polarStep
      dsimp only [α]
      change 1 - (z i + (1 - (z i) ^ 2) * p * x) ^ 2 = _
      linear_combination -(1 - (z i) ^ 2) ^ 2 * p ^ 2 * hx2
    rw [hstep_sq, Real.sqrt_mul hz2_nn]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    have hq := sqrt_one_add_quad_upper hα_lo hα_hi
    have halg : 1 + α / 2 - α ^ 2 / 16 = c_const + c_lin * x := by
      dsimp only [α, c_const, c_lin]
      linear_combination -(z i) ^ 2 * p ^ 2 / 4 * hx2
    rwa [halg] at hq
  have hc_const_le : c_const ≤ 1 - p ^ 2 / 4 := by
    dsimp only [c_const]
    have hsq4 : 0 ≤ (1 - (z i) ^ 2) ^ 2 * p ^ 4 := by positivity
    nlinarith
  have hc_lin_abs : |c_lin| ≤ 2 * p := by
    dsimp only [c_lin]
    rw [abs_neg, show z i * p + z i * (1 - (z i) ^ 2) * p ^ 3 / 4 =
      z i * (p + (1 - (z i) ^ 2) * p ^ 3 / 4) by ring, abs_mul]
    have hp3_le : (1 - (z i) ^ 2) * p ^ 3 ≤ p := by
      calc
        (1 - (z i) ^ 2) * p ^ 3 ≤ 1 * p ^ 3 :=
          mul_le_mul_of_nonneg_right hz2_le (by positivity)
        _ = p ^ 3 := one_mul _
        _ ≤ p := by nlinarith
    have hpos_r : 0 ≤ p + (1 - (z i) ^ 2) * p ^ 3 / 4 := by positivity
    rw [abs_of_nonneg hpos_r]
    have h1 : |z i| ≤ 1 := hz i
    have h2 : p + (1 - (z i) ^ 2) * p ^ 3 / 4 ≤ 2 * p := by linarith
    exact le_trans (mul_le_mul h1 h2 hpos_r (by norm_num)) (by ring_nf; exact le_rfl)
  have hbias_i : |(1 / (2 ^ s : ℝ)) * ∑ u : Assignment s, boolToSign (G u i)| ≤ delta := by
    have h := hG {i} (Finset.singleton_nonempty i)
    simpa [Cslib.BitString.chi_singleton] using h
  have havg_bound :
      (1 / (2 ^ s : ℝ)) * (∑ u : Assignment s, (c_const + c_lin * boolToSign (G u i))) ≤
        1 - p ^ 2 / 8 := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul,
      Nat.cast_pow, Nat.cast_ofNat, mul_add]
    have h2s : (2 ^ s : ℝ) ≠ 0 := by positivity
    have hconst_avg : (1 / (2 ^ s : ℝ)) * ((2 ^ s : ℝ) * c_const) = c_const := by
      field_simp [h2s]
    rw [hconst_avg]
    have hlin_avg :
        |(1 / (2 ^ s : ℝ)) * (c_lin * ∑ u : Assignment s, boolToSign (G u i))| ≤ p ^ 2 / 8 := by
      rw [show (1 / (2 ^ s : ℝ)) * (c_lin * ∑ u : Assignment s, boolToSign (G u i)) =
        c_lin * ((1 / (2 ^ s : ℝ)) * ∑ u : Assignment s, boolToSign (G u i)) by ring, abs_mul]
      calc
        |c_lin| * |(1 / (2 ^ s : ℝ)) * ∑ u : Assignment s, boolToSign (G u i)|
          ≤ (2 * p) * delta :=
            mul_le_mul hc_lin_abs hbias_i (abs_nonneg _) (by positivity)
        _ ≤ (2 * p) * (p / 16) := mul_le_mul_of_nonneg_left hdelta_p (by positivity)
        _ = p ^ 2 / 8 := by ring
    have hlin_le := (abs_le.mp hlin_avg).2
    linarith
  calc
    (1 / (2 ^ s : ℝ)) *
        (∑ u : Assignment s,
          Real.sqrt (1 - (polarStep p z (fun j => boolToSign (G u j)) i) ^ 2))
      ≤ (1 / (2 ^ s : ℝ)) *
          ∑ u : Assignment s, Real.sqrt (1 - (z i) ^ 2) * (c_const + c_lin * boolToSign (G u i)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ => hpt u) (by positivity)
    _ = Real.sqrt (1 - (z i) ^ 2) *
          ((1 / (2 ^ s : ℝ)) * ∑ u : Assignment s, (c_const + c_lin * boolToSign (G u i))) := by
        rw [← Finset.mul_sum]
        ring
    _ ≤ Real.sqrt (1 - (z i) ^ 2) * (1 - p ^ 2 / 8) :=
        mul_le_mul_of_nonneg_left havg_bound (Real.sqrt_nonneg _)
    _ = (1 - p ^ 2 / 8) * Real.sqrt (1 - (z i) ^ 2) := mul_comm _ _

/-- Deterministic sign rounding `[-1, 1]^n → Assignment n` (`true` iff `z_i < 0`). -/
@[expose] noncomputable def roundToAssign {n : ℕ} (z : Fin n → ℝ) : Assignment n :=
  fun i => decide (z i < 0)

/-- Coordinate rounding error is bounded by `√(1 - z_i^2)`. -/
theorem abs_boolToSign_roundToAssign_sub_le_sqrt {n : ℕ} {z : Fin n → ℝ}
    (hz : ∀ i : Fin n, |z i| ≤ 1) (i : Fin n) :
    |boolToSign (roundToAssign z i) - z i| ≤ Real.sqrt (1 - (z i) ^ 2) := by
  obtain ⟨hzl, hzu⟩ := abs_le.mp (hz i)
  unfold roundToAssign
  by_cases hlt : z i < 0
  · rw [decide_eq_true hlt, boolToSign_eq_signVal, Cslib.BitString.signVal_true]
    have habs : |-1 - z i| = 1 + z i := by
      rw [show -1 - z i = -(1 + z i) by ring, abs_neg, abs_of_nonneg (by linarith)]
    rw [habs, ← Real.sqrt_sq (by linarith : 0 ≤ 1 + z i)]
    exact Real.sqrt_le_sqrt (by nlinarith)
  · rw [decide_eq_false hlt, boolToSign_eq_signVal, Cslib.BitString.signVal_false]
    have habs : |1 - z i| = 1 - z i := abs_of_nonneg (by linarith)
    rw [habs, ← Real.sqrt_sq (by linarith : 0 ≤ 1 - z i)]
    exact Real.sqrt_le_sqrt (by nlinarith)

/-- Rounding error on `multilinearExt f z` is bounded by `∑_i √(1 - z_i^2)`. -/
theorem roundToAssign_multilinearExt_error {n : ℕ} (f : BoolFunc n) {z : Fin n → ℝ}
    (hz : ∀ i : Fin n, |z i| ≤ 1) :
    |boolToSign (f (roundToAssign z)) - multilinearExt f z| ≤
      ∑ i : Fin n, Real.sqrt (1 - (z i) ^ 2) := by
  rw [← multilinearExt_boolToSign f (roundToAssign z)]
  have hround_le : ∀ i : Fin n, |boolToSign (roundToAssign z i)| ≤ 1 := fun i =>
    le_of_eq (Cslib.BitString.abs_signVal (roundToAssign z i))
  exact le_trans (abs_multilinearExt_sub_le_sum f hround_le hz)
    (Finset.sum_le_sum fun i _ => abs_boolToSign_roundToAssign_sub_le_sqrt hz i)

/-- `R`-step CHHL19 polarized random-walk fractional vector driven by `aghpSmallBiasPRG r n`. -/
@[expose] noncomputable def polarizedWalkVec (p : ℝ) (r n : ℕ) :
    (R : ℕ) → Assignment ((2 * r) * R) → (Fin n → ℝ)
  | 0, _ => fun _ => 0
  | R + 1, seed =>
    let pair := splitAddSeed ((2 * r) * R) (2 * r) seed
    polarStep p (polarizedWalkVec p r n R pair.1)
      (fun i => boolToSign (aghpSmallBiasPRG r n pair.2 i))

/-- All coordinates of `polarizedWalkVec` stay in `[-1, 1]`. -/
theorem abs_polarizedWalkVec_le_one {p : ℝ} (hp0 : 0 ≤ p) (hp_half : p ≤ 1 / 2)
    (r n : ℕ) :
    ∀ (R : ℕ) (seed : Assignment ((2 * r) * R)) (i : Fin n),
      |polarizedWalkVec p r n R seed i| ≤ 1 := by
  intro R
  induction R with
  | zero =>
    intro _ _
    norm_num [polarizedWalkVec]
  | succ R ih =>
    intro seed i
    dsimp only [polarizedWalkVec]
    exact abs_polarStep_le_one hp0 hp_half
      (ih (splitAddSeed ((2 * r) * R) (2 * r) seed).1)
      (fun j => le_of_eq (Cslib.BitString.abs_signVal _)) i

/-- Multi-step expectation error of `polarizedWalkVec` on hereditarily half-point critical `f`. -/
theorem polarizedWalkVec_exp_error {n r : ℕ} {f : BoolFunc n} {lam p : ℝ}
    (hlam1 : 1 ≤ lam) (hcrit : IsHereditarilyCriticalAtHalf f lam)
    (hp0 : 0 ≤ p) (hplam : p ≤ 1 / (8 * lam)) :
    ∀ R : ℕ,
      |((1 / (2 ^ ((2 * r) * R) : ℝ)) *
          ∑ seed : Assignment ((2 * r) * R),
            multilinearExt f (polarizedWalkVec p r n R seed)) -
        fourierCoeff (boolToSign ∘ f) ∅| ≤
      (R : ℝ) * ((n : ℝ) / (2 ^ r : ℝ)) := by
  have hp_half : p ≤ 1 / 2 := le_trans hplam (by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith)
  intro R
  induction R with
  | zero =>
    simp only [Nat.mul_zero, pow_zero, div_self (by norm_num : (1 : ℝ) ≠ 0), one_mul,
      Nat.cast_zero, zero_mul]
    have hcard0 : (Finset.univ : Finset (Assignment 0)).card = 1 := by
      simp
    obtain ⟨z₀, hz₀⟩ := Finset.card_eq_one.mp hcard0
    rw [hz₀, Finset.sum_singleton]
    dsimp only [polarizedWalkVec]
    rw [multilinearExt_zero, sub_self, abs_zero]
  | succ R ih =>
    have heq_sum :
        ((1 / (2 ^ ((2 * r) * (R + 1)) : ℝ)) *
            ∑ seed : Assignment ((2 * r) * (R + 1)),
              multilinearExt f (polarizedWalkVec p r n (R + 1) seed)) =
          (1 / (2 ^ ((2 * r) * R) : ℝ)) *
            ∑ prev : Assignment ((2 * r) * R),
              ((1 / (2 ^ (2 * r) : ℝ)) *
                ∑ step : Assignment (2 * r),
                  multilinearExt f
                    (polarStep p (polarizedWalkVec p r n R prev)
                      (fun i => boolToSign (aghpSmallBiasPRG r n step i)))) := by
      have hbij :
          (∑ seed : Assignment ((2 * r) * (R + 1)),
              multilinearExt f (polarizedWalkVec p r n (R + 1) seed)) =
            ∑ pair : Assignment ((2 * r) * R) × Assignment (2 * r),
              multilinearExt f
                (polarizedWalkVec p r n (R + 1)
                  ((splitAddSeed ((2 * r) * R) (2 * r)).symm pair)) :=
        (Equiv.sum_comp (splitAddSeed ((2 * r) * R) (2 * r)).symm
          (fun seed : Assignment ((2 * r) * (R + 1)) =>
            multilinearExt f (polarizedWalkVec p r n (R + 1) seed))).symm
      rw [hbij, Fintype.sum_prod_type]
      have hpow_split : (1 / (2 ^ ((2 * r) * (R + 1)) : ℝ)) =
          (1 / (2 ^ ((2 * r) * R) : ℝ)) * (1 / (2 ^ (2 * r) : ℝ)) := by
        rw [Nat.mul_succ, pow_add, one_div_mul_one_div]
      rw [hpow_split, mul_assoc, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun prev _ => ?_
      congr 1
      refine Finset.sum_congr rfl fun step _ => ?_
      dsimp only [polarizedWalkVec]
      rw [Equiv.apply_symm_apply]
    rw [heq_sum]
    set M_R : ℝ := (1 / (2 ^ ((2 * r) * R) : ℝ)) *
      ∑ prev : Assignment ((2 * r) * R), multilinearExt f (polarizedWalkVec p r n R prev)
    have hstep_diff :
        |((1 / (2 ^ ((2 * r) * R) : ℝ)) *
            ∑ prev : Assignment ((2 * r) * R),
              ((1 / (2 ^ (2 * r) : ℝ)) *
                ∑ step : Assignment (2 * r),
                  multilinearExt f
                    (polarStep p (polarizedWalkVec p r n R prev)
                      (fun i => boolToSign (aghpSmallBiasPRG r n step i))))) - M_R| ≤
          (n : ℝ) / (2 ^ r : ℝ) := by
      dsimp only [M_R]
      rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (2 ^ ((2 * r) * R) : ℝ))]
      have hper : ∀ prev : Assignment ((2 * r) * R),
          |((1 / (2 ^ (2 * r) : ℝ)) *
              ∑ step : Assignment (2 * r),
                multilinearExt f
                  (polarStep p (polarizedWalkVec p r n R prev)
                    (fun i => boolToSign (aghpSmallBiasPRG r n step i)))) -
            multilinearExt f (polarizedWalkVec p r n R prev)| ≤
            (n : ℝ) / (2 ^ r : ℝ) := by
        intro prev
        exact polarStep_smallBias_error hlam1 hcrit hp0 hplam (by positivity)
          (abs_polarizedWalkVec_le_one hp0 hp_half r n R prev)
          (aghpSmallBiasPRG_isSmallBias r n)
      calc
        (1 / (2 ^ ((2 * r) * R) : ℝ)) *
            |∑ prev : Assignment ((2 * r) * R),
              (((1 / (2 ^ (2 * r) : ℝ)) *
                  ∑ step : Assignment (2 * r),
                    multilinearExt f
                      (polarStep p (polarizedWalkVec p r n R prev)
                        (fun i => boolToSign (aghpSmallBiasPRG r n step i)))) -
                multilinearExt f (polarizedWalkVec p r n R prev))|
          ≤ (1 / (2 ^ ((2 * r) * R) : ℝ)) *
              ∑ _prev : Assignment ((2 * r) * R), ((n : ℝ) / (2 ^ r : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (le_trans (Finset.abs_sum_le_sum_abs _ _)
                (Finset.sum_le_sum fun prev _ => hper prev))
              (by positivity)
        _ = (n : ℝ) / (2 ^ r : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
              Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
            have hpos : (2 ^ ((2 * r) * R) : ℝ) ≠ 0 := by positivity
            field_simp [hpos]
    have htri := abs_sub_le
      ((1 / (2 ^ ((2 * r) * R) : ℝ)) *
        ∑ prev : Assignment ((2 * r) * R),
          ((1 / (2 ^ (2 * r) : ℝ)) *
            ∑ step : Assignment (2 * r),
              multilinearExt f
                (polarStep p (polarizedWalkVec p r n R prev)
                  (fun i => boolToSign (aghpSmallBiasPRG r n step i)))))
      M_R (fourierCoeff (boolToSign ∘ f) ∅)
    push_cast
    linarith

/-- Multi-step coordinate potential decay of `polarizedWalkVec`. -/
theorem polarizedWalkVec_sqrt_potential {n r : ℕ} {p : ℝ}
    (hp0 : 0 ≤ p) (hp4 : p ≤ 1 / 4) (hr_bias : (n : ℝ) / (2 ^ r : ℝ) ≤ p / 16) :
    ∀ (R : ℕ) (i : Fin n),
      (1 / (2 ^ ((2 * r) * R) : ℝ)) *
          (∑ seed : Assignment ((2 * r) * R),
            Real.sqrt (1 - (polarizedWalkVec p r n R seed i) ^ 2)) ≤
        (1 - p ^ 2 / 8) ^ R := by
  have hp_half : p ≤ 1 / 2 := by linarith
  intro R
  induction R with
  | zero =>
    intro i
    simp only [Nat.mul_zero, pow_zero, div_self (by norm_num : (1 : ℝ) ≠ 0), one_mul]
    have hcard0 : (Finset.univ : Finset (Assignment 0)).card = 1 := by
      simp
    obtain ⟨z₀, hz₀⟩ := Finset.card_eq_one.mp hcard0
    rw [hz₀, Finset.sum_singleton]
    dsimp only [polarizedWalkVec]
    norm_num
  | succ R ih =>
    intro i
    have heq_sum :
        ((1 / (2 ^ ((2 * r) * (R + 1)) : ℝ)) *
            ∑ seed : Assignment ((2 * r) * (R + 1)),
              Real.sqrt (1 - (polarizedWalkVec p r n (R + 1) seed i) ^ 2)) =
          (1 / (2 ^ ((2 * r) * R) : ℝ)) *
            ∑ prev : Assignment ((2 * r) * R),
              ((1 / (2 ^ (2 * r) : ℝ)) *
                ∑ step : Assignment (2 * r),
                  Real.sqrt
                    (1 - (polarStep p (polarizedWalkVec p r n R prev)
                      (fun j => boolToSign (aghpSmallBiasPRG r n step j)) i) ^ 2)) := by
      have hbij :
          (∑ seed : Assignment ((2 * r) * (R + 1)),
              Real.sqrt (1 - (polarizedWalkVec p r n (R + 1) seed i) ^ 2)) =
            ∑ pair : Assignment ((2 * r) * R) × Assignment (2 * r),
              Real.sqrt
                (1 - (polarizedWalkVec p r n (R + 1)
                  ((splitAddSeed ((2 * r) * R) (2 * r)).symm pair) i) ^ 2) :=
        (Equiv.sum_comp (splitAddSeed ((2 * r) * R) (2 * r)).symm
          (fun seed : Assignment ((2 * r) * (R + 1)) =>
            Real.sqrt (1 - (polarizedWalkVec p r n (R + 1) seed i) ^ 2))).symm
      rw [hbij, Fintype.sum_prod_type]
      have hpow_split : (1 / (2 ^ ((2 * r) * (R + 1)) : ℝ)) =
          (1 / (2 ^ ((2 * r) * R) : ℝ)) * (1 / (2 ^ (2 * r) : ℝ)) := by
        rw [Nat.mul_succ, pow_add, one_div_mul_one_div]
      rw [hpow_split, mul_assoc, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun prev _ => ?_
      congr 1
      refine Finset.sum_congr rfl fun step _ => ?_
      dsimp only [polarizedWalkVec]
      rw [Equiv.apply_symm_apply]
    rw [heq_sum]
    have hper : ∀ prev : Assignment ((2 * r) * R),
        (1 / (2 ^ (2 * r) : ℝ)) *
            (∑ step : Assignment (2 * r),
              Real.sqrt
                (1 - (polarStep p (polarizedWalkVec p r n R prev)
                  (fun j => boolToSign (aghpSmallBiasPRG r n step j)) i) ^ 2)) ≤
          (1 - p ^ 2 / 8) * Real.sqrt (1 - (polarizedWalkVec p r n R prev i) ^ 2) := by
      intro prev
      exact polarStep_sqrt_contraction hp0 hp4 hr_bias
        (abs_polarizedWalkVec_le_one hp0 hp_half r n R prev)
        (aghpSmallBiasPRG_isSmallBias r n) i
    calc
      (1 / (2 ^ ((2 * r) * R) : ℝ)) *
          (∑ prev : Assignment ((2 * r) * R),
            ((1 / (2 ^ (2 * r) : ℝ)) *
              ∑ step : Assignment (2 * r),
                Real.sqrt
                  (1 - (polarStep p (polarizedWalkVec p r n R prev)
                    (fun j => boolToSign (aghpSmallBiasPRG r n step j)) i) ^ 2)))
        ≤ (1 / (2 ^ ((2 * r) * R) : ℝ)) *
            ∑ prev : Assignment ((2 * r) * R),
              (1 - p ^ 2 / 8) * Real.sqrt (1 - (polarizedWalkVec p r n R prev i) ^ 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun prev _ => hper prev) (by positivity)
      _ = (1 - p ^ 2 / 8) *
            ((1 / (2 ^ ((2 * r) * R) : ℝ)) *
              ∑ prev : Assignment ((2 * r) * R),
                Real.sqrt (1 - (polarizedWalkVec p r n R prev i) ^ 2)) := by
          rw [← Finset.mul_sum]
          ring
      _ ≤ (1 - p ^ 2 / 8) * (1 - p ^ 2 / 8) ^ R :=
          mul_le_mul_of_nonneg_left (ih i) (by nlinarith)
      _ = (1 - p ^ 2 / 8) ^ (R + 1) := by ring

/-- **CHHL19 Polarized Random-Walk Boolean PRG**:
runs `R` small-bias polarized steps of size `p` and rounds deterministically to `Assignment n`. -/
@[expose] noncomputable def polarizedWalkPRG (p : ℝ) (r n R : ℕ) :
    Assignment ((2 * r) * R) → Assignment n :=
  fun seed => roundToAssign (polarizedWalkVec p r n R seed)

/-- **Polarized Random-Walk PRG Fooling Theorem for Hereditarily Half-Point Critical Functions**. -/
theorem polarizedWalkPRG_fools_hereditarilyCriticalAtHalf {r n R : ℕ} {lam p eps : ℝ}
    (hlam1 : 1 ≤ lam) (hp0 : 0 ≤ p) (hplam : p ≤ 1 / (8 * lam))
    (hr_bias : (n : ℝ) / (2 ^ r : ℝ) ≤ p / 16)
    (heps : (1 / 2 : ℝ) *
      ((n : ℝ) * (1 - p ^ 2 / 8) ^ R + (R : ℝ) * ((n : ℝ) / (2 ^ r : ℝ))) ≤ eps) :
    EpsFools (polarizedWalkPRG p r n R)
      {f : BoolFunc n | IsHereditarilyCriticalAtHalf f lam} eps := by
  have hp4 : p ≤ 1 / 4 := le_trans hplam (by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith)
  have hp_half : p ≤ 1 / 2 := by linarith
  intro f hf
  rw [abs_prgBitExp_sub_unifBitExp_eq_sign]
  unfold polarizedWalkPRG
  set avg_ml : ℝ := (1 / (2 ^ ((2 * r) * R) : ℝ)) *
    ∑ seed : Assignment ((2 * r) * R), multilinearExt f (polarizedWalkVec p r n R seed)
  have hround_err :
      |((1 / (2 ^ ((2 * r) * R) : ℝ)) *
          ∑ seed : Assignment ((2 * r) * R),
            boolToSign (f (roundToAssign (polarizedWalkVec p r n R seed)))) - avg_ml| ≤
        (n : ℝ) * (1 - p ^ 2 / 8) ^ R := by
    dsimp only [avg_ml]
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (2 ^ ((2 * r) * R) : ℝ))]
    calc
      (1 / (2 ^ ((2 * r) * R) : ℝ)) *
          |∑ seed : Assignment ((2 * r) * R),
            (boolToSign (f (roundToAssign (polarizedWalkVec p r n R seed))) -
              multilinearExt f (polarizedWalkVec p r n R seed))|
        ≤ (1 / (2 ^ ((2 * r) * R) : ℝ)) *
            ∑ seed : Assignment ((2 * r) * R),
              ∑ i : Fin n, Real.sqrt (1 - (polarizedWalkVec p r n R seed i) ^ 2) :=
          mul_le_mul_of_nonneg_left
            (le_trans (Finset.abs_sum_le_sum_abs _ _)
              (Finset.sum_le_sum fun seed _ =>
                roundToAssign_multilinearExt_error f
                  (abs_polarizedWalkVec_le_one hp0 hp_half r n R seed)))
            (by positivity)
      _ = ∑ i : Fin n,
            ((1 / (2 ^ ((2 * r) * R) : ℝ)) *
              ∑ seed : Assignment ((2 * r) * R),
                Real.sqrt (1 - (polarizedWalkVec p r n R seed i) ^ 2)) := by
          rw [Finset.sum_comm, Finset.mul_sum]
      _ ≤ ∑ _i : Fin n, (1 - p ^ 2 / 8) ^ R :=
          Finset.sum_le_sum fun i _ => polarizedWalkVec_sqrt_potential hp0 hp4 hr_bias R i
      _ = (n : ℝ) * (1 - p ^ 2 / 8) ^ R := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hwalk_err := polarizedWalkVec_exp_error (r := r) hlam1 hf hp0 hplam R
  have htri := abs_sub_le
    ((1 / (2 ^ ((2 * r) * R) : ℝ)) *
      ∑ seed : Assignment ((2 * r) * R),
        boolToSign (f (roundToAssign (polarizedWalkVec p r n R seed))))
    avg_ml (fourierCoeff (boolToSign ∘ f) ∅)
  linarith

/-- Polarized random-walk PRG fooling theorem for hereditarily `lam`-critical functions. -/
theorem polarizedWalkPRG_fools_hereditarilyCritical {r n R : ℕ} {lam p eps : ℝ}
    (hlam1 : 1 ≤ lam) (hp0 : 0 ≤ p) (hplam : p ≤ 1 / (8 * lam))
    (hr_bias : (n : ℝ) / (2 ^ r : ℝ) ≤ p / 16)
    (heps : (1 / 2 : ℝ) *
      ((n : ℝ) * (1 - p ^ 2 / 8) ^ R + (R : ℝ) * ((n : ℝ) / (2 ^ r : ℝ))) ≤ eps) :
    EpsFools (polarizedWalkPRG p r n R)
      {f : BoolFunc n | IsHereditarilyCritical f lam} eps := by
  intro f hf
  exact polarizedWalkPRG_fools_hereditarilyCriticalAtHalf hlam1 hp0 hplam hr_bias heps f
    (hf.toAtHalf hlam1)

end Papers.arxiv_2301_10102
