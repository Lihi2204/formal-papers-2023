module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuval Filmus, Itai Leigh, Artur Riazanov,
   Dmitry Sokolov, "Sampling and Certifying Symmetric Functions", arXiv:2305.04363,
   https://arxiv.org/abs/2305.04363. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Logics.Propositional.DNF
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2305_04363.Defs
public import Papers.arxiv_2305_04363.SpreadLemma
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.Union
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Improved Robust Sunflower Lemma, Petal Lemmas, and DNF Sparsification

Proves Theorems 2.3–2.6 and sub-DNF sparsification for *"Sampling and Certifying Symmetric
Functions"* (`arXiv:2305.04363`) under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2305_04363.sunflowerConst`: explicit universal constant `B = 200` for
  Theorem 2.3 and Corollary 2.4.

## Main results

* `Papers.arxiv_2305_04363.exists_robustSunflower_uniform`: Theorem 2.3
  (`thm:improved-sunflower`, `random.tex:513`).
* `Papers.arxiv_2305_04363.exists_robustSunflower_nonempty`: Corollary 2.4
  (`cor:improved-sunflower-cor`, `random.tex:520`).
* `Papers.arxiv_2305_04363.robustSunflower_erase_prob`,
  `Papers.arxiv_2305_04363.robustSunflower_erase`,
  `Papers.arxiv_2305_04363.not_robustSunflower_erase_unconditional`: Lemma 2.5
  (`lem:robust-sunflower-petal-removing`, `random.tex:539`) with exact sharp condition
  `p + ε < 1 / 2` and a counterexample without it.
* `Papers.arxiv_2305_04363.robustSunflower_k_petals_prob`: Lemma 2.6
  (`lem:k-petals-in-robust-sunflower`, `random.tex:582`).
* `Papers.arxiv_2305_04363.dnf_sparsification`: Sub-DNF sparsification derived from
  Corollary 2.4 and Lemma 2.5.
-/

public section

namespace Papers.arxiv_2305_04363

open Cslib Cslib.BitString Cslib.Probability.PMF Cslib.Logic.PL Finset
open scoped unitInterval ENNReal

private theorem finset_sdiff_subset_iff' {ι : Type*} [DecidableEq ι] {a b c : Finset ι} :
    a \ b ⊆ c ↔ a ⊆ c ∪ b := by
  simp only [Finset.subset_iff, Finset.mem_sdiff, Finset.mem_union]
  constructor
  · intro h x hx
    by_cases hxb : x ∈ b
    · exact Or.inr hxb
    · exact Or.inl (h ⟨hx, hxb⟩)
  · intro h x hx
    exact (h hx.1).resolve_right hx.2

/-! ### Theorem 2.3 and Corollary 2.4: Improved Robust Sunflower Lemma -/

/-- Explicit universal constant `B = 200` for Theorem 2.3 (`thm:improved-sunflower`) and
Corollary 2.4 (`cor:improved-sunflower-cor`). -/
def sunflowerConst : ℝ := 200

/-- Numerical value of `sunflowerConst`. -/
theorem sunflowerConst_eq : sunflowerConst = 200 := by
  rw [sunflowerConst]

/-- `sunflowerConst` is positive. -/
theorem sunflowerConst_pos : 0 < sunflowerConst := by
  rw [sunflowerConst_eq]; norm_num

/-- **Theorem 2.3 (`thm:improved-sunflower`, `random.tex:513`)**: Every family `ℱ` of `d`-element
sets (`d ≥ 1`) with `|ℱ| ≥ (B log(d / ε) / p)^d` (for `p, ε ∈ (0, 1 / 2]`) contains a
`(p, ε)`-robust sunflower. -/
theorem exists_robustSunflower_uniform {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ℕ} (hd1 : 1 ≤ d) {p : I} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) ≤ 1 / 2)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) {ℱ : Finset (Finset ι)}
    (hunif : ∀ S ∈ ℱ, S.card = d)
    (hcard : (sunflowerConst * Real.log ((d : ℝ) / ε) / (p : ℝ)) ^ d ≤ (ℱ.card : ℝ)) :
    ∃ 𝒮 ⊆ ℱ, IsRobustSunflower p ε 𝒮 := by
  classical
  let r : ℝ := 150 * Real.log ((d : ℝ) / ε) / (p : ℝ)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 (by omega)
  have hde2 : (2 : ℝ) ≤ (d : ℝ) / ε := by
    rw [le_div_iff₀ hε0]
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd1
    linarith
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
    have : Real.exp (1 / 2 : ℝ) < 2 := by
      have h := Real.exp_bound (x := (1 / 2 : ℝ)) (n := 3) (by norm_num) (by norm_num)
      rw [abs_le] at h
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
      norm_num at h
      linarith
    rw [← Real.log_exp (1 / 2 : ℝ)]
    exact Real.log_lt_log (Real.exp_pos _) this
  have hlog_de : (1 / 2 : ℝ) < Real.log ((d : ℝ) / ε) :=
    lt_of_lt_of_le hlog2 (Real.log_le_log (by norm_num) hde2)
  have hr_gt1 : 1 < r := by
    dsimp [r]
    rw [lt_div_iff₀ hp0]
    nlinarith
  have hr_pos : 0 < r := by linarith
  have hr_lt : r < sunflowerConst * Real.log ((d : ℝ) / ε) / (p : ℝ) := by
    dsimp [r, sunflowerConst]
    rw [div_lt_div_iff_of_pos_right hp0]
    nlinarith
  have hcard_gt : r ^ d < (ℱ.card : ℝ) :=
    lt_of_lt_of_le (pow_lt_pow_left₀ hr_lt hr_pos.le (by omega)) hcard
  have hℱ_pos : 0 < (ℱ.card : ℝ) := lt_trans (by positivity) hcard_gt
  let goodK : Finset (Finset ι) := Finset.univ.filter fun K =>
    r⁻¹ ^ K.card * (ℱ.card : ℝ) ≤ ((ℱ.filter fun S => K ⊆ S).card : ℝ)
  have hgoodK_ne : goodK.Nonempty := by
    refine ⟨∅, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
    simp
  obtain ⟨K, hKmem, hKmax⟩ := goodK.exists_max_image Finset.card hgoodK_ne
  have hKcond : r⁻¹ ^ K.card * (ℱ.card : ℝ) ≤ ((ℱ.filter fun S => K ⊆ S).card : ℝ) :=
    (Finset.mem_filter.1 hKmem).2
  set 𝒮 : Finset (Finset ι) := ℱ.filter fun S => K ⊆ S
  have h𝒮_sub : 𝒮 ⊆ ℱ := Finset.filter_subset _ _
  have h𝒮_card_pos : 0 < (𝒮.card : ℝ) :=
    lt_of_lt_of_le (mul_pos (pow_pos (inv_pos.2 hr_pos) _) hℱ_pos) hKcond
  have h𝒮_ne : 𝒮.Nonempty := Finset.card_pos.1 (by exact_mod_cast h𝒮_card_pos)
  have hKlt : K.card < d := by
    by_contra hge
    push Not at hge
    obtain ⟨S₀, hS₀⟩ := h𝒮_ne
    have hKS₀ : K ⊆ S₀ := (Finset.mem_filter.1 hS₀).2
    have hS₀card : S₀.card = d := hunif S₀ (h𝒮_sub hS₀)
    have hKeq : K = S₀ := Finset.eq_of_subset_of_card_le hKS₀ (by omega)
    have h𝒮_le1 : 𝒮.card ≤ 1 := Finset.card_le_one.2 fun S₁ hS₁ S₂ hS₂ => by
      have h1 : K = S₁ := Finset.eq_of_subset_of_card_le (Finset.mem_filter.1 hS₁).2
        (by rw [hunif S₁ (h𝒮_sub hS₁)]; omega)
      have h2 : K = S₂ := Finset.eq_of_subset_of_card_le (Finset.mem_filter.1 hS₂).2
        (by rw [hunif S₂ (h𝒮_sub hS₂)]; omega)
      exact h1.symm.trans h2
    have h1 : (𝒮.card : ℝ) ≤ 1 := by exact_mod_cast h𝒮_le1
    have hKeqd : K.card = d := hKeq ▸ hS₀card
    rw [hKeqd, inv_pow] at hKcond
    have hgt1 : 1 < (r ^ d)⁻¹ * (ℱ.card : ℝ) := by
      rw [inv_mul_eq_div, one_lt_div (pow_pos hr_pos d)]
      exact hcard_gt
    linarith
  let 𝒢 : Finset (Finset ι) := 𝒮.image (· \ K)
  have hinj : Set.InjOn (fun S : Finset ι => S \ K) 𝒮 := fun S₁ hS₁ S₂ hS₂ heq => by
    dsimp only at heq
    rw [← Finset.sdiff_union_of_subset (Finset.mem_filter.1 hS₁).2,
      ← Finset.sdiff_union_of_subset (Finset.mem_filter.1 hS₂).2, heq]
  have h𝒢_card : 𝒢.card = 𝒮.card := Finset.card_image_of_injOn hinj
  have h𝒢_ne : 𝒢.Nonempty := h𝒮_ne.image _
  have h𝒢_unif : ∀ A ∈ 𝒢, A.card ≤ d - K.card := by
    intro A hA
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.1 hA
    rw [Finset.card_sdiff_of_subset (Finset.mem_filter.1 hS).2, hunif S (h𝒮_sub hS)]
  have h𝒢_sp : IsSpread r (uniformOfFinset 𝒢 h𝒢_ne) := by
    rw [isSpread_iff]
    intro T
    rw [toOuterMeasure_uniformOfFinset_toReal, h𝒢_card]
    simp only [Set.mem_ofPred_eq]
    by_cases hT0 : T = ∅
    · subst hT0
      simp only [Finset.empty_subset, Finset.filter_true, h𝒢_card, Finset.card_empty, pow_zero]
      rw [div_self h𝒮_card_pos.ne']
    · by_cases hdisj : Disjoint T K
      · have hfilt_card : (𝒢.filter fun A => T ⊆ A).card =
            (ℱ.filter fun S => K ∪ T ⊆ S).card := by
          refine Finset.card_nbij' (fun A => A ∪ K) (fun S => S \ K) ?_ ?_ ?_ ?_
          · intro A hA
            obtain ⟨hA𝒢, hTA⟩ := Finset.mem_filter.1 hA
            obtain ⟨S, hS, rfl⟩ := Finset.mem_image.1 hA𝒢
            have hKS : K ⊆ S := (Finset.mem_filter.1 hS).2
            dsimp only
            rw [Finset.sdiff_union_of_subset hKS]
            exact Finset.mem_filter.2 ⟨h𝒮_sub hS,
              Finset.union_subset hKS (hTA.trans Finset.sdiff_subset)⟩
          · intro S hS
            obtain ⟨hSℱ, hKTS⟩ := Finset.mem_filter.1 hS
            have hKS : K ⊆ S := Finset.subset_union_left.trans hKTS
            have hTS : T ⊆ S := Finset.subset_union_right.trans hKTS
            refine Finset.mem_filter.2 ⟨Finset.mem_image.2
              ⟨S, Finset.mem_filter.2 ⟨hSℱ, hKS⟩, rfl⟩, ?_⟩
            exact Finset.subset_sdiff.2 ⟨hTS, hdisj⟩
          · intro A hA
            obtain ⟨S, hS, rfl⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hA).1
            dsimp only
            rw [Finset.sdiff_union_of_subset (Finset.mem_filter.1 hS).2]
          · intro S hS
            exact Finset.sdiff_union_of_subset (Finset.subset_union_left.trans
              (Finset.mem_filter.1 hS).2)
        rw [hfilt_card, div_le_iff₀ h𝒮_card_pos]
        have hnot_mem : K ∪ T ∉ goodK := by
          intro hmem
          have hle := hKmax (K ∪ T) hmem
          rw [Finset.card_union_of_disjoint hdisj.symm] at hle
          have hTpos : 0 < T.card := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hT0)
          omega
        have hlt : ((ℱ.filter fun S => K ∪ T ⊆ S).card : ℝ) <
            r⁻¹ ^ (K ∪ T).card * (ℱ.card : ℝ) := by
          simpa [goodK] using hnot_mem
        rw [Finset.card_union_of_disjoint hdisj.symm, pow_add] at hlt
        have hrinv_nn : 0 ≤ r⁻¹ ^ T.card := by positivity
        calc ((ℱ.filter fun S => K ∪ T ⊆ S).card : ℝ)
            ≤ r⁻¹ ^ K.card * r⁻¹ ^ T.card * (ℱ.card : ℝ) := hlt.le
          _ = r⁻¹ ^ T.card * (r⁻¹ ^ K.card * (ℱ.card : ℝ)) := by ring
          _ ≤ r⁻¹ ^ T.card * (𝒮.card : ℝ) := mul_le_mul_of_nonneg_left hKcond hrinv_nn
      · have hemp : (𝒢.filter fun A => T ⊆ A) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro A hA
          obtain ⟨hA𝒢, hTA⟩ := Finset.mem_filter.1 hA
          obtain ⟨S, _, rfl⟩ := Finset.mem_image.1 hA𝒢
          exact hdisj (Finset.sdiff_disjoint.mono_left hTA)
        rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div]
        positivity
  have hkern : setFamilyKernel 𝒮 h𝒮_ne = K := by
    apply Finset.Subset.antisymm
    · intro x hx
      by_contra hxK
      have hT_all : ∀ A ∈ 𝒢, {x} ⊆ A := by
        intro A hA
        obtain ⟨S, hS, rfl⟩ := Finset.mem_image.1 hA
        exact Finset.singleton_subset_iff.2 (Finset.mem_sdiff.2
          ⟨(mem_setFamilyKernel h𝒮_ne).1 hx S hS, hxK⟩)
      have hsp1 := (isSpread_iff.1 h𝒢_sp) {x}
      rw [toOuterMeasure_uniformOfFinset_toReal, Finset.card_singleton, pow_one] at hsp1
      simp only [Set.mem_ofPred_eq] at hsp1
      have hfilt : (𝒢.filter fun A => {x} ⊆ A) = 𝒢 :=
        Finset.filter_true_of_mem hT_all
      rw [hfilt, div_self (Nat.cast_ne_zero.2 h𝒢_ne.card_pos.ne')] at hsp1
      have hinv_lt : r⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr_gt1
      linarith
    · intro x hx
      exact (mem_setFamilyKernel h𝒮_ne).2 fun S hS => (Finset.mem_filter.1 hS).2 hx
  have hKnotin : K ∉ 𝒮 := fun hK => by
    have := hunif K (h𝒮_sub hK)
    omega
  have hspread_prob :
      1 - ε ≤ ((bernoulliSubsetPMF ι p).toOuterMeasure {R | ∃ A ∈ 𝒢, A ⊆ R}).toReal := by
    have hd'_pos : 1 ≤ d - K.card := by omega
    have hr_le : 150 * Real.log (((d - K.card : ℕ) : ℝ) / ε) / (p : ℝ) ≤ r := by
      dsimp [r]
      refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by norm_num)) hp0.le
      refine Real.log_le_log (div_pos (Nat.cast_pos.2 (by omega)) hε0) ?_
      exact div_le_div_of_nonneg_right (Nat.cast_le.2 (Nat.sub_le d K.card)) hε0.le
    exact spread_miss_prob_le h𝒢_ne hd'_pos h𝒢_unif hp0 hp1 hε0 hε1 hr_le h𝒢_sp
  have hevent : {R : Finset ι | ∃ A ∈ 𝒢, A ⊆ R} = {R : Finset ι | ∃ S ∈ 𝒮, S ⊆ R ∪ K} := by
    ext R
    simp only [Set.mem_ofPred_eq, 𝒢, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨S, hS, rfl⟩, hSR⟩
      exact ⟨S, hS, finset_sdiff_subset_iff'.1 hSR⟩
    · rintro ⟨S, hS, hSRK⟩
      exact ⟨S \ K, ⟨S, hS, rfl⟩, finset_sdiff_subset_iff'.2 hSRK⟩
  refine ⟨𝒮, h𝒮_sub, isRobustSunflower_iff.2 ⟨h𝒮_ne, hkern ▸ hKnotin, ?_⟩⟩
  rwa [hkern, ← hevent]

/-- **Corollary 2.4 (`cor:improved-sunflower-cor`, `random.tex:520`)**: Every family `ℱ` of
nonempty sets of size at most `d` (`d ≥ 1`) with `|ℱ| ≥ d * (B log(d / ε) / p)^d` (for
`p, ε ∈ (0, 1 / 2]`) contains a `(p, ε)`-robust sunflower. -/
theorem exists_robustSunflower_nonempty {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ℕ} (hd1 : 1 ≤ d) {p : I} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) ≤ 1 / 2)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) {ℱ : Finset (Finset ι)}
    (hne : ∀ S ∈ ℱ, S.Nonempty) (hle : ∀ S ∈ ℱ, S.card ≤ d)
    (hcard : (d : ℝ) * (sunflowerConst * Real.log ((d : ℝ) / ε) / (p : ℝ)) ^ d ≤ (ℱ.card : ℝ)) :
    ∃ 𝒮 ⊆ ℱ, IsRobustSunflower p ε 𝒮 := by
  classical
  let sizes : Finset ℕ := Finset.Icc 1 d
  have hsizes_ne : sizes.Nonempty := ⟨1, Finset.mem_Icc.2 ⟨le_rfl, hd1⟩⟩
  have hsum : ∑ k ∈ sizes, (ℱ.filter fun S => S.card = k).card = ℱ.card := by
    rw [Finset.sum_card_fiberwise_eq_card_filter]
    have hfilt : ℱ.filter (fun S => S.card ∈ sizes) = ℱ :=
      Finset.filter_true_of_mem fun S hS => Finset.mem_Icc.2 ⟨(hne S hS).card_pos, hle S hS⟩
    rw [hfilt]
  obtain ⟨d₀, hd₀_mem, hd₀_max⟩ := sizes.exists_max_image
    (fun k => (ℱ.filter fun S => S.card = k).card) hsizes_ne
  have hd₀1 : 1 ≤ d₀ := (Finset.mem_Icc.1 hd₀_mem).1
  have hd₀le : d₀ ≤ d := (Finset.mem_Icc.1 hd₀_mem).2
  have hle_sum : ℱ.card ≤ d * (ℱ.filter fun S => S.card = d₀).card := by
    calc ℱ.card = ∑ k ∈ sizes, (ℱ.filter fun S => S.card = k).card := hsum.symm
      _ ≤ ∑ _k ∈ sizes, (ℱ.filter fun S => S.card = d₀).card := Finset.sum_le_sum hd₀_max
      _ = d * (ℱ.filter fun S => S.card = d₀).card := by
          rw [Finset.sum_const, Nat.card_Icc, show d + 1 - 1 = d by omega, smul_eq_mul]
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 (by omega)
  have hbase_ge1 : 1 ≤ sunflowerConst * Real.log ((d₀ : ℝ) / ε) / (p : ℝ) := by
    have hde2 : (2 : ℝ) ≤ (d₀ : ℝ) / ε := by
      rw [le_div_iff₀ hε0]
      have : (1 : ℝ) ≤ d₀ := by exact_mod_cast hd₀1
      linarith
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
      have : Real.exp (1 / 2 : ℝ) < 2 := by
        have h := Real.exp_bound (x := (1 / 2 : ℝ)) (n := 3) (by norm_num) (by norm_num)
        rw [abs_le] at h
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
        norm_num at h
        linarith
      rw [← Real.log_exp (1 / 2 : ℝ)]
      exact Real.log_lt_log (Real.exp_pos _) this
    have hlog : (1 / 2 : ℝ) < Real.log ((d₀ : ℝ) / ε) :=
      lt_of_lt_of_le hlog2 (Real.log_le_log (by norm_num) hde2)
    rw [one_le_div hp0, sunflowerConst]
    nlinarith
  have hbase_mono : sunflowerConst * Real.log ((d₀ : ℝ) / ε) / (p : ℝ) ≤
      sunflowerConst * Real.log ((d : ℝ) / ε) / (p : ℝ) := by
    refine div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left ?_ sunflowerConst_pos.le) hp0.le
    exact Real.log_le_log (div_pos (Nat.cast_pos.2 (by omega)) hε0)
      (div_le_div_of_nonneg_right (Nat.cast_le.2 hd₀le) hε0.le)
  have hsub_card : (sunflowerConst * Real.log ((d₀ : ℝ) / ε) / (p : ℝ)) ^ d₀ ≤
      ((ℱ.filter fun S => S.card = d₀).card : ℝ) := by
    have h1 : (sunflowerConst * Real.log ((d : ℝ) / ε) / (p : ℝ)) ^ d ≤
        ((ℱ.filter fun S => S.card = d₀).card : ℝ) := by
      have hcast : (ℱ.card : ℝ) ≤ (d : ℝ) * ((ℱ.filter fun S => S.card = d₀).card : ℝ) := by
        exact_mod_cast hle_sum
      nlinarith
    calc (sunflowerConst * Real.log ((d₀ : ℝ) / ε) / (p : ℝ)) ^ d₀
        ≤ (sunflowerConst * Real.log ((d₀ : ℝ) / ε) / (p : ℝ)) ^ d :=
          pow_le_pow_right₀ hbase_ge1 hd₀le
      _ ≤ (sunflowerConst * Real.log ((d : ℝ) / ε) / (p : ℝ)) ^ d :=
          pow_le_pow_left₀ (by linarith) hbase_mono d
      _ ≤ ((ℱ.filter fun S => S.card = d₀).card : ℝ) := h1
  obtain ⟨𝒮, h𝒮sub, h𝒮⟩ := exists_robustSunflower_uniform hd₀1 hp0 hp1 hε0 hε1
    (fun S hS => (Finset.mem_filter.1 hS).2) hsub_card
  exact ⟨𝒮, h𝒮sub.trans (Finset.filter_subset _ _), h𝒮⟩

/-! ### Lemma 2.5: Removing a Petal from a Robust Sunflower -/

private noncomputable def ternaryCoin {p : I} (hp : 2 * (p : ℝ) ≤ 1) : PMF (Fin 3) :=
  PMF.ofFintype
    (fun c : Fin 3 =>
      if c = 0 then ENNReal.ofReal (p : ℝ)
      else if c = 1 then ENNReal.ofReal (p : ℝ)
      else ENNReal.ofReal (1 - 2 * (p : ℝ)))
    (by
      rw [Fin.sum_univ_three]
      simp only [Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one,
        Fin.reduceEq]
      rw [← ENNReal.ofReal_add p.2.1 p.2.1,
        ← ENNReal.ofReal_add (add_nonneg p.2.1 p.2.1) (sub_nonneg.2 hp)]
      have : (p : ℝ) + (p : ℝ) + (1 - 2 * (p : ℝ)) = 1 := by ring
      rw [this, ENNReal.ofReal_one])

/-- **Lemma 2.5 (`lem:robust-sunflower-petal-removing`, probability bound)**: Removing any petal
`N` from a `(p, ε)`-robust sunflower `ℱ` with kernel `K` (for `2 * p ≤ 1`) leaves a family whose
covering probability under `bernoulliSubsetPMF ι (2 * p)` relative to `K` is at least `1 - 2 * ε`.
-/
theorem robustSunflower_erase_prob {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : I} (hp : 2 * (p : ℝ) ≤ 1) {ε : ℝ} {ℱ : Finset (Finset ι)}
    (hℱ : ℱ.Nonempty) (hK : setFamilyKernel ℱ hℱ ∉ ℱ)
    (hprob : 1 - ε ≤ ((bernoulliSubsetPMF ι p).toOuterMeasure
      {R | ∃ S ∈ ℱ, S ⊆ R ∪ setFamilyKernel ℱ hℱ}).toReal)
    (N : Finset ι) :
    1 - 2 * ε ≤
      ((bernoulliSubsetPMF ι ⟨2 * (p : ℝ), by linarith [p.2.1], hp⟩).toOuterMeasure
        {R | ∃ S ∈ ℱ.erase N, S ⊆ R ∪ setFamilyKernel ℱ hℱ}).toReal := by
  classical
  let K := setFamilyKernel ℱ hℱ
  change K ∉ ℱ at hK
  let p2 : I := ⟨2 * (p : ℝ), by linarith [p.2.1], hp⟩
  let τ : PMF (ι → Fin 3) := Cslib.Probability.PMF.pi (fun _ : ι => ternaryCoin hp)
  let R₁ : (ι → Fin 3) → Finset ι := fun c => Finset.univ.filter fun i => c i = 0
  let R₂ : (ι → Fin 3) → Finset ι := fun c => Finset.univ.filter fun i => c i = 1
  let R₁₂ : (ι → Fin 3) → Finset ι := fun c => Finset.univ.filter fun i => c i = 0 ∨ c i = 1
  have hlaw₁ : τ.map R₁ = bernoulliSubsetPMF ι p := by
    have hcoord : (ternaryCoin hp).map (fun c : Fin 3 => decide (c = 0)) = coin p := by
      ext b
      rw [PMF.map_apply, tsum_fintype, Fin.sum_univ_three]
      cases b
      · simp only [ternaryCoin, PMF.ofFintype_apply, Fin.isValue, ↓reduceIte,
          Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, Fin.reduceEq, decide_true,
          Bool.false_eq_true, decide_false, zero_add, coin_apply]
        rw [← ENNReal.ofReal_add p.2.1 (sub_nonneg.2 hp)]
        congr 1; ring
      · simp [ternaryCoin, coin_apply]
    have h1 : τ.map R₁ = (τ.map fun c i => decide (c i = 0)).map
        (fun x => Finset.univ.filter fun i => x i = true) := by
      rw [PMF.map_comp]
      rfl
    rw [h1, bernoulliSubsetPMF_eq_map, bernoulliBoolPMF_eq_product, productBoolPMF_eq_pi]
    congr 1
    dsimp only [τ]
    exact (pi_map (p := fun _ : ι => ternaryCoin hp)
      (f := fun _ (c : Fin 3) => decide (c = 0))).symm.trans (by simp only [hcoord])
  have hlaw₂ : τ.map R₂ = bernoulliSubsetPMF ι p := by
    have hcoord : (ternaryCoin hp).map (fun c : Fin 3 => decide (c = 1)) = coin p := by
      ext b
      rw [PMF.map_apply, tsum_fintype, Fin.sum_univ_three]
      cases b
      · simp only [ternaryCoin, PMF.ofFintype_apply, Fin.isValue, ↓reduceIte,
          Fin.reduceEq, decide_false, decide_true, Bool.false_eq_true, add_zero, coin_apply]
        rw [← ENNReal.ofReal_add p.2.1 (sub_nonneg.2 hp)]
        congr 1; ring
      · simp [ternaryCoin, coin_apply]
    have h1 : τ.map R₂ = (τ.map fun c i => decide (c i = 1)).map
        (fun x => Finset.univ.filter fun i => x i = true) := by
      rw [PMF.map_comp]
      rfl
    rw [h1, bernoulliSubsetPMF_eq_map, bernoulliBoolPMF_eq_product, productBoolPMF_eq_pi]
    congr 1
    dsimp only [τ]
    exact (pi_map (p := fun _ : ι => ternaryCoin hp)
      (f := fun _ (c : Fin 3) => decide (c = 1))).symm.trans (by simp only [hcoord])
  have hlaw₁₂ : τ.map R₁₂ = bernoulliSubsetPMF ι p2 := by
    have hcoord : (ternaryCoin hp).map (fun c : Fin 3 => decide (c = 0 ∨ c = 1)) = coin p2 := by
      ext b
      rw [PMF.map_apply, tsum_fintype, Fin.sum_univ_three]
      cases b
      · simp [ternaryCoin, coin_apply, p2]
      · simp only [ternaryCoin, PMF.ofFintype_apply, Fin.isValue, ↓reduceIte,
          Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, Fin.reduceEq, true_or, decide_true,
          or_true, or_self, decide_false, Bool.true_eq_false, add_zero, coin_apply, p2]
        rw [← ENNReal.ofReal_add p.2.1 p.2.1]
        congr 1; ring
    have h1 : τ.map R₁₂ = (τ.map fun c i => decide (c i = 0 ∨ c i = 1)).map
        (fun x => Finset.univ.filter fun i => x i = true) := by
      rw [PMF.map_comp]
      rfl
    rw [h1, bernoulliSubsetPMF_eq_map, bernoulliBoolPMF_eq_product, productBoolPMF_eq_pi]
    congr 1
    dsimp only [τ]
    exact (pi_map (p := fun _ : ι => ternaryCoin hp)
      (f := fun _ (c : Fin 3) => decide (c = 0 ∨ c = 1))).symm.trans (by simp only [hcoord])
  let E₁ : Set (ι → Fin 3) := {c | ∃ S ∈ ℱ, S ⊆ R₁ c ∪ K}
  let E₂ : Set (ι → Fin 3) := {c | ∃ S ∈ ℱ, S ⊆ R₂ c ∪ K}
  let E₁₂ : Set (ι → Fin 3) := {c | ∃ S ∈ ℱ.erase N, S ⊆ R₁₂ c ∪ K}
  have hsub : E₁ ∩ E₂ ⊆ E₁₂ := by
    rintro c ⟨⟨S₁, hS₁, h1⟩, ⟨S₂, hS₂, h2⟩⟩
    have hne : S₁ ≠ S₂ := by
      rintro rfl
      have hsubK : S₁ ⊆ K := by
        intro x hx
        rcases Finset.mem_union.1 (h1 hx) with hx1 | hxK
        · rcases Finset.mem_union.1 (h2 hx) with hx2 | hxK
          · have h0 : c x = 0 := (Finset.mem_filter.1 hx1).2
            have h1' : c x = 1 := (Finset.mem_filter.1 hx2).2
            exact absurd (h0.symm.trans h1') (by decide)
          · exact hxK
        · exact hxK
      have heqK : S₁ = K := Finset.Subset.antisymm hsubK (setFamilyKernel_subset hℱ hS₁)
      exact hK (heqK ▸ hS₁)
    have hR1sub : R₁ c ⊆ R₁₂ c := fun x hx =>
      Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inl (Finset.mem_filter.1 hx).2⟩
    have hR2sub : R₂ c ⊆ R₁₂ c := fun x hx =>
      Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inr (Finset.mem_filter.1 hx).2⟩
    by_cases h1N : S₁ = N
    · exact ⟨S₂, Finset.mem_erase.2 ⟨h1N ▸ hne.symm, hS₂⟩,
        h2.trans (Finset.union_subset_union_left hR2sub)⟩
    · exact ⟨S₁, Finset.mem_erase.2 ⟨h1N, hS₁⟩,
        h1.trans (Finset.union_subset_union_left hR1sub)⟩
  have hE₁ : 1 - ε ≤ (τ.toOuterMeasure E₁).toReal := by
    have heq : τ.toOuterMeasure E₁ =
        (bernoulliSubsetPMF ι p).toOuterMeasure {R | ∃ S ∈ ℱ, S ⊆ R ∪ K} := by
      rw [← hlaw₁, PMF.toOuterMeasure_map_apply]; rfl
    rw [heq]; exact hprob
  have hE₂ : 1 - ε ≤ (τ.toOuterMeasure E₂).toReal := by
    have heq : τ.toOuterMeasure E₂ =
        (bernoulliSubsetPMF ι p).toOuterMeasure {R | ∃ S ∈ ℱ, S ⊆ R ∪ K} := by
      rw [← hlaw₂, PMF.toOuterMeasure_map_apply]; rfl
    rw [heq]; exact hprob
  have hE₁₂ : (τ.toOuterMeasure E₁₂).toReal =
      ((bernoulliSubsetPMF ι p2).toOuterMeasure {R | ∃ S ∈ ℱ.erase N, S ⊆ R ∪ K}).toReal := by
    rw [← hlaw₁₂, PMF.toOuterMeasure_map_apply]; rfl
  have hunion : (τ.toOuterMeasure (E₁ᶜ ∪ E₂ᶜ)).toReal ≤
      (τ.toOuterMeasure E₁ᶜ).toReal + (τ.toOuterMeasure E₂ᶜ).toReal :=
    ENNReal.toReal_le_add (MeasureTheory.measure_union_le E₁ᶜ E₂ᶜ)
      (toOuterMeasure_ne_top _ _) (toOuterMeasure_ne_top _ _)
  have hc1 := toOuterMeasure_toReal_add_compl τ E₁
  have hc2 := toOuterMeasure_toReal_add_compl τ E₂
  have hc12 := toOuterMeasure_toReal_add_compl τ (E₁ ∩ E₂)
  rw [Set.compl_inter] at hc12
  have hmono : (τ.toOuterMeasure (E₁ ∩ E₂)).toReal ≤ (τ.toOuterMeasure E₁₂).toReal :=
    ENNReal.toReal_mono (toOuterMeasure_ne_top _ _) (τ.toOuterMeasure.mono hsub)
  rw [← hE₁₂]
  linarith

/-- **Lemma 2.5 (`lem:robust-sunflower-petal-removing`, sharp repaired form)**: If `ℱ` is a
`(p, ε)`-robust sunflower with kernel `K` and `p + ε < 1 / 2`, then removing any petal `N` yields
a `(2 * p, 2 * ε)`-robust sunflower whose kernel is still literally `K`. -/
theorem robustSunflower_erase {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : I} {ε : ℝ} (hpε : (p : ℝ) + ε < 1 / 2) (hε0 : 0 ≤ ε)
    {ℱ : Finset (Finset ι)} (hℱ : ℱ.Nonempty) (hK : setFamilyKernel ℱ hℱ ∉ ℱ)
    (hprob : 1 - ε ≤ ((bernoulliSubsetPMF ι p).toOuterMeasure
      {R | ∃ S ∈ ℱ, S ⊆ R ∪ setFamilyKernel ℱ hℱ}).toReal)
    (N : Finset ι) :
    let p2 : I := ⟨2 * (p : ℝ), by linarith [p.2.1], by linarith⟩
    ∃ hne : (ℱ.erase N).Nonempty,
      setFamilyKernel (ℱ.erase N) hne = setFamilyKernel ℱ hℱ ∧
      IsRobustSunflower p2 (2 * ε) (ℱ.erase N) := by
  classical
  have hp : 2 * (p : ℝ) ≤ 1 := by linarith
  let p2 : I := ⟨2 * (p : ℝ), by linarith [p.2.1], hp⟩
  have hprob' : 1 - 2 * ε ≤ ((bernoulliSubsetPMF ι p2).toOuterMeasure
      {R | ∃ S ∈ ℱ.erase N, S ⊆ R ∪ setFamilyKernel ℱ hℱ}).toReal :=
    robustSunflower_erase_prob hp hℱ hK hprob N
  have hpos : 0 < 1 - 2 * ε := by linarith [p.2.1]
  have hne : (ℱ.erase N).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0 : ((bernoulliSubsetPMF ι p2).toOuterMeasure
        {R | ∃ S ∈ ℱ.erase N, S ⊆ R ∪ setFamilyKernel ℱ hℱ}).toReal = 0 := by
      simp [hemp]
    linarith
  have hkern : setFamilyKernel (ℱ.erase N) hne = setFamilyKernel ℱ hℱ := by
    apply Finset.Subset.antisymm
    · intro x hx
      by_contra hxK
      have hsub : {R : Finset ι | ∃ S ∈ ℱ.erase N, S ⊆ R ∪ setFamilyKernel ℱ hℱ} ⊆
          {R : Finset ι | {x} ⊆ R} := by
        rintro R ⟨S, hS, hSRK⟩
        rw [Set.mem_ofPred_eq, Finset.singleton_subset_iff]
        have hxS : x ∈ S := (mem_setFamilyKernel hne).1 hx S hS
        exact (Finset.mem_union.1 (hSRK hxS)).resolve_right hxK
      have hle : ((bernoulliSubsetPMF ι p2).toOuterMeasure
            {R | ∃ S ∈ ℱ.erase N, S ⊆ R ∪ setFamilyKernel ℱ hℱ}).toReal ≤
          ((bernoulliSubsetPMF ι p2).toOuterMeasure {R : Finset ι | {x} ⊆ R}).toReal :=
        ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
          ((bernoulliSubsetPMF ι p2).toOuterMeasure.mono hsub)
      have hsing : ((bernoulliSubsetPMF ι p2).toOuterMeasure {R : Finset ι | {x} ⊆ R}).toReal =
          (p2 : ℝ) := by
        rw [toOuterMeasure_apply_toReal]
        trans (∑ a ∈ Finset.univ.filter (fun a : Finset ι => {x} ⊆ a),
            (bernoulliSubsetPMF ι p2 a).toReal)
        · rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun a _ => ?_
          by_cases h : x ∈ a <;> simp [h]
        · simpa using bernoulliSubsetPMF_superset p2 {x}
      rw [hsing] at hle
      have hp2 : (p2 : ℝ) = 2 * (p : ℝ) := rfl
      linarith
    · intro x hx
      exact (mem_setFamilyKernel hne).2 fun S hS =>
        (mem_setFamilyKernel hℱ).1 hx S (Finset.mem_of_mem_erase hS)
  refine ⟨hne, hkern, isRobustSunflower_iff.2 ⟨hne, ?_, ?_⟩⟩
  · rw [hkern]
    exact fun h => hK (Finset.mem_of_mem_erase h)
  · rwa [hkern]

/-- **Counterexample to literal Lemma 2.5 without `p + ε < 1 / 2`** (see `README.md`
`## Formalization Notes`): on `Fin 6` with `p = 2 / 5` and `ε = 2 / 5` (so `2p = 4 / 5 < 1` and
`2ε = 4 / 5 < 1`), the family `{{0}, {1, 2}, {1, 3}, {1, 4}, {1, 5}}` is a `(2/5, 2/5)`-robust
sunflower with empty kernel `∅`, yet erasing `{0}` strictly enlarges the kernel to `{1} ≠ ∅`. -/
theorem not_robustSunflower_erase_unconditional :
    let p : I := ⟨2 / 5, by norm_num, by norm_num⟩
    let ℱ : Finset (Finset (Fin 6)) := {{0}, {1, 2}, {1, 3}, {1, 4}, {1, 5}}
    ∃ (hℱ : ℱ.Nonempty) (hne : (ℱ.erase {0}).Nonempty),
      IsRobustSunflower p (2 / 5) ℱ ∧
      setFamilyKernel ℱ hℱ = ∅ ∧
      setFamilyKernel (ℱ.erase {0}) hne ≠ setFamilyKernel ℱ hℱ := by
  let p : I := ⟨2 / 5, by norm_num, by norm_num⟩
  let ℱ : Finset (Finset (Fin 6)) := {{0}, {1, 2}, {1, 3}, {1, 4}, {1, 5}}
  have hℱ : ℱ.Nonempty := by decide
  have hne : (ℱ.erase {0}).Nonempty := by decide
  have hK : setFamilyKernel ℱ hℱ = ∅ := by
    ext x
    simp only [mem_setFamilyKernel, Finset.notMem_empty, iff_false, not_forall]
    fin_cases x
    · exact ⟨{1, 2}, by decide, by decide⟩
    · exact ⟨{0}, by decide, by decide⟩
    · exact ⟨{0}, by decide, by decide⟩
    · exact ⟨{0}, by decide, by decide⟩
    · exact ⟨{0}, by decide, by decide⟩
    · exact ⟨{0}, by decide, by decide⟩
  have hK' : setFamilyKernel (ℱ.erase {0}) hne = {1} := by
    have hmem : ∀ S : Finset (Fin 6),
        S ∈ ℱ.erase {0} ↔ S = {1, 2} ∨ S = {1, 3} ∨ S = {1, 4} ∨ S = {1, 5} := by
      intro S
      simp only [ℱ, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨h0, rfl | rfl | rfl | rfl | rfl⟩
        · exact absurd rfl h0
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
      · rintro (rfl | rfl | rfl | rfl) <;> decide
    ext x
    simp only [mem_setFamilyKernel, hmem, Finset.mem_singleton]
    constructor
    · intro h
      have h12 := h {1, 2} (Or.inl rfl)
      have h13 := h {1, 3} (Or.inr (Or.inl rfl))
      fin_cases x <;> simp_all
    · rintro rfl S (rfl | rfl | rfl | rfl) <;> decide
  refine ⟨hℱ, hne, isRobustSunflower_iff.2 ⟨hℱ, ?_, ?_⟩, hK, by rw [hK, hK']; decide⟩
  · rw [hK]; decide
  · rw [hK]
    have hcompl := toOuterMeasure_toReal_add_compl (bernoulliSubsetPMF (Fin 6) p)
      {R | ∃ S ∈ ℱ, S ⊆ R ∪ ∅}
    suffices hmiss : ((bernoulliSubsetPMF (Fin 6) p).toOuterMeasure
        ({R | ∃ S ∈ ℱ, S ⊆ R ∪ ∅}ᶜ)).toReal ≤ 2 / 5 by linarith
    rw [toOuterMeasure_apply_toReal]
    let M₁ : Finset (Finset (Fin 6)) :=
      Finset.univ.filter fun R => (0 : Fin 6) ∉ R ∧ (1 : Fin 6) ∉ R
    let M₂ : Finset (Finset (Fin 6)) := {{1}}
    have hsub : Finset.univ.filter (fun R => R ∈ ({R | ∃ S ∈ ℱ, S ⊆ R ∪ ∅}ᶜ : Set _)) ⊆
        M₁ ∪ M₂ := by
      intro R hR
      rw [Finset.mem_filter] at hR
      have hno : ∀ S ∈ ℱ, ¬S ⊆ R := by
        intro S hS hSR
        exact hR.2 ⟨S, hS, by simpa using hSR⟩
      have h0 : (0 : Fin 6) ∉ R := fun h =>
        hno {0} (by decide) (Finset.singleton_subset_iff.2 h)
      by_cases h1 : (1 : Fin 6) ∈ R
      · refine Finset.mem_union_right _ (Finset.mem_singleton.2 ?_)
        ext x
        simp only [Finset.mem_singleton]
        constructor
        · intro hx
          fin_cases x
          · exact absurd hx h0
          · rfl
          · exact absurd (Finset.insert_subset h1 (Finset.singleton_subset_iff.2 hx))
              (hno {1, 2} (by decide))
          · exact absurd (Finset.insert_subset h1 (Finset.singleton_subset_iff.2 hx))
              (hno {1, 3} (by decide))
          · exact absurd (Finset.insert_subset h1 (Finset.singleton_subset_iff.2 hx))
              (hno {1, 4} (by decide))
          · exact absurd (Finset.insert_subset h1 (Finset.singleton_subset_iff.2 hx))
              (hno {1, 5} (by decide))
        · rintro rfl; exact h1
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h0, h1⟩)
    have hdisj12 : Disjoint M₁ M₂ := by decide
    have hsum_le :
        (∑ R : Finset (Fin 6),
          if R ∈ ({R | ∃ S ∈ ℱ, S ⊆ R ∪ ∅}ᶜ : Set _) then
            (bernoulliSubsetPMF (Fin 6) p R).toReal else 0) ≤
        (∑ R ∈ M₁, (bernoulliSubsetPMF (Fin 6) p R).toReal) +
        (bernoulliSubsetPMF (Fin 6) p {1}).toReal := by
      calc (∑ R : Finset (Fin 6),
              if R ∈ ({R | ∃ S ∈ ℱ, S ⊆ R ∪ ∅}ᶜ : Set _) then
                (bernoulliSubsetPMF (Fin 6) p R).toReal else 0)
          = ∑ R ∈ Finset.univ.filter (fun R => R ∈ ({R | ∃ S ∈ ℱ, S ⊆ R ∪ ∅}ᶜ : Set _)),
              (bernoulliSubsetPMF (Fin 6) p R).toReal := by
            rw [Finset.sum_filter]
        _ ≤ ∑ R ∈ M₁ ∪ M₂, (bernoulliSubsetPMF (Fin 6) p R).toReal :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => ENNReal.toReal_nonneg)
        _ = (∑ R ∈ M₁, (bernoulliSubsetPMF (Fin 6) p R).toReal) +
            ∑ R ∈ M₂, (bernoulliSubsetPMF (Fin 6) p R).toReal :=
              Finset.sum_union hdisj12
        _ = _ := by simp [M₂]
    have hM1 : ∑ R ∈ M₁, (bernoulliSubsetPMF (Fin 6) p R).toReal = (3 / 5 : ℝ) ^ 2 := by
      let U : Finset (Fin 6) := {2, 3, 4, 5}
      have hM1_eq : M₁ = U.powerset := by decide
      rw [hM1_eq]
      have hterm : ∀ R ∈ U.powerset, (bernoulliSubsetPMF (Fin 6) p R).toReal =
          (3 / 5 : ℝ) ^ 2 * ((2 / 5 : ℝ) ^ R.card * (3 / 5 : ℝ) ^ (U.card - R.card)) := by
        intro R hR
        have hle : R.card ≤ 4 :=
          (Finset.card_le_card (Finset.mem_powerset.1 hR)).trans (by decide)
        rw [bernoulliSubsetPMF_apply_toReal]
        have hUcard : U.card = 4 := by decide
        have hpval : (p : ℝ) = 2 / 5 := rfl
        rw [Fintype.card_fin, hUcard, hpval]
        norm_num
        rw [show 6 - R.card = 2 + (4 - R.card) by omega, pow_add]
        ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_powerset_pow_mul_pow]
      norm_num
    have hM2 : (bernoulliSubsetPMF (Fin 6) p {1}).toReal =
        (2 / 5 : ℝ) * (3 / 5 : ℝ) ^ 5 := by
      rw [bernoulliSubsetPMF_apply_toReal]
      have hpval : (p : ℝ) = 2 / 5 := rfl
      rw [Finset.card_singleton, Fintype.card_fin, hpval]
      norm_num
    rw [hM1, hM2] at hsum_le
    norm_num at hsum_le ⊢
    linarith

/-! ### Lemma 2.6: `k` Distinct Petals in a Robust Sunflower -/

/-- **Lemma 2.6 (`lem:k-petals-in-robust-sunflower`, `random.tex:582`)**: If `ℱ` is a
`(1 / (2k), ε)`-robust sunflower (`k ≥ 1`) with kernel `K`, then a uniformly random subset
`R ~ Unif(2^ι)` satisfies `∃ 𝒯 ⊆ ℱ, 𝒯.card = k ∧ ∀ S ∈ 𝒯, S ⊆ R ∪ K` with probability at least
`1 - ε * k`. -/
theorem robustSunflower_k_petals_prob {ι : Type*} [Fintype ι] [DecidableEq ι]
    {k : ℕ} (hk : 1 ≤ k) {ε : ℝ} {ℱ : Finset (Finset ι)}
    (hℱ : ℱ.Nonempty) (hK : setFamilyKernel ℱ hℱ ∉ ℱ)
    (hprob : 1 - ε ≤ ((bernoulliSubsetPMF ι
        ⟨1 / (2 * (k : ℝ)), by positivity, by
          rw [div_le_one (by positivity)]
          have : (1 : ℝ) ≤ k := by exact_mod_cast hk
          linarith⟩).toOuterMeasure
      {R | ∃ S ∈ ℱ, S ⊆ R ∪ setFamilyKernel ℱ hℱ}).toReal) :
    1 - ε * (k : ℝ) ≤
      ((bernoulliSubsetPMF ι ⟨1 / 2, by norm_num, by norm_num⟩).toOuterMeasure
        {R | ∃ 𝒯 ⊆ ℱ, 𝒯.card = k ∧ ∀ S ∈ 𝒯, S ⊆ R ∪ setFamilyKernel ℱ hℱ}).toReal := by
  classical
  let K := setFamilyKernel ℱ hℱ
  change K ∉ ℱ at hK
  have h2k_pos : 0 < 2 * k := by omega
  have : Nonempty (Fin (2 * k)) := ⟨⟨0, h2k_pos⟩⟩
  let p_k : I := ⟨1 / (2 * (k : ℝ)), by positivity, by
    rw [div_le_one (by positivity)]
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith⟩
  let p_half : I := ⟨1 / 2, by norm_num, by norm_num⟩
  let τ : PMF (ι → Fin (2 * k)) :=
    Cslib.Probability.PMF.pi (fun _ : ι => uniformOfFintype (Fin (2 * k)))
  let Rpart (r : Fin k) : (ι → Fin (2 * k)) → Finset ι :=
    fun c => Finset.univ.filter fun i => (c i).val = r.val
  let Rall : (ι → Fin (2 * k)) → Finset ι :=
    fun c => Finset.univ.filter fun i => (c i).val < k
  have hmap_apply : ∀ (g : Fin (2 * k) → Bool) (b : Bool),
      (((uniformOfFintype (Fin (2 * k))).map g) b).toReal =
        ((Finset.univ.filter fun a : Fin (2 * k) => g a = b).card : ℝ) / (2 * (k : ℝ)) := by
    intro g b
    rw [PMF.map_apply, tsum_fintype,
      ENNReal.toReal_sum (fun _ _ => by
        split_ifs
        · exact PMF.apply_ne_top _ _
        · exact ENNReal.zero_ne_top)]
    trans (∑ a ∈ Finset.univ.filter (fun a : Fin (2 * k) => g a = b),
        (1 : ℝ) / (2 * (k : ℝ)))
    · rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases h : g a = b
      · simp only [h, ↓reduceIte, uniformOfFintype_apply, Fintype.card_fin,
          ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]
        push_cast; rfl
      · have hne : b ≠ g a := Ne.symm h
        simp only [h, hne, ↓reduceIte, ENNReal.toReal_zero]
    · rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
  have hlaw_part (r : Fin k) : τ.map (Rpart r) = bernoulliSubsetPMF ι p_k := by
    have hcoord :
        (uniformOfFintype (Fin (2 * k))).map (fun a : Fin (2 * k) => decide (a.val = r.val)) =
        coin p_k := by
      ext b
      apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).1
      rw [coin_apply_toReal, hmap_apply]
      have hcard_t : (Finset.univ.filter fun a : Fin (2 * k) => a.val = r.val).card = 1 := by
        rw [Finset.card_eq_one]
        refine ⟨⟨r.val, by omega⟩, ?_⟩
        ext a; simp [Fin.ext_iff]
      cases b
      · have hf : (Finset.univ.filter fun a : Fin (2 * k) =>
            decide (a.val = r.val) = false).card = 2 * k - 1 := by
          have hadd := Finset.card_filter_add_card_filter_not
            (s := (Finset.univ : Finset (Fin (2 * k)))) (fun a => a.val = r.val)
          rw [hcard_t, Finset.card_univ, Fintype.card_fin] at hadd
          have heq : (Finset.univ.filter fun a : Fin (2 * k) =>
              decide (a.val = r.val) = false) =
              Finset.univ.filter fun a : Fin (2 * k) => ¬a.val = r.val := by
            ext a; simp
          rw [heq]; omega
        rw [hf, Nat.cast_sub (by omega)]
        simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, Bool.false_eq_true, ↓reduceIte]
        change (2 * (k : ℝ) - 1) / (2 * (k : ℝ)) = 1 - 1 / (2 * (k : ℝ))
        have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
        field_simp [hkR]
      · have hf : (Finset.univ.filter fun a : Fin (2 * k) => decide (a.val = r.val) = true) =
            Finset.univ.filter fun a : Fin (2 * k) => a.val = r.val := by ext a; simp
        rw [hf, hcard_t]
        simp only [Nat.cast_one, ↓reduceIte]
        rfl
    have h1 : τ.map (Rpart r) = (τ.map fun c i => decide ((c i).val = r.val)).map
        (fun x => Finset.univ.filter fun i => x i = true) := by
      rw [PMF.map_comp]
      rfl
    rw [h1, bernoulliSubsetPMF_eq_map, bernoulliBoolPMF_eq_product, productBoolPMF_eq_pi]
    congr 1
    dsimp only [τ]
    exact (pi_map (p := fun _ : ι => uniformOfFintype (Fin (2 * k)))
      (f := fun _ (a : Fin (2 * k)) => decide (a.val = r.val))).symm.trans (by simp only [hcoord])
  have hlaw_all : τ.map Rall = bernoulliSubsetPMF ι p_half := by
    have hcoord :
        (uniformOfFintype (Fin (2 * k))).map (fun a : Fin (2 * k) => decide (a.val < k)) =
        coin p_half := by
      ext b
      apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).1
      rw [coin_apply_toReal, hmap_apply]
      have hcard_t : (Finset.univ.filter fun a : Fin (2 * k) => a.val < k).card = k := by
        have heq : (Finset.univ.filter fun a : Fin (2 * k) => a.val < k) =
            (Finset.range k).attachFin
              (fun x hx => by have := Finset.mem_range.1 hx; omega) := by
          ext a; simp
        rw [heq, Finset.card_attachFin, Finset.card_range]
      cases b
      · have hf : (Finset.univ.filter fun a : Fin (2 * k) =>
            decide (a.val < k) = false).card = k := by
          have hadd := Finset.card_filter_add_card_filter_not
            (s := (Finset.univ : Finset (Fin (2 * k)))) (fun a => a.val < k)
          rw [hcard_t, Finset.card_univ, Fintype.card_fin] at hadd
          have heq : (Finset.univ.filter fun a : Fin (2 * k) => decide (a.val < k) = false) =
              Finset.univ.filter fun a : Fin (2 * k) => ¬a.val < k := by
            ext a; simp
          rw [heq]; omega
        rw [hf]
        simp only [Bool.false_eq_true, ↓reduceIte]
        change (k : ℝ) / (2 * (k : ℝ)) = 1 - 1 / 2
        have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
        field_simp [hkR]
        ring
      · have hf : (Finset.univ.filter fun a : Fin (2 * k) => decide (a.val < k) = true) =
            Finset.univ.filter fun a : Fin (2 * k) => a.val < k := by ext a; simp
        rw [hf, hcard_t]
        simp only [↓reduceIte]
        change (k : ℝ) / (2 * (k : ℝ)) = 1 / 2
        have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
        field_simp [hkR]
    have h1 : τ.map Rall = (τ.map fun c i => decide ((c i).val < k)).map
        (fun x => Finset.univ.filter fun i => x i = true) := by
      rw [PMF.map_comp]
      rfl
    rw [h1, bernoulliSubsetPMF_eq_map, bernoulliBoolPMF_eq_product, productBoolPMF_eq_pi]
    congr 1
    dsimp only [τ]
    exact (pi_map (p := fun _ : ι => uniformOfFintype (Fin (2 * k)))
      (f := fun _ (a : Fin (2 * k)) => decide (a.val < k))).symm.trans (by simp only [hcoord])
  let Bad (r : Fin k) : Set (ι → Fin (2 * k)) := {c | ¬∃ S ∈ ℱ, S ⊆ Rpart r c ∪ K}
  let Good : Set (ι → Fin (2 * k)) :=
    {c | ∃ 𝒯 ⊆ ℱ, 𝒯.card = k ∧ ∀ S ∈ 𝒯, S ⊆ Rall c ∪ K}
  have hBad_le (r : Fin k) : (τ.toOuterMeasure (Bad r)).toReal ≤ ε := by
    have hcomp := toOuterMeasure_toReal_add_compl τ {c | ∃ S ∈ ℱ, S ⊆ Rpart r c ∪ K}
    have heq : τ.toOuterMeasure {c | ∃ S ∈ ℱ, S ⊆ Rpart r c ∪ K} =
        (bernoulliSubsetPMF ι p_k).toOuterMeasure {R | ∃ S ∈ ℱ, S ⊆ R ∪ K} := by
      rw [← hlaw_part r, PMF.toOuterMeasure_map_apply]; rfl
    rw [heq] at hcomp
    have hB : Bad r = {c | ∃ S ∈ ℱ, S ⊆ Rpart r c ∪ K}ᶜ := rfl
    rw [hB]
    linarith
  have hsub : Goodᶜ ⊆ ⋃ r ∈ (Finset.univ : Finset (Fin k)), Bad r := by
    intro c hc
    by_contra hnot
    have hnot' : ∀ r : Fin k, ∃ S ∈ ℱ, S ⊆ Rpart r c ∪ K := fun r =>
      by_contra fun h => hnot (Set.mem_biUnion (Finset.mem_univ r) h)
    choose S hSℱ hSsub using hnot'
    have hinj : Function.Injective S := by
      intro r₁ r₂ heq
      by_contra hne
      have hsubK : S r₁ ⊆ K := by
        intro x hx
        rcases Finset.mem_union.1 (hSsub r₁ hx) with hx1 | hxK
        · rcases Finset.mem_union.1 (hSsub r₂ (heq ▸ hx)) with hx2 | hxK
          · have h1 : (c x).val = r₁.val := (Finset.mem_filter.1 hx1).2
            have h2 : (c x).val = r₂.val := (Finset.mem_filter.1 hx2).2
            exact absurd (Fin.ext (h1.symm.trans h2)) hne
          · exact hxK
        · exact hxK
      exact hK (Finset.Subset.antisymm hsubK (setFamilyKernel_subset hℱ (hSℱ r₁)) ▸ hSℱ r₁)
    apply hc
    refine ⟨Finset.univ.image S, ?_, ?_, ?_⟩
    · intro T hT
      obtain ⟨r, -, rfl⟩ := Finset.mem_image.1 hT
      exact hSℱ r
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    · intro T hT
      obtain ⟨r, -, rfl⟩ := Finset.mem_image.1 hT
      refine (hSsub r).trans (Finset.union_subset_union_left fun x hx => ?_)
      have hv : (c x).val = r.val := (Finset.mem_filter.1 hx).2
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hv ▸ r.isLt⟩
  have hmiss : (τ.toOuterMeasure Goodᶜ).toReal ≤ ε * (k : ℝ) := by
    calc (τ.toOuterMeasure Goodᶜ).toReal
        ≤ (τ.toOuterMeasure (⋃ r ∈ (Finset.univ : Finset (Fin k)), Bad r)).toReal :=
          ENNReal.toReal_mono (toOuterMeasure_ne_top _ _) (τ.toOuterMeasure.mono hsub)
      _ ≤ ∑ r : Fin k, (τ.toOuterMeasure (Bad r)).toReal :=
          toOuterMeasure_toReal_biUnion_finset_le τ Finset.univ Bad
      _ ≤ ∑ _r : Fin k, ε := Finset.sum_le_sum fun r _ => hBad_le r
      _ = ε * (k : ℝ) := by simp [mul_comm]
  have hgood_eq : (τ.toOuterMeasure Good).toReal =
      ((bernoulliSubsetPMF ι p_half).toOuterMeasure
        {R | ∃ 𝒯 ⊆ ℱ, 𝒯.card = k ∧ ∀ S ∈ 𝒯, S ⊆ R ∪ K}).toReal := by
    rw [← hlaw_all, PMF.toOuterMeasure_map_apply]; rfl
  have hcomp := toOuterMeasure_toReal_add_compl τ Good
  linarith

/-! ### DNF Sparsification via Monotone-Consistent Robust Sunflowers -/

private def assignLiterals {m : ℕ} (ρ : BitString m) : Finset (Fin m × Bool) :=
  Finset.univ.image fun i : Fin m => (i, ρ i)

private def IsConsistentSet {m : ℕ} (S : Finset (Fin m × Bool)) : Prop :=
  ∃ ρ : BitString m, S ⊆ assignLiterals ρ

private def termLitSet {m : ℕ} (t : Term (Fin m)) : Finset (Fin m × Bool) :=
  t.toFinset

private theorem eval_term_iff_subset_assignLiterals {m : ℕ} (t : Term (Fin m)) (x : BitString m) :
    t.eval x = true ↔ termLitSet t ⊆ assignLiterals x := by
  rw [Term.eval_eq_true_iff]
  constructor
  · intro h l hl
    have hl' : l ∈ t := List.mem_toFinset.1 hl
    have hval := h l hl'
    exact Finset.mem_image.2 ⟨l.1, Finset.mem_univ _, Prod.ext rfl hval⟩
  · intro h l hl
    have hmem := h (List.mem_toFinset.2 hl)
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hmem
    have hi1 : i = l.1 := congrArg Prod.fst hi
    have hi2 : x i = l.2 := congrArg Prod.snd hi
    exact hi1 ▸ hi2

private theorem bernoulliHalf_on_assignLiterals {m : ℕ} (ρ : BitString m) :
    (uniformOfFintype (BitString m)).map
        (fun y => (assignLiterals y) ∩ (assignLiterals ρ)) =
      (bernoulliSubsetPMF (Fin m) ⟨1 / 2, by norm_num, by norm_num⟩).map
        (fun U => U.image fun i => (i, ρ i)) := by
  let p_half : I := ⟨1 / 2, by norm_num, by norm_num⟩
  have hfair : bernoulliBoolPMF (Fin m) p_half = uniformOfFintype (BitString m) := by
    rw [bernoulliBoolPMF_eq_product, productBoolPMF_eq_pi]
    simp only [coin_eq_uniformOfFintype (p := p_half) rfl]
    exact pi_uniformOfFintype
  rw [bernoulliSubsetPMF_eq_map, hfair, PMF.map_comp]
  let flip : BitString m ≃ BitString m :=
    { toFun := fun y i => decide (y i = ρ i)
      invFun := fun z i => if z i then ρ i else !ρ i
      left_inv := fun y => funext fun i => by cases hy : y i <;> cases hρ : ρ i <;> simp [hy, hρ]
      right_inv := fun z => funext fun i => by cases hz : z i <;> cases hρ : ρ i <;> simp [hz, hρ] }
  have hflip : (uniformOfFintype (BitString m)).map flip = uniformOfFintype (BitString m) :=
    uniformOfFintype_map_equiv flip
  conv_rhs => rw [← hflip]
  rw [PMF.map_comp]
  congr 1 with y : 1
  ext ⟨i, b⟩
  simp only [Function.comp_apply, Finset.mem_inter, assignLiterals, Finset.mem_image,
    Finset.mem_univ, true_and, Finset.mem_filter, flip]
  constructor
  · rintro ⟨⟨i₁, h1⟩, ⟨i₂, h2⟩⟩
    have hi1 : i₁ = i := congrArg Prod.fst h1
    have hb1 : y i₁ = b := congrArg Prod.snd h1
    have hi2 : i₂ = i := congrArg Prod.fst h2
    have hb2 : ρ i₂ = b := congrArg Prod.snd h2
    subst hi1; subst hi2; subst hb2
    exact ⟨i₂, by simp [hb1], rfl⟩
  · rintro ⟨i₁, heq, h2⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
    have hyeq : y i₁ = ρ i₁ := by simpa using heq
    exact ⟨⟨i₁, by simp [hyeq]⟩, ⟨i₁, rfl⟩⟩

/-- **Sub-DNF Sparsification**: Given any width-`d` (`d ≥ 1`) DNF `φ` on `m` variables and
parameters `δ₀ ∈ (0, 1/4)`, `M ≥ d * (8 * B * log(d / δ₀))^d`, and `2 * 2^d * M * δ₀ ≤ δ`, there
exists a sub-DNF `ψ` of `φ` of size at most `M + 1` such that
`Pr_{y ~ {0, 1}^m}[φ.eval y ≠ ψ.eval y] ≤ δ`. -/
theorem dnf_sparsification {m d : ℕ} (hd1 : 1 ≤ d) (φ : DNF (Fin m))
    (hwidth : ∀ t ∈ φ, t.length ≤ d) {δ₀ δ : ℝ} (hδ₀_pos : 0 < δ₀) (hδ₀_lt : δ₀ < 1 / 4)
    (M : ℝ) (hM : (d : ℝ) * (8 * sunflowerConst * Real.log ((d : ℝ) / δ₀)) ^ d ≤ M)
    (herr : 2 * (2 : ℝ) ^ d * M * δ₀ ≤ δ) :
    ∃ ψ : DNF (Fin m),
      (∀ t ∈ ψ, t ∈ φ) ∧
      (ψ.length : ℝ) ≤ M + 1 ∧
      (∀ t ∈ ψ, t.length ≤ d) ∧
      (∀ y : BitString m, ψ.eval y = true → φ.eval y = true) ∧
      ((uniformOfFintype (BitString m)).toOuterMeasure
        {y | φ.eval y ≠ ψ.eval y}).toReal ≤ δ := by
  classical
  by_cases hemp : ∃ t ∈ φ, t.length = 0
  · obtain ⟨t₀, ht₀, hlen⟩ := hemp
    refine ⟨[t₀], by simp [ht₀], ?_,
      by intro t ht; simp only [List.mem_singleton] at ht; subst ht; omega, ?_, ?_⟩
    · have hM_nn : 0 ≤ M := by
        have hde2 : (2 : ℝ) ≤ (d : ℝ) / δ₀ := by
          rw [le_div_iff₀ hδ₀_pos]
          have : (1 : ℝ) ≤ d := by exact_mod_cast hd1
          linarith
        have hlog_nn : 0 ≤ Real.log ((d : ℝ) / δ₀) := Real.log_nonneg (by linarith)
        have hB := sunflowerConst_pos
        exact le_trans (by positivity) hM
      simp; linarith
    · intro y hy
      rw [DNF.eval_eq_true_iff] at hy ⊢
      obtain ⟨t, ht, hte⟩ := hy
      simp only [List.mem_singleton] at ht
      exact ⟨t, ht ▸ ht₀, hte⟩
    · let ψ₀ : DNF (Fin m) := [t₀]
      have hzero : {y : BitString m | φ.eval y ≠ ψ₀.eval y} = ∅ := by
        ext y
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
        have ht₀_nil : t₀ = [] := List.eq_nil_of_length_eq_zero hlen
        have h1 : ψ₀.eval y = true :=
          (DNF.eval_eq_true_iff y ψ₀).2 ⟨t₀, by simp [ψ₀], by simp [ht₀_nil]⟩
        have h2 : φ.eval y = true :=
          (DNF.eval_eq_true_iff y φ).2 ⟨t₀, ht₀, by simp [ht₀_nil]⟩
        rw [h1, h2]
      rw [hzero]
      have hδ_nn : 0 ≤ δ := by
        have hde2 : (2 : ℝ) ≤ (d : ℝ) / δ₀ := by
          rw [le_div_iff₀ hδ₀_pos]
          have : (1 : ℝ) ≤ d := by exact_mod_cast hd1
          linarith
        have hlog_nn : 0 ≤ Real.log ((d : ℝ) / δ₀) := Real.log_nonneg (by linarith)
        have hB := sunflowerConst_pos
        have hM_nn : 0 ≤ M := le_trans (by positivity) hM
        exact le_trans (by positivity) herr
      simpa using hδ_nn
  let ℱ : Finset (Finset (Fin m × Bool)) :=
    (φ.map termLitSet).toFinset.filter IsConsistentSet
  have hℱ_ne : ∀ S ∈ ℱ, S.Nonempty := by
    intro S hS
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 (Finset.mem_filter.1 hS).1)
    by_contra hno
    rw [Finset.not_nonempty_iff_eq_empty] at hno
    have hnil : t = [] := by
      cases t with
      | nil => rfl
      | cons l ls =>
        have : l ∈ termLitSet (l :: ls) := by simp [termLitSet]
        rw [hno] at this
        exact (Finset.notMem_empty l this).elim
    exact hemp ⟨t, ht, by simp [hnil]⟩
  have hℱ_card : ∀ S ∈ ℱ, S.card ≤ d := by
    intro S hS
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 (Finset.mem_filter.1 hS).1)
    exact (List.toFinset_card_le t).trans (hwidth t ht)
  let p_qtr : I := ⟨1 / 4, by norm_num, by norm_num⟩
  let HasMonoSF : Finset (Finset (Fin m × Bool)) → Prop := fun ℋ =>
    ∃ (ρ : BitString m) (𝒮 : Finset (Finset (Fin m))),
      𝒮.image (fun A => A.image fun i => (i, ρ i)) ⊆ ℋ ∧
      IsRobustSunflower p_qtr δ₀ 𝒮
  let valid : Finset (Finset (Finset (Fin m × Bool))) :=
    ℱ.powerset.filter fun ℋ => ¬HasMonoSF ℋ
  have hvalid_ne : valid.Nonempty := by
    refine ⟨∅, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.empty_subset _), ?_⟩⟩
    rintro ⟨ρ, 𝒮, hsub, hSF⟩
    obtain ⟨h𝒮_ne, -, -⟩ := isRobustSunflower_iff.1 hSF
    obtain ⟨A, hA⟩ := h𝒮_ne
    exact Finset.notMem_empty _ (hsub (Finset.mem_image.2 ⟨A, hA, rfl⟩))
  obtain ⟨𝒢, h𝒢mem, h𝒢max⟩ := valid.exists_max_image Finset.card hvalid_ne
  have h𝒢_sub : 𝒢 ⊆ ℱ := Finset.mem_powerset.1 (Finset.mem_filter.1 h𝒢mem).1
  have h𝒢_noSF : ¬HasMonoSF 𝒢 := (Finset.mem_filter.1 h𝒢mem).2
  have h𝒢_card_le : (𝒢.card : ℝ) ≤ M := by
    by_contra hgt
    push Not at hgt
    have hsum_avg : ∑ ρ : BitString m,
        ((𝒢.filter fun S => S ⊆ assignLiterals ρ).card : ℝ) ≥
        (2 : ℝ) ^ m * (𝒢.card : ℝ) / (2 : ℝ) ^ d := by
      have hswap : ∑ ρ : BitString m, ((𝒢.filter fun S => S ⊆ assignLiterals ρ).card : ℝ) =
          ∑ S ∈ 𝒢, ((Finset.univ.filter fun ρ : BitString m =>
            S ⊆ assignLiterals ρ).card : ℝ) := by
        simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
        exact Finset.sum_comm
      rw [hswap]
      have hterm : ∀ S ∈ 𝒢,
          (2 : ℝ) ^ m / (2 : ℝ) ^ d ≤
            ((Finset.univ.filter fun ρ : BitString m => S ⊆ assignLiterals ρ).card : ℝ) := by
        intro S hS
        obtain ⟨ρ₀, hρ₀⟩ := (Finset.mem_filter.1 (h𝒢_sub hS)).2
        let V : Finset (Fin m) := S.image Prod.fst
        have hVcard : V.card ≤ d := (Finset.card_image_le).trans (hℱ_card S (h𝒢_sub hS))
        have hS_eq : S = V.image fun i => (i, ρ₀ i) := by
          ext ⟨i, b⟩
          simp only [V, Finset.mem_image, Prod.mk.injEq]
          constructor
          · intro h
            have hmem := hρ₀ h
            obtain ⟨j, -, hj⟩ := Finset.mem_image.1 hmem
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj hj
            exact ⟨j, ⟨(j, ρ₀ j), h, rfl⟩, rfl, rfl⟩
          · rintro ⟨j, ⟨⟨j', b'⟩, hj', rfl⟩, rfl, rfl⟩
            have hmem := hρ₀ hj'
            obtain ⟨k, -, hk⟩ := Finset.mem_image.1 hmem
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj hk
            exact hj'
        have hcount : (Finset.univ.filter fun ρ : BitString m => S ⊆ assignLiterals ρ).card =
            2 ^ (m - V.card) := by
          have heq : (Finset.univ.filter fun ρ : BitString m => S ⊆ assignLiterals ρ) =
              Finset.univ.filter fun ρ : BitString m => ∀ i ∈ V, ρ i = ρ₀ i := by
            ext ρ
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rw [hS_eq]
            constructor
            · intro h i hi
              have := h (Finset.mem_image.2 ⟨i, hi, rfl⟩)
              obtain ⟨j, -, hj⟩ := Finset.mem_image.1 this
              obtain ⟨rfl, hb⟩ := Prod.mk.inj hj
              exact hb
            · intro h l hl
              obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hl
              exact Finset.mem_image.2 ⟨i, Finset.mem_univ _, by rw [h i hi]⟩
          rw [heq]
          let e : {ρ : BitString m // ∀ i ∈ V, ρ i = ρ₀ i} ≃ ({i : Fin m // i ∉ V} → Bool) :=
            { toFun := fun ρ i => ρ.1 i.1
              invFun := fun g => ⟨fun i => if hi : i ∈ V then ρ₀ i else g ⟨i, hi⟩,
                fun i hi => by simp [hi]⟩
              left_inv := fun ⟨ρ, hρ⟩ => Subtype.ext (funext fun i => by
                by_cases hi : i ∈ V <;> simp [hi, hρ])
              right_inv := fun g => funext fun ⟨i, hi⟩ => by simp [hi] }
          have h1 : (Finset.univ.filter fun ρ : BitString m => ∀ i ∈ V, ρ i = ρ₀ i).card =
              Fintype.card {ρ : BitString m // ∀ i ∈ V, ρ i = ρ₀ i} :=
            (Fintype.card_subtype _).symm
          rw [h1, Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool,
            Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin]
        rw [hcount]
        have hVle : V.card ≤ m := (Finset.card_le_univ V).trans_eq (Fintype.card_fin m)
        rw [div_le_iff₀ (by positivity)]
        push_cast
        rw [← pow_add]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      calc ∑ S ∈ 𝒢, ((Finset.univ.filter fun ρ : BitString m => S ⊆ assignLiterals ρ).card : ℝ)
          ≥ ∑ _S ∈ 𝒢, (2 : ℝ) ^ m / (2 : ℝ) ^ d := Finset.sum_le_sum hterm
        _ = (2 : ℝ) ^ m * (𝒢.card : ℝ) / (2 : ℝ) ^ d := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
    obtain ⟨ρ, -, hρ_max⟩ := Finset.univ.exists_max_image
      (fun ρ : BitString m => ((𝒢.filter fun S => S ⊆ assignLiterals ρ).card : ℝ))
      Finset.univ_nonempty
    have hρ_big : (𝒢.card : ℝ) / (2 : ℝ) ^ d ≤
        ((𝒢.filter fun S => S ⊆ assignLiterals ρ).card : ℝ) := by
      have hle_sum : ∑ ρ' : BitString m,
          ((𝒢.filter fun S => S ⊆ assignLiterals ρ').card : ℝ) ≤
          (2 : ℝ) ^ m * ((𝒢.filter fun S => S ⊆ assignLiterals ρ).card : ℝ) := by
        calc _ ≤ ∑ _ρ' : BitString m,
                ((𝒢.filter fun S => S ⊆ assignLiterals ρ).card : ℝ) :=
              Finset.sum_le_sum fun ρ' _ => hρ_max ρ' (Finset.mem_univ _)
          _ = (2 : ℝ) ^ m * ((𝒢.filter fun S => S ⊆ assignLiterals ρ).card : ℝ) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
                Fintype.card_fin, nsmul_eq_mul]; push_cast; rfl
      have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
      rw [mul_div_assoc] at hsum_avg
      nlinarith
    let ℋ : Finset (Finset (Fin m)) :=
      (𝒢.filter fun S => S ⊆ assignLiterals ρ).image (fun S => S.image Prod.fst)
    have hback : ∀ S ∈ 𝒢.filter (fun S => S ⊆ assignLiterals ρ),
        (S.image Prod.fst).image (fun i => (i, ρ i)) = S := by
      intro S hS
      have hsub := (Finset.mem_filter.1 hS).2
      ext ⟨i, b⟩
      simp only [Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨j, ⟨⟨j', b'⟩, hj', rfl⟩, rfl, rfl⟩
        obtain ⟨k, -, hk⟩ := Finset.mem_image.1 (hsub hj')
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hk
        exact hj'
      · intro h
        obtain ⟨k, -, hk⟩ := Finset.mem_image.1 (hsub h)
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hk
        exact ⟨k, ⟨(k, ρ k), h, rfl⟩, rfl, rfl⟩
    have hℋ_card : ℋ.card = (𝒢.filter fun S => S ⊆ assignLiterals ρ).card := by
      refine Finset.card_image_of_injOn fun S₁ hS₁ S₂ hS₂ heq => ?_
      rw [← hback S₁ hS₁, ← hback S₂ hS₂, heq]
    have hℋ_ne : ∀ A ∈ ℋ, A.Nonempty := by
      intro A hA
      obtain ⟨S, hS, rfl⟩ := Finset.mem_image.1 hA
      exact (hℱ_ne S (h𝒢_sub (Finset.mem_filter.1 hS).1)).image _
    have hℋ_le : ∀ A ∈ ℋ, A.card ≤ d := by
      intro A hA
      obtain ⟨S, hS, rfl⟩ := Finset.mem_image.1 hA
      exact Finset.card_image_le.trans (hℱ_card S (h𝒢_sub (Finset.mem_filter.1 hS).1))
    have hℋ_big : (d : ℝ) * (sunflowerConst * Real.log ((d : ℝ) / δ₀) / (p_qtr : ℝ)) ^ d ≤
        (ℋ.card : ℝ) := by
      rw [hℋ_card]
      have hpq : (p_qtr : ℝ) = 1 / 4 := rfl
      rw [hpq]
      have h8 : (8 * sunflowerConst * Real.log ((d : ℝ) / δ₀)) ^ d / (2 : ℝ) ^ d =
          (sunflowerConst * Real.log ((d : ℝ) / δ₀) / (1 / 4 : ℝ)) ^ d := by
        rw [← div_pow]
        congr 1; ring
      have hMdiv : (d : ℝ) * (sunflowerConst * Real.log ((d : ℝ) / δ₀) / (1 / 4 : ℝ)) ^ d ≤
          M / (2 : ℝ) ^ d := by
        rw [← h8, ← mul_div_assoc]
        exact div_le_div_of_nonneg_right hM (by positivity)
      exact hMdiv.trans ((div_le_div_of_nonneg_right hgt.le (by positivity)).trans hρ_big)
    obtain ⟨𝒮, h𝒮sub, h𝒮⟩ := exists_robustSunflower_nonempty hd1 (p := p_qtr)
      (by norm_num) (by norm_num) hδ₀_pos (by linarith) hℋ_ne hℋ_le hℋ_big
    apply h𝒢_noSF
    refine ⟨ρ, 𝒮, ?_, h𝒮⟩
    intro S hS
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.1 hS
    obtain ⟨S₀, hS₀, rfl⟩ := Finset.mem_image.1 (h𝒮sub hA)
    rw [hback S₀ hS₀]
    exact (Finset.mem_filter.1 hS₀).1
  have hpick : ∀ S ∈ 𝒢, ∃ t ∈ φ, termLitSet t = S := fun S hS =>
    List.mem_map.1 (List.mem_toFinset.1 (Finset.mem_filter.1 (h𝒢_sub hS)).1)
  let ψ : DNF (Fin m) := 𝒢.attach.toList.map fun S => (hpick S.1 S.2).choose
  have hψ_mem : ∀ t ∈ ψ, t ∈ φ := by
    intro t ht
    obtain ⟨S, -, rfl⟩ := List.mem_map.1 ht
    exact (hpick S.1 S.2).choose_spec.1
  have hψ_len : (ψ.length : ℝ) ≤ M + 1 := by
    rw [List.length_map, Finset.length_toList, Finset.card_attach]
    linarith
  have hψ_eval_iff : ∀ y : BitString m,
      ψ.eval y = true ↔ ∃ S ∈ 𝒢, S ⊆ assignLiterals y := by
    intro y
    rw [DNF.eval_eq_true_iff]
    constructor
    · rintro ⟨t, ht, hte⟩
      obtain ⟨⟨S, hS⟩, -, rfl⟩ := List.mem_map.1 ht
      exact ⟨S, hS, (hpick S hS).choose_spec.2 ▸ (eval_term_iff_subset_assignLiterals _ y).1 hte⟩
    · rintro ⟨S, hS, hSy⟩
      refine ⟨(hpick S hS).choose, List.mem_map.2 ⟨⟨S, hS⟩, Finset.mem_toList.2
        (Finset.mem_attach _ _), rfl⟩, ?_⟩
      exact (eval_term_iff_subset_assignLiterals _ y).2 ((hpick S hS).choose_spec.2.symm ▸ hSy)
  let badKernels : Finset (Finset (Fin m × Bool)) :=
    (𝒢.biUnion Finset.powerset).filter fun K =>
      ((uniformOfFintype (BitString m)).toOuterMeasure
        {y | K ⊆ assignLiterals y ∧ ψ.eval y = false}).toReal ≤ 2 * δ₀
  have hcover : {y : BitString m | φ.eval y ≠ ψ.eval y} ⊆
      ⋃ K ∈ badKernels, {y : BitString m | K ⊆ assignLiterals y ∧ ψ.eval y = false} := by
    intro y hy
    have hφy : φ.eval y = true := by
      by_contra h
      have hφf : φ.eval y = false := Bool.eq_false_iff.2 h
      have hψf : ψ.eval y = false := Bool.eq_false_iff.2 fun ht => by
        obtain ⟨t, htψ, hte⟩ := (DNF.eval_eq_true_iff y ψ).1 ht
        exact h ((DNF.eval_eq_true_iff y φ).2 ⟨t, hψ_mem t htψ, hte⟩)
      exact hy (hφf.trans hψf.symm)
    have hψy : ψ.eval y = false := by
      cases h : ψ.eval y
      · rfl
      · exact absurd (hφy.trans h.symm) hy
    obtain ⟨t, htφ, hty⟩ := (DNF.eval_eq_true_iff y φ).1 hφy
    set S := termLitSet t
    have hSy : S ⊆ assignLiterals y := (eval_term_iff_subset_assignLiterals t y).1 hty
    have hSℱ : S ∈ ℱ := Finset.mem_filter.2 ⟨List.mem_toFinset.2
      (List.mem_map.2 ⟨t, htφ, rfl⟩), ⟨y, hSy⟩⟩
    have hSnot𝒢 : S ∉ 𝒢 := fun hS𝒢 => by
      have := (hψ_eval_iff y).2 ⟨S, hS𝒢, hSy⟩
      rw [hψy] at this
      exact Bool.false_ne_true this
    have hhas : HasMonoSF (insert S 𝒢) := by
      by_contra hno
      have hmem : insert S 𝒢 ∈ valid := Finset.mem_filter.2
        ⟨Finset.mem_powerset.2 (Finset.insert_subset hSℱ h𝒢_sub), hno⟩
      have hle := h𝒢max (insert S 𝒢) hmem
      rw [Finset.card_insert_of_notMem hSnot𝒢] at hle
      omega
    obtain ⟨ρ, 𝒮, h𝒮_sub, h𝒮_sf⟩ := hhas
    obtain ⟨h𝒮_ne, hK_notmem, h𝒮_prob⟩ := isRobustSunflower_iff.1 h𝒮_sf
    let lift (A : Finset (Fin m)) : Finset (Fin m × Bool) := A.image fun i => (i, ρ i)
    have hS_in : ∃ A₀ ∈ 𝒮, lift A₀ = S := by
      by_contra hno
      push Not at hno
      apply h𝒢_noSF
      refine ⟨ρ, 𝒮, fun L hL => ?_, isRobustSunflower_iff.2 ⟨h𝒮_ne, hK_notmem, h𝒮_prob⟩⟩
      obtain ⟨A, hA, rfl⟩ := Finset.mem_image.1 hL
      exact Finset.mem_of_mem_insert_of_ne (h𝒮_sub hL) (hno A hA)
    obtain ⟨A₀, hA₀, hA₀eq⟩ := hS_in
    obtain ⟨h𝒮'_ne, hkern', hSF'⟩ :=
      robustSunflower_erase (p := p_qtr) (by change (1 / 4 : ℝ) + δ₀ < 1 / 2; linarith)
        hδ₀_pos.le h𝒮_ne hK_notmem h𝒮_prob A₀
    obtain ⟨_, _, hprob'⟩ := isRobustSunflower_iff.1 hSF'
    let K₀ : Finset (Fin m) := setFamilyKernel 𝒮 h𝒮_ne
    let K : Finset (Fin m × Bool) := lift K₀
    have hK_sub_S : K ⊆ S := by
      rw [← hA₀eq]
      exact Finset.image_subset_image (setFamilyKernel_subset h𝒮_ne hA₀)
    have hK_in_biUnion : K ∈ 𝒢.biUnion Finset.powerset := by
      obtain ⟨A₁, hA₁⟩ := h𝒮'_ne
      have hA₁_ne : A₁ ≠ A₀ := (Finset.mem_erase.1 hA₁).1
      have hA₁_mem : A₁ ∈ 𝒮 := (Finset.mem_erase.1 hA₁).2
      have hliftA₁_ne : lift A₁ ≠ S := by
        rw [← hA₀eq]
        intro heq
        apply hA₁_ne
        ext i
        have := Finset.ext_iff.1 heq (i, ρ i)
        simpa [lift] using this
      have hliftA₁_𝒢 : lift A₁ ∈ 𝒢 :=
        Finset.mem_of_mem_insert_of_ne
          (h𝒮_sub (Finset.mem_image.2 ⟨A₁, hA₁_mem, rfl⟩)) hliftA₁_ne
      exact Finset.mem_biUnion.2 ⟨lift A₁, hliftA₁_𝒢,
        Finset.mem_powerset.2
          (Finset.image_subset_image (setFamilyKernel_subset h𝒮_ne hA₁_mem))⟩
    have hK_prob : ((uniformOfFintype (BitString m)).toOuterMeasure
        {z | K ⊆ assignLiterals z ∧ ψ.eval z = false}).toReal ≤ 2 * δ₀ := by
      let p_half : I := ⟨1 / 2, by norm_num, by norm_num⟩
      have hsub_ev : {z : BitString m | K ⊆ assignLiterals z ∧ ψ.eval z = false} ⊆
          (fun z => (assignLiterals z) ∩ (assignLiterals ρ)) ⁻¹'
            {L | ¬∃ A ∈ 𝒮.erase A₀, lift A ⊆ L ∪ K} := by
        rintro z ⟨hKz, hψz⟩ ⟨A, hA, hAL⟩
        have hA_ne : A ≠ A₀ := (Finset.mem_erase.1 hA).1
        have hA_mem : A ∈ 𝒮 := (Finset.mem_erase.1 hA).2
        have hliftA_ne : lift A ≠ S := by
          rw [← hA₀eq]
          intro heq
          apply hA_ne
          ext i
          have := Finset.ext_iff.1 heq (i, ρ i)
          simpa [lift] using this
        have hliftA_𝒢 : lift A ∈ 𝒢 :=
          Finset.mem_of_mem_insert_of_ne
            (h𝒮_sub (Finset.mem_image.2 ⟨A, hA_mem, rfl⟩)) hliftA_ne
        have hliftA_z : lift A ⊆ assignLiterals z := by
          intro x hx
          rcases Finset.mem_union.1 (hAL hx) with hxL | hxK
          · exact (Finset.mem_inter.1 hxL).1
          · exact hKz hxK
        have := (hψ_eval_iff z).2 ⟨lift A, hliftA_𝒢, hliftA_z⟩
        rw [hψz] at this
        exact Bool.false_ne_true this
      calc ((uniformOfFintype (BitString m)).toOuterMeasure
              {z | K ⊆ assignLiterals z ∧ ψ.eval z = false}).toReal
          ≤ (((uniformOfFintype (BitString m)).map
                (fun z => (assignLiterals z) ∩ (assignLiterals ρ))).toOuterMeasure
              {L | ¬∃ A ∈ 𝒮.erase A₀, lift A ⊆ L ∪ K}).toReal := by
            rw [PMF.toOuterMeasure_map_apply]
            exact ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
              ((uniformOfFintype _).toOuterMeasure.mono hsub_ev)
        _ = ((bernoulliSubsetPMF (Fin m) p_half).toOuterMeasure
              {U | ¬∃ A ∈ 𝒮.erase A₀, A ⊆ U ∪ K₀}).toReal := by
            rw [bernoulliHalf_on_assignLiterals ρ, PMF.toOuterMeasure_map_apply]
            congr 2
            ext U
            simp only [Set.mem_preimage, Set.mem_ofPred_eq, not_iff_not]
            refine exists_congr fun A => and_congr_right fun _ => ?_
            constructor
            · intro h i hi
              have hmem := h (Finset.mem_image.2 ⟨i, hi, rfl⟩)
              rcases Finset.mem_union.1 hmem with h1 | h2
              · obtain ⟨j, hj, hjeq⟩ := Finset.mem_image.1 h1
                exact Finset.mem_union_left _ ((Prod.mk.inj hjeq).1 ▸ hj)
              · obtain ⟨j, hj, hjeq⟩ := Finset.mem_image.1 h2
                exact Finset.mem_union_right _ ((Prod.mk.inj hjeq).1 ▸ hj)
            · intro h x hx
              obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
              rcases Finset.mem_union.1 (h hi) with h1 | h2
              · exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨i, h1, rfl⟩)
              · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨i, h2, rfl⟩)
        _ ≤ 2 * δ₀ := by
            have hcomp := toOuterMeasure_toReal_add_compl (bernoulliSubsetPMF (Fin m) p_half)
              {U | ∃ A ∈ 𝒮.erase A₀, A ⊆ U ∪ K₀}
            have hp2_eq : (⟨2 * (p_qtr : ℝ), by norm_num, by norm_num⟩ : I) = p_half := by
              apply Subtype.ext; change 2 * (1 / 4 : ℝ) = 1 / 2; norm_num
            rw [hkern', hp2_eq] at hprob'
            have hcompl_eq : ({U | ¬∃ A ∈ 𝒮.erase A₀, A ⊆ U ∪ K₀} : Set _) =
                {U | ∃ A ∈ 𝒮.erase A₀, A ⊆ U ∪ K₀}ᶜ := rfl
            rw [hcompl_eq]
            linarith
    exact Set.mem_biUnion (Finset.mem_filter.2 ⟨hK_in_biUnion, hK_prob⟩)
      ⟨hK_sub_S.trans hSy, hψy⟩
  have hbad_card : (badKernels.card : ℝ) ≤ (2 : ℝ) ^ d * M := by
    have hle1 : badKernels.card ≤ (𝒢.biUnion Finset.powerset).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    have hle2 : (𝒢.biUnion Finset.powerset).card ≤ 𝒢.card * 2 ^ d := by
      calc (𝒢.biUnion Finset.powerset).card
          ≤ ∑ S ∈ 𝒢, (Finset.powerset S).card := Finset.card_biUnion_le
        _ ≤ ∑ _S ∈ 𝒢, 2 ^ d := Finset.sum_le_sum fun S hS => by
            rw [Finset.card_powerset]
            exact Nat.pow_le_pow_right (by omega) (hℱ_card S (h𝒢_sub hS))
        _ = 𝒢.card * 2 ^ d := by simp
    have hcast : (badKernels.card : ℝ) ≤ (𝒢.card : ℝ) * (2 : ℝ) ^ d := by
      exact_mod_cast (hle1.trans hle2)
    have h2d : (0 : ℝ) ≤ (2 : ℝ) ^ d := by positivity
    nlinarith
  refine ⟨ψ, hψ_mem, hψ_len, fun t ht => hwidth t (hψ_mem t ht), ?_, ?_⟩
  · intro y hy
    obtain ⟨t, htψ, hty⟩ := (DNF.eval_eq_true_iff y ψ).1 hy
    exact (DNF.eval_eq_true_iff y φ).2 ⟨t, hψ_mem t htψ, hty⟩
  · calc ((uniformOfFintype (BitString m)).toOuterMeasure
            {y | φ.eval y ≠ ψ.eval y}).toReal
        ≤ ((uniformOfFintype (BitString m)).toOuterMeasure
            (⋃ K ∈ badKernels, {y | K ⊆ assignLiterals y ∧ ψ.eval y = false})).toReal :=
          ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
            ((uniformOfFintype _).toOuterMeasure.mono hcover)
      _ ≤ ∑ K ∈ badKernels, ((uniformOfFintype (BitString m)).toOuterMeasure
            {y | K ⊆ assignLiterals y ∧ ψ.eval y = false}).toReal :=
          toOuterMeasure_toReal_biUnion_finset_le _ badKernels _
      _ ≤ ∑ _K ∈ badKernels, 2 * δ₀ :=
          Finset.sum_le_sum fun K hK => (Finset.mem_filter.1 hK).2
      _ = (badKernels.card : ℝ) * (2 * δ₀) := by simp
      _ ≤ ((2 : ℝ) ^ d * M) * (2 * δ₀) :=
          mul_le_mul_of_nonneg_right hbad_card (by linarith)
      _ ≤ δ := by linarith

end Papers.arxiv_2305_04363
