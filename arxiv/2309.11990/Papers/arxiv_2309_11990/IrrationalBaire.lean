module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitalij A. Chatyrko,
   "On σ-compact Hattori spaces", arXiv:2309.11990 (v1),
   https://arxiv.org/abs/2309.11990v1. Original paper copyright (c) 2023 the author,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md.
-/

public import PaperLib.SetTheory.Descriptive.BorelHierarchy
public import PaperLib.Topology.Instances.CantorSpace
public import Mathlib.NumberTheory.Real.Irrational
public import Papers.arxiv_2309_11990.Defs

import PaperLib.Topology.Instances.Real
import Mathlib.Topology.Instances.Irrational
import Mathlib.Topology.LocallyConstant.Basic
import Papers.arxiv_2309_11990.Characterizations

/-!
# Baire Space Homeomorphism, Cantor Embedding, and $\sigma$-Compact Subsets of $\mathbb{P}$

This module establishes the classical topological identifications for the subspace
$\mathbb{P} = \{x \in \mathbb{R} \mid x \notin \mathbb{Q}\}$ (`{x : ℝ // Irrational x}`) of
irrational real numbers used in Section 2 and Section 3 of Vitalij A. Chatyrko,
*On $\sigma$-compact Hattori spaces* (`arXiv:2309.11990v1`):

1. **Baire space homeomorphism**: `nonempty_homeomorph_nat_nat_irrational` and
   `nonempty_homeomorph_irrational_nat_nat` construct a homeomorphism between Baire space
   `ℕ → ℕ` and `{x : ℝ // Irrational x}` via nested rational subdivisions avoiding a fixed
   enumeration of `ℚ`.
2. **Topological embedding into the ternary Cantor set**: `exists_isEmbedding_irrational_cantorSet`
   embeds `{x : ℝ // Irrational x}` into `cantorSet` via indicator sequences of rational cuts.
3. **Characterization of $\sigma$-compact subsets of $\mathbb{P}$ (Section 3, Observation (c))**:
   `isSigmaCompact_irrational_iff_exists_isBoldfaceSigma0_two_cantorSet` and
   `isSigmaCompact_irrational_iff_exists_subset_cantorSet_isBoldfaceSigma0_two` show that a subset
   of `{x : ℝ // Irrational x}` is $\sigma$-compact if and only if it is homeomorphic to an
   $F_\sigma$-subset (`Descriptive.IsBoldfaceSigma0 2`) of the standard Cantor set $\mathbb{C}$
   (`cantorSet`).

## Main declarations

- `Papers.arxiv_2309_11990.nonempty_homeomorph_nat_nat_irrational`,
  `Papers.arxiv_2309_11990.nonempty_homeomorph_irrational_nat_nat`.
- `Papers.arxiv_2309_11990.exists_isEmbedding_irrational_cantorSet`.
- `Papers.arxiv_2309_11990.isSigmaCompact_irrational_iff_exists_isBoldfaceSigma0_two_cantorSet`,
  `Papers.arxiv_2309_11990.`
    `isSigmaCompact_irrational_iff_exists_subset_cantorSet_isBoldfaceSigma0_two`.

## Source correspondence

- `main.tex` (`arXiv:2309.11990v1`):
  - Section 2, Remark 2.6 (lines 206–208): `nonempty_homeomorph_nat_nat_irrational`,
    `nonempty_homeomorph_irrational_nat_nat`.
  - Section 3, Observation (c) (lines 274–275):
    `exists_isEmbedding_irrational_cantorSet`,
    `isSigmaCompact_irrational_iff_exists_isBoldfaceSigma0_two_cantorSet`,
    `isSigmaCompact_irrational_iff_exists_subset_cantorSet_isBoldfaceSigma0_two`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2309_11990

open Filter Function PaperLib Set Topology

section BaireHomeomorph

private def ratRayPt (a b : ℚ) (m : ℕ) : ℚ := b - (b - a) / 2 ^ m

private lemma ratRayPt_zero (a b : ℚ) : ratRayPt a b 0 = a := by unfold ratRayPt; ring

private lemma ratRayPt_bounds {a b : ℚ} (hab : a < b) (m : ℕ) :
    a ≤ ratRayPt a b m ∧ ratRayPt a b m < b ∧
      0 < ratRayPt a b (m + 1) - ratRayPt a b m ∧
      ratRayPt a b (m + 1) - ratRayPt a b m ≤ (b - a) / 2 := by
  have hpos : (0 : ℚ) < (b - a) / 2 ^ m := div_pos (sub_pos.mpr hab) (by positivity)
  have hle : (b - a) / 2 ^ m ≤ b - a :=
    div_le_self (sub_nonneg.mpr hab.le) (one_le_pow₀ (by norm_num))
  have hdiff : ratRayPt a b (m + 1) - ratRayPt a b m = (b - a) / 2 ^ (m + 1) := by
    unfold ratRayPt; rw [pow_succ]; ring
  have hstep_le : (b - a) / 2 ^ (m + 1) ≤ (b - a) / 2 := by
    refine div_le_div_of_nonneg_left (sub_nonneg.mpr hab.le) (by norm_num) ?_
    simpa using (pow_le_pow_right₀ (by norm_num) (by omega) : (2 : ℚ) ^ 1 ≤ 2 ^ (m + 1))
  exact ⟨by unfold ratRayPt; linarith, by unfold ratRayPt; linarith,
    hdiff ▸ div_pos (sub_pos.mpr hab) (by positivity), hdiff ▸ hstep_le⟩

private lemma exists_ratRayPt_Ioo {a b : ℚ} (hab : a < b) {x : ℝ} (hx : Irrational x)
    (hax : (a : ℝ) < x) (hxb : x < (b : ℝ)) :
    ∃ m : ℕ, (ratRayPt a b m : ℝ) < x ∧ x < (ratRayPt a b (m + 1) : ℝ) := by
  classical
  have hbx : 0 < (b : ℝ) - x := sub_pos.mpr hxb
  have hba : 0 < (b : ℝ) - (a : ℝ) := sub_pos.mpr (Rat.cast_lt.mpr hab)
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (div_pos hbx hba) (one_half_lt_one (α := ℝ))
  have hex : ∃ m : ℕ, x < (ratRayPt a b m : ℝ) := ⟨M, by
    unfold ratRayPt; push_cast
    have h1 : ((b : ℝ) - a) / (2 : ℝ) ^ M = ((b : ℝ) - a) * (1 / 2 : ℝ) ^ M := by
      rw [one_div_pow]; ring
    linarith [(lt_div_iff₀ hba).mp hM]⟩
  let m₀ := Nat.find hex
  have hm₀_spec : x < (ratRayPt a b m₀ : ℝ) := Nat.find_spec hex
  have hm₀_ne : m₀ ≠ 0 := fun h0 ↦ lt_asymm hax (by simpa [h0, ratRayPt_zero] using hm₀_spec)
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm₀_ne
  have hk_lt : k < Nat.find hex := by change k < m₀; omega
  rw [hk] at hm₀_spec
  refine ⟨k, ?_, hm₀_spec⟩
  exact (not_lt.mp (Nat.find_min hex hk_lt)).lt_of_ne fun heq ↦ hx ⟨_, heq⟩

private def ratMid (qEnum : ℕ → ℚ) (p q : ℚ) (n : ℕ) : ℚ :=
  if p < qEnum n ∧ qEnum n < q then qEnum n else (p + q) / 2

private lemma ratMid_mem_Ioo (qEnum : ℕ → ℚ) {p q : ℚ} (hpq : p < q) (n : ℕ) :
    p < ratMid qEnum p q n ∧ ratMid qEnum p q n < q := by
  unfold ratMid; split_ifs with h; exacts [h, ⟨by linarith, by linarith⟩]

private def ratCutPt (qEnum : ℕ → ℚ) (p q : ℚ) (n : ℕ) : ℤ → ℚ
  | Int.ofNat m => ratRayPt (ratMid qEnum p q n) q m
  | Int.negSucc k => -ratRayPt (-ratMid qEnum p q n) (-p) (k + 1)

private lemma ratCutPt_zero (qEnum : ℕ → ℚ) (p q : ℚ) (n : ℕ) :
    ratCutPt qEnum p q n 0 = ratMid qEnum p q n := ratRayPt_zero _ _

private lemma ratCutPt_mem_Ioo (qEnum : ℕ → ℚ) {p q : ℚ} (hpq : p < q) (n : ℕ) (z : ℤ) :
    p < ratCutPt qEnum p q n z ∧ ratCutPt qEnum p q n z < q := by
  obtain ⟨hp', hq'⟩ := ratMid_mem_Ioo qEnum hpq n
  cases z with
  | ofNat m =>
    have hb := ratRayPt_bounds hq' m
    exact ⟨hp'.trans_le hb.1, hb.2.1⟩
  | negSucc k =>
    have hb := ratRayPt_bounds (neg_lt_neg hp') k
    have hb1 := ratRayPt_bounds (neg_lt_neg hp') (k + 1)
    change p < -ratRayPt _ _ (k + 1) ∧ -ratRayPt _ _ (k + 1) < q
    exact ⟨by linarith [hb1.2.1], by linarith [hb.1, hb.2.2.1]⟩

private lemma ratCutPt_step_bounds (qEnum : ℕ → ℚ) {p q : ℚ} (hpq : p < q) (n : ℕ) (z : ℤ) :
    0 < ratCutPt qEnum p q n (z + 1) - ratCutPt qEnum p q n z ∧
      ratCutPt qEnum p q n (z + 1) - ratCutPt qEnum p q n z ≤ (q - p) / 2 := by
  obtain ⟨hp', hq'⟩ := ratMid_mem_Ioo qEnum hpq n
  cases z with
  | ofNat m =>
    have hb := ratRayPt_bounds hq' m
    change 0 < ratRayPt _ q (m + 1) - ratRayPt _ q m ∧
      ratRayPt _ q (m + 1) - ratRayPt _ q m ≤ _
    exact ⟨hb.2.2.1, by linarith [hb.2.2.2]⟩
  | negSucc k =>
    cases k with
    | zero =>
      have hb := ratRayPt_bounds (neg_lt_neg hp') 0
      have h0 := ratRayPt_zero (-ratMid qEnum p q n) (-p)
      change 0 < ratCutPt qEnum p q n 0 - -ratRayPt (-ratMid qEnum p q n) (-p) 1 ∧
        ratCutPt qEnum p q n 0 - -ratRayPt (-ratMid qEnum p q n) (-p) 1 ≤ _
      rw [ratCutPt_zero]; exact ⟨by linarith [hb.2.2.1, h0], by linarith [hb.2.2.2, h0]⟩
    | succ k =>
      have hb := ratRayPt_bounds (neg_lt_neg hp') (k + 1)
      change 0 < -ratRayPt _ _ (k + 1) - -ratRayPt _ _ (k + 2) ∧
        -ratRayPt _ _ (k + 1) - -ratRayPt _ _ (k + 2) ≤ _
      exact ⟨by linarith [hb.2.2.1], by linarith [hb.2.2.2]⟩

private lemma strictMono_ratCutPt (qEnum : ℕ → ℚ) {p q : ℚ} (hpq : p < q) (n : ℕ) :
    StrictMono (ratCutPt qEnum p q n) :=
  strictMono_int_of_lt_succ fun z ↦ sub_pos.mp (ratCutPt_step_bounds qEnum hpq n z).1

private lemma ratEnum_notMem_ratCutPt_Ioo (qEnum : ℕ → ℚ) {p q : ℚ} (hpq : p < q) (n : ℕ)
    (z : ℤ) : (qEnum n : ℝ) ∉ Ioo (ratCutPt qEnum p q n z : ℝ)
      (ratCutPt qEnum p q n (z + 1) : ℝ) := by
  rintro ⟨hlo, hhi⟩
  have hlo_q : ratCutPt qEnum p q n z < qEnum n := Rat.cast_lt.mp hlo
  have hhi_q : qEnum n < ratCutPt qEnum p q n (z + 1) := Rat.cast_lt.mp hhi
  have h_in : p < qEnum n ∧ qEnum n < q :=
    ⟨(ratCutPt_mem_Ioo qEnum hpq n z).1.trans hlo_q,
      hhi_q.trans (ratCutPt_mem_Ioo qEnum hpq n (z + 1)).2⟩
  have hmid : qEnum n = ratCutPt qEnum p q n 0 := by rw [ratCutPt_zero, ratMid, ite_eq_left h_in]
  rw [hmid] at hlo_q hhi_q
  have hz1 := (strictMono_ratCutPt qEnum hpq n).lt_iff_lt.mp hlo_q
  have hz2 := (strictMono_ratCutPt qEnum hpq n).lt_iff_lt.mp hhi_q
  omega

private lemma exists_ratCutPt_Ioo_of_irrational (qEnum : ℕ → ℚ) {p q : ℚ} (hpq : p < q) (n : ℕ)
    {x : ℝ} (hx : Irrational x) (hpx : (p : ℝ) < x) (hxq : x < (q : ℝ)) :
    ∃ z : ℤ, (ratCutPt qEnum p q n z : ℝ) < x ∧ x < (ratCutPt qEnum p q n (z + 1) : ℝ) := by
  obtain ⟨hp', hq'⟩ := ratMid_mem_Ioo qEnum hpq n
  rcases lt_or_gt_of_ne (fun h : x = (ratMid qEnum p q n : ℝ) ↦ hx ⟨_, h.symm⟩) with hlt | hgt
  · obtain ⟨_ | k, hm1, hm2⟩ := exists_ratRayPt_Ioo (neg_lt_neg hp') hx.neg
      (by push_cast; linarith) (by push_cast; linarith)
    · refine ⟨Int.negSucc 0, ?_, by simpa [ratCutPt_zero] using hlt⟩
      change ((-ratRayPt (-ratMid qEnum p q n) (-p) 1 : ℚ) : ℝ) < x; push_cast; linarith
    · refine ⟨Int.negSucc (k + 1), ?_, ?_⟩
      · change ((-ratRayPt (-ratMid qEnum p q n) (-p) (k + 2) : ℚ) : ℝ) < x; push_cast; linarith
      · change x < ((-ratRayPt (-ratMid qEnum p q n) (-p) (k + 1) : ℚ) : ℝ); push_cast; linarith
  · obtain ⟨m, hm1, hm2⟩ := exists_ratRayPt_Ioo hq' hx hgt hxq
    exact ⟨Int.ofNat m, hm1, hm2⟩

private def baireIvl (qEnum : ℕ → ℚ) (s : ℕ → ℕ) : ℕ → ℚ × ℚ
  | 0 => ((Equiv.intEquivNat.symm (s 0) : ℚ), (Equiv.intEquivNat.symm (s 0) : ℚ) + 1)
  | n + 1 => (ratCutPt qEnum (baireIvl qEnum s n).1 (baireIvl qEnum s n).2 n
      (Equiv.intEquivNat.symm (s (n + 1))),
    ratCutPt qEnum (baireIvl qEnum s n).1 (baireIvl qEnum s n).2 n
      (Equiv.intEquivNat.symm (s (n + 1)) + 1))

private lemma baireIvl_eq_of_eq_upto (qEnum : ℕ → ℚ) {s t : ℕ → ℕ} {m : ℕ}
    (h : ∀ i ≤ m, s i = t i) : baireIvl qEnum s m = baireIvl qEnum t m := by
  induction m with
  | zero => simp [baireIvl, h 0 le_rfl]
  | succ n ih => simp only [baireIvl, ih fun i hi ↦ h i (Nat.le_succ_of_le hi), h (n + 1) le_rfl]

private lemma baireIvl_lt (qEnum : ℕ → ℚ) (s : ℕ → ℕ) (m : ℕ) :
    (baireIvl qEnum s m).1 < (baireIvl qEnum s m).2 := by
  induction m with
  | zero => simp [baireIvl]
  | succ n ih =>
    exact sub_pos.mp (ratCutPt_step_bounds qEnum ih n (Equiv.intEquivNat.symm (s (n + 1)))).1

private lemma baireIvl_strict_nest (qEnum : ℕ → ℚ) (s : ℕ → ℕ) (n : ℕ) :
    (baireIvl qEnum s n).1 < (baireIvl qEnum s (n + 1)).1 ∧
      (baireIvl qEnum s (n + 1)).2 < (baireIvl qEnum s n).2 := by
  have ih := baireIvl_lt qEnum s n
  exact ⟨(ratCutPt_mem_Ioo qEnum ih n _).1, (ratCutPt_mem_Ioo qEnum ih n _).2⟩

private lemma baireIvl_diam_le (qEnum : ℕ → ℚ) (s : ℕ → ℕ) (m : ℕ) :
    (baireIvl qEnum s m).2 - (baireIvl qEnum s m).1 ≤ (1 / 2 : ℚ) ^ m := by
  induction m with
  | zero => simp [baireIvl]
  | succ n ih =>
    have hstep := (ratCutPt_step_bounds qEnum (baireIvl_lt qEnum s n) n
      (Equiv.intEquivNat.symm (s (n + 1)))).2
    change ratCutPt qEnum _ _ n _ - ratCutPt qEnum _ _ n _ ≤ _
    rw [pow_succ]; linarith

private lemma strictMono_baireIvl_fst (qEnum : ℕ → ℚ) (s : ℕ → ℕ) :
    StrictMono (fun m ↦ ((baireIvl qEnum s m).1 : ℝ)) :=
  strictMono_nat_of_lt_succ fun n ↦ Rat.cast_lt.mpr (baireIvl_strict_nest qEnum s n).1

private lemma strictAnti_baireIvl_snd (qEnum : ℕ → ℚ) (s : ℕ → ℕ) :
    StrictAnti (fun m ↦ ((baireIvl qEnum s m).2 : ℝ)) :=
  strictAnti_nat_of_succ_lt fun n ↦ Rat.cast_lt.mpr (baireIvl_strict_nest qEnum s n).2

private lemma baireIvl_fst_lt_snd (qEnum : ℕ → ℚ) (s : ℕ → ℕ) (j k : ℕ) :
    ((baireIvl qEnum s j).1 : ℝ) < ((baireIvl qEnum s k).2 : ℝ) := by
  rcases le_total j k with hjk | hkj
  · exact ((strictMono_baireIvl_fst qEnum s).monotone hjk).trans_lt
      (Rat.cast_lt.mpr (baireIvl_lt qEnum s k))
  · exact (Rat.cast_lt.mpr (baireIvl_lt qEnum s j)).trans_le
      ((strictAnti_baireIvl_snd qEnum s).antitone hkj)

private noncomputable def baireVal (qEnum : ℕ → ℚ) (s : ℕ → ℕ) : ℝ :=
  ⨆ m : ℕ, ((baireIvl qEnum s m).1 : ℝ)

private lemma baireVal_mem_Ioo (qEnum : ℕ → ℚ) (s : ℕ → ℕ) (m : ℕ) :
    ((baireIvl qEnum s m).1 : ℝ) < baireVal qEnum s ∧
      baireVal qEnum s < ((baireIvl qEnum s m).2 : ℝ) := by
  have hbdd : BddAbove (range fun k : ℕ ↦ ((baireIvl qEnum s k).1 : ℝ)) :=
    ⟨((baireIvl qEnum s 0).2 : ℝ), by rintro _ ⟨k, rfl⟩; exact (baireIvl_fst_lt_snd qEnum s k 0).le⟩
  exact ⟨(strictMono_baireIvl_fst qEnum s (Nat.lt_succ_self m)).trans_le (le_ciSup hbdd (m + 1)),
    (ciSup_le fun k ↦ (baireIvl_fst_lt_snd qEnum s k (m + 1)).le).trans_lt
      (strictAnti_baireIvl_snd qEnum s (Nat.lt_succ_self m))⟩

private lemma irrational_baireVal {qEnum : ℕ → ℚ} (hq : Surjective qEnum) (s : ℕ → ℕ) :
    Irrational (baireVal qEnum s) := by
  rintro ⟨q, hq_eq⟩
  obtain ⟨n, rfl⟩ := hq q
  have hmem := baireVal_mem_Ioo qEnum s (n + 1)
  rw [← hq_eq] at hmem
  exact ratEnum_notMem_ratCutPt_Ioo qEnum (baireIvl_lt qEnum s n) n _ hmem

private lemma eq_upto_of_baireVal_mem_Ioo (qEnum : ℕ → ℚ) {s t : ℕ → ℕ} {m : ℕ}
    (hlo : ((baireIvl qEnum s m).1 : ℝ) < baireVal qEnum t)
    (hhi : baireVal qEnum t < ((baireIvl qEnum s m).2 : ℝ)) :
    ∀ i ≤ m, t i = s i := by
  induction m with
  | zero =>
    intro i hi
    obtain rfl : i = 0 := Nat.le_zero.mp hi
    have ht0 := baireVal_mem_Ioo qEnum t 0
    simp only [baireIvl, Rat.cast_intCast, Rat.cast_add, Rat.cast_one] at hlo hhi ht0
    have hlt1 : Equiv.intEquivNat.symm (s 0) < Equiv.intEquivNat.symm (t 0) + 1 := by
      exact_mod_cast hlo.trans ht0.2
    have hlt2 : Equiv.intEquivNat.symm (t 0) < Equiv.intEquivNat.symm (s 0) + 1 := by
      exact_mod_cast ht0.1.trans hhi
    exact Equiv.intEquivNat.symm.injective (by omega)
  | succ n ih =>
    have hlo_n := (strictMono_baireIvl_fst qEnum s (Nat.lt_succ_self n)).trans hlo
    have hhi_n := hhi.trans (strictAnti_baireIvl_snd qEnum s (Nat.lt_succ_self n))
    intro i hi
    rcases Nat.of_le_succ hi with hin | rfl
    · exact ih hlo_n hhi_n i hin
    · have hivl_eq := baireIvl_eq_of_eq_upto qEnum fun j hj ↦ ih hlo_n hhi_n j hj
      have ht_succ := baireVal_mem_Ioo qEnum t (n + 1)
      simp only [baireIvl, hivl_eq] at ht_succ hlo hhi
      have hmono := strictMono_ratCutPt qEnum (baireIvl_lt qEnum s n) n
      have h1 := hmono.lt_iff_lt.mp (Rat.cast_lt.mp (hlo.trans ht_succ.2))
      have h2 := hmono.lt_iff_lt.mp (Rat.cast_lt.mp (ht_succ.1.trans hhi))
      change t (n + 1) = s (n + 1)
      exact Equiv.intEquivNat.symm.injective (by omega)

/-- Baire space `ℕ → ℕ` is homeomorphic to the subspace `{x : ℝ // Irrational x}` of irrational
real numbers. -/
theorem nonempty_homeomorph_nat_nat_irrational :
    Nonempty ((ℕ → ℕ) ≃ₜ {x : ℝ // Irrational x}) := by
  classical
  obtain ⟨qEnum, hq⟩ := exists_surjective_nat ℚ
  let φ : (ℕ → ℕ) → {x : ℝ // Irrational x} :=
    fun s ↦ ⟨baireVal qEnum s, irrational_baireVal hq s⟩
  have hφ_cont : Continuous φ := by
    refine Continuous.subtype_mk (continuous_iff_continuousAt.mpr fun s ↦ ?_) _
    rw [Metric.continuousAt_iff']
    intro ε hε
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hε (one_half_lt_one (α := ℝ))
    filter_upwards [(PiNat.isOpen_cylinder _ s (m + 1)).mem_nhds
      (PiNat.self_mem_cylinder s (m + 1))] with t hcyl
    have hivl := baireIvl_eq_of_eq_upto qEnum fun i hi ↦
      PiNat.mem_cylinder_iff.mp hcyl i (Nat.lt_succ_of_le hi)
    have hs_mem := baireVal_mem_Ioo qEnum s m
    have ht_mem := hivl ▸ baireVal_mem_Ioo qEnum t m
    have hdiam : ((baireIvl qEnum s m).2 : ℝ) - ((baireIvl qEnum s m).1 : ℝ) ≤ (1 / 2 : ℝ) ^ m := by
      simpa using (Rat.cast_le (K := ℝ)).mpr (baireIvl_diam_le qEnum s m)
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  have hφ_inj : Injective φ := by
    intro s t hst
    ext m
    have hm := baireVal_mem_Ioo qEnum t m
    have heq : baireVal qEnum s = baireVal qEnum t := congrArg Subtype.val hst
    rw [← heq] at hm
    exact eq_upto_of_baireVal_mem_Ioo qEnum hm.1 hm.2 m le_rfl
  have hφ_surj : Surjective φ := by
    intro ⟨x, hx⟩
    let z₀ : ℤ := ⌊x⌋
    have hx0 : ((z₀ : ℚ) : ℝ) < x ∧ x < (((z₀ : ℚ) + 1 : ℚ) : ℝ) := by
      push_cast
      refine ⟨(Int.floor_le x).lt_of_ne fun heq ↦ hx ⟨z₀, ?_⟩, Int.lt_floor_add_one x⟩
      exact_mod_cast heq
    let step : ℕ → {pq : ℚ × ℚ // pq.1 < pq.2 ∧ (pq.1 : ℝ) < x ∧ x < (pq.2 : ℝ)} :=
      Nat.rec ⟨(z₀, z₀ + 1), by linarith, hx0.1, hx0.2⟩ fun n cur ↦
        let hex := exists_ratCutPt_Ioo_of_irrational qEnum cur.2.1 n hx cur.2.2.1 cur.2.2.2
        ⟨(ratCutPt qEnum cur.1.1 cur.1.2 n hex.choose,
          ratCutPt qEnum cur.1.1 cur.1.2 n (hex.choose + 1)),
          sub_pos.mp (ratCutPt_step_bounds qEnum cur.2.1 n hex.choose).1,
          hex.choose_spec.1, hex.choose_spec.2⟩
    let s : ℕ → ℕ := fun
      | 0 => Equiv.intEquivNat z₀
      | n + 1 => Equiv.intEquivNat
          (exists_ratCutPt_Ioo_of_irrational qEnum (step n).2.1 n hx
            (step n).2.2.1 (step n).2.2.2).choose
    have hstep_eq : ∀ m, baireIvl qEnum s m = (step m).1 :=
      Nat.rec (by simp [baireIvl, s, step]) fun n ih ↦ by simp [baireIvl, s, step, ih]
    refine ⟨s, Subtype.ext ?_⟩
    by_contra hne
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (abs_pos.mpr (sub_ne_zero.mpr hne))
      (one_half_lt_one (α := ℝ))
    have hs_m := baireVal_mem_Ioo qEnum s m
    have hx_m : (((step m).1.1 : ℚ) : ℝ) < x ∧ x < (((step m).1.2 : ℚ) : ℝ) := (step m).2.2
    rw [← hstep_eq m] at hx_m
    have hdiam : ((baireIvl qEnum s m).2 : ℝ) - ((baireIvl qEnum s m).1 : ℝ) ≤ (1 / 2 : ℝ) ^ m := by
      simpa using (Rat.cast_le (K := ℝ)).mpr (baireIvl_diam_le qEnum s m)
    exact lt_irrefl _ ((abs_lt.mpr ⟨by linarith, by linarith⟩).trans hm)
  have hφ_open : IsOpenMap φ := by
    intro U hU
    rw [isOpen_iff_forall_mem_open]
    rintro _ ⟨s, hsU, rfl⟩
    obtain ⟨I, u, hu, hIu⟩ := isOpen_pi_iff.mp hU s hsU
    let m : ℕ := I.sup id
    refine ⟨{x | ((baireIvl qEnum s m).1 : ℝ) < (x : ℝ) ∧ (x : ℝ) < ((baireIvl qEnum s m).2 : ℝ)},
      ?_, (isOpen_lt continuous_const continuous_subtype_val).inter
        (isOpen_lt continuous_subtype_val continuous_const), baireVal_mem_Ioo qEnum s m⟩
    intro z hz
    obtain ⟨t, rfl⟩ := hφ_surj z
    have hts := eq_upto_of_baireVal_mem_Ioo qEnum hz.1 hz.2
    exact ⟨t, hIu fun i hi ↦ hts i (Finset.le_sup (f := id) hi) ▸ (hu i hi).2, rfl⟩
  exact ⟨(Equiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩).toHomeomorphOfContinuousOpen hφ_cont hφ_open⟩

/-- The subspace `{x : ℝ // Irrational x}` of irrational real numbers is homeomorphic to Baire
space `ℕ → ℕ`. -/
theorem nonempty_homeomorph_irrational_nat_nat :
    Nonempty ({x : ℝ // Irrational x} ≃ₜ (ℕ → ℕ)) :=
  let ⟨e⟩ := nonempty_homeomorph_nat_nat_irrational
  ⟨e.symm⟩

end BaireHomeomorph

/-- The subspace `{x : ℝ // Irrational x}` of irrational real numbers admits a topological
embedding into the ternary Cantor set `cantorSet`. -/
theorem exists_isEmbedding_irrational_cantorSet :
    ∃ e : {x : ℝ // Irrational x} → cantorSet, Topology.IsEmbedding e := by
  classical
  obtain ⟨qEnum, hq⟩ := exists_surjective_nat ℚ
  let f : {x : ℝ // Irrational x} → (ℕ → Bool) :=
    fun x n ↦ decide ((x : ℝ) < (qEnum n : ℝ))
  have hf_cont : Continuous f := by
    refine continuous_pi fun n ↦ IsLocallyConstant.continuous ?_
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    by_cases hx : (x : ℝ) < (qEnum n : ℝ)
    · filter_upwards [(Irrational.isClopen_lt_ratCast (qEnum n)).isOpen.mem_nhds hx] with y hy
      dsimp only [f]; simp [hx, show (y : ℝ) < (qEnum n : ℝ) from hy]
    · have hx' : (qEnum n : ℝ) < (x : ℝ) := by
        have hxc : x ∈ ({z : {z : ℝ // Irrational z} | (z : ℝ) < (qEnum n : ℝ)})ᶜ := hx
        rwa [Irrational.compl_lt_ratCast] at hxc
      filter_upwards [(Irrational.isClopen_ratCast_lt (qEnum n)).isOpen.mem_nhds hx'] with y hy
      dsimp only [f]; simp [hx, not_lt.mpr (le_of_lt hy : (qEnum n : ℝ) ≤ y)]
  have hf_inj : Injective f := by
    intro x y hxy
    by_contra hne
    wlog hlt : (x : ℝ) < (y : ℝ) generalizing x y
    · exact this hxy.symm (Ne.symm hne)
        ((lt_or_gt_of_ne (Subtype.coe_ne_coe.mpr hne)).resolve_left hlt)
    obtain ⟨q, hxq, hqy⟩ := exists_rat_btwn hlt
    obtain ⟨n, rfl⟩ := hq q
    have hn := congrFun hxy n
    simp [f, hxq, not_lt.mpr hqy.le] at hn
  have hf_ind : Topology.IsInducing f := Topology.isInducing_iff_nhds.mpr fun x ↦
    le_antisymm (tendsto_iff_comap.mp hf_cont.continuousAt) fun U hU ↦ by
      obtain ⟨V, hV, hVU⟩ := mem_comap.mp (nhds_induced Subtype.val x ▸ hU)
      obtain ⟨ε, hε, hballV⟩ := Metric.mem_nhds_iff.mp hV
      obtain ⟨q₁, hq₁_lo, hq₁_hi⟩ := exists_rat_btwn (show (x : ℝ) - ε < (x : ℝ) by linarith)
      obtain ⟨q₂, hq₂_lo, hq₂_hi⟩ := exists_rat_btwn (show (x : ℝ) < (x : ℝ) + ε by linarith)
      obtain ⟨n₁, rfl⟩ := hq q₁
      obtain ⟨n₂, rfl⟩ := hq q₂
      let W : Set (ℕ → Bool) :=
        (fun z : ℕ → Bool ↦ z n₁) ⁻¹' {false} ∩ (fun z : ℕ → Bool ↦ z n₂) ⁻¹' {true}
      have hW_open : IsOpen W :=
        ((isOpen_discrete {false}).preimage (continuous_apply n₁)).inter
          ((isOpen_discrete {true}).preimage (continuous_apply n₂))
      refine ⟨W, hW_open.mem_nhds ⟨decide_eq_false (not_lt.mpr hq₁_hi.le), decide_eq_true hq₂_lo⟩,
        fun y hy ↦ hVU (hballV ?_)⟩
      rw [Real.ball_eq_Ioo]
      exact ⟨by linarith [not_lt.mp (of_decide_eq_false hy.1)],
        by linarith [of_decide_eq_true hy.2]⟩
  exact ⟨cantorSetHomeomorphNatToBool.symm ∘ f,
    cantorSetHomeomorphNatToBool.symm.isEmbedding.comp ⟨hf_ind, hf_inj⟩⟩

/-! ### $\sigma$-compact subsets of $\mathbb{P}$ (Section 3, Observation (c)) -/

/-- A subset of the space `{x : ℝ // Irrational x}` of irrational numbers is $\sigma$-compact if
and only if it is homeomorphic to an $F_\sigma$-subset (`Descriptive.IsBoldfaceSigma0 2`) of
`cantorSet`. -/
theorem isSigmaCompact_irrational_iff_exists_isBoldfaceSigma0_two_cantorSet
    {S : Set {x : ℝ // Irrational x}} :
    IsSigmaCompact S ↔
      ∃ T : Set cantorSet, Descriptive.IsBoldfaceSigma0 2 T ∧ Nonempty (↥S ≃ₜ ↥T) := by
  have hcpt : CompactSpace cantorSet := isCompact_iff_compactSpace.mp isCompact_cantorSet
  constructor
  · intro hS
    obtain ⟨e, he⟩ := exists_isEmbedding_irrational_cantorSet
    have hT_sigma : IsSigmaCompact (e '' S) := hS.image he.continuous
    exact ⟨e '' S, isBoldfaceSigma0_two_of_isSigmaCompact hT_sigma, ⟨he.homeomorphImage S⟩⟩
  · rintro ⟨T, hT_Fσ, ⟨hST⟩⟩
    have hT_sigma : IsSigmaCompact T := isSigmaCompact_of_isBoldfaceSigma0_two hT_Fσ
    rw [isSigmaCompact_iff_isSigmaCompact_univ, hST.isEmbedding.isSigmaCompact_iff,
      Set.image_univ_of_surjective hST.surjective, ← isSigmaCompact_iff_isSigmaCompact_univ]
    exact hT_sigma

/-- A subset of `{x : ℝ // Irrational x}` is $\sigma$-compact if and only if it is homeomorphic
to an $F_\sigma$-subset (`Descriptive.IsBoldfaceSigma0 2`) of $\mathbb{R}$ contained in
`cantorSet`. -/
theorem isSigmaCompact_irrational_iff_exists_subset_cantorSet_isBoldfaceSigma0_two
    {S : Set {x : ℝ // Irrational x}} :
    IsSigmaCompact S ↔
      ∃ T : Set ℝ, T ⊆ cantorSet ∧ Descriptive.IsBoldfaceSigma0 2 T ∧ Nonempty (↥S ≃ₜ ↥T) := by
  rw [isSigmaCompact_irrational_iff_exists_isBoldfaceSigma0_two_cantorSet]
  constructor
  · rintro ⟨T, hT_Fσ, ⟨hST⟩⟩
    rcases Descriptive.isBoldfaceSigma0_two_iff_exists_isClosed.mp hT_Fσ with ⟨F, hFc, rfl⟩
    refine ⟨Subtype.val '' (⋃ n, F n), Subtype.coe_image_subset cantorSet _, ?_, ?_⟩
    · rw [Set.image_iUnion]
      refine Descriptive.IsBoldfaceSigma0.iUnion fun n ↦ ?_
      exact (Descriptive.isBoldfacePi0_one_iff.mpr
        (isClosed_cantorSet.isClosedMap_subtype_val (F n) (hFc n))).isBoldfaceSigma0_succ
    · exact ⟨hST.trans (Topology.IsEmbedding.subtypeVal.homeomorphImage (⋃ n, F n))⟩
  · rintro ⟨T, hT_sub, hT_Fσ, ⟨hST⟩⟩
    rcases Descriptive.isBoldfaceSigma0_two_iff_exists_isClosed.mp hT_Fσ with ⟨F, hFc, rfl⟩
    let T' : Set cantorSet := Subtype.val ⁻¹' (⋃ n, F n)
    have hT'_Fσ : Descriptive.IsBoldfaceSigma0 2 T' := by
      dsimp only [T']
      rw [Set.preimage_iUnion]
      refine Descriptive.IsBoldfaceSigma0.iUnion fun n ↦ ?_
      exact (Descriptive.isBoldfacePi0_one_iff.mpr
        ((hFc n).preimage continuous_subtype_val)).isBoldfaceSigma0_succ
    let e : ↥(⋃ n, F n) ≃ₜ ↥T' :=
      { toFun := fun x ↦ ⟨⟨x.1, hT_sub x.2⟩, x.2⟩
        invFun := fun y ↦ ⟨y.1.1, y.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
        continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
    exact ⟨T', hT'_Fσ, ⟨hST.trans e⟩⟩

end Papers.arxiv_2309_11990
