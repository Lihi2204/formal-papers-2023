module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Wojciech Bielas, Mateusz Kula, Szymon Plewik, "On compact subsets of the reals",
arXiv:2312.13047 (v1), https://arxiv.org/abs/2312.13047. Original paper copyright (c) 2023
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Topology.Sets.RegularClosed
public import Papers.arxiv_2312_13047.GapIntervalOrder

import Mathlib.Order.Ideal
import Mathlib.Order.Prod.Lex.Basic

/-!
# Cantorval Order Uniqueness and Special `L`-Cantorvals (`arXiv:2312.13047`, Section 3)

This module formalizes the back-and-forth order uniqueness results from Section 3 of
Wojciech Bielas, Mateusz Kula, and Szymon Plewik, *On compact subsets of the reals*
(`arXiv:2312.13047v1`):
1. Dyadic partition `ratIccDyadicPart` / `ratIccNonDyadicPart` and Lemma `\label{l1}`
   (`exists_orderIso_ratIcc_preserving_partition`).
2. Properties of `cantorGapStage` and `modelCantorval`, together with Corollary 12
   (`exists_strictMono_homeomorph_modelCantorval`).
3. Special $L$-Cantorval properties `(I)`--`(III)` (`covBy_interval_of_gap`,
   `exists_gap_covBy_interval`, `denselyOrdered_gaps`, `nonempty_orderIso_gaps_ratIcc`),
   nonexistence of gap predecessors (`not_covBy_gap`), the counterexample and sharp repair for
   Lemma `\label{l2}`, and Corollary 15 (`exists_strictMono_homeomorph_of_isSpecialLCantorval`).

## Source correspondence (`main.tex`, `arXiv:2312.13047v1`)

- Section 3, lines 305--307 (`cantorGapStage`, `modelCantorval`), 396--417 (`l1`, model Cantorval
  uniqueness), 433--467 (`(I)`--`(III)`, `l2`, special $L$-Cantorval uniqueness).

## Note on Lemma 14

In `arXiv:2312.13047v1` (Section 3, Lemma `\label{l2}`, line 453), conditions `(I)`--`(III)` allow
the greatest element of $A_i$ either to be greatest in $A_i \cup B_i$ or to have an immediate
successor in $B_i$ serving as greatest element of $A_i \cup B_i$
(`Papers.«arxiv-2312.13047».not_forall_orderIso_of_specialLCantorval_props`). Requiring
$(\exists x \in A_1, \mathrm{IsGreatest}\, \mathrm{univ}\, x) \leftrightarrow
(\exists y \in A_2, \mathrm{IsGreatest}\, \mathrm{univ}\, y)$ gives the sharp equivalence
(`Papers.«arxiv-2312.13047».exists_orderIso_of_specialLCantorval_props_iff`).
-/

@[expose] public section

open Filter Function Metric Set TopologicalSpace Topology

namespace Papers.arxiv_2312_13047

/-! ### Lemma 11 (`\label{l1}`): colored back-and-forth isomorphism (lines 396--404) -/

section Lemma11

/-- The dyadic rationals in $\mathbb{Q} \cap [0, 1]$, i.e., rationals of the form $k / 2^m$. -/
def ratIccDyadicPart : Set ↥(Icc (0 : ℚ) 1) :=
  {q : ↥(Icc (0 : ℚ) 1) | ∃ m : ℕ, ∃ k : ℤ, (q : ℚ) = (k : ℚ) / (2 : ℚ) ^ m}

/-- Definitional unfolding of `Papers.«arxiv-2312.13047».ratIccDyadicPart`. -/
lemma ratIccDyadicPart_def :
    ratIccDyadicPart =
      {q : ↥(Icc (0 : ℚ) 1) | ∃ m : ℕ, ∃ k : ℤ, (q : ℚ) = (k : ℚ) / (2 : ℚ) ^ m} := rfl

@[simp, grind =] lemma mem_ratIccDyadicPart_iff {q : ↥(Icc (0 : ℚ) 1)} :
    q ∈ ratIccDyadicPart ↔ ∃ m : ℕ, ∃ k : ℤ, (q : ℚ) = (k : ℚ) / (2 : ℚ) ^ m := Iff.rfl

/-- The non-dyadic rationals in $\mathbb{Q} \cap [0, 1]$. -/
def ratIccNonDyadicPart : Set ↥(Icc (0 : ℚ) 1) := ratIccDyadicPartᶜ

/-- Definitional unfolding of `Papers.«arxiv-2312.13047».ratIccNonDyadicPart`. -/
lemma ratIccNonDyadicPart_def : ratIccNonDyadicPart = ratIccDyadicPartᶜ := rfl

@[simp, grind =] lemma mem_ratIccNonDyadicPart_iff {q : ↥(Icc (0 : ℚ) 1)} :
    q ∈ ratIccNonDyadicPart ↔ q ∉ ratIccDyadicPart := Iff.rfl

lemma ratIcc_partition_union : ratIccDyadicPart ∪ ratIccNonDyadicPart = Set.univ :=
  union_compl_self _

lemma ratIcc_partition_disjoint : Disjoint ratIccDyadicPart ratIccNonDyadicPart :=
  disjoint_compl_right

lemma zero_mem_ratIccDyadicPart :
    (⟨0, left_mem_Icc.mpr zero_le_one⟩ : ↥(Icc (0 : ℚ) 1)) ∈ ratIccDyadicPart :=
  ⟨0, 0, by norm_num⟩

lemma one_mem_ratIccDyadicPart :
    (⟨1, right_mem_Icc.mpr zero_le_one⟩ : ↥(Icc (0 : ℚ) 1)) ∈ ratIccDyadicPart :=
  ⟨0, 1, by norm_num⟩

lemma ratIcc_partition_dense (p q : ↥(Icc (0 : ℚ) 1)) (hpq : p < q) :
    (∃ a ∈ ratIccDyadicPart, p < a ∧ a < q) ∧ (∃ b ∈ ratIccNonDyadicPart, p < b ∧ b < q) := by
  have hpq' : (p : ℚ) < (q : ℚ) := hpq
  have hex : ∀ c : ℚ, 0 < c → ∃ (m : ℕ) (k : ℤ),
      c < ((q : ℚ) - (p : ℚ)) * (2 : ℚ) ^ m ∧
      (p : ℚ) * (2 : ℚ) ^ m < (k : ℚ) ∧ (k : ℚ) ≤ (p : ℚ) * (2 : ℚ) ^ m + 1 := fun c hc ↦ by
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (show (0 : ℚ) < ((q : ℚ) - (p : ℚ)) / c from
      div_pos (sub_pos.mpr hpq') hc) (show (1 / 2 : ℚ) < 1 by norm_num)
    have hpow_pos : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
    rw [one_div, inv_pow] at hm
    have hmul := mul_lt_mul_of_pos_right hm hpow_pos
    rw [inv_mul_cancel₀ hpow_pos.ne'] at hmul
    have hmul' : 1 < (((q : ℚ) - (p : ℚ)) * (2 : ℚ) ^ m) / c := by
      simpa [div_mul_eq_mul_div] using hmul
    let k : ℤ := ⌊(p : ℚ) * (2 : ℚ) ^ m⌋ + 1
    have hk2 : (k : ℚ) ≤ (p : ℚ) * (2 : ℚ) ^ m + 1 := by
      have := Int.floor_le ((p : ℚ) * (2 : ℚ) ^ m); push_cast [k]; linarith
    exact ⟨m, k, by simpa [one_mul] using (lt_div_iff₀ hc).mp hmul',
      by simp [k, Int.lt_floor_add_one], hk2⟩
  refine ⟨?_, ?_⟩
  · obtain ⟨m, k, hm, hk1, hk2⟩ := hex 2 (by norm_num)
    have hpow_pos : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
    have hpa : (p : ℚ) < (k : ℚ) / (2 : ℚ) ^ m := (lt_div_iff₀ hpow_pos).mpr hk1
    have haq : (k : ℚ) / (2 : ℚ) ^ m < (q : ℚ) := (div_lt_iff₀ hpow_pos).mpr (by linarith)
    exact ⟨⟨(k : ℚ) / (2 : ℚ) ^ m, p.2.1.trans hpa.le, haq.le.trans q.2.2⟩, ⟨m, k, rfl⟩, hpa, haq⟩
  · obtain ⟨m, k, hm, hk1, hk2⟩ := hex 4 (by norm_num)
    have hden_pos : (0 : ℚ) < 3 * (2 : ℚ) ^ m := by positivity
    let bval : ℚ := (3 * (k : ℚ) + 1) / (3 * (2 : ℚ) ^ m)
    have hpb : (p : ℚ) < bval := (lt_div_iff₀ hden_pos).mpr (by linarith)
    have hbq : bval < (q : ℚ) := (div_lt_iff₀ hden_pos).mpr (by linarith)
    refine ⟨⟨bval, p.2.1.trans hpb.le, hbq.le.trans q.2.2⟩, ?_, hpb, hbq⟩
    rintro ⟨n, j, heq⟩
    have heq_z : (3 * k + 1) * (2 : ℤ) ^ n = 3 * j * (2 : ℤ) ^ m := by
      have hq : ((3 * k + 1 : ℤ) : ℚ) * (2 : ℚ) ^ n = ((3 * j : ℤ) : ℚ) * (2 : ℚ) ^ m := by
        change (3 * (k : ℚ) + 1) / (3 * (2 : ℚ) ^ m) = (j : ℚ) / (2 : ℚ) ^ n at heq
        rw [div_eq_div_iff hden_pos.ne' (by positivity)] at heq; push_cast; linarith
      exact_mod_cast hq
    have h3_dvd : (3 : ℤ) ∣ (3 * k + 1) * (2 : ℤ) ^ n := ⟨j * (2 : ℤ) ^ m, by linarith⟩
    rw [← Int.natAbs_dvd_natAbs] at h3_dvd
    have hdvd_num : (3 : ℤ) ∣ 3 * k + 1 := Int.natCast_dvd.mpr
      ((Nat.Coprime.pow_right n (by decide : Nat.Coprime 3 2)).dvd_of_dvd_mul_right
        (by simpa [Int.natAbs_mul, Int.natAbs_pow] using h3_dvd))
    have hdvd_one : (3 : ℤ) ∣ 1 := by
      have h := dvd_sub hdvd_num (show (3 : ℤ) ∣ 3 * k from ⟨k, rfl⟩); simp at h
    omega

private lemma cmp_eq_cmp_swap {α β : Type*} [LinearOrder α] [LinearOrder β]
    {a₁ a₂ : α} {b₁ b₂ : β} (h : cmp a₁ a₂ = cmp b₁ b₂) : cmp a₂ a₁ = cmp b₂ b₁ := by
  rcases lt_trichotomy a₁ a₂ with hlt | rfl | hgt <;>
    rcases lt_trichotomy b₁ b₂ with hlt' | rfl | hgt'
  · rw [← cmp_eq_gt_iff] at hlt hlt'; exact hlt.trans hlt'.symm
  · rw [← cmp_eq_lt_iff] at hlt; rw [h, cmp_self_eq_eq] at hlt; cases hlt
  · rw [← cmp_eq_lt_iff] at hlt; rw [← cmp_eq_gt_iff] at hgt'; rw [h, hgt'] at hlt; cases hlt
  · rw [← cmp_eq_lt_iff] at hlt'; rw [← h, cmp_self_eq_eq] at hlt'; cases hlt'
  · rw [cmp_self_eq_eq, cmp_self_eq_eq]
  · rw [← cmp_eq_gt_iff] at hgt'; rw [← h, cmp_self_eq_eq] at hgt'; cases hgt'
  · rw [← cmp_eq_gt_iff] at hgt; rw [← cmp_eq_lt_iff] at hlt'; rw [h, hlt'] at hgt; cases hgt
  · rw [← cmp_eq_gt_iff] at hgt; rw [h, cmp_self_eq_eq] at hgt; cases hgt
  · rw [← cmp_eq_lt_iff] at hgt hgt'; exact hgt.trans hgt'.symm

private def ColoredPartialIso {α β : Type*} [LinearOrder α] [LinearOrder β]
    (A₁ : Set α) (A₂ : Set β) : Type _ :=
  {f : Finset (α × β) //
    (∀ p ∈ f, ∀ q ∈ f, cmp p.1 q.1 = cmp p.2 q.2) ∧ ∀ p ∈ f, p.1 ∈ A₁ ↔ p.2 ∈ A₂}

private instance {α β : Type*} [LinearOrder α] [LinearOrder β] (A₁ : Set α) (A₂ : Set β) :
    Preorder (ColoredPartialIso A₁ A₂) := Subtype.preorder _

private lemma coloredPartialIso_choose {β : Type*} [LinearOrder β] {P : β → Prop}
    (lo hi : Finset β) (hlh : ∀ u ∈ lo, ∀ v ∈ hi, u < v)
    (hmin : ∀ v : β, ∃ b, P b ∧ b < v) (hmax : ∀ u : β, ∃ b, P b ∧ u < b)
    (hbtwn : ∀ u v : β, u < v → ∃ b, P b ∧ u < b ∧ b < v) (hne : ∃ b : β, P b) :
    ∃ b : β, P b ∧ (∀ u ∈ lo, u < b) ∧ (∀ v ∈ hi, b < v) := by
  by_cases hlo : lo.Nonempty <;> by_cases hhi : hi.Nonempty
  · obtain ⟨b, hbP, hbu, hbv⟩ :=
      hbtwn _ _ (hlh _ (Finset.max'_mem lo hlo) _ (Finset.min'_mem hi hhi))
    exact ⟨b, hbP, fun u hu ↦ lt_of_le_of_lt (Finset.le_max' lo u hu) hbu,
      fun v hv ↦ lt_of_lt_of_le hbv (Finset.min'_le hi v hv)⟩
  · obtain ⟨b, hbP, hbu⟩ := hmax (lo.max' hlo)
    exact ⟨b, hbP, fun u hu ↦ lt_of_le_of_lt (Finset.le_max' lo u hu) hbu,
      fun v hv ↦ False.elim (hhi ⟨v, hv⟩)⟩
  · obtain ⟨b, hbP, hbv⟩ := hmin (hi.min' hhi)
    exact ⟨b, hbP, fun u hu ↦ False.elim (hlo ⟨u, hu⟩),
      fun v hv ↦ lt_of_lt_of_le hbv (Finset.min'_le hi v hv)⟩
  · obtain ⟨b, hbP⟩ := hne
    exact ⟨b, hbP, fun u hu ↦ False.elim (hlo ⟨u, hu⟩), fun v hv ↦ False.elim (hhi ⟨v, hv⟩)⟩

private lemma coloredPartialIso_exists_across {α β : Type*} [LinearOrder α] [LinearOrder β]
    {A₁ : Set α} {A₂ : Set β}
    (hminA : ∀ v : β, ∃ a ∈ A₂, a < v) (hminB : ∀ v : β, ∃ b ∉ A₂, b < v)
    (hmaxA : ∀ u : β, ∃ a ∈ A₂, u < a) (hmaxB : ∀ u : β, ∃ b ∉ A₂, u < b)
    (hbtwnA : ∀ u v : β, u < v → ∃ a ∈ A₂, u < a ∧ a < v)
    (hbtwnB : ∀ u v : β, u < v → ∃ b ∉ A₂, u < b ∧ b < v)
    (hneA : ∃ a : β, a ∈ A₂) (hneB : ∃ b : β, b ∉ A₂)
    (f : ColoredPartialIso A₁ A₂) (a : α) :
    ∃ b : β, (a ∈ A₁ ↔ b ∈ A₂) ∧ ∀ p ∈ f.1, cmp p.1 a = cmp p.2 b := by
  classical
  by_cases hex : ∃ b : β, (a, b) ∈ f.1
  · obtain ⟨b, hb⟩ := hex; exact ⟨b, f.2.2 (a, b) hb, fun p hp ↦ f.2.1 p hp (a, b) hb⟩
  · let lo := {p ∈ f.1 | p.1 < a}.image Prod.snd
    let hi := {p ∈ f.1 | a < p.1}.image Prod.snd
    have hlh : ∀ u ∈ lo, ∀ v ∈ hi, u < v := fun u hu v hv ↦ by
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hv
      rw [Finset.mem_filter] at hp hq
      exact (lt_iff_lt_of_cmp_eq_cmp (f.2.1 p hp.1 q hq.1)).mp (hp.2.trans hq.2)
    have hex_b : ∃ b : β, (a ∈ A₁ ↔ b ∈ A₂) ∧ (∀ u ∈ lo, u < b) ∧ (∀ v ∈ hi, b < v) := by
      by_cases haA : a ∈ A₁
      · obtain ⟨b, hbA, hlo_b, hhi_b⟩ := coloredPartialIso_choose lo hi hlh hminA hmaxA hbtwnA hneA
        exact ⟨b, iff_of_true haA hbA, hlo_b, hhi_b⟩
      · obtain ⟨b, hbB, hlo_b, hhi_b⟩ := coloredPartialIso_choose lo hi hlh hminB hmaxB hbtwnB hneB
        exact ⟨b, iff_of_false haA hbB, hlo_b, hhi_b⟩
    obtain ⟨b, hcolor, hlo_b, hhi_b⟩ := hex_b
    refine ⟨b, hcolor, fun ⟨p1, p2⟩ hp ↦ ?_⟩
    rcases lt_or_gt_of_ne (fun h : p1 = a ↦ hex ⟨p2, h ▸ hp⟩) with hlt | hgt
    · have hp2 : p1 < a ∧ p2 < b :=
        ⟨hlt, hlo_b p2 (Finset.mem_image.mpr ⟨(p1, p2), Finset.mem_filter.mpr ⟨hp, hlt⟩, rfl⟩)⟩
      rw [← cmp_eq_lt_iff, ← cmp_eq_lt_iff] at hp2; exact hp2.1.trans hp2.2.symm
    · have hp2 : a < p1 ∧ b < p2 :=
        ⟨hgt, hhi_b p2 (Finset.mem_image.mpr ⟨(p1, p2), Finset.mem_filter.mpr ⟨hp, hgt⟩, rfl⟩)⟩
      rw [← cmp_eq_gt_iff, ← cmp_eq_gt_iff] at hp2; exact hp2.1.trans hp2.2.symm

private noncomputable def coloredPartialIsoComm {α β : Type*} [LinearOrder α] [LinearOrder β]
    {A₁ : Set α} {A₂ : Set β} (f : ColoredPartialIso A₁ A₂) : ColoredPartialIso A₂ A₁ :=
  ⟨@Finset.image _ _ (Classical.decEq _) (Equiv.prodComm α β) f.1,
    fun p hp q hq ↦ by
      rw [@Finset.mem_image] at hp hq; obtain ⟨p', hp', rfl⟩ := hp; obtain ⟨q', hq', rfl⟩ := hq
      exact (f.2.1 p' hp' q' hq').symm,
    fun p hp ↦ by
      rw [@Finset.mem_image] at hp; obtain ⟨p', hp', rfl⟩ := hp
      exact (f.2.2 p' hp').symm⟩

private lemma mem_coloredPartialIsoComm_iff {α β : Type*} [LinearOrder α] [LinearOrder β]
    {A₁ : Set α} {A₂ : Set β} (f : ColoredPartialIso A₁ A₂) (p : β × α) :
    p ∈ (coloredPartialIsoComm f).1 ↔ (p.2, p.1) ∈ f.1 := by
  change p ∈ @Finset.image _ _ (Classical.decEq _) (Equiv.prodComm α β) f.1 ↔ _
  rw [@Finset.mem_image]; exact ⟨fun ⟨q, hq, hqp⟩ ↦ hqp ▸ hq, fun h ↦ ⟨(p.2, p.1), h, rfl⟩⟩

private noncomputable def coloredPartialIso_cofinal_left {α β : Type*}
    [LinearOrder α] [LinearOrder β] {A₁ : Set α} {A₂ : Set β}
    (hminA : ∀ v : β, ∃ a ∈ A₂, a < v) (hminB : ∀ v : β, ∃ b ∉ A₂, b < v)
    (hmaxA : ∀ u : β, ∃ a ∈ A₂, u < a) (hmaxB : ∀ u : β, ∃ b ∉ A₂, u < b)
    (hbtwnA : ∀ u v : β, u < v → ∃ a ∈ A₂, u < a ∧ a < v)
    (hbtwnB : ∀ u v : β, u < v → ∃ b ∉ A₂, u < b ∧ b < v)
    (hneA : ∃ a : β, a ∈ A₂) (hneB : ∃ b : β, b ∉ A₂) (a : α) :
    Order.Cofinal (ColoredPartialIso A₁ A₂) where
  carrier := {f | ∃ b : β, (a, b) ∈ f.1}
  isCofinal f := by
    classical
    obtain ⟨b, hbcol, hbcmp⟩ :=
      coloredPartialIso_exists_across hminA hminB hmaxA hmaxB hbtwnA hbtwnB hneA hneB f a
    refine ⟨⟨insert (a, b) f.1, fun p hp q hq ↦ ?_, fun p hp ↦ ?_⟩,
      ⟨b, Finset.mem_insert_self _ _⟩, Finset.subset_insert _ _⟩
    · rw [Finset.mem_insert] at hp hq; rcases hp with rfl | hpf <;> rcases hq with rfl | hqf
      · simp [cmp_self_eq_eq]
      · exact cmp_eq_cmp_swap (hbcmp q hqf)
      · exact hbcmp p hpf
      · exact f.2.1 p hpf q hqf
    · rw [Finset.mem_insert] at hp; exact hp.elim (fun h ↦ h ▸ hbcol) fun h ↦ f.2.2 p h

private lemma iooColorDense {L : Type*} [LinearOrder L] {A B : Set L}
    (hAB : A ∪ B = Set.univ) (hdisj : Disjoint A B) {lmin lmax : L} (hlt : lmin < lmax)
    (hdense : ∀ x y : L, x < y → (∃ a ∈ A, x < a ∧ a < y) ∧ (∃ b ∈ B, x < b ∧ b < y)) :
    let α := ↥(Ioo lmin lmax); let A' : Set α := {x | x.1 ∈ A}
    (∀ v : α, ∃ a ∈ A', a < v) ∧ (∀ v : α, ∃ b ∉ A', b < v) ∧
      (∀ u : α, ∃ a ∈ A', u < a) ∧ (∀ u : α, ∃ b ∉ A', u < b) ∧
      (∀ u v : α, u < v → ∃ a ∈ A', u < a ∧ a < v) ∧
      (∀ u v : α, u < v → ∃ b ∉ A', u < b ∧ b < v) ∧
      (∃ a : α, a ∈ A') ∧ (∃ b : α, b ∉ A') := by
  intro α A'
  have hB : ∀ x : L, x ∈ B ↔ x ∉ A := fun x ↦
    ⟨fun h hx ↦ hdisj.notMem_of_mem_left hx h, fun h ↦ (eq_univ_iff_forall.mp hAB x).resolve_left h⟩
  exact ⟨fun v ↦ let ⟨a, ha, h1, h2⟩ := (hdense lmin v.1 v.2.1).1
      ⟨⟨a, h1, h2.trans v.2.2⟩, ha, h2⟩,
    fun v ↦ let ⟨b, hb, h1, h2⟩ := (hdense lmin v.1 v.2.1).2
      ⟨⟨b, h1, h2.trans v.2.2⟩, (hB b).mp hb, h2⟩,
    fun u ↦ let ⟨a, ha, h1, h2⟩ := (hdense u.1 lmax u.2.2).1
      ⟨⟨a, u.2.1.trans h1, h2⟩, ha, h1⟩,
    fun u ↦ let ⟨b, hb, h1, h2⟩ := (hdense u.1 lmax u.2.2).2
      ⟨⟨b, u.2.1.trans h1, h2⟩, (hB b).mp hb, h1⟩,
    fun u v huv ↦ let ⟨a, ha, h1, h2⟩ := (hdense u.1 v.1 huv).1
      ⟨⟨a, u.2.1.trans h1, h2.trans v.2.2⟩, ha, h1, h2⟩,
    fun u v huv ↦ let ⟨b, hb, h1, h2⟩ := (hdense u.1 v.1 huv).2
      ⟨⟨b, u.2.1.trans h1, h2.trans v.2.2⟩, (hB b).mp hb, h1, h2⟩,
    let ⟨a, ha, h1, h2⟩ := (hdense lmin lmax hlt).1; ⟨⟨a, h1, h2⟩, ha⟩,
    let ⟨b, hb, h1, h2⟩ := (hdense lmin lmax hlt).2; ⟨⟨b, h1, h2⟩, (hB b).mp hb⟩⟩

private noncomputable def extendBoundedIooOrderIso {α β : Type*} [LinearOrder α] [LinearOrder β]
    {a₀ a₁ : α} (ha₀ : IsLeast Set.univ a₀) (ha₁ : IsGreatest Set.univ a₁) (ha01 : a₀ < a₁)
    {b₀ b₁ : β} (hb₀ : IsLeast Set.univ b₀) (hb₁ : IsGreatest Set.univ b₁) (hb01 : b₀ < b₁)
    (e : ↥(Ioo a₀ a₁) ≃o ↥(Ioo b₀ b₁)) : α ≃o β :=
  let f : α → β := fun x ↦ if hx0 : x = a₀ then b₀ else if hx1 : x = a₁ then b₁ else
    (e ⟨x, lt_of_le_of_ne (ha₀.2 (mem_univ x)) (Ne.symm hx0),
      lt_of_le_of_ne (ha₁.2 (mem_univ x)) hx1⟩).1
  have hf0 : f a₀ = b₀ := by simp [f]
  have hf1 : f a₁ = b₁ := by simp [f, ha01.ne']
  have hfIoo : ∀ {x : α} (hx : x ∈ Ioo a₀ a₁), f x = (e ⟨x, hx⟩).1 := fun hx ↦ by
    simp [f, hx.1.ne', hx.2.ne]
  StrictMono.orderIsoOfSurjective f
    (fun x₁ x₂ hlt ↦ by
      rcases eq_or_lt_of_le (ha₀.2 (mem_univ x₁)) with h10 | h10 <;>
          rcases eq_or_lt_of_le (ha₁.2 (mem_univ x₂)) with h21 | h21
      · simpa [← h10, h21, hf0, hf1] using hb01
      · have hx₂ : x₂ ∈ Ioo a₀ a₁ := ⟨h10.symm ▸ hlt, h21⟩
        rw [← h10, hf0, hfIoo hx₂]; exact (e ⟨x₂, hx₂⟩).2.1
      · have hx₁ : x₁ ∈ Ioo a₀ a₁ := ⟨h10, h21 ▸ hlt⟩
        rw [h21, hf1, hfIoo hx₁]; exact (e ⟨x₁, hx₁⟩).2.2
      · have hx₁ : x₁ ∈ Ioo a₀ a₁ := ⟨h10, hlt.trans h21⟩
        have hx₂ : x₂ ∈ Ioo a₀ a₁ := ⟨h10.trans hlt, h21⟩
        rw [hfIoo hx₁, hfIoo hx₂]; exact e.strictMono hlt)
    (fun y ↦ by
      rcases eq_or_lt_of_le (hb₀.2 (mem_univ y)) with h0 | h0
      · exact ⟨a₀, h0 ▸ hf0⟩
      · rcases eq_or_lt_of_le (hb₁.2 (mem_univ y)) with h1 | h1
        · exact ⟨a₁, h1 ▸ hf1⟩
        · have hy : y ∈ Ioo b₀ b₁ := ⟨h0, h1⟩
          exact ⟨(e.symm ⟨y, hy⟩).1,
            (hfIoo (e.symm ⟨y, hy⟩).2).trans (congrArg Subtype.val (e.apply_symm_apply ⟨y, hy⟩))⟩)

/-- Colored back-and-forth isomorphism for two countable bounded linear orders equipped with
order-dense complementary partitions containing both endpoints in the first part. -/
theorem exists_orderIso_of_dense_bipartition
    {L₁ L₂ : Type*} [LinearOrder L₁] [Countable L₁] [Nontrivial L₁]
    [LinearOrder L₂] [Countable L₂] [Nontrivial L₂]
    {A₁ B₁ : Set L₁} (hAB₁ : A₁ ∪ B₁ = Set.univ) (hdisj₁ : Disjoint A₁ B₁)
    {min₁ max₁ : L₁} (hmin₁ : IsLeast Set.univ min₁) (hmax₁ : IsGreatest Set.univ max₁)
    (hmin₁A : min₁ ∈ A₁) (hmax₁A : max₁ ∈ A₁)
    (hdense₁ : ∀ x y : L₁, x < y → (∃ a ∈ A₁, x < a ∧ a < y) ∧ (∃ b ∈ B₁, x < b ∧ b < y))
    {A₂ B₂ : Set L₂} (hAB₂ : A₂ ∪ B₂ = Set.univ) (hdisj₂ : Disjoint A₂ B₂)
    {min₂ max₂ : L₂} (hmin₂ : IsLeast Set.univ min₂) (hmax₂ : IsGreatest Set.univ max₂)
    (hmin₂A : min₂ ∈ A₂) (hmax₂A : max₂ ∈ A₂)
    (hdense₂ : ∀ x y : L₂, x < y → (∃ a ∈ A₂, x < a ∧ a < y) ∧ (∃ b ∈ B₂, x < b ∧ b < y)) :
    ∃ F : L₁ ≃o L₂, F '' A₁ = A₂ := by
  have h1_lt : min₁ < max₁ := let ⟨x, y, h⟩ := exists_pair_lt L₁
    (hmin₁.2 (mem_univ x)).trans_lt (h.trans_le (hmax₁.2 (mem_univ y)))
  have h2_lt : min₂ < max₂ := let ⟨x, y, h⟩ := exists_pair_lt L₂
    (hmin₂.2 (mem_univ x)).trans_lt (h.trans_le (hmax₂.2 (mem_univ y)))
  let α := ↥(Ioo min₁ max₁); let β := ↥(Ioo min₂ max₂)
  let A₁' : Set α := {x | x.1 ∈ A₁}; let A₂' : Set β := {y | y.1 ∈ A₂}
  obtain ⟨hm1A, hm1B, hx1A, hx1B, hb1A, hb1B, he1A, he1B⟩ :=
    iooColorDense hAB₁ hdisj₁ h1_lt hdense₁
  obtain ⟨hm2A, hm2B, hx2A, hx2B, hb2A, hb2B, he2A, he2B⟩ :=
    iooColorDense hAB₂ hdisj₂ h2_lt hdense₂
  let defLeft : α → Order.Cofinal (ColoredPartialIso A₁' A₂') :=
    coloredPartialIso_cofinal_left hm2A hm2B hx2A hx2B hb2A hb2B he2A he2B
  let defRight : β → Order.Cofinal (ColoredPartialIso A₁' A₂') := fun b ↦
    { carrier := {f | ∃ a : α, (a, b) ∈ f.1}
      isCofinal := fun f ↦ by
        obtain ⟨f', ⟨a, ha⟩, hsub⟩ :=
          (coloredPartialIso_cofinal_left hm1A hm1B hx1A hx1B hb1A hb1B he1A he1B b).isCofinal
            (coloredPartialIsoComm f)
        refine ⟨coloredPartialIsoComm f', ⟨a, (mem_coloredPartialIsoComm_iff f' (a, b)).mpr ha⟩,
          fun p hp ↦ (mem_coloredPartialIsoComm_iff f' p).mpr
            (hsub ((mem_coloredPartialIsoComm_iff f (p.2, p.1)).mpr hp))⟩ }
  cases nonempty_encodable α; cases nonempty_encodable β
  let f₀ : ColoredPartialIso A₁' A₂' := ⟨∅, fun _ h ↦ False.elim (Finset.notMem_empty _ h),
    fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩
  let toCof := Sum.elim defLeft defRight
  let ourIdeal := Order.idealOfCofinals f₀ toCof
  let Fsrc (a : α) : {b : β // ∃ f ∈ ourIdeal, (a, b) ∈ f.1} :=
    have hex : ∃ f, (∃ b : β, (a, b) ∈ f.1) ∧ f ∈ ourIdeal :=
      Order.cofinal_meets_idealOfCofinals f₀ toCof (Sum.inl a)
    ⟨hex.choose_spec.1.choose, hex.choose, hex.choose_spec.2, hex.choose_spec.1.choose_spec⟩
  let Gsrc (b : β) : {a : α // ∃ f ∈ ourIdeal, (a, b) ∈ f.1} :=
    have hex : ∃ f, (∃ a : α, (a, b) ∈ f.1) ∧ f ∈ ourIdeal :=
      Order.cofinal_meets_idealOfCofinals f₀ toCof (Sum.inr b)
    ⟨hex.choose_spec.1.choose, hex.choose, hex.choose_spec.2, hex.choose_spec.1.choose_spec⟩
  let e : α ≃o β := OrderIso.ofCmpEqCmp (fun a ↦ (Fsrc a).1) (fun b ↦ (Gsrc b).1) fun a b ↦ by
    obtain ⟨f, hf, ha⟩ := (Fsrc a).2; obtain ⟨g, hg, hb⟩ := (Gsrc b).2
    obtain ⟨m, _, hfm, hgm⟩ := ourIdeal.directed f hf g hg
    exact m.2.1 (a, (Fsrc a).1) (hfm ha) ((Gsrc b).1, b) (hgm hb)
  have he_col : ∀ a : α, e a ∈ A₂' ↔ a ∈ A₁' := fun a ↦
    let ⟨f, _, ha⟩ := (Fsrc a).2; (f.2.2 (a, (Fsrc a).1) ha).symm
  let F := extendBoundedIooOrderIso hmin₁ hmax₁ h1_lt hmin₂ hmax₂ h2_lt e
  have hF0 : F min₁ = min₂ := by change (if _ : min₁ = min₁ then min₂ else _) = min₂; simp
  have hF1 : F max₁ = max₂ := by
    change (if _ : max₁ = min₁ then min₂ else if _ : max₁ = max₁ then max₂ else _) = max₂
    simp [h1_lt.ne']
  have hFIoo : ∀ {x : L₁} (hx : x ∈ Ioo min₁ max₁), F x = (e ⟨x, hx⟩).1 := fun hx ↦ by
    change (if _ : _ = min₁ then min₂ else if _ : _ = max₁ then max₂ else _) = _
    simp [hx.1.ne', hx.2.ne]
  have hF_iff : ∀ x : L₁, F x ∈ A₂ ↔ x ∈ A₁ := fun x ↦ by
    rcases eq_or_lt_of_le (hmin₁.2 (mem_univ x)) with rfl | h0
    · rw [hF0]; exact iff_of_true hmin₂A hmin₁A
    · rcases eq_or_lt_of_le (hmax₁.2 (mem_univ x)) with rfl | h1
      · rw [hF1]; exact iff_of_true hmax₂A hmax₁A
      · rw [hFIoo ⟨h0, h1⟩]; exact he_col ⟨x, h0, h1⟩
  exact ⟨F, by ext y; exact ⟨by rintro ⟨x, hx, rfl⟩; exact (hF_iff x).mpr hx,
    fun hy ↦ ⟨F.symm y, (hF_iff (F.symm y)).mp (by rw [F.apply_symm_apply]; exact hy),
      F.apply_symm_apply y⟩⟩⟩

/-- Every countable nontrivial bounded linear order $L$ partitioned into two disjoint order-dense
subsets $A, B$ with $\min L, \max L \in A$ admits an order isomorphism
$F : L \simeq_o (\mathbb{Q} \cap [0, 1])$ mapping $A$ onto `ratIccDyadicPart`. -/
theorem exists_orderIso_ratIcc_preserving_partition {L : Type*} [LinearOrder L] [Countable L]
    [Nontrivial L] {A B : Set L} (hAB : A ∪ B = Set.univ) (hdisj : Disjoint A B)
    {lmin lmax : L} (hlmin : IsLeast Set.univ lmin) (hlmax : IsGreatest Set.univ lmax)
    (hlminA : lmin ∈ A) (hlmaxA : lmax ∈ A)
    (hdense : ∀ x y : L, x < y → (∃ a ∈ A, x < a ∧ a < y) ∧ (∃ b ∈ B, x < b ∧ b < y)) :
    ∃ F : L ≃o ↥(Icc (0 : ℚ) 1), F '' A = ratIccDyadicPart := by
  have _ : Nontrivial ↥(Icc (0 : ℚ) 1) :=
    ⟨⟨⟨0, left_mem_Icc.mpr zero_le_one⟩, ⟨1, right_mem_Icc.mpr zero_le_one⟩, by simp⟩⟩
  exact exists_orderIso_of_dense_bipartition hAB hdisj hlmin hlmax hlminA hlmaxA hdense
    ratIcc_partition_union ratIcc_partition_disjoint
    ⟨mem_univ _, fun q _ ↦ Subtype.mk_le_mk.mpr q.2.1⟩
    ⟨mem_univ _, fun q _ ↦ Subtype.mk_le_mk.mpr q.2.2⟩
    zero_mem_ratIccDyadicPart one_mem_ratIccDyadicPart ratIcc_partition_dense

end Lemma11

/-! ### Model Cantorval and Corollary 12 (lines 305--307, 408--417) -/

section ModelCantorvalUniqueness

/-- Stage-$n+1$ ternary gaps equal `preCantorSet n \ preCantorSet (n + 1)`. -/
lemma cantorGapStage_eq_sdiff (n : ℕ) :
    cantorGapStage (n + 1) = preCantorSet n \ preCantorSet (n + 1) := by
  induction n with
  | zero =>
    ext x
    rw [cantorGapStage_one, preCantorSet_zero, preCantorSet_succ, preCantorSet_zero]
    simp only [Set.mem_Ioo, Set.mem_sdiff, Set.mem_Icc, Set.mem_union, Set.mem_image, not_or]
    constructor
    · rintro ⟨hx1, hx2⟩
      refine ⟨⟨by linarith, by linarith⟩, fun ⟨y, hy, hfy⟩ ↦ ?_, fun ⟨y, hy, hfy⟩ ↦ ?_⟩
      · linarith [hy.2]
      · linarith [hy.1]
    · rintro ⟨⟨hx0, hx1⟩, hL, hR⟩
      refine ⟨lt_of_not_ge fun hle ↦ hL ⟨3 * x, ⟨by linarith, by linarith⟩, by ring⟩,
        lt_of_not_ge fun hle ↦ hR ⟨3 * x - 2, ⟨by linarith, by linarith⟩, by ring⟩⟩
  | succ n ih =>
    rw [cantorGapStage_add_two, ih]
    ext x
    simp only [Set.mem_union, Set.mem_image, Set.mem_sdiff]
    constructor
    · rintro (⟨y, ⟨hy1, hy2⟩, rfl⟩ | ⟨y, ⟨hy1, hy2⟩, rfl⟩)
      · refine ⟨by rw [preCantorSet_succ]; exact Or.inl ⟨y, hy1, rfl⟩, ?_⟩
        rw [preCantorSet_succ]; simp only [Set.mem_union, Set.mem_image, not_or]
        refine ⟨fun ⟨z, hz, hfz⟩ ↦ hy2 ((show y = z by linarith) ▸ hz), fun ⟨z, hz, hfz⟩ ↦ ?_⟩
        linarith [(preCantorSet_subset_unitInterval hy1).2, (preCantorSet_subset_unitInterval hz).1]
      · refine ⟨by rw [preCantorSet_succ]; exact Or.inr ⟨y, hy1, rfl⟩, ?_⟩
        rw [preCantorSet_succ]; simp only [Set.mem_union, Set.mem_image, not_or]
        refine ⟨fun ⟨z, hz, hfz⟩ ↦ ?_, fun ⟨z, hz, hfz⟩ ↦ hy2 ((show y = z by linarith) ▸ hz)⟩
        linarith [(preCantorSet_subset_unitInterval hy1).1, (preCantorSet_subset_unitInterval hz).2]
    · rintro ⟨hx1, hx2⟩
      rw [preCantorSet_succ] at hx1 hx2
      simp only [Set.mem_union, Set.mem_image, not_or] at hx1 hx2
      rcases hx1 with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
      · exact Or.inl ⟨y, ⟨hy, fun h ↦ hx2.1 ⟨y, h, rfl⟩⟩, rfl⟩
      · exact Or.inr ⟨y, ⟨hy, fun h ↦ hx2.2 ⟨y, h, rfl⟩⟩, rfl⟩

/-- Distinct stages `cantorGapStage m` and `cantorGapStage n` are disjoint. -/
lemma cantorGapStage_pairwiseDisjoint :
    Pairwise fun m n ↦ Disjoint (cantorGapStage m) (cantorGapStage n) := by
  intro m n hne
  rcases m with _ | m
  · simp [cantorGapStage_zero]
  · rcases n with _ | n
    · simp [cantorGapStage_zero]
    · rw [cantorGapStage_eq_sdiff, cantorGapStage_eq_sdiff]
      rcases lt_or_gt_of_ne (Nat.succ_ne_succ_iff.mp hne) with hlt | hlt
      · exact disjoint_left.mpr fun _ hx₁ hx₂ ↦
          hx₁.2 (preCantorSet_antitone (Nat.succ_le_of_lt hlt) hx₂.1)
      · exact disjoint_left.mpr fun _ hx₁ hx₂ ↦
          hx₂.2 (preCantorSet_antitone (Nat.succ_le_of_lt hlt) hx₁.1)

/-- Each `cantorGapStage n` is open in $\mathbb{R}$. -/
lemma isOpen_cantorGapStage : ∀ n : ℕ, IsOpen (cantorGapStage n)
  | 0 => cantorGapStage_zero ▸ isOpen_empty
  | 1 => cantorGapStage_one ▸ isOpen_Ioo
  | n + 2 => by
    rw [cantorGapStage_add_two]
    let f := Homeomorph.mulLeft₀ (1 / 3 : ℝ) (by norm_num)
    let g := (Homeomorph.addLeft (2 : ℝ)).trans f
    have hf : (fun x : ℝ ↦ x / 3) '' cantorGapStage (n + 1) = f '' cantorGapStage (n + 1) := by
      ext y; simp [f, div_eq_inv_mul]
    have hg : (fun x : ℝ ↦ (2 + x) / 3) '' cantorGapStage (n + 1) =
        g '' cantorGapStage (n + 1) := by ext y; simp [g, f, div_eq_inv_mul]
    rw [hf, hg]
    exact (f.isOpenMap _ (isOpen_cantorGapStage (n + 1))).union
      (g.isOpenMap _ (isOpen_cantorGapStage (n + 1)))

/-- The ternary Cantor set is contained in `modelCantorval`. -/
lemma cantorSet_subset_modelCantorval : cantorSet ⊆ modelCantorval := fun x hx ↦
  mem_modelCantorval_iff.mpr ⟨cantorSet_subset_unitInterval hx, fun k ↦ by
    cases hk : 2 * k with
    | zero => simp [cantorGapStage_zero]
    | succ m => rw [cantorGapStage_eq_sdiff]; exact fun h ↦ h.2 (mem_iInter.mp hx _)⟩

/-- Every $x \in \mathrm{preCantorSet}\, n$ lies in an interval block $[a, b] \subseteq
\mathrm{preCantorSet}\, n$ of width $3^{-n}$ whose open middle third lies in
`cantorGapStage (n + 1)`. -/
lemma preCantorSet_exists_block_width :
    ∀ (n : ℕ) {x : ℝ}, x ∈ preCantorSet n →
      ∃ a b : ℝ, x ∈ Icc a b ∧ b - a = (1 / 3 : ℝ) ^ n ∧ Icc a b ⊆ preCantorSet n ∧
        Ioo (a + (b - a) / 3) (a + 2 * (b - a) / 3) ⊆ cantorGapStage (n + 1)
  | 0, x, hx => ⟨0, 1, preCantorSet_zero ▸ hx, by norm_num, preCantorSet_zero ▸ Subset.rfl,
      fun y hy ↦ by rw [cantorGapStage_one]; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩
  | n + 1, x, hx => by
    rw [preCantorSet_succ] at hx
    rcases hx with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
    · obtain ⟨a, b, hyab, hlen, hsub, hgap⟩ := preCantorSet_exists_block_width n hy
      refine ⟨a / 3, b / 3, ⟨by linarith [hyab.1], by linarith [hyab.2]⟩,
        by rw [pow_succ]; linarith, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
      · rw [preCantorSet_succ]
        exact Or.inl ⟨3 * z, hsub ⟨by linarith [hz.1], by linarith [hz.2]⟩, by ring⟩
      · rw [cantorGapStage_add_two]
        exact Or.inl ⟨3 * z, hgap ⟨by linarith [hz.1], by linarith [hz.2]⟩, by ring⟩
    · obtain ⟨a, b, hyab, hlen, hsub, hgap⟩ := preCantorSet_exists_block_width n hy
      refine ⟨(2 + a) / 3, (2 + b) / 3, ⟨by linarith [hyab.1], by linarith [hyab.2]⟩,
        by rw [pow_succ]; linarith, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
      · rw [preCantorSet_succ]
        exact Or.inr ⟨3 * z - 2, hsub ⟨by linarith [hz.1], by linarith [hz.2]⟩, by ring⟩
      · rw [cantorGapStage_add_two]
        exact Or.inr ⟨3 * z - 2, hgap ⟨by linarith [hz.1], by linarith [hz.2]⟩, by ring⟩

/-- The model Cantorval is compact in $\mathbb{R}$. -/
theorem modelCantorval_isCompact : IsCompact modelCantorval :=
  isCompact_Icc.of_isClosed_subset
    (isClosed_Icc.sdiff (isOpen_iUnion fun k ↦ isOpen_cantorGapStage (2 * k)))
    fun _ hx ↦ (mem_modelCantorval_iff.mp hx).1

/-- Any point in `modelCantorval \ cantorSet` belongs to some odd stage
`cantorGapStage (2 * k + 1)`. -/
lemma modelCantorval_mem_sdiff_cantorSet {x : ℝ} (hx : x ∈ modelCantorval)
    (hxC : x ∉ cantorSet) : ∃ k : ℕ, x ∈ cantorGapStage (2 * k + 1) := by
  have hex : ∃ n : ℕ, x ∉ preCantorSet n := by simpa [cantorSet] using hxC
  classical
  have h0 : x ∈ preCantorSet 0 := by
    rw [preCantorSet_zero]; exact (mem_modelCantorval_iff.mp hx).1
  have hne0 : Nat.find hex ≠ 0 := fun h ↦ by
    have hsp := Nat.find_spec hex
    rw [h] at hsp
    exact hsp h0
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hne0
  have hmem : x ∈ cantorGapStage (m + 1) := by
    rw [cantorGapStage_eq_sdiff]
    have hmin : m < Nat.find hex := hm ▸ Nat.lt_succ_self m
    refine ⟨not_not.mp (Nat.find_min hex hmin), ?_⟩
    have hsp := Nat.find_spec hex
    rwa [hm] at hsp
  rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨k, by rwa [two_mul]⟩
  · exact absurd hmem (by simpa [show 2 * (k + 1) = 2 * k + 1 + 1 by ring] using
      (mem_modelCantorval_iff.mp hx).2 (k + 1))

/-- Every odd stage `cantorGapStage (2 * k + 1)` is contained in `modelCantorval`. -/
lemma odd_cantorGapStage_subset_modelCantorval (k : ℕ) :
    cantorGapStage (2 * k + 1) ⊆ modelCantorval := fun _ hx ↦ mem_modelCantorval_iff.mpr
  ⟨cantorGapStage_eq_sdiff (2 * k) ▸ hx |> fun h ↦ preCantorSet_subset_unitInterval h.1,
    fun _ hxm ↦ (cantorGapStage_pairwiseDisjoint (by omega)).notMem_of_mem_left hx hxm⟩

/-- The model Cantorval is regular closed in $\mathbb{R}$. -/
theorem modelCantorval_isRegularClosed : IsRegularClosed modelCantorval := by
  rw [isRegularClosed_iff_subset_closure_interior modelCantorval_isCompact.isClosed]
  intro x hx
  by_cases hxC : x ∈ cantorSet
  · rw [Metric.mem_closure_iff]; intro ε hε
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (show (1 / 3 : ℝ) < 1 by norm_num)
    obtain ⟨a, b, hxab, hlen, _, hgap⟩ :=
      preCantorSet_exists_block_width (2 * k) (mem_iInter.mp hxC (2 * k))
    have hpow_le : (1 / 3 : ℝ) ^ (2 * k) ≤ (1 / 3 : ℝ) ^ k :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have hpos : 0 < b - a := hlen.symm ▸ by positivity
    have hlt : b - a < ε := hlen.symm ▸ hpow_le.trans_lt hk
    refine ⟨a + (b - a) / 2, interior_maximal (odd_cantorGapStage_subset_modelCantorval k)
      (isOpen_cantorGapStage (2 * k + 1)) (hgap ⟨by linarith, by linarith⟩), ?_⟩
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [hxab.1, hxab.2, hpos, hlt], by linarith [hxab.1, hxab.2, hpos, hlt]⟩
  · obtain ⟨k, hk⟩ := modelCantorval_mem_sdiff_cantorSet hx hxC
    exact subset_closure (interior_maximal (odd_cantorGapStage_subset_modelCantorval k)
      (isOpen_cantorGapStage (2 * k + 1)) hk)

/-- No interval of `modelCantorval` has a free endpoint in `modelCantorval`. -/
theorem modelCantorval_no_free_endpoint :
    ∀ I ∈ intervalsOf modelCantorval, ∀ e : ℝ, ¬ IsRealFreeEndpoint modelCantorval I e := by
  intro I hI e he
  obtain ⟨hab, hIcc⟩ := IsIntervalOf.eq_Icc modelCantorval_isCompact hI
  have hI_sub : I ⊆ modelCantorval := (mem_intervalsOf_iff.mp hI).subset
  have hdisj_Ioo : Ioo (sInf I) (sSup I) ∩ cantorSet = ∅ := eq_empty_iff_forall_notMem.mpr
    fun y ⟨hy_oo, hyC⟩ ↦ by
      obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one
        (lt_min (sub_pos.mpr hy_oo.1) (sub_pos.mpr hy_oo.2)) (show (1 / 3 : ℝ) < 1 by norm_num)
      obtain ⟨a, b, hyab, hlen, _, hgap⟩ :=
        preCantorSet_exists_block_width (2 * k + 1) (mem_iInter.mp hyC (2 * k + 1))
      have hpow_le : (1 / 3 : ℝ) ^ (2 * k + 1) ≤ (1 / 3 : ℝ) ^ k :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      have hpos : 0 < b - a := hlen.symm ▸ by positivity
      have hlt : b - a < min (y - sInf I) (sSup I - y) := hlen.symm ▸ hpow_le.trans_lt hk
      have hm_Icc : a + (b - a) / 2 ∈ Icc (sInf I) (sSup I) :=
        ⟨by linarith [hyab.1, hyab.2, hlt.trans_le (min_le_left _ _)],
         by linarith [hyab.1, hyab.2, hlt.trans_le (min_le_right _ _)]⟩
      exact (mem_modelCantorval_iff.mp (hI_sub (hIcc.symm.subset hm_Icc))).2 (k + 1)
        (by simpa [show 2 * (k + 1) = (2 * k + 1) + 1 by ring] using
          hgap ⟨by linarith, by linarith⟩)
  have hpt_cantor : ∀ z : ℝ, z ∈ modelCantorval →
      (∃ δ > 0, Ioo (z - δ) z ⊆ modelCantorvalᶜ ∨ Ioo z (z + δ) ⊆ modelCantorvalᶜ) →
      z ∈ cantorSet := fun z hz ⟨δ, hδ, hLR⟩ ↦ by_contra fun hzC ↦ by
    obtain ⟨k, hmem_gap⟩ := modelCantorval_mem_sdiff_cantorSet hz hzC
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (isOpen_cantorGapStage (2 * k + 1)) z hmem_gap
    have hmin : 0 < min δ r := lt_min hδ hr
    have hball' : ∀ w ∈ Ioo (z - r) (z + r), w ∈ modelCantorval := fun _ hw ↦
      odd_cantorGapStage_subset_modelCantorval k (hball (by rw [Real.ball_eq_Ioo]; exact hw))
    rcases hLR with hL | hR
    · exact hL ⟨by linarith [min_le_left δ r], by linarith⟩
        (hball' (z - min δ r / 2) ⟨by linarith [min_le_right δ r], by linarith⟩)
    · exact hR ⟨by linarith, by linarith [min_le_left δ r]⟩
        (hball' (z + min δ r / 2) ⟨by linarith, by linarith [min_le_right δ r]⟩)
  rcases (IsIntervalOf.isRealFreeEndpoint_iff_sub_Ioo modelCantorval_isCompact hI e).mp he with
    ⟨rfl, c, hc, hsub⟩ | ⟨rfl, d, hd, hsub⟩
  · have haC := hpt_cantor (sInf I) (hI_sub (hIcc.symm.subset (left_mem_Icc.mpr hab.le)))
      ⟨sInf I - c, sub_pos.mpr hc, Or.inl fun _ hy ↦ hsub ⟨by linarith [hy.1], hy.2⟩⟩
    obtain ⟨y, ⟨hy_oo, hyC⟩, hyne⟩ :=
      (accPt_iff_nhds.mp (cantorSet_accPt haC)) (Ioo c (sSup I)) (isOpen_Ioo.mem_nhds ⟨hc, hab⟩)
    rcases lt_or_gt_of_ne hyne with hlt | hgt
    · exact hsub ⟨hy_oo.1, hlt⟩ (cantorSet_subset_modelCantorval hyC)
    · exact (eq_empty_iff_forall_notMem.mp hdisj_Ioo) y ⟨⟨hgt, hy_oo.2⟩, hyC⟩
  · have hbC := hpt_cantor (sSup I) (hI_sub (hIcc.symm.subset (right_mem_Icc.mpr hab.le)))
      ⟨d - sSup I, sub_pos.mpr hd, Or.inr fun _ hy ↦ hsub ⟨hy.1, by linarith [hy.2]⟩⟩
    obtain ⟨y, ⟨hy_oo, hyC⟩, hyne⟩ :=
      (accPt_iff_nhds.mp (cantorSet_accPt hbC)) (Ioo (sInf I) d) (isOpen_Ioo.mem_nhds ⟨hab, hd⟩)
    rcases lt_or_gt_of_ne hyne with hlt | hgt
    · exact (eq_empty_iff_forall_notMem.mp hdisj_Ioo) y ⟨⟨hy_oo.1, hlt⟩, hyC⟩
    · exact hsub ⟨hgt, hy_oo.2⟩ (cantorSet_subset_modelCantorval hyC)

/-- For a nonempty compact regular-closed subset $X \subseteq \mathbb{R}$ with no free
endpoints, `GapInterval.gaps X` and `GapInterval.intervals X` are both order-dense in
`GapInterval X`. -/
theorem regularClosed_no_free_endpoint_gap_interval_dense {X : Set ℝ} (hX : IsCompact X)
    (hXne : X.Nonempty) (hreg : IsRegularClosed X)
    (hnofree : ∀ I ∈ intervalsOf X, ∀ e : ℝ, ¬ IsRealFreeEndpoint X I e) :
    ∀ I J : GapInterval X, I < J →
      (∃ K ∈ GapInterval.gaps X, I < K ∧ K < J) ∧
        (∃ M ∈ GapInterval.intervals X, I < M ∧ M < J) := by
  have hsup_lt_inf : ∀ {I J : GapInterval X}, I < J → sSup I.val < sInf J.val := by
    intro I J hIJ
    have hIne : I ≠ GapInterval.topGap hX hXne := fun h ↦
      hIJ.not_ge (h ▸ (GapInterval.isGreatest_topGap hX hXne).2 (mem_univ J))
    have hJne : J ≠ GapInterval.botGap hX hXne := fun h ↦
      hIJ.not_ge (h ▸ (GapInterval.isLeast_botGap hX hXne).2 (mem_univ I))
    have hIb := (GapInterval.bddAbove_val_iff_ne_topGap hX hXne I).mpr hIne
    have hJb := (GapInterval.bddBelow_val_iff_ne_botGap hX hXne J).mpr hJne
    have hle : sSup I.val ≤ sInf J.val := csSup_le I.val_nonempty fun _ hx ↦
      le_csInf J.val_nonempty fun _ hy ↦ (GapInterval.lt_iff.mp hIJ hx hy).le
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    rcases I.mem with hIG | hII <;> rcases J.mem with hJG | hJI
    · obtain ⟨haX, _, c, hc, hc_sub⟩ := IsGapOf.bddAbove_endpoints hX hXne hIG hIb
      obtain ⟨_, _, d, hd, hd_sub⟩ := IsGapOf.bddBelow_endpoints hX hXne hJG hJb
      have hcl : sSup I.val ∈ closure (interior X) := hreg.symm ▸ haX
      obtain ⟨z, hzIoo, hzint⟩ := mem_closure_iff.mp hcl (Ioo c d) isOpen_Ioo ⟨hc, heq ▸ hd⟩
      have hza : z = sSup I.val := by_contra fun hne ↦ by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact (mem_gapsOf_iff.mp hIG).subset_compl (hc_sub ⟨hzIoo.1, hlt⟩) (interior_subset hzint)
        · exact (mem_gapsOf_iff.mp hJG).subset_compl (hd_sub ⟨heq ▸ hgt, hzIoo.2⟩)
            (interior_subset hzint)
      obtain ⟨U, hUX, hUo, haU⟩ := mem_interior.mp (hza ▸ hzint)
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hUo (sSup I.val) haU
      let w := (max c (sSup I.val - r / 2) + sSup I.val) / 2
      have hmax_lt : max c (sSup I.val - r / 2) < sSup I.val := max_lt hc (by linarith)
      have hw1 : w ∈ Ioo c (sSup I.val) := by
        dsimp only [w]
        exact ⟨by linarith [le_max_left c (sSup I.val - r / 2), hmax_lt], by linarith [hmax_lt]⟩
      have hw2 : w ∈ Metric.ball (sSup I.val) r := by
        rw [Real.ball_eq_Ioo]; dsimp only [w]
        exact ⟨by linarith [le_max_right c (sSup I.val - r / 2), hmax_lt], by linarith [hmax_lt]⟩
      exact (mem_gapsOf_iff.mp hIG).subset_compl (hc_sub hw1) (hUX (hball hw2))
    · exact hnofree J.val hJI (sInf J.val)
        ((IsIntervalOf.isRealFreeEndpoint_sInf_iff hX hJI).mpr ⟨I.val, hIG, hIb, heq⟩)
    · exact hnofree I.val hII (sSup I.val)
        ((IsIntervalOf.isRealFreeEndpoint_sSup_iff hX hII).mpr ⟨J.val, hJG, hJb, heq.symm⟩)
    · exact (GapInterval.disjoint_val_of_ne hIJ.ne).notMem_of_mem_left
        (((mem_intervalsOf_iff.mp hII).isCompact hX).sSup_mem I.val_nonempty)
        (heq ▸ ((mem_intervalsOf_iff.mp hJI).isCompact hX).sInf_mem J.val_nonempty)
  have hmem_sup : ∀ I : GapInterval X, I ≠ GapInterval.topGap hX hXne → sSup I.val ∈ X :=
    fun I hIne ↦ I.mem.elim (fun hG ↦ (IsGapOf.bddAbove_endpoints hX hXne hG
      ((GapInterval.bddAbove_val_iff_ne_topGap hX hXne I).mpr hIne)).1)
      fun hI ↦ (mem_intervalsOf_iff.mp hI).subset
        (((mem_intervalsOf_iff.mp hI).isCompact hX).sSup_mem I.val_nonempty)
  have hmem_inf : ∀ J : GapInterval X, J ≠ GapInterval.botGap hX hXne → sInf J.val ∈ X :=
    fun J hJne ↦ J.mem.elim (fun hG ↦ (IsGapOf.bddBelow_endpoints hX hXne hG
      ((GapInterval.bddBelow_val_iff_ne_botGap hX hXne J).mpr hJne)).1)
      fun hI ↦ (mem_intervalsOf_iff.mp hI).subset
        (((mem_intervalsOf_iff.mp hI).isCompact hX).sInf_mem J.val_nonempty)
  have hleft_int : ∀ {I : GapInterval X} {M : Set ℝ}, I ≠ GapInterval.topGap hX hXne →
      M ∈ intervalsOf X → (∃ z ∈ M, sSup I.val < z) → ∀ y ∈ M, sSup I.val < y := by
    intro I M hIne hM ⟨z, hzM, hzs⟩ y hyM; by_contra hle; push Not at hle
    have haM : sSup I.val ∈ M := (mem_intervalsOf_iff.mp hM).ordConnected.out hyM hzM ⟨hle, hzs.le⟩
    rcases I.mem with hIG | hII
    · obtain ⟨_, _, c, hc, hc_sub⟩ := IsGapOf.bddAbove_endpoints hX hXne hIG
        ((GapInterval.bddAbove_val_iff_ne_topGap hX hXne I).mpr hIne)
      obtain ⟨_, hIcc⟩ := IsIntervalOf.eq_Icc hX hM
      have hinf_le : sInf M ≤ sSup I.val := (hIcc.subset haM).1
      have hle_sup : sSup I.val ≤ sSup M := (hIcc.subset haM).2
      rcases lt_or_eq_of_le hinf_le with hlt' | heq'
      · have hw1 : (max c (sInf M) + sSup I.val) / 2 ∈ Ioo c (sSup I.val) :=
          ⟨by linarith [le_max_left c (sInf M), max_lt hc hlt'], by linarith [max_lt hc hlt']⟩
        have hw2 : (max c (sInf M) + sSup I.val) / 2 ∈ M := hIcc.symm.subset
          ⟨by linarith [le_max_right c (sInf M), max_lt hc hlt'],
            by linarith [max_lt hc hlt', hle_sup]⟩
        exact (mem_gapsOf_iff.mp hIG).subset_compl (hc_sub hw1)
          ((mem_intervalsOf_iff.mp hM).subset hw2)
      · exact hnofree M hM (sInf M) ((IsIntervalOf.isRealFreeEndpoint_sInf_iff hX hM).mpr
          ⟨I.val, hIG, (GapInterval.bddAbove_val_iff_ne_topGap hX hXne I).mpr hIne, heq'.symm⟩)
    · have haI : sSup I.val ∈ I.val :=
        ((mem_intervalsOf_iff.mp hII).isCompact hX).sSup_mem I.val_nonempty
      have hIM : I.val = M := by_contra fun hne ↦
        (intervalsOf_pairwiseDisjoint X hII hM hne).notMem_of_mem_left haI haM
      rw [← hIM] at hzM
      exact hzs.not_ge (le_csSup ((mem_intervalsOf_iff.mp hII).isCompact hX).bddAbove hzM)
  have hright_int : ∀ {J : GapInterval X} {M : Set ℝ}, J ≠ GapInterval.botGap hX hXne →
      M ∈ intervalsOf X → (∃ z ∈ M, z < sInf J.val) → ∀ y ∈ M, y < sInf J.val := by
    intro J M hJne hM ⟨z, hzM, hzs⟩ y hyM; by_contra hle; push Not at hle
    have hbM : sInf J.val ∈ M := (mem_intervalsOf_iff.mp hM).ordConnected.out hzM hyM ⟨hzs.le, hle⟩
    rcases J.mem with hJG | hJI
    · obtain ⟨_, _, d, hd, hd_sub⟩ := IsGapOf.bddBelow_endpoints hX hXne hJG
        ((GapInterval.bddBelow_val_iff_ne_botGap hX hXne J).mpr hJne)
      obtain ⟨_, hIcc⟩ := IsIntervalOf.eq_Icc hX hM
      have hle_sup : sInf J.val ≤ sSup M := (hIcc.subset hbM).2
      have hinf_le : sInf M ≤ sInf J.val := (hIcc.subset hbM).1
      rcases lt_or_eq_of_le hle_sup with hlt' | heq'
      · have hw1 : (sInf J.val + min d (sSup M)) / 2 ∈ Ioo (sInf J.val) d :=
          ⟨by linarith [lt_min hd hlt'], by linarith [min_le_left d (sSup M), lt_min hd hlt']⟩
        have hw2 : (sInf J.val + min d (sSup M)) / 2 ∈ M := hIcc.symm.subset
          ⟨by linarith [lt_min hd hlt', hinf_le],
            by linarith [min_le_right d (sSup M), lt_min hd hlt']⟩
        exact (mem_gapsOf_iff.mp hJG).subset_compl (hd_sub hw1)
          ((mem_intervalsOf_iff.mp hM).subset hw2)
      · exact hnofree M hM (sSup M) ((IsIntervalOf.isRealFreeEndpoint_sSup_iff hX hM).mpr
          ⟨J.val, hJG, (GapInterval.bddBelow_val_iff_ne_botGap hX hXne J).mpr hJne, heq'⟩)
    · have hbJ : sInf J.val ∈ J.val :=
        ((mem_intervalsOf_iff.mp hJI).isCompact hX).sInf_mem J.val_nonempty
      have hJM : J.val = M := by_contra fun hne ↦
        (intervalsOf_pairwiseDisjoint X hJI hM hne).notMem_of_mem_left hbJ hbM
      rw [← hJM] at hzM
      exact hzs.not_ge (csInf_le ((mem_intervalsOf_iff.mp hJI).isCompact hX).bddBelow hzM)
  intro I J hIJ
  have hIne : I ≠ GapInterval.topGap hX hXne := fun h ↦
    hIJ.not_ge (h ▸ (GapInterval.isGreatest_topGap hX hXne).2 (mem_univ J))
  have hJne : J ≠ GapInterval.botGap hX hXne := fun h ↦
    hIJ.not_ge (h ▸ (GapInterval.isLeast_botGap hX hXne).2 (mem_univ I))
  have hab : sSup I.val < sInf J.val := hsup_lt_inf hIJ
  have haX := hmem_sup I hIne; have hbX := hmem_inf J hJne
  have hbtwn : ∀ {K : GapInterval X}, K.val ⊆ Ioo (sSup I.val) (sInf J.val) → I < K ∧ K < J :=
    fun {K} hK ↦ ⟨GapInterval.lt_iff.mpr fun _ hu _ hv ↦ (le_csSup
        ((GapInterval.bddAbove_val_iff_ne_topGap hX hXne I).mpr hIne) hu).trans_lt (hK hv).1,
      GapInterval.lt_iff.mpr fun _ hu _ hv ↦ (hK hu).2.trans_le
        (csInf_le ((GapInterval.bddBelow_val_iff_ne_botGap hX hXne J).mpr hJne) hv)⟩
  refine ⟨?_, ?_⟩
  · have hcompl_ne : (Ioo (sSup I.val) (sInf J.val) ∩ Xᶜ).Nonempty := by_contra fun hno ↦ by
      rw [not_nonempty_iff_eq_empty, eq_empty_iff_forall_notMem] at hno
      have hIoo_sub : Ioo (sSup I.val) (sInf J.val) ⊆ X :=
        fun z hz ↦ by_contra fun hzX ↦ hno z ⟨hz, hzX⟩
      have hIcc_sub : Icc (sSup I.val) (sInf J.val) ⊆ X :=
        closure_Ioo hab.ne ▸ hX.isClosed.closure_subset_iff.mpr hIoo_sub
      let M := connectedComponentIn X ((sSup I.val + sInf J.val) / 2)
      have hM_sub : Icc (sSup I.val) (sInf J.val) ⊆ M :=
        isPreconnected_Icc.subset_connectedComponentIn ⟨by linarith, by linarith⟩ hIcc_sub
      have hM : M ∈ intervalsOf X := mem_intervalsOf_iff.mpr (isIntervalOf_iff.mpr
        ⟨⟨_, hIcc_sub ⟨by linarith, by linarith⟩, rfl⟩,
          sSup I.val, hM_sub (left_mem_Icc.mpr hab.le),
          sInf J.val, hM_sub (right_mem_Icc.mpr hab.le), hab.ne⟩)
      exact (hleft_int hIne hM ⟨sInf J.val, hM_sub (right_mem_Icc.mpr hab.le), hab⟩
        (sSup I.val) (hM_sub (left_mem_Icc.mpr hab.le))).false
    obtain ⟨z, hz_oo, hzX⟩ := hcompl_ne
    let K : GapInterval X :=
      ⟨connectedComponentIn Xᶜ z, Or.inl (mem_gapsOf_iff.mpr (isGapOf_iff.mpr ⟨z, hzX, rfl⟩))⟩
    refine ⟨K, mem_gapsOf_iff.mpr (isGapOf_iff.mpr ⟨z, hzX, rfl⟩), hbtwn fun y hy ↦ ⟨?_, ?_⟩⟩
    · by_contra hle; exact connectedComponentIn_subset Xᶜ z
        (isPreconnected_connectedComponentIn.ordConnected.out hy (mem_connectedComponentIn hzX)
          ⟨not_lt.mp hle, hz_oo.1.le⟩) haX
    · by_contra hle; exact connectedComponentIn_subset Xᶜ z
        (isPreconnected_connectedComponentIn.ordConnected.out (mem_connectedComponentIn hzX) hy
          ⟨hz_oo.2.le, not_lt.mp hle⟩) hbX
  · have hint_ne : (Ioo (sSup I.val) (sInf J.val) ∩ interior X).Nonempty := by_contra fun hno ↦ by
      rw [not_nonempty_iff_eq_empty, eq_empty_iff_forall_notMem] at hno
      have hIoo_sub : Ioo (sSup I.val) (sInf J.val) ⊆ Xᶜ := fun z hz hzX ↦ by
        obtain ⟨w, hwIoo, hwint⟩ := mem_closure_iff.mp (hreg.symm ▸ hzX) _ isOpen_Ioo hz
        exact hno w ⟨hwIoo, hwint⟩
      let G : GapInterval X :=
        ⟨Ioo (sSup I.val) (sInf J.val), Or.inl (Ioo_mem_gapsOf hab haX hbX hIoo_sub)⟩
      have hIG : I < G := GapInterval.lt_iff.mpr fun _ hu _ hv ↦ (le_csSup
        ((GapInterval.bddAbove_val_iff_ne_topGap hX hXne I).mpr hIne) hu).trans_lt hv.1
      have hlt := hsup_lt_inf hIG
      change sSup I.val < sInf (Ioo (sSup I.val) (sInf J.val)) at hlt
      rw [csInf_Ioo hab] at hlt; exact hlt.false
    obtain ⟨z, hz_oo, hzint⟩ := hint_ne
    obtain ⟨U, hUX, hUo, hzU⟩ := mem_interior.mp hzint
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hUo z hzU
    have hIoo_sub := isPreconnected_Ioo.subset_connectedComponentIn
      (show z ∈ Ioo (z - r) (z + r) from ⟨by linarith, by linarith⟩)
      (Real.ball_eq_Ioo z r ▸ hball.trans hUX)
    let M : GapInterval X := ⟨connectedComponentIn X z, Or.inr (mem_intervalsOf_iff.mpr
      (isIntervalOf_iff.mpr ⟨⟨z, hUX hzU, rfl⟩,
        z, mem_connectedComponentIn (hUX hzU), z + r / 2, hIoo_sub ⟨by linarith, by linarith⟩,
        by linarith⟩))⟩
    have hM : M.val ∈ intervalsOf X := M.mem.resolve_left fun hG ↦
      (disjoint_gapsOf_intervalsOf X).notMem_of_mem_left hG
        (mem_intervalsOf_iff.mpr (isIntervalOf_iff.mpr ⟨⟨z, hUX hzU, rfl⟩,
          z, mem_connectedComponentIn (hUX hzU), z + r / 2, hIoo_sub ⟨by linarith, by linarith⟩,
          by linarith⟩))
    refine ⟨M, hM, hbtwn fun y hy ↦
      ⟨hleft_int hIne hM ⟨z, mem_connectedComponentIn (hUX hzU), hz_oo.1⟩ y hy,
       hright_int hJne hM ⟨z, mem_connectedComponentIn (hUX hzU), hz_oo.2⟩ y hy⟩⟩

/-- Every nonempty compact regular-closed subset $X \subseteq \mathbb{R}$ whose intervals have no
free endpoints is mapped onto `modelCantorval` by a strictly increasing homeomorphism of
$\mathbb{R}$. -/
theorem exists_strictMono_homeomorph_modelCantorval {X : Set ℝ} (hX : IsCompact X)
    (hXne : X.Nonempty) (hreg : IsRegularClosed X)
    (hnofree : ∀ I ∈ intervalsOf X, ∀ e : ℝ, ¬ IsRealFreeEndpoint X I e) :
    ∃ f : ℝ ≃ₜ ℝ, StrictMono f ∧ f '' X = modelCantorval := by
  have hC := modelCantorval_isCompact
  have hCne : modelCantorval.Nonempty := ⟨0, cantorSet_subset_modelCantorval zero_mem_cantorSet⟩
  have _ := GapInterval.countable hX.isClosed
  have _ := GapInterval.nontrivial_of_isCompact_nonempty hX hXne
  have _ := GapInterval.countable hC.isClosed
  have _ := GapInterval.nontrivial_of_isCompact_nonempty hC hCne
  obtain ⟨F, hFg⟩ := exists_orderIso_of_dense_bipartition
    (GapInterval.gaps_union_intervals X) (GapInterval.disjoint_gaps_intervals X)
    (GapInterval.isLeast_botGap hX hXne) (GapInterval.isGreatest_topGap hX hXne)
    (GapInterval.botGap_mem_gaps hX hXne) (GapInterval.topGap_mem_gaps hX hXne)
    (regularClosed_no_free_endpoint_gap_interval_dense hX hXne hreg hnofree)
    (GapInterval.gaps_union_intervals modelCantorval)
    (GapInterval.disjoint_gaps_intervals modelCantorval)
    (GapInterval.isLeast_botGap hC hCne) (GapInterval.isGreatest_topGap hC hCne)
    (GapInterval.botGap_mem_gaps hC hCne) (GapInterval.topGap_mem_gaps hC hCne)
    (regularClosed_no_free_endpoint_gap_interval_dense hC hCne modelCantorval_isRegularClosed
      modelCantorval_no_free_endpoint)
  exact (exists_strictMono_homeomorph_image_eq_iff hX hC).mpr ⟨F, hFg⟩

end ModelCantorvalUniqueness

/-! ### Special `L`-Cantorvals, Lemma 14 (`\label{l2}`), and Corollary 15 (lines 433--467) -/

section SpecialLCantorvalLemma14

private lemma covBy_of_sSup_eq_sInf {X : Set ℝ} {I J : GapInterval X}
    (hI_sub : I.val ⊆ Iio (sSup I.val)) (hI_oo : ∃ c < sSup I.val, Ioo c (sSup I.val) ⊆ I.val)
    (hJb : BddBelow J.val) (hJ_inf : sInf J.val ∈ J.val) (heq : sSup I.val = sInf J.val) :
    I ⋖ J := by
  refine ⟨GapInterval.lt_iff.mpr fun _ hx _ hy ↦
      (show _ < sSup I.val from hI_sub hx).trans_le (heq ▸ csInf_le hJb hy),
    fun K hIK hKJ ↦ ?_⟩
  obtain ⟨w, hwK⟩ := K.val_nonempty
  have hlt : w < sSup I.val := heq ▸ GapInterval.lt_iff.mp hKJ hwK hJ_inf
  obtain ⟨c, hc, hc_sub⟩ := hI_oo
  have hmI : (max c w + sSup I.val) / 2 ∈ I.val :=
    hc_sub ⟨by linarith [le_max_left c w, max_lt hc hlt], by linarith [max_lt hc hlt]⟩
  linarith [le_max_right c w, GapInterval.lt_iff.mp hIK hmI hwK]

/-- Property **(I)**: in a special $L$-Cantorval $X$, every non-greatest gap $I \in \mathcal{A}_X$
has an immediate successor $J \in \mathcal{B}_X$ ($I \lessdot J$). -/
theorem IsSpecialLCantorval.covBy_interval_of_gap {X : Set ℝ} (hX : IsSpecialLCantorval X)
    {I : GapInterval X} (hI : I ∈ GapInterval.gaps X) (hnot : ¬ IsGreatest Set.univ I) :
    ∃ J ∈ GapInterval.intervals X, I ⋖ J := by
  obtain ⟨⟨hXne, hXc, hL_adj, _⟩, _⟩ := isSpecialLCantorval_iff.mp hX
  have hIne : I ≠ GapInterval.topGap hXc hXne := fun h ↦
    hnot (h ▸ GapInterval.isGreatest_topGap hXc hXne)
  have hIb := (GapInterval.bddAbove_val_iff_ne_topGap hXc hXne I).mpr hIne
  obtain ⟨_, hI_sub, c, hc, hc_sub⟩ :=
    IsGapOf.bddAbove_endpoints hXc hXne (GapInterval.mem_gaps_iff.mp hI) hIb
  obtain ⟨Jval, hJval, hsSup_mem⟩ := hL_adj I.val (GapInterval.mem_gaps_iff.mp hI) hIb
  obtain ⟨hJlt, hJIcc⟩ := IsIntervalOf.eq_Icc hXc hJval
  have hJc := (mem_intervalsOf_iff.mp hJval).isCompact hXc
  have hsInf_eq : sInf Jval = sSup I.val := le_antisymm (csInf_le hJc.bddBelow hsSup_mem) <|
    by_contra fun hlt ↦ by
      have hlt' : sInf Jval < sSup I.val := not_le.mp hlt
      have hwI : (max c (sInf Jval) + sSup I.val) / 2 ∈ I.val :=
        hc_sub ⟨by linarith [le_max_left c (sInf Jval), max_lt hc hlt'],
          by linarith [max_lt hc hlt']⟩
      have hwJ : (max c (sInf Jval) + sSup I.val) / 2 ∈ Jval := hJIcc.symm.subset
        ⟨by linarith [le_max_right c (sInf Jval), max_lt hc hlt'],
          (by linarith [max_lt hc hlt'] :
            (max c (sInf Jval) + sSup I.val) / 2 < sSup I.val).le.trans (hJIcc.subset hsSup_mem).2⟩
      exact (mem_gapsOf_iff.mp (GapInterval.mem_gaps_iff.mp hI)).subset_compl hwI
        ((mem_intervalsOf_iff.mp hJval).subset hwJ)
  exact ⟨⟨Jval, Or.inr hJval⟩, hJval, covBy_of_sSup_eq_sInf hI_sub ⟨c, hc, hc_sub⟩
    hJc.bddBelow (hJIcc.symm.subset (left_mem_Icc.mpr hJlt.le)) hsInf_eq.symm⟩

/-- Property **(II)**: in a special $L$-Cantorval $X$, every interval $J \in \mathcal{B}_X$ has an
immediate predecessor $I \in \mathcal{A}_X$ ($I \lessdot J$). -/
theorem IsSpecialLCantorval.exists_gap_covBy_interval {X : Set ℝ} (hX : IsSpecialLCantorval X)
    {J : GapInterval X} (hJ : J ∈ GapInterval.intervals X) :
    ∃ I ∈ GapInterval.gaps X, I ⋖ J := by
  obtain ⟨⟨hXne, hXc, _, _⟩, hfree⟩ := isSpecialLCantorval_iff.mp hX
  have hJval := GapInterval.mem_intervals_iff.mp hJ
  obtain ⟨G, hG, hGb, hGsup⟩ :=
    (IsIntervalOf.isRealFreeEndpoint_sInf_iff hXc hJval).mp (hfree J.val hJval)
  obtain ⟨_, hG_sub, c, hc, hc_sub⟩ := IsGapOf.bddAbove_endpoints hXc hXne hG hGb
  obtain ⟨hJlt, hJIcc⟩ := IsIntervalOf.eq_Icc hXc hJval
  have hJc := (mem_intervalsOf_iff.mp hJval).isCompact hXc
  exact ⟨⟨G, Or.inl hG⟩, hG, covBy_of_sSup_eq_sInf hG_sub ⟨c, hc, hc_sub⟩
    hJc.bddBelow (hJIcc.symm.subset (left_mem_Icc.mpr hJlt.le)) hGsup⟩

/-- In a special $L$-Cantorval $X$, `GapInterval.gaps X` is densely ordered. -/
theorem IsSpecialLCantorval.denselyOrdered_gaps {X : Set ℝ} (hX : IsSpecialLCantorval X) :
    DenselyOrdered ↥(GapInterval.gaps X) := by
  obtain ⟨⟨hXne, hXc, _, hL_acc⟩, _⟩ := isSpecialLCantorval_iff.mp hX
  refine ⟨fun I J hIJ ↦ ?_⟩
  have hIne : ¬ IsGreatest Set.univ I.1 := fun h ↦ hIJ.not_ge (h.2 (mem_univ J.1))
  obtain ⟨K, hKI, hcov⟩ := hX.covBy_interval_of_gap I.2 hIne
  have hKJ : K < J.1 := lt_of_le_of_ne (hcov.ge_of_gt (show I.1 < J.1 from hIJ)) fun h ↦
    (GapInterval.disjoint_gaps_intervals X).notMem_of_mem_left J.2 (h ▸ hKI)
  have hJne : J.1 ≠ GapInterval.botGap hXc hXne := fun h ↦
    (show I.1 < J.1 from hIJ).not_ge (h ▸ (GapInterval.isLeast_botGap hXc hXne).2 (mem_univ I.1))
  have hJb := (GapInterval.bddBelow_val_iff_ne_botGap hXc hXne J.1).mpr hJne
  obtain ⟨hKlt, hKIcc⟩ := IsIntervalOf.eq_Icc hXc (GapInterval.mem_intervals_iff.mp hKI)
  have hKs : sSup K.val ∈ K.val := hKIcc.symm.subset (right_mem_Icc.mpr hKlt.le)
  have hle : sSup K.val ≤ sInf J.1.val := le_csInf J.1.val_nonempty fun _ hy ↦
    (GapInterval.lt_iff.mp hKJ hKs hy).le
  have hlt_KJ : sSup K.val < sInf J.1.val := lt_of_le_of_ne hle fun heq ↦ by
    obtain ⟨H, hH, hH_sub⟩ := (hL_acc J.1.val (GapInterval.mem_gaps_iff.mp J.2) hJb
      (sSup K.val - sInf K.val) (sub_pos.mpr hKlt)).2
    have hH_sub' : H ⊆ K.val := fun y hy ↦ hKIcc.symm.subset
      ⟨by linarith [(hH_sub hy).1, heq], (hH_sub hy).2.le.trans heq.ge⟩
    obtain ⟨z, hz⟩ := (mem_gapsOf_iff.mp hH).nonempty
    exact (mem_gapsOf_iff.mp hH).subset_compl hz ((mem_intervalsOf_iff.mp hKI).subset (hH_sub' hz))
  obtain ⟨H, hH, hH_sub⟩ := (hL_acc J.1.val (GapInterval.mem_gaps_iff.mp J.2) hJb
    (sInf J.1.val - sSup K.val) (sub_pos.mpr hlt_KJ)).2
  have hsub_oo : H ⊆ Ioo (sSup K.val) (sInf J.1.val) := fun _ hy ↦
    ⟨by linarith [(hH_sub hy).1], (hH_sub hy).2⟩
  let G : GapInterval X := ⟨H, Or.inl hH⟩
  have hKG : K < G := GapInterval.lt_iff.mpr fun _ hx _ hy ↦
    (le_csSup ((mem_intervalsOf_iff.mp hKI).isCompact hXc).bddAbove hx).trans_lt (hsub_oo hy).1
  have hGJ : G < J.1 := GapInterval.lt_iff.mpr fun _ hx _ hy ↦
    (hsub_oo hx).2.trans_le (csInf_le hJb hy)
  exact ⟨⟨G, hH⟩, hcov.lt.trans hKG, hGJ⟩

/-- Property **(III)**: for any special $L$-Cantorval $X \subseteq \mathbb{R}$, $\mathcal{A}_X$ is
order-isomorphic to $\mathbb{Q} \cap [0, 1]$. -/
theorem IsSpecialLCantorval.nonempty_orderIso_gaps_ratIcc {X : Set ℝ}
    (hX : IsSpecialLCantorval X) :
    Nonempty (↥(GapInterval.gaps X) ≃o ↥(Icc (0 : ℚ) 1)) := by
  have _ := GapInterval.countable hX.1.2.1.isClosed
  have _ := hX.denselyOrdered_gaps
  have _ := GapInterval.nontrivial_gaps_of_isCompact_nonempty hX.1.2.1 hX.1.1
  have _ : Nontrivial ↥(Icc (0 : ℚ) 1) :=
    ⟨⟨⟨0, left_mem_Icc.mpr zero_le_one⟩, ⟨1, right_mem_Icc.mpr zero_le_one⟩, by simp⟩⟩
  exact nonempty_orderIso_of_countable_dense_bounded
    (⟨mem_univ _, fun I _ ↦ (GapInterval.isLeast_botGap hX.1.2.1 hX.1.1).2 (mem_univ I.1)⟩ :
      IsLeast Set.univ ⟨GapInterval.botGap hX.1.2.1 hX.1.1,
        GapInterval.botGap_mem_gaps hX.1.2.1 hX.1.1⟩)
    (⟨mem_univ _, fun I _ ↦ (GapInterval.isGreatest_topGap hX.1.2.1 hX.1.1).2 (mem_univ I.1)⟩ :
      IsGreatest Set.univ ⟨GapInterval.topGap hX.1.2.1 hX.1.1,
        GapInterval.topGap_mem_gaps hX.1.2.1 hX.1.1⟩)
    (⟨mem_univ _, fun q _ ↦ Subtype.mk_le_mk.mpr q.2.1⟩ :
      IsLeast Set.univ (⟨0, left_mem_Icc.mpr zero_le_one⟩ : ↥(Icc (0 : ℚ) 1)))
    (⟨mem_univ _, fun q _ ↦ Subtype.mk_le_mk.mpr q.2.2⟩ :
      IsGreatest Set.univ (⟨1, right_mem_Icc.mpr zero_le_one⟩ : ↥(Icc (0 : ℚ) 1)))

/-- In a special $L$-Cantorval $X$, no gap $I \in \mathcal{A}_X$ has an immediate predecessor in
`GapInterval X`. -/
theorem IsSpecialLCantorval.not_covBy_gap {X : Set ℝ} (hX : IsSpecialLCantorval X)
    {I : GapInterval X} (hI : I ∈ GapInterval.gaps X) (J : GapInterval X) : ¬ J ⋖ I := by
  intro hJI
  rcases J.mem with hJG | hJIv
  · obtain ⟨⟨K, _⟩, hJK, hKI⟩ := hX.denselyOrdered_gaps.dense ⟨J, hJG⟩ ⟨I, hI⟩ hJI.lt
    exact hJI.2 hJK hKI
  · obtain ⟨K, hKG, hKJ⟩ := hX.exists_gap_covBy_interval hJIv
    obtain ⟨⟨M, hMG⟩, hKM, hMI⟩ :=
      hX.denselyOrdered_gaps.dense ⟨K, hKG⟩ ⟨I, hI⟩ (hKJ.lt.trans hJI.lt)
    have hJM : J < M := lt_of_le_of_ne (hKJ.ge_of_gt (show K < M from hKM)) fun h ↦
      (GapInterval.disjoint_gaps_intervals X).notMem_of_mem_left hMG (h ▸ hJIv)
    exact hJI.2 hJM hMI

/-- Conditions `(I)`--`(III)` alone on infinite countable partitioned linear orders $L_1 = A_1 \cup
B_1$ and $L_2 = A_2 \cup B_2$ do not guarantee an order isomorphism mapping $A_1$ onto $A_2$,
because $L_1$ may have its greatest element in $A_1$ while $L_2$ has its greatest element in $B_2$.
-/
theorem not_forall_orderIso_of_specialLCantorval_props :
    ∃ (L₁ : Type) (_ : LinearOrder L₁) (_ : Infinite L₁) (_ : Countable L₁) (A₁ B₁ : Set L₁),
      A₁ ∪ B₁ = Set.univ ∧ Disjoint A₁ B₁ ∧
      (∀ x ∈ A₁, ¬ IsGreatest Set.univ x → ∃ y ∈ B₁, x ⋖ y) ∧
      (∀ y ∈ B₁, ∃ x ∈ A₁, x ⋖ y) ∧ Nonempty (↥A₁ ≃o ↥(Icc (0 : ℚ) 1)) ∧
    ∃ (L₂ : Type) (_ : LinearOrder L₂) (_ : Infinite L₂) (_ : Countable L₂) (A₂ B₂ : Set L₂),
      A₂ ∪ B₂ = Set.univ ∧ Disjoint A₂ B₂ ∧
      (∀ x ∈ A₂, ¬ IsGreatest Set.univ x → ∃ y ∈ B₂, x ⋖ y) ∧
      (∀ y ∈ B₂, ∃ x ∈ A₂, x ⋖ y) ∧ Nonempty (↥A₂ ≃o ↥(Icc (0 : ℚ) 1)) ∧
      ¬ ∃ F : L₁ ≃o L₂, F '' A₁ = A₂ := by
  let Q := ↥(Icc (0 : ℚ) 1)
  let L₂ := Q ×ₗ Bool
  let A₂ : Set L₂ := {p | (ofLex p).2 = false}
  let B₂ : Set L₂ := {p | (ofLex p).2 = true}
  let L₁ := {p : L₂ // ¬ ((ofLex p).1.1 = 1 ∧ (ofLex p).2 = true)}
  let A₁ : Set L₁ := {p | (ofLex p.1).2 = false}
  let B₁ : Set L₁ := {p | (ofLex p.1).2 = true}
  let qNat : ℕ → Q := fun n ↦ ⟨1 / (n + 1 : ℚ), by positivity,
    div_le_one_of_le₀ (by norm_cast; omega) (by positivity)⟩
  have hqNat_inj : Injective qNat := fun m n h ↦ by
    have hq : (1 : ℚ) / (m + 1 : ℚ) = 1 / (n + 1 : ℚ) := congrArg Subtype.val h
    rw [one_div, one_div, inv_inj] at hq
    exact Nat.cast_injective (add_right_cancel hq)
  have hL₂_cnt : Countable L₂ := Injective.countable (f := ofLex) (Equiv.injective _)
  have hL₁_cnt : Countable L₁ := Subtype.countable
  have hL₂_inf : Infinite L₂ := Infinite.of_injective (fun n ↦ toLex (qNat n, false))
    fun _ _ h ↦ hqNat_inj (congrArg (fun p : L₂ ↦ (ofLex p).1) h)
  have hL₁_inf : Infinite L₁ := Infinite.of_injective
    (fun n ↦ ⟨toLex (qNat n, false), by simp⟩) fun _ _ h ↦
      hqNat_inj (congrArg (fun p : L₂ ↦ (ofLex p).1) (Subtype.ext_iff.mp h))
  have hAB₂ : A₂ ∪ B₂ = Set.univ := eq_univ_of_forall fun p ↦ by
    cases h : (ofLex p).2 <;> [exact Or.inl h; exact Or.inr h]
  have hdisj₂ : Disjoint A₂ B₂ :=
    disjoint_left.mpr fun _ h1 h2 ↦ Bool.false_ne_true (h1.symm.trans h2)
  have hAB₁ : A₁ ∪ B₁ = Set.univ := eq_univ_of_forall fun p ↦ by
    cases h : (ofLex p.1).2 <;> [exact Or.inl h; exact Or.inr h]
  have hdisj₁ : Disjoint A₁ B₁ :=
    disjoint_left.mpr fun _ h1 h2 ↦ Bool.false_ne_true (h1.symm.trans h2)
  have hcov₂ : ∀ q : Q, toLex (q, false) ⋖ toLex (q, true) := fun q ↦
    Prod.Lex.toLex_covBy_toLex_iff.mpr (Or.inl ⟨rfl, Bool.false_lt_true,
      fun b h1 h2 ↦ by cases b <;> simp_all⟩)
  have hI₂ : ∀ x ∈ A₂, ¬ IsGreatest Set.univ x → ∃ y ∈ B₂, x ⋖ y := fun x hx _ ↦ by
    have hxeq : x = toLex ((ofLex x).1, false) := ofLex.injective (Prod.ext rfl hx)
    rw [hxeq]; exact ⟨toLex ((ofLex x).1, true), rfl, hcov₂ _⟩
  have hII₂ : ∀ y ∈ B₂, ∃ x ∈ A₂, x ⋖ y := fun y hy ↦ by
    have hyeq : y = toLex ((ofLex y).1, true) := ofLex.injective (Prod.ext rfl hy)
    rw [hyeq]; exact ⟨toLex ((ofLex y).1, false), rfl, hcov₂ _⟩
  have hIII₂ : Nonempty (↥A₂ ≃o Q) := ⟨{
    toFun := fun p ↦ (ofLex p.1).1
    invFun := fun q ↦ ⟨toLex (q, false), rfl⟩
    left_inv := fun ⟨p, hp⟩ ↦ Subtype.ext (ofLex.injective (Prod.ext rfl hp.symm))
    right_inv := fun _ ↦ rfl
    map_rel_iff' := fun {p₁ p₂} ↦ by
      change (ofLex p₁.1).1 ≤ (ofLex p₂.1).1 ↔ p₁.1 ≤ p₂.1
      rw [Prod.Lex.le_iff']
      exact ⟨fun h ↦ ⟨h, fun _ ↦ by
          rw [show (ofLex p₁.1).2 = false from p₁.2, show (ofLex p₂.1).2 = false from p₂.2]⟩,
        fun h ↦ h.1⟩ }⟩
  have hI₁ : ∀ x ∈ A₁, ¬ IsGreatest Set.univ x → ∃ y ∈ B₁, x ⋖ y := fun ⟨x, hx⟩ hA hnot ↦ by
    let q := (ofLex x).1
    have hxeq : x = toLex (q, false) := ofLex.injective (Prod.ext rfl hA)
    by_cases hq1 : q.1 = 1
    · exfalso; apply hnot; refine ⟨mem_univ _, fun ⟨y, hy⟩ _ ↦ ?_⟩
      change y ≤ x; rw [hxeq, Prod.Lex.le_iff']
      refine ⟨Subtype.mk_le_mk.mpr (by rw [hq1]; exact (ofLex y).1.2.2), fun heq ↦ ?_⟩
      have hqt : (ofLex y).1.1 = 1 := (congrArg Subtype.val heq).trans hq1
      cases hyb : (ofLex y).2
      · rfl
      · exact absurd ⟨hqt, hyb⟩ hy
    · refine ⟨⟨toLex (q, true), fun h ↦ hq1 h.1⟩, rfl, ?_⟩
      refine ⟨by change x < toLex (q, true); rw [hxeq]; exact (hcov₂ q).lt, fun z hxz hzy ↦ ?_⟩
      exact (hcov₂ q).2 (by change x < z.1 at hxz; rwa [← hxeq]) hzy
  have hII₁ : ∀ y ∈ B₁, ∃ x ∈ A₁, x ⋖ y := fun ⟨y, hy⟩ hB ↦ by
    let q := (ofLex y).1
    have hyeq : y = toLex (q, true) := ofLex.injective (Prod.ext rfl hB)
    refine ⟨⟨toLex (q, false), by simp⟩, rfl, ?_⟩
    refine ⟨by change toLex (q, false) < y; rw [hyeq]; exact (hcov₂ q).lt, fun z hxz hzy ↦ ?_⟩
    exact (hcov₂ q).2 hxz (by change z.1 < y at hzy; rwa [← hyeq])
  have hIII₁ : Nonempty (↥A₁ ≃o Q) := ⟨{
    toFun := fun p ↦ (ofLex p.1.1).1
    invFun := fun q ↦ ⟨⟨toLex (q, false), by simp⟩, rfl⟩
    left_inv := fun ⟨⟨p, _⟩, hp⟩ ↦
      Subtype.ext (Subtype.ext (ofLex.injective (Prod.ext rfl hp.symm)))
    right_inv := fun _ ↦ rfl
    map_rel_iff' := fun {p₁ p₂} ↦ by
      change (ofLex p₁.1.1).1 ≤ (ofLex p₂.1.1).1 ↔ p₁.1.1 ≤ p₂.1.1
      rw [Prod.Lex.le_iff']
      exact ⟨fun h ↦ ⟨h, fun _ ↦ by
          rw [show (ofLex p₁.1.1).2 = false from p₁.2, show (ofLex p₂.1.1).2 = false from p₂.2]⟩,
        fun h ↦ h.1⟩ }⟩
  refine ⟨L₁, inferInstance, hL₁_inf, hL₁_cnt, A₁, B₁, hAB₁, hdisj₁, hI₁, hII₁, hIII₁,
    L₂, inferInstance, hL₂_inf, hL₂_cnt, A₂, B₂, hAB₂, hdisj₂, hI₂, hII₂, hIII₂, ?_⟩
  rintro ⟨F, hFA⟩
  let m₁ : L₁ := ⟨toLex (⟨1, right_mem_Icc.mpr zero_le_one⟩, false), by simp⟩
  have hm₁_max : IsGreatest Set.univ m₁ := ⟨mem_univ _, fun ⟨y, hy⟩ _ ↦ by
    change y ≤ toLex (⟨1, right_mem_Icc.mpr zero_le_one⟩, false)
    rw [Prod.Lex.le_iff']; refine ⟨(ofLex y).1.2.2, fun heq ↦ ?_⟩
    cases hyb : (ofLex y).2
    · rfl
    · exact absurd ⟨congrArg Subtype.val heq, hyb⟩ hy⟩
  have hFm₁_max : IsGreatest Set.univ (F m₁) := ⟨mem_univ _, fun w _ ↦ by
    simpa using F.monotone (hm₁_max.2 (mem_univ (F.symm w)))⟩
  let m₂ : L₂ := toLex (⟨1, right_mem_Icc.mpr zero_le_one⟩, true)
  have hm₂_max : IsGreatest Set.univ m₂ := ⟨mem_univ _, fun w _ ↦ by
    rw [Prod.Lex.le_iff']; exact ⟨(ofLex w).1.2.2, fun _ ↦ Bool.le_true _⟩⟩
  have hFm₁_eq : F m₁ = m₂ := hFm₁_max.unique hm₂_max
  have hm₂A : m₂ ∈ A₂ := hFA ▸ hFm₁_eq ▸ mem_image_of_mem F (rfl : m₁ ∈ A₁)
  exact Bool.false_ne_true hm₂A.symm

/-- For linear orders $L_1 = A_1 \cup B_1$ and $L_2 = A_2 \cup B_2$ with disjoint parts satisfying
conditions `(I)`--`(III)`, an order isomorphism $F : L_1 \simeq_o L_2$ mapping $A_1$ onto $A_2$
exists if and only if both orders agree on whether the greatest element belongs to $A_i$. -/
theorem exists_orderIso_of_specialLCantorval_props_iff
    {L₁ L₂ : Type*} [LinearOrder L₁] [LinearOrder L₂]
    {A₁ B₁ : Set L₁} (hAB₁ : A₁ ∪ B₁ = Set.univ) (hdisj₁ : Disjoint A₁ B₁)
    (hI₁ : ∀ x ∈ A₁, ¬ IsGreatest Set.univ x → ∃ y ∈ B₁, x ⋖ y)
    (hII₁ : ∀ y ∈ B₁, ∃ x ∈ A₁, x ⋖ y) (hIII₁ : Nonempty (↥A₁ ≃o ↥(Icc (0 : ℚ) 1)))
    {A₂ B₂ : Set L₂} (hAB₂ : A₂ ∪ B₂ = Set.univ) (hdisj₂ : Disjoint A₂ B₂)
    (hI₂ : ∀ x ∈ A₂, ¬ IsGreatest Set.univ x → ∃ y ∈ B₂, x ⋖ y)
    (hII₂ : ∀ y ∈ B₂, ∃ x ∈ A₂, x ⋖ y) (hIII₂ : Nonempty (↥A₂ ≃o ↥(Icc (0 : ℚ) 1))) :
    (∃ F : L₁ ≃o L₂, F '' A₁ = A₂) ↔
      ((∃ x ∈ A₁, IsGreatest Set.univ x) ↔ (∃ y ∈ A₂, IsGreatest Set.univ y)) := by
  classical
  constructor
  · rintro ⟨F, hFA⟩
    refine ⟨fun ⟨x, hx, hmax⟩ ↦ ⟨F x, hFA ▸ mem_image_of_mem F hx, mem_univ _, fun w _ ↦ by
        simpa using F.monotone (hmax.2 (mem_univ (F.symm w)))⟩,
      fun ⟨y, hy, hmax⟩ ↦ ?_⟩
    have hinv : F.symm y ∈ A₁ := by
      obtain ⟨x, hx, hxy⟩ := hFA ▸ (show y ∈ A₂ from hy); rwa [← hxy, F.symm_apply_apply]
    exact ⟨F.symm y, hinv, mem_univ _, fun w _ ↦ by
      simpa using F.symm.monotone (hmax.2 (mem_univ (F w)))⟩
  · intro htop_iff
    obtain ⟨f₁⟩ := hIII₁; obtain ⟨f₂⟩ := hIII₂
    let e : ↥A₁ ≃o ↥A₂ := f₁.trans f₂.symm
    have hcov_pred_u : ∀ {x₁ x₂ y : L₁}, x₁ ⋖ y → x₂ ⋖ y → x₁ = x₂ :=
      fun h1 h2 ↦ by_contra fun hne ↦ (lt_or_gt_of_ne hne).elim
        (fun hlt ↦ h1.2 hlt h2.lt) fun hgt ↦ h2.2 hgt h1.lt
    have hcov_succ_u : ∀ {x y₁ y₂ : L₂}, x ⋖ y₁ → x ⋖ y₂ → y₁ = y₂ :=
      fun h1 h2 ↦ by_contra fun hne ↦ (lt_or_gt_of_ne hne).elim
        (fun hlt ↦ h2.2 h1.lt hlt) fun hgt ↦ h1.2 h2.lt hgt
    have he_not_max : ∀ {x : L₁} (hx : x ∈ A₁), ¬ IsGreatest Set.univ x →
        ¬ IsGreatest Set.univ (e ⟨x, hx⟩).1 := fun {x} hx hnot hmax₂ ↦ by
      obtain ⟨z, hz, hz_max⟩ := htop_iff.mpr ⟨(e ⟨x, hx⟩).1, (e ⟨x, hx⟩).2, hmax₂⟩
      have hzx : z ≤ x := e.le_iff_le.mp (hmax₂.2 (mem_univ (e ⟨z, hz⟩).1))
      exact hnot ⟨mem_univ x, fun w _ ↦ (hz_max.2 (mem_univ w)).trans hzx⟩
    have he_symm_not_max : ∀ {y : L₂} (hy : y ∈ A₂), ¬ IsGreatest Set.univ y →
        ¬ IsGreatest Set.univ (e.symm ⟨y, hy⟩).1 := fun {y} hy hnot hmax₁ ↦ by
      obtain ⟨z, hz, hz_max⟩ := htop_iff.mp ⟨(e.symm ⟨y, hy⟩).1, (e.symm ⟨y, hy⟩).2, hmax₁⟩
      have hzy : z ≤ y := e.symm.le_iff_le.mp (hmax₁.2 (mem_univ (e.symm ⟨z, hz⟩).1))
      exact hnot ⟨mem_univ y, fun w _ ↦ (hz_max.2 (mem_univ w)).trans hzy⟩
    let F : L₁ → L₂ := fun u ↦
      if hu : u ∈ A₁ then (e ⟨u, hu⟩).1
      else
        have huB : u ∈ B₁ :=
          ((mem_union u A₁ B₁).mp (eq_univ_iff_forall.mp hAB₁ u)).resolve_left hu
        let hx := hII₁ u huB
        let x := hx.choose
        have hx_spec := hx.choose_spec
        have hnot₂ := he_not_max hx_spec.1 fun hm ↦ hx_spec.2.lt.not_ge (hm.2 (mem_univ u))
        (hI₂ (e ⟨x, hx_spec.1⟩).1 (e ⟨x, hx_spec.1⟩).2 hnot₂).choose
    have hFA : ∀ {u : L₁} (hu : u ∈ A₁), F u = (e ⟨u, hu⟩).1 := fun hu ↦ by simp [F, hu]
    have hFB : ∀ {u : L₁} (hu : u ∈ B₁) {x : L₁} (hx : x ∈ A₁),
        x ⋖ u → F u ∈ B₂ ∧ F x ⋖ F u := by
      intro u hu x hx hxu
      have huA : u ∉ A₁ := fun h ↦ hdisj₁.notMem_of_mem_left h hu
      rw [hFA hx]
      dsimp only [F]
      split_ifs
      set hx' := hII₁ u (((mem_union u A₁ B₁).mp (eq_univ_iff_forall.mp hAB₁ u)).resolve_left huA)
      set x₀ := hx'.choose
      have hx₀ := hx'.choose_spec
      have heq : (⟨x₀, hx₀.1⟩ : ↥A₁) = ⟨x, hx⟩ := Subtype.ext (hcov_pred_u hx₀.2 hxu)
      have hspec := (hI₂ (e ⟨x₀, hx₀.1⟩).1 (e ⟨x₀, hx₀.1⟩).2
        (he_not_max hx₀.1 fun hm ↦ hx₀.2.lt.not_ge (hm.2 (mem_univ u)))).choose_spec
      refine ⟨hspec.1, ?_⟩
      rw [← heq]
      exact hspec.2
    have hmono : StrictMono F := fun u v huv ↦ by
      by_cases hu : u ∈ A₁ <;> by_cases hv : v ∈ A₁
      · rw [hFA hu, hFA hv]; exact e.strictMono huv
      · have hvB : v ∈ B₁ := (eq_univ_iff_forall.mp hAB₁ v).resolve_left hv
        obtain ⟨x, hxA, hxv⟩ := hII₁ v hvB
        have hFx_le : F u ≤ F x := by
          rw [hFA hu, hFA hxA]; exact e.monotone (hxv.le_of_lt huv)
        exact hFx_le.trans_lt (hFB hvB hxA hxv).2.lt
      · have huB : u ∈ B₁ := (eq_univ_iff_forall.mp hAB₁ u).resolve_left hu
        obtain ⟨x, hxA, hxu⟩ := hII₁ u huB
        have hFxv : F x < F v := by rw [hFA hxA, hFA hv]; exact e.strictMono (hxu.lt.trans huv)
        obtain ⟨hFuB, hcov⟩ := hFB huB hxA hxu
        have hne : F v ≠ F u := fun h ↦
          hdisj₂.notMem_of_mem_left (hFA hv ▸ (e ⟨v, hv⟩).2) (h ▸ hFuB)
        exact by_contra fun hle ↦ hcov.2 hFxv (lt_of_le_of_ne (not_lt.mp hle) hne)
      · have huB : u ∈ B₁ := (eq_univ_iff_forall.mp hAB₁ u).resolve_left hu
        have hvB : v ∈ B₁ := (eq_univ_iff_forall.mp hAB₁ v).resolve_left hv
        obtain ⟨x₁, hx₁A, hx₁u⟩ := hII₁ u huB
        obtain ⟨x₂, hx₂A, hx₂v⟩ := hII₁ v hvB
        have hx₁₂ : x₁ < x₂ := hx₁u.lt.trans_le (hx₂v.le_of_lt huv)
        have hFx₁₂ : F x₁ < F x₂ := by rw [hFA hx₁A, hFA hx₂A]; exact e.strictMono hx₁₂
        obtain ⟨hFuB, hcov₁⟩ := hFB huB hx₁A hx₁u
        obtain ⟨_, hcov₂⟩ := hFB hvB hx₂A hx₂v
        have hne : F x₂ ≠ F u := fun h ↦
          hdisj₂.notMem_of_mem_left (hFA hx₂A ▸ (e ⟨x₂, hx₂A⟩).2) (h ▸ hFuB)
        have hFu_lt_Fx₂ : F u < F x₂ :=
          by_contra fun hle ↦ hcov₁.2 hFx₁₂ (lt_of_le_of_ne (not_lt.mp hle) hne)
        exact hFu_lt_Fx₂.trans hcov₂.lt
    have hsurj : Surjective F := fun w ↦ by
      by_cases hw : w ∈ A₂
      · refine ⟨(e.symm ⟨w, hw⟩).1, ?_⟩
        rw [hFA (e.symm ⟨w, hw⟩).2]
        exact congrArg Subtype.val (e.apply_symm_apply ⟨w, hw⟩)
      · have hwB : w ∈ B₂ := (eq_univ_iff_forall.mp hAB₂ w).resolve_left hw
        obtain ⟨z, hzA, hzw⟩ := hII₂ w hwB
        let x := (e.symm ⟨z, hzA⟩).1
        have hxA : x ∈ A₁ := (e.symm ⟨z, hzA⟩).2
        have hnot₁ := he_symm_not_max hzA fun hm ↦ hzw.lt.not_ge (hm.2 (mem_univ w))
        obtain ⟨y, hyB, hxy⟩ := hI₁ x hxA hnot₁
        have hFx : F x = z := by
          rw [hFA hxA]; exact congrArg Subtype.val (e.apply_symm_apply ⟨z, hzA⟩)
        have hcov' : z ⋖ F y := hFx ▸ (hFB hyB hxA hxy).2
        exact ⟨y, hcov_succ_u hcov' hzw⟩
    have hF_iff : ∀ u : L₁, F u ∈ A₂ ↔ u ∈ A₁ := fun u ↦ by
      by_cases hu : u ∈ A₁
      · exact iff_of_true (hFA hu ▸ (e ⟨u, hu⟩).2) hu
      · have huB : u ∈ B₁ := (eq_univ_iff_forall.mp hAB₁ u).resolve_left hu
        obtain ⟨x, hxA, hxu⟩ := hII₁ u huB
        exact iff_of_false (fun h ↦ hdisj₂.notMem_of_mem_left h (hFB huB hxA hxu).1) hu
    let Fiso := StrictMono.orderIsoOfSurjective F hmono hsurj
    refine ⟨Fiso, ?_⟩
    ext w
    exact ⟨by rintro ⟨u, hu, rfl⟩; exact (hF_iff u).mpr hu,
      fun hw ↦ ⟨Fiso.symm w, (hF_iff (Fiso.symm w)).mp (by
        rw [show F (Fiso.symm w) = w from Fiso.apply_symm_apply w]
        exact hw), Fiso.apply_symm_apply w⟩⟩

/-- Any two special $L$-Cantorvals $X, Y \subseteq \mathbb{R}$ are mapped onto each other by a
strictly increasing homeomorphism of $\mathbb{R}$. -/
theorem exists_strictMono_homeomorph_of_isSpecialLCantorval {X Y : Set ℝ}
    (hX : IsSpecialLCantorval X) (hY : IsSpecialLCantorval Y) :
    ∃ f : ℝ ≃ₜ ℝ, StrictMono f ∧ f '' X = Y := by
  obtain ⟨F, hFg⟩ := (exists_orderIso_of_specialLCantorval_props_iff
    (GapInterval.gaps_union_intervals X) (GapInterval.disjoint_gaps_intervals X)
    (fun _ hI hnot ↦ hX.covBy_interval_of_gap hI hnot)
    (fun _ hJ ↦ hX.exists_gap_covBy_interval hJ) hX.nonempty_orderIso_gaps_ratIcc
    (GapInterval.gaps_union_intervals Y) (GapInterval.disjoint_gaps_intervals Y)
    (fun _ hI hnot ↦ hY.covBy_interval_of_gap hI hnot)
    (fun _ hJ ↦ hY.exists_gap_covBy_interval hJ) hY.nonempty_orderIso_gaps_ratIcc).mpr
      (iff_of_true ⟨GapInterval.topGap hX.1.2.1 hX.1.1,
        GapInterval.topGap_mem_gaps hX.1.2.1 hX.1.1,
        GapInterval.isGreatest_topGap hX.1.2.1 hX.1.1⟩
        ⟨GapInterval.topGap hY.1.2.1 hY.1.1,
        GapInterval.topGap_mem_gaps hY.1.2.1 hY.1.1,
        GapInterval.isGreatest_topGap hY.1.2.1 hY.1.1⟩)
  exact (exists_strictMono_homeomorph_image_eq_iff hX.1.2.1 hY.1.2.1).mpr ⟨F, hFg⟩

end SpecialLCantorvalLemma14

end Papers.arxiv_2312_13047

end
