module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Trygub, "Full Characterization of
   Color Degree Sequences in Complete Graphs Without Tricolored Triangles", arXiv:2304.14579,
   https://arxiv.org/abs/2304.14579. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Interval.Finset.Fin
public import Papers.arxiv_2304_14579.Setup
import PaperLib.Combinatorics.EdgeColoring.GallaiColoring
import PaperLib.Combinatorics.EdgeColoring.LocalEdgeColoring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Papers.arxiv_2304_14579.Constructor
import Papers.arxiv_2304_14579.Necessity

/-!
# Sufficiency and Full Characterization (`arXiv:2304.14579`)

Formalizes the sufficiency proof (`thm:mainB`) and the combined necessity-and-sufficiency
characterization of Gallai color degree sequences from Section 5 of Anton Trygub's paper
*Full Characterization of Color Degree Sequences in Complete Graphs Without Tricolored Triangles*
(`arXiv:2304.14579`), together with the compiling counterexample for the `t = 1` even-`m` reduction
step and an intended-domain non-vacuity witness on `K₄`.

## Main declarations

- `Papers.arxiv_2304_14579.isValidColorDegreeSeq_of_tail_sum_ge_one` (Theorem `thm:mainB`)
- `Papers.arxiv_2304_14579.isValidColorDegreeSeq_iff_tail_sum` (combined characterization)
- `Papers.arxiv_2304_14579.erratum_mainB_even_m_t1_counterexample`
- `Papers.arxiv_2304_14579.nonvacuity_fin_four_three_colors`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2304.14579`):
- `thm:mainB` (L228–L235, proof L414–L474): `isValidColorDegreeSeq_of_tail_sum_ge_one`
- Abstract characterization (L153–L157): `isValidColorDegreeSeq_iff_tail_sum`

## Formalization Notes

In the inductive proof of `thm:mainB` (L431–L434), the even-`m` reduction fails when `t = 1` and
`m = n` (witnessed at `n = 4`, `d = (1, 1, 1, 1)` by `erratum_mainB_even_m_t1_counterexample`);
handling `t = 1` directly via a monochromatic coloring completes the proof of `thm:mainB` without
modifying its statement. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2304_14579

open SimpleGraph

section Sufficiency

private lemma filter_lt_eq_prefix {n : ℕ} {d : Fin n → ℕ} (hmono : Monotone d) (t : ℕ) :
    let r := (Finset.univ.filter (fun i : Fin n ↦ d i < t)).card
    ∀ i : Fin n, d i < t ↔ i.1 < r := by
  classical
  intro r
  let S := Finset.univ.filter (fun i : Fin n ↦ d i < t)
  have hdown : ∀ {a b : Fin n}, a ≤ b → b ∈ S → a ∈ S := by
    intro a b hab hb
    rw [Finset.mem_filter] at hb ⊢
    exact ⟨Finset.mem_univ a, lt_of_le_of_lt (hmono hab) hb.2⟩
  have hS_eq : S = Finset.univ.filter (fun i : Fin n ↦ i.1 < r) := by
    by_cases hr0 : r = 0
    · have hSe : S = ∅ := Finset.card_eq_zero.mp hr0
      rw [hSe, hr0]
      ext i
      simp
    · by_contra hne
      have hcard_eq : S.card = (Finset.univ.filter (fun i : Fin n ↦ i.1 < r)).card := by
        have hcard_pre : (Finset.univ.filter (fun i : Fin n ↦ i.1 < r)).card = r := by
          have hr_le : r ≤ n := by
            simpa [r, S] using (Finset.card_le_univ S)
          have hbij : (Finset.univ.filter (fun i : Fin n ↦ i.1 < r)).card =
              (Finset.univ : Finset (Fin r)).card := by
            refine Finset.card_nbij
              (fun i : Fin n ↦ if h : i.1 < r then ⟨i.1, h⟩ else ⟨0, by omega⟩)
              ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro a ha b hb hab
              have ha' : a.1 < r := (Finset.mem_filter.mp ha).2
              have hb' : b.1 < r := (Finset.mem_filter.mp hb).2
              simp only [dite_eq_left, ha', hb'] at hab
              exact Fin.ext (congrArg (Fin.val : Fin r → ℕ) hab)
            · intro j _
              refine ⟨⟨j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, ?_⟩
              simp [j.2]
          simpa using hbij
        exact hcard_pre.symm
      have hnot_sub : ¬ S ⊆ Finset.univ.filter (fun i : Fin n ↦ i.1 < r) := fun hsub ↦
        hne (Finset.eq_of_subset_of_card_le hsub hcard_eq.ge)
      obtain ⟨b, hbS, hb_not⟩ := Finset.not_subset.mp hnot_sub
      have hbr : r ≤ b.1 := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hb_not
        exact hb_not
      have hsub_le : Finset.Iic b ⊆ S := fun a ha ↦ hdown (Finset.mem_Iic.mp ha) hbS
      have hcard_le := Finset.card_le_card hsub_le
      rw [Fin.card_Iic] at hcard_le
      change b.1 + 1 ≤ r at hcard_le
      omega
  intro i
  have hmem : i ∈ S ↔ i ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < r) := by rw [hS_eq]
  simpa [S] using hmem

private lemma tail_sum_eq_const_mul {n : ℕ} (k : Fin n) (c : ℝ) :
    ∑ _i ∈ Finset.Ici k, c = ((n - k.1 : ℕ) : ℝ) * c := by
  rw [Finset.sum_const, Fin.card_Ici, nsmul_eq_mul]

private lemma sum_two_pow_even_of_forall_pos {α : Type*} (s : Finset α) (f : α → ℕ)
    (hf : ∀ x ∈ s, 1 ≤ f x) : Even (∑ x ∈ s, 2 ^ f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have ha1 : 1 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hev_a : Even (2 ^ f a) := by
      rw [Nat.even_pow]
      exact ⟨even_two, by omega⟩
    exact hev_a.add (ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))

private lemma odd_ge_even_add_one {a b : ℕ} (ha : Odd a) (hb : Even b) (hle : b ≤ a) :
    b + 1 ≤ a := by
  rcases ha with ⟨ka, rfl⟩
  rcases hb with ⟨kb, rfl⟩
  omega

/-- **Sufficiency of the Color-Degree Characterization** (`thm:mainB`): if `d : Fin n → ℕ`
satisfies `0 < d 0 ≤ d 1 ≤ ⋯ ≤ d (n - 1)` and
`∑ i ∈ Finset.Ici k, 1 / 2 ^ ((d i : ℤ) - (prevDegree d k : ℤ)) ≥ 1` for every `k : Fin n`,
then there exists a Gallai coloring of `Kₙ` with color degree sequence `d`. -/
theorem isValidColorDegreeSeq_of_tail_sum_ge_one :
    ∀ {n : ℕ} (d : Fin n → ℕ),
      (∀ i : Fin n, 0 < d i) →
      Monotone d →
      (∀ k : Fin n,
        (1 : ℝ) ≤ ∑ i ∈ Finset.Ici k,
          (1 : ℝ) / (2 : ℝ) ^ ((d i : ℤ) - (prevDegree d k : ℤ))) →
      IsValidColorDegreeSeq d := by
  intro n
  induction n with
  | zero =>
    intro d _ _ _
    rw [isValidColorDegreeSeq_iff]
    exact ⟨EdgeLabeling.mk (fun i ↦ i.elim0) (fun i ↦ i.elim0),
      TopEdgeLabeling.isGallaiColoring_iff.mpr fun u ↦ u.elim0, fun i ↦ i.elim0⟩
  | succ m ih =>
    cases m with
    | zero =>
      intro d hpos _ hsum
      exfalso
      have h0 := hsum 0
      have hIci : Finset.Ici (0 : Fin 1) = {0} := by ext i; fin_cases i; simp
      rw [hIci, Finset.sum_singleton, prevDegree_zero] at h0
      simp only [Nat.cast_zero, sub_zero, zpow_natCast] at h0
      have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ d 0 := by
        have h1 : 1 ≤ d 0 := hpos 0
        calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℕ) := by norm_num
          _ ≤ (2 : ℝ) ^ d 0 := pow_le_pow_right₀ (by norm_num) h1
      have hdiv : (1 : ℝ) / (2 : ℝ) ^ d 0 ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) hpow
      linarith
    | succ m' =>
      cases m' with
      | zero =>
        intro d hpos hmono hsum
        have h1 := hsum 1
        have hIci1 : Finset.Ici (1 : Fin 2) = {1} := by ext i; fin_cases i <;> decide
        rw [hIci1, Finset.sum_singleton] at h1
        have hp1 : prevDegree d 1 = d 0 := by simpa using prevDegree_succ d 0
        rw [hp1] at h1
        have hle01 : d 0 ≤ d 1 := hmono (by decide)
        have hsub01 : ((d 1 : ℤ) - (d 0 : ℤ)) = ((d 1 - d 0 : ℕ) : ℤ) :=
          (Nat.cast_sub hle01).symm
        rw [hsub01, zpow_natCast] at h1
        have hd01 : d 0 = d 1 := by
          by_contra hne
          have hge1 : 1 ≤ d 1 - d 0 := by omega
          have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ (d 1 - d 0) := by
            calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℕ) := by norm_num
              _ ≤ (2 : ℝ) ^ (d 1 - d 0) := pow_le_pow_right₀ (by norm_num) hge1
          have hdiv : (1 : ℝ) / (2 : ℝ) ^ (d 1 - d 0) ≤ 1 / 2 :=
            one_div_le_one_div_of_le (by norm_num) hpow
          linarith
        have h0 := hsum 0
        have hIci0 : Finset.Ici (0 : Fin 2) = {0, 1} := by ext i; fin_cases i <;> decide
        rw [hIci0, Finset.sum_pair (by decide), prevDegree_zero, ← hd01] at h0
        simp only [Nat.cast_zero, sub_zero, zpow_natCast] at h0
        have hd0_le1 : d 0 ≤ 1 := by
          by_contra hgt
          have hge2 : 2 ≤ d 0 := by omega
          have hpow : (4 : ℝ) ≤ (2 : ℝ) ^ d 0 := by
            calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
              _ ≤ (2 : ℝ) ^ d 0 := pow_le_pow_right₀ (by norm_num) hge2
          have hdiv : (1 : ℝ) / (2 : ℝ) ^ d 0 ≤ 1 / 4 :=
            one_div_le_one_div_of_le (by norm_num) hpow
          linarith
        have hdeq : d = fun _ : Fin 2 ↦ 1 := by
          ext i
          fin_cases i
          · dsimp only
            have := hpos 0
            change d 0 = 1
            omega
          · dsimp only
            have := hpos 0
            change d 1 = 1
            omega
        rw [hdeq]
        exact isValidColorDegreeSeq_const_one (le_refl 2)
      | succ m'' =>
        intro d hpos hmono hsum
        classical
        let n := m'' + 3
        let lastFin : Fin n := ⟨n - 1, by omega⟩
        let prevFin : Fin n := ⟨n - 2, by omega⟩
        let t := d lastFin
        by_cases ht1 : t = 1
        · have hdeq : d = fun _ : Fin n ↦ 1 := by
            ext i
            have hi_le : d i ≤ t := hmono (show i ≤ lastFin by change i.1 ≤ n - 1; omega)
            have hi_pos := hpos i
            omega
          rw [hdeq]
          exact isValidColorDegreeSeq_const_one (by omega)
        · have ht2 : 2 ≤ t := by
            have := hpos lastFin
            omega
          have hprev_eq_t : d prevFin = t := by
            have hlast := hsum lastFin
            have hIci_last : Finset.Ici lastFin = {lastFin} := by
              ext i
              simp only [Finset.mem_Ici, Finset.mem_singleton, Fin.le_def, Fin.ext_iff, lastFin]
              omega
            rw [hIci_last, Finset.sum_singleton] at hlast
            have hplast : prevDegree d lastFin = d prevFin := by
              have hlast_eq : lastFin = (⟨n - 2, by omega⟩ : Fin (n - 1)).succ := by
                ext; simp [lastFin]; omega
              have hprev_eq : prevFin = (⟨n - 2, by omega⟩ : Fin (n - 1)).castSucc := by
                ext; simp [prevFin]
              rw [hlast_eq, prevDegree_succ, hprev_eq]
            rw [hplast] at hlast
            have hle : d prevFin ≤ t := hmono (by change n - 2 ≤ n - 1; omega)
            have hsub : ((t : ℤ) - (d prevFin : ℤ)) = ((t - d prevFin : ℕ) : ℤ) :=
              (Nat.cast_sub hle).symm
            rw [hsub, zpow_natCast] at hlast
            by_contra hne
            have hge1 : 1 ≤ t - d prevFin := by omega
            have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ (t - d prevFin) := by
              calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℕ) := by norm_num
                _ ≤ (2 : ℝ) ^ (t - d prevFin) := pow_le_pow_right₀ (by norm_num) hge1
            have hdiv : (1 : ℝ) / (2 : ℝ) ^ (t - d prevFin) ≤ 1 / 2 :=
              one_div_le_one_div_of_le (by norm_num) hpow
            linarith
          let r := (Finset.univ.filter (fun i : Fin n ↦ d i < t)).card
          have hr_iff : ∀ i : Fin n, d i < t ↔ i.1 < r := filter_lt_eq_prefix hmono t
          have hr_le : r ≤ n - 2 := by
            by_contra hgt
            have hlt : prevFin.1 < r := by simp only [prevFin]; omega
            have := (hr_iff prevFin).mpr hlt
            omega
          have hd_eq_t : ∀ i : Fin n, r ≤ i.1 → d i = t := by
            intro i hi
            have hnot : ¬ d i < t := fun hlt ↦ by have := (hr_iff i).mp hlt; omega
            have hle : d i ≤ t := hmono (by change i.1 ≤ n - 1; omega)
            omega
          rcases Nat.even_or_odd (n - r) with heven | hodd
          · -- Even m case: replace two copies of t by one copy of t - 1
            let d' : Fin (m'' + 2) → ℕ := fun i ↦
              if h : i.1 < r then d ⟨i.1, by omega⟩
              else if i.1 = r then t - 1
              else t
            have hd'_pos : ∀ i : Fin (m'' + 2), 0 < d' i := by
              intro i
              simp only [d']
              split_ifs with h1 h2
              · exact hpos _
              · omega
              · omega
            have hd'_mono : Monotone d' := by
              intro a b hab
              change a.1 ≤ b.1 at hab
              simp only [d']
              split_ifs with ha1 hb1 hb2 ha2 hb3 hb4
              · exact hmono (show (⟨a.1, by omega⟩ : Fin n) ≤ ⟨b.1, by omega⟩ by exact hab)
              · have := (hr_iff ⟨a.1, by omega⟩).mpr ha1; omega
              · have := (hr_iff ⟨a.1, by omega⟩).mpr ha1; omega
              · omega
              · exact le_refl _
              · omega
              · omega
              · omega
              · exact le_refl _
            have hd'_dup : duplicateSeq d' ⟨r, by omega⟩ 1 = d := by
              ext i
              simp only [duplicateSeq_def, d']
              by_cases h1 : i.1 < r
              · simp [h1]
              · by_cases h2 : i.1 ≤ r + 1
                · have hnot : ¬ r < r := lt_irrefl r
                  have hdt : d i = t := hd_eq_t i (by omega)
                  simp only [dite_eq_right, h1, not_false_eq_true, ite_true, h2, hnot, hdt]
                  omega
                · have hsub1 : ¬ i.1 - 1 < r := by omega
                  have hsub2 : i.1 - 1 ≠ r := by omega
                  have hdt : d i = t := hd_eq_t i (by omega)
                  simp [h1, h2, hsub1, hsub2, hdt]
            have hd'_sum : ∀ k : Fin (m'' + 2),
                (1 : ℝ) ≤ ∑ i ∈ Finset.Ici k,
                  (1 : ℝ) / (2 : ℝ) ^ ((d' i : ℤ) - (prevDegree d' k : ℤ)) := by
              intro k
              by_cases hk_high : r + 2 ≤ k.1
              · have hp_t : prevDegree d' k = t := by
                  obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr
                    (show k ≠ 0 by intro h; simp [h] at hk_high)
                  rw [prevDegree_succ]
                  have hj1 : ¬ j.1 < r := by
                    have : r + 2 ≤ j.1 + 1 := hk_high
                    omega
                  have hj2 : j.1 ≠ r := by
                    have : r + 2 ≤ j.1 + 1 := hk_high
                    omega
                  simp [d', hj1, hj2]
                have hterms : ∀ i ∈ Finset.Ici k,
                    (1 : ℝ) / (2 : ℝ) ^ ((d' i : ℤ) - (prevDegree d' k : ℤ)) = 1 := by
                  intro i hi
                  have hik : k ≤ i := Finset.mem_Ici.mp hi
                  have hik' : k.1 ≤ i.1 := hik
                  have hi1 : ¬ i.1 < r := by omega
                  have hi2 : i.1 ≠ r := by omega
                  have hdi : d' i = t := by simp [d', hi1, hi2]
                  rw [hdi, hp_t, sub_self, zpow_zero, div_one]
                rw [Finset.sum_congr rfl hterms, tail_sum_eq_const_mul, mul_one]
                have hge1 : 1 ≤ m'' + 2 - k.1 := by omega
                exact_mod_cast hge1
              · by_cases hk_mid : k.1 = r + 1
                · have hm4 : 4 ≤ n - r := by
                    rcases heven with ⟨q, hq⟩
                    have hge3 : 3 ≤ n - r := by omega
                    omega
                  have hp_tm1 : prevDegree d' k = t - 1 := by
                    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr
                      (show k ≠ 0 by intro h; simp [h] at hk_mid)
                    rw [prevDegree_succ]
                    have hj_eq : j.1 = r := by
                      have : j.1 + 1 = r + 1 := hk_mid
                      omega
                    simp [d', hj_eq]
                  have hterms : ∀ i ∈ Finset.Ici k,
                      (1 : ℝ) / (2 : ℝ) ^ ((d' i : ℤ) - (prevDegree d' k : ℤ)) = 1 / 2 := by
                    intro i hi
                    have hik : k ≤ i := Finset.mem_Ici.mp hi
                    have hik' : k.1 ≤ i.1 := hik
                    have hi1 : ¬ i.1 < r := by omega
                    have hi2 : i.1 ≠ r := by omega
                    have hdi : d' i = t := by simp [d', hi1, hi2]
                    rw [hdi, hp_tm1]
                    have hsub : ((t : ℤ) - ((t - 1 : ℕ) : ℤ)) = 1 := by omega
                    rw [hsub, zpow_one]
                  rw [Finset.sum_congr rfl hterms, tail_sum_eq_const_mul]
                  have hge2 : (2 : ℝ) ≤ ((m'' + 2 - k.1 : ℕ) : ℝ) := by
                    have : 2 ≤ m'' + 2 - k.1 := by omega
                    exact_mod_cast this
                  linarith
                · have hk_le : k.1 ≤ r := by omega
                  let kBig : Fin n := k.castSucc
                  have hp_eq : prevDegree d' k = prevDegree d kBig := by
                    induction k using Fin.cases with
                    | zero => simp [kBig]
                    | succ j =>
                      have hj_lt : j.1 < r := by
                        have : j.1 + 1 ≤ r := hk_le
                        omega
                      have hkBig : kBig = j.castSucc.succ := by ext; simp [kBig]
                      rw [prevDegree_succ, hkBig, prevDegree_succ]
                      simp only [d', dite_eq_left, hj_lt, Fin.val_castSucc]
                      congr 1
                  let p := prevDegree d kBig
                  have hsplit_d' :
                      ∑ i ∈ Finset.Ici k,
                        (1 : ℝ) / (2 : ℝ) ^ ((d' i : ℤ) - (p : ℤ)) =
                      (∑ i ∈ (Finset.Ici k).filter (fun i : Fin (m'' + 2) ↦ i.1 < r),
                        (1 : ℝ) / (2 : ℝ) ^ ((d' i : ℤ) - (p : ℤ))) +
                      (∑ i ∈ (Finset.Ici k).filter (fun i : Fin (m'' + 2) ↦ ¬ i.1 < r),
                        (1 : ℝ) / (2 : ℝ) ^ ((d' i : ℤ) - (p : ℤ))) :=
                    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
                  have hsplit_d :
                      ∑ i ∈ Finset.Ici kBig,
                        (1 : ℝ) / (2 : ℝ) ^ ((d i : ℤ) - (p : ℤ)) =
                      (∑ i ∈ (Finset.Ici kBig).filter (fun i : Fin n ↦ i.1 < r),
                        (1 : ℝ) / (2 : ℝ) ^ ((d i : ℤ) - (p : ℤ))) +
                      (∑ i ∈ (Finset.Ici kBig).filter (fun i : Fin n ↦ ¬ i.1 < r),
                        (1 : ℝ) / (2 : ℝ) ^ ((d i : ℤ) - (p : ℤ))) :=
                    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
                  have hlow_eq :
                      ∑ i ∈ (Finset.Ici k).filter (fun i : Fin (m'' + 2) ↦ i.1 < r),
                        (1 : ℝ) / (2 : ℝ) ^ ((d' i : ℤ) - (p : ℤ)) =
                      ∑ i ∈ (Finset.Ici kBig).filter (fun i : Fin n ↦ i.1 < r),
                        (1 : ℝ) / (2 : ℝ) ^ ((d i : ℤ) - (p : ℤ)) := by
                    refine Finset.sum_nbij Fin.castSucc ?_ ?_ ?_ ?_
                    · intro i hi
                      simp only [Finset.mem_filter, Finset.mem_Ici, Fin.le_def,
                        Fin.val_castSucc, kBig] at hi ⊢
                      exact hi
                    · intro a _ b _ hab; exact Fin.castSucc_injective _ hab
                    · intro j hj
                      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ici, Fin.le_def,
                        Fin.val_castSucc, kBig] at hj
                      refine ⟨⟨j.1, by omega⟩, ?_, by ext; rfl⟩
                      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ici, Fin.le_def]
                      exact hj
                    · intro i hi
                      have hir : i.1 < r := (Finset.mem_filter.mp hi).2
                      have hdi : d' i = d i.castSucc := by
                        simp only [d', dite_eq_left, hir]
                        congr 1
                      rw [hdi]
                  have hhigh_d' :
                      ∑ i ∈ (Finset.Ici k).filter (fun i : Fin (m'' + 2) ↦ ¬ i.1 < r),
                        (1 : ℝ) / (2 : ℝ) ^ ((d' i : ℤ) - (p : ℤ)) =
                      ((n - r : ℕ) : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ ((t : ℤ) - (p : ℤ))) := by
                    let rFin : Fin (m'' + 2) := ⟨r, by omega⟩
                    have hfilt_eq :
                        (Finset.Ici k).filter (fun i : Fin (m'' + 2) ↦ ¬ i.1 < r) =
                          Finset.Ici rFin := by
                      ext i
                      simp only [Finset.mem_filter, Finset.mem_Ici, Fin.le_def, not_lt, rFin]
                      omega
                    have hr_mem : rFin ∈ Finset.Ici rFin := Finset.mem_Ici.mpr (le_refl rFin)
                    rw [hfilt_eq, ← Finset.add_sum_erase _ _ hr_mem]
                    have hr_val : d' rFin = t - 1 := by
                      simp [d', rFin]
                    have hrest_eq : ∀ i ∈ (Finset.Ici rFin).erase rFin,
                        (1 : ℝ) / (2 : ℝ) ^ ((d' i : ℤ) - (p : ℤ)) =
                          (1 : ℝ) / (2 : ℝ) ^ ((t : ℤ) - (p : ℤ)) := by
                      intro i hi
                      have hne : i ≠ rFin := (Finset.mem_erase.mp hi).1
                      have hge : rFin ≤ i := Finset.mem_Ici.mp (Finset.mem_erase.mp hi).2
                      have hge' : rFin.1 ≤ i.1 := hge
                      have hi1 : ¬ i.1 < r := by simp only [rFin] at hge'; omega
                      have hi2 : i.1 ≠ r := fun h ↦ hne (Fin.ext h)
                      have hdi : d' i = t := by simp [d', hi1, hi2]
                      rw [hdi]
                    rw [Finset.sum_congr rfl hrest_eq, Finset.sum_const,
                      Finset.card_erase_of_mem hr_mem, Fin.card_Ici,
                      nsmul_eq_mul, hr_val]
                    have hexp : ((t - 1 : ℕ) : ℤ) - (p : ℤ) = ((t : ℤ) - (p : ℤ)) - 1 := by omega
                    rw [hexp, zpow_sub_one₀ (by norm_num : (2 : ℝ) ≠ 0)]
                    have hcard_eq : ((m'' + 2 - rFin.1 - 1 : ℕ) : ℝ) = ((n - r : ℕ) : ℝ) - 2 := by
                      have h1 : m'' + 2 - rFin.1 - 1 + 2 = n - r := by simp [rFin, n]; omega
                      have h1' : ((m'' + 2 - rFin.1 - 1 : ℕ) : ℝ) + 2 = ((n - r : ℕ) : ℝ) := by
                        exact_mod_cast h1
                      linarith
                    rw [hcard_eq]
                    ring
                  have hhigh_d :
                      ∑ i ∈ (Finset.Ici kBig).filter (fun i : Fin n ↦ ¬ i.1 < r),
                        (1 : ℝ) / (2 : ℝ) ^ ((d i : ℤ) - (p : ℤ)) =
                      ((n - r : ℕ) : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ ((t : ℤ) - (p : ℤ))) := by
                    let rBig : Fin n := ⟨r, by omega⟩
                    have hfilt_eq :
                        (Finset.Ici kBig).filter (fun i : Fin n ↦ ¬ i.1 < r) =
                          Finset.Ici rBig := by
                      ext i
                      simp only [Finset.mem_filter, Finset.mem_Ici, Fin.le_def, not_lt,
                        rBig, kBig, Fin.val_castSucc]
                      omega
                    rw [hfilt_eq]
                    have hterms : ∀ i ∈ Finset.Ici rBig,
                        (1 : ℝ) / (2 : ℝ) ^ ((d i : ℤ) - (p : ℤ)) =
                          (1 : ℝ) / (2 : ℝ) ^ ((t : ℤ) - (p : ℤ)) := by
                      intro i hi
                      have hge : rBig ≤ i := Finset.mem_Ici.mp hi
                      rw [hd_eq_t i hge]
                    rw [Finset.sum_congr rfl hterms, tail_sum_eq_const_mul]
                  rw [hp_eq, hsplit_d', hlow_eq, hhigh_d', ← hhigh_d, ← hsplit_d]
                  exact hsum kBig
            have hvalid' : IsValidColorDegreeSeq d' := ih d' hd'_pos hd'_mono hd'_sum
            rw [← hd'_dup]
            exact isValidColorDegreeSeq_duplicate_succ hvalid' ⟨r, by omega⟩
          · -- Odd m case: drop the last copy of t
            have hm3 : 3 ≤ n - r := by
              rcases hodd with ⟨q, hq⟩
              omega
            let d' : Fin (m'' + 2) → ℕ := fun i ↦ d i.castSucc
            have hd'_pos : ∀ i : Fin (m'' + 2), 0 < d' i := fun i ↦ hpos i.castSucc
            have hd'_mono : Monotone d' := fun a b hab ↦
              hmono (Fin.castSucc_le_castSucc_iff.mpr hab)
            have hd'_dup : duplicateSeq d' (Fin.last (m'' + 1)) 0 = d := by
              ext i
              simp only [duplicateSeq_def, d', add_zero]
              split_ifs with h1 h2
              · congr 1
              · have hdt : d i = t := hd_eq_t i (by simp only [Fin.val_last] at h1; omega)
                have hdt' : d (Fin.last (m'' + 1)).castSucc = t :=
                  hd_eq_t _ (by simp; omega)
                rw [hdt, hdt']
              · exfalso
                simp only [Fin.val_last] at h2
                have := i.2
                omega
            have hd'_sum : ∀ k : Fin (m'' + 2),
                (1 : ℝ) ≤ ∑ i ∈ Finset.Ici k,
                  (1 : ℝ) / (2 : ℝ) ^ ((d' i : ℤ) - (prevDegree d' k : ℤ)) := by
              intro k
              by_cases hk_high : r + 1 ≤ k.1
              · have hp_t : prevDegree d' k = t := by
                  obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr
                    (show k ≠ 0 by intro h; simp [h] at hk_high)
                  rw [prevDegree_succ]
                  exact hd_eq_t _ (by
                    simp only [Fin.val_castSucc]
                    have : r + 1 ≤ j.1 + 1 := hk_high
                    omega)
                have hterms : ∀ i ∈ Finset.Ici k,
                    (1 : ℝ) / (2 : ℝ) ^ ((d' i : ℤ) - (prevDegree d' k : ℤ)) = 1 := by
                  intro i hi
                  have hik : k ≤ i := Finset.mem_Ici.mp hi
                  have hik' : k.1 ≤ i.1 := hik
                  have hdi : d' i = t := hd_eq_t i.castSucc (by simp; omega)
                  rw [hdi, hp_t, sub_self, zpow_zero, div_one]
                rw [Finset.sum_congr rfl hterms, tail_sum_eq_const_mul, mul_one]
                have hge1 : 1 ≤ m'' + 2 - k.1 := by omega
                exact_mod_cast hge1
              · have hk_le : k.1 ≤ r := by omega
                let kBig : Fin n := k.castSucc
                have hp_eq : prevDegree d' k = prevDegree d kBig := by
                  induction k using Fin.cases with
                  | zero => simp [kBig]
                  | succ j =>
                    have hkBig : kBig = j.castSucc.succ := by ext; simp [kBig]
                    rw [prevDegree_succ, hkBig, prevDegree_succ]
                let p := prevDegree d kBig
                have hp_lt_t : p < t := by
                  induction k using Fin.cases with
                  | zero =>
                    have hp0 : p = 0 := by simp [p, kBig]
                    omega
                  | succ j =>
                    have hkBig : kBig = j.castSucc.succ := by ext; simp [kBig]
                    have hpj : p = d j.castSucc.castSucc := by
                      simp [p, hkBig]
                    have hj_lt : j.1 < r := by
                      have : j.1 + 1 ≤ r := hk_le
                      omega
                    rw [hpj]
                    exact (hr_iff j.castSucc.castSucc).mpr (by simpa using hj_lt)
                have hsum_big := hsum kBig
                have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (t - p) := by positivity
                have hmul := mul_le_mul_of_nonneg_left hsum_big hpow_pos.le
                rw [mul_one, Finset.mul_sum] at hmul
                have hterm_eq : ∀ i ∈ Finset.Ici kBig,
                    (2 : ℝ) ^ (t - p) * ((1 : ℝ) / (2 : ℝ) ^ ((d i : ℤ) - (p : ℤ))) =
                      ((2 ^ (t - d i) : ℕ) : ℝ) := by
                  intro i hi
                  have hle_t : d i ≤ t := hmono (show i ≤ lastFin by change i.1 ≤ n - 1; omega)
                  have hle_p : p ≤ d i := prevDegree_le_of_monotone hmono (Finset.mem_Ici.mp hi)
                  have hpow1 : (2 : ℝ) ^ ((d i : ℤ) - (p : ℤ)) = (2 : ℝ) ^ (d i - p) := by
                    rw [← zpow_natCast, Nat.cast_sub hle_p]
                  rw [hpow1, mul_one_div, div_eq_iff (by positivity)]
                  rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_add]
                  congr 1
                  omega
                rw [Finset.sum_congr rfl hterm_eq] at hmul
                have hnat_le : 2 ^ (t - p) ≤ ∑ i ∈ Finset.Ici kBig, 2 ^ (t - d i) := by
                  have hmul' : ((2 ^ (t - p) : ℕ) : ℝ) ≤
                      ((∑ i ∈ Finset.Ici kBig, 2 ^ (t - d i) : ℕ) : ℝ) := by
                    simpa [Nat.cast_sum] using hmul
                  exact_mod_cast hmul'
                have hlhs_even : Even (2 ^ (t - p)) := by
                  rw [Nat.even_pow]
                  exact ⟨even_two, by omega⟩
                have hrhs_odd : Odd (∑ i ∈ Finset.Ici kBig, 2 ^ (t - d i)) := by
                  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Ici kBig)
                    (fun i : Fin n ↦ i.1 < r)]
                  have hev_low : Even (∑ i ∈ (Finset.Ici kBig).filter (fun i : Fin n ↦ i.1 < r),
                      2 ^ (t - d i)) := by
                    refine sum_two_pow_even_of_forall_pos _ _ fun i hi ↦ ?_
                    have hir : i.1 < r := (Finset.mem_filter.mp hi).2
                    have hlt := (hr_iff i).mpr hir
                    omega
                  have hhigh_eq : ∑ i ∈ (Finset.Ici kBig).filter (fun i : Fin n ↦ ¬ i.1 < r),
                      2 ^ (t - d i) = n - r := by
                    let rBig : Fin n := ⟨r, by omega⟩
                    have hfilt_eq : (Finset.Ici kBig).filter (fun i : Fin n ↦ ¬ i.1 < r) =
                        Finset.Ici rBig := by
                      ext i
                      simp only [Finset.mem_filter, Finset.mem_Ici, Fin.le_def, not_lt,
                        rBig, kBig, Fin.val_castSucc]
                      omega
                    rw [hfilt_eq]
                    have hones : ∀ i ∈ Finset.Ici rBig, 2 ^ (t - d i) = 1 := by
                      intro i hi
                      have hge : rBig ≤ i := Finset.mem_Ici.mp hi
                      rw [hd_eq_t i hge, Nat.sub_self, pow_zero]
                    rw [Finset.sum_congr rfl hones, Finset.sum_const, Fin.card_Ici, smul_eq_mul,
                      mul_one]
                  rw [hhigh_eq]
                  exact Even.add_odd hev_low hodd
                have hnat_strict : 2 ^ (t - p) + 1 ≤ ∑ i ∈ Finset.Ici kBig, 2 ^ (t - d i) :=
                  odd_ge_even_add_one hrhs_odd hlhs_even hnat_le
                have hlast_mem : lastFin ∈ Finset.Ici kBig := by
                  simp only [Finset.mem_Ici, Fin.le_def, lastFin, kBig, Fin.val_castSucc]
                  omega
                have hpeel : ∑ i ∈ Finset.Ici kBig, 2 ^ (t - d i) =
                    (∑ i ∈ Finset.Ici k, 2 ^ (t - d' i)) + 1 := by
                  rw [← Finset.add_sum_erase _ _ hlast_mem, add_comm]
                  have hlast_val : 2 ^ (t - d lastFin) = 1 := by
                    simp [t]
                  rw [hlast_val]
                  congr 1
                  symm
                  refine Finset.sum_nbij Fin.castSucc ?_ ?_ ?_ ?_
                  · intro i hi
                    rw [Finset.mem_erase, Finset.mem_Ici]
                    refine ⟨fun h ↦ by
                      have := congrArg Fin.val h
                      simp only [Fin.val_castSucc, lastFin, n] at this
                      omega, ?_⟩
                    exact Fin.castSucc_le_castSucc_iff.mpr (Finset.mem_Ici.mp hi)
                  · intro a _ b _ hab; exact Fin.castSucc_injective _ hab
                  · intro j hj
                    rw [Finset.mem_coe, Finset.mem_erase, Finset.mem_Ici] at hj
                    have hjne : j ≠ lastFin := hj.1
                    have hjge : kBig ≤ j := hj.2
                    have hjlt : j.1 < m'' + 2 := by
                      have : j.1 ≠ n - 1 := fun h ↦ hjne (Fin.ext h)
                      omega
                    refine ⟨⟨j.1, hjlt⟩, Finset.mem_coe.mpr (Finset.mem_Ici.mpr ?_), by ext; rfl⟩
                    exact hjge
                  · intro _ _; rfl
                have hnat_d' : 2 ^ (t - p) ≤ ∑ i ∈ Finset.Ici k, 2 ^ (t - d' i) := by omega
                have hreal_d' : (2 : ℝ) ^ (t - p) ≤
                    ∑ i ∈ Finset.Ici k, ((2 ^ (t - d' i) : ℕ) : ℝ) := by
                  have h' : ((2 ^ (t - p) : ℕ) : ℝ) ≤
                      ((∑ i ∈ Finset.Ici k, 2 ^ (t - d' i) : ℕ) : ℝ) := by
                    exact_mod_cast hnat_d'
                  simpa [Nat.cast_sum] using h'
                have hdiv_d' : (1 : ℝ) ≤
                    ∑ i ∈ Finset.Ici k, ((2 ^ (t - d' i) : ℕ) : ℝ) / (2 : ℝ) ^ (t - p) := by
                  have hsum_div :
                      ∑ i ∈ Finset.Ici k, ((2 ^ (t - d' i) : ℕ) : ℝ) / (2 : ℝ) ^ (t - p) =
                        (∑ i ∈ Finset.Ici k, ((2 ^ (t - d' i) : ℕ) : ℝ)) / (2 : ℝ) ^ (t - p) := by
                    simp only [div_eq_mul_inv, Finset.sum_mul]
                  rw [hsum_div, one_le_div hpow_pos]
                  exact hreal_d'
                rw [hp_eq]
                refine hdiv_d'.trans_eq (Finset.sum_congr rfl fun i hi ↦ ?_)
                have hle_t : d' i ≤ t := hmono (show i.castSucc ≤ lastFin by
                  change i.1 ≤ n - 1; omega)
                have hle_p : p ≤ d' i := by
                  change prevDegree d kBig ≤ d' i
                  rw [← hp_eq]
                  exact prevDegree_le_of_monotone hd'_mono (Finset.mem_Ici.mp hi)
                have hpow1 : (2 : ℝ) ^ ((d' i : ℤ) - (p : ℤ)) = (2 : ℝ) ^ (d' i - p) := by
                  rw [← zpow_natCast, Nat.cast_sub hle_p]
                rw [hpow1, Nat.cast_pow, Nat.cast_ofNat,
                  div_eq_div_iff (by positivity) (by positivity), one_mul, ← pow_add]
                congr 1
                omega
            have hvalid' : IsValidColorDegreeSeq d' := ih d' hd'_pos hd'_mono hd'_sum
            rw [← hd'_dup]
            exact isValidColorDegreeSeq_duplicate_same (by omega) hvalid' (Fin.last (m'' + 1))

/-- **Full Characterization of Gallai Color Degree Sequences** (combining `thm:mainA` and
`thm:mainB`): for `n ≥ 2` and a non-decreasing sequence `d : Fin n → ℕ`, `d` arises as the color
degree sequence of a Gallai coloring of `Kₙ` if and only if every `d i` is positive and
`∑ i ∈ Finset.Ici k, 1 / 2 ^ ((d i : ℤ) - (prevDegree d k : ℤ)) ≥ 1` holds for all `k : Fin n`. -/
theorem isValidColorDegreeSeq_iff_tail_sum {n : ℕ} (hn : 2 ≤ n) {d : Fin n → ℕ}
    (hmono : Monotone d) :
    IsValidColorDegreeSeq d ↔
      (∀ i : Fin n, 0 < d i) ∧
      ∀ k : Fin n,
        (1 : ℝ) ≤ ∑ i ∈ Finset.Ici k,
          (1 : ℝ) / (2 : ℝ) ^ ((d i : ℤ) - (prevDegree d k : ℤ)) := by
  constructor
  · intro hd
    obtain ⟨C, hC, hdeg⟩ := isValidColorDegreeSeq_iff.mp hd
    have hmonoC : Monotone C.colorDegree := by
      intro a b hab
      rw [hdeg a, hdeg b]
      exact hmono hab
    refine ⟨fun i ↦ ?_, fun k ↦ ?_⟩
    · rw [← hdeg i]
      exact colorDegree_pos_of_two_le (by simpa using hn) C i
    · have h := tail_sum_inv_two_pow_ge_one hC hmonoC k
      have hfun : C.colorDegree = d := funext hdeg
      rwa [hfun] at h
  · rintro ⟨hpos, hsum⟩
    exact isValidColorDegreeSeq_of_tail_sum_ge_one d hpos hmono hsum

end Sufficiency

section ErrataAndNonVacuity

private lemma tail_sum_fin4_of (d : Fin 4 → ℕ)
    (h0 : (1 : ℝ) ≤ (1 : ℝ) / (2 : ℝ) ^ (d 0 : ℤ) + (1 : ℝ) / (2 : ℝ) ^ (d 1 : ℤ) +
      (1 : ℝ) / (2 : ℝ) ^ (d 2 : ℤ) + (1 : ℝ) / (2 : ℝ) ^ (d 3 : ℤ))
    (h1 : (1 : ℝ) ≤ (1 : ℝ) / (2 : ℝ) ^ ((d 1 : ℤ) - (d 0 : ℤ)) +
      (1 : ℝ) / (2 : ℝ) ^ ((d 2 : ℤ) - (d 0 : ℤ)) +
      (1 : ℝ) / (2 : ℝ) ^ ((d 3 : ℤ) - (d 0 : ℤ)))
    (h2 : (1 : ℝ) ≤ (1 : ℝ) / (2 : ℝ) ^ ((d 2 : ℤ) - (d 1 : ℤ)) +
      (1 : ℝ) / (2 : ℝ) ^ ((d 3 : ℤ) - (d 1 : ℤ)))
    (h3 : (1 : ℝ) ≤ (1 : ℝ) / (2 : ℝ) ^ ((d 3 : ℤ) - (d 2 : ℤ))) :
    ∀ k : Fin 4,
      (1 : ℝ) ≤ ∑ i ∈ Finset.Ici k,
        (1 : ℝ) / (2 : ℝ) ^ ((d i : ℤ) - (prevDegree d k : ℤ)) := by
  intro k
  fin_cases k
  · have hIci : Finset.Ici (0 : Fin 4) = Finset.univ := by ext i; simp
    simpa [hIci, Fin.sum_univ_four] using h0
  · have hIci : Finset.Ici (1 : Fin 4) = {1, 2, 3} := by ext i; fin_cases i <;> decide
    have hp : prevDegree d 1 = d 0 := by simpa using prevDegree_succ d 0
    simpa [hIci, hp, add_assoc] using h1
  · have hIci : Finset.Ici (2 : Fin 4) = {2, 3} := by ext i; fin_cases i <;> decide
    have hp : prevDegree d 2 = d 1 := by simpa using prevDegree_succ d 1
    simpa [hIci, hp] using h2
  · have hIci : Finset.Ici (3 : Fin 4) = {3} := by ext i; fin_cases i <;> decide
    have hp : prevDegree d 3 = d 2 := by simpa using prevDegree_succ d 2
    simpa [hIci, hp] using h3

/-- **Counterexample for the even-`m` reduction step in the proof of `thm:mainB` when `t = 1`**:
for `n = 4` and `d = (1, 1, 1, 1)`, all hypotheses of `thm:mainB` hold (with `t = 1` and `m = 4`
even), yet the reduced sequence `(0, 1, 1)` for `K₃` claimed in the proof is not valid. -/
theorem erratum_mainB_even_m_t1_counterexample :
    let d : Fin 4 → ℕ := ![1, 1, 1, 1]
    (∀ i : Fin 4, 0 < d i) ∧
    Monotone d ∧
    (∀ k : Fin 4,
      (1 : ℝ) ≤ ∑ i ∈ Finset.Ici k,
        (1 : ℝ) / (2 : ℝ) ^ ((d i : ℤ) - (prevDegree d k : ℤ))) ∧
    ¬ IsValidColorDegreeSeq (![0, 1, 1] : Fin 3 → ℕ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> decide
  · intro a b hab; fin_cases a <;> fin_cases b <;> simp_all
  · exact tail_sum_fin4_of (![1, 1, 1, 1] : Fin 4 → ℕ)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · intro h
    obtain ⟨C, _, hdeg⟩ := isValidColorDegreeSeq_iff.mp h
    have hpos := colorDegree_pos_of_two_le (show 2 ≤ Fintype.card (Fin 3) by simp) C 0
    have h0 := hdeg 0
    simp at h0
    omega

/-- **Intended-domain non-vacuity check**: the sequence `(1, 2, 3, 3)` on `K₄` satisfies all
hypotheses of `thm:mainB` and is realized by a genuine 3-color Gallai coloring of `K₄` with
non-constant color degrees. -/
theorem nonvacuity_fin_four_three_colors :
    let d : Fin 4 → ℕ := ![1, 2, 3, 3]
    (∀ i : Fin 4, 0 < d i) ∧
    Monotone d ∧
    (∀ k : Fin 4,
      (1 : ℝ) ≤ ∑ i ∈ Finset.Ici k,
        (1 : ℝ) / (2 : ℝ) ^ ((d i : ℤ) - (prevDegree d k : ℤ))) ∧
    IsValidColorDegreeSeq d := by
  have hpos : ∀ i : Fin 4, 0 < (![1, 2, 3, 3] : Fin 4 → ℕ) i := by
    intro i; fin_cases i <;> decide
  have hmono : Monotone (![1, 2, 3, 3] : Fin 4 → ℕ) := by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp_all
  have hsum := tail_sum_fin4_of (![1, 2, 3, 3] : Fin 4 → ℕ)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hpos, hmono, hsum, isValidColorDegreeSeq_of_tail_sum_ge_one _ hpos hmono hsum⟩

end ErrataAndNonVacuity

end Papers.arxiv_2304_14579
