module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sándor Z. Kiss, Csaba Sándor, Quan-Hui
   Yang, "On monotone increasing representation functions", arXiv:2303.01314,
   https://arxiv.org/abs/2303.01314. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.OrderedRep
public import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Upper Bound on the 3-Fold Ordered Representation Function

This module formalizes the L-shaped partition upper bound on the 3-fold ordered representation
function `Set.orderedRep A 3 n` in terms of the counting function `A.natCount n`, its real-valued
form with fractional part, the derived `k`-fold bound for `k ≥ 3`, and the sharpness equality for
initial intervals `Set.Iic m` at `n = ⌊3m / 2⌋`, all under standard Lean axioms.
-/

namespace Papers.arxiv_2303_01314

private lemma sum_range_two_mul_add_one (r : ℕ) :
    ∑ k ∈ Finset.range r, (2 * k + 1) = r ^ 2 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, ih]
    ring

private lemma sum_range_min_odd_eq (m : ℕ) :
    ∑ i ∈ Finset.range m, min (2 * m - 2 * i - 1) m = m * (m / 2) + (m - m / 2) ^ 2 := by
  rw [← Finset.sum_range_add_sum_Ico _ (Nat.div_le_self m 2)]
  have hleft : ∑ i ∈ Finset.range (m / 2), min (2 * m - 2 * i - 1) m = m * (m / 2) := by
    have hcongr : ∀ i ∈ Finset.range (m / 2), min (2 * m - 2 * i - 1) m = m := by
      intro i hi
      rw [Finset.mem_range] at hi
      exact min_eq_right (by omega)
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]
  have hright : ∑ i ∈ Finset.Ico (m / 2) m, min (2 * m - 2 * i - 1) m = (m - m / 2) ^ 2 := by
    rw [← sum_range_two_mul_add_one (m - m / 2)]
    refine Finset.sum_bij (fun i _ ↦ m - 1 - i) ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_Ico] at hi
      rw [Finset.mem_range]
      omega
    · intro i₁ hi₁ i₂ hi₂ heq
      rw [Finset.mem_Ico] at hi₁ hi₂
      omega
    · intro k hk
      rw [Finset.mem_range] at hk
      refine ⟨m - 1 - k, ?_, by omega⟩
      rw [Finset.mem_Ico]
      omega
    · intro i hi
      rw [Finset.mem_Ico] at hi
      have hmin : min (2 * m - 2 * i - 1) m = 2 * m - 2 * i - 1 := min_eq_left (by omega)
      rw [hmin]
      omega
  rw [hleft, hright]

private lemma nat_bound_eq_real (m : ℕ) :
    ((m * (m / 2) + (m - m / 2) ^ 2 : ℕ) : ℝ) =
      (3 / 4 : ℝ) * (m : ℝ) ^ 2 + Int.fract ((m : ℝ) ^ 2 / 4) := by
  rcases Nat.even_or_odd' m with ⟨q, rfl | rfl⟩
  · have hdiv : 2 * q / 2 = q := by omega
    have hsub : 2 * q - q = q := by omega
    rw [hdiv, hsub]
    have hsq : ((2 * q : ℕ) : ℝ) ^ 2 / 4 = ((q ^ 2 : ℤ) : ℝ) := by
      push_cast
      ring
    rw [hsq, Int.fract_intCast]
    push_cast
    ring
  · have hdiv : (2 * q + 1) / 2 = q := by omega
    have hsub : 2 * q + 1 - q = q + 1 := by omega
    rw [hdiv, hsub]
    have hsq : ((2 * q + 1 : ℕ) : ℝ) ^ 2 / 4 = (((q ^ 2 + q : ℕ) : ℤ) : ℝ) + (1 / 4 : ℝ) := by
      push_cast
      ring
    have hfract : Int.fract (1 / 4 : ℝ) = 1 / 4 :=
      Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩
    rw [hsq, Int.fract_intCast_add, hfract]
    push_cast
    ring

private lemma fract_sq_div_four_le_quarter (m : ℕ) :
    Int.fract ((m : ℝ) ^ 2 / 4) ≤ 1 / 4 := by
  rcases Nat.even_or_odd' m with ⟨q, rfl | rfl⟩
  · have hsq : ((2 * q : ℕ) : ℝ) ^ 2 / 4 = ((q ^ 2 : ℤ) : ℝ) := by
      push_cast
      ring
    rw [hsq, Int.fract_intCast]
    norm_num
  · have hsq : ((2 * q + 1 : ℕ) : ℝ) ^ 2 / 4 = (((q ^ 2 + q : ℕ) : ℤ) : ℝ) + (1 / 4 : ℝ) := by
      push_cast
      ring
    rw [hsq, Int.fract_intCast_add, Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩]

private lemma sum_orderedRep_le_natCount_pow (A : Set ℕ) (j n : ℕ) :
    ∑ u ∈ Finset.range (n + 1), Set.orderedRep A j u ≤ A.natCount n ^ j := by
  classical
  let S : Finset ℕ := (Finset.Iic n).filter (· ∈ A)
  let P : Finset (Fin j → ℕ) := Fintype.piFinset fun _ : Fin j ↦ S
  let F : Finset (Fin j → ℕ) := P.filter fun f ↦ ∑ i, f i ≤ n
  have hsum :
      ∑ u ∈ Finset.range (n + 1), Set.orderedRep A j u = F.card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun f ↦ ∑ i, f i) (t := Finset.range (n + 1))]
    · refine Finset.sum_congr rfl fun u hu ↦ ?_
      rw [Finset.mem_range] at hu
      rw [Set.orderedRep_eq_card_filter]
      congr 1
      ext f
      simp only [F, P, S, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Iic]
      constructor
      · intro ⟨hf, hsum⟩
        refine ⟨⟨fun i ↦ ⟨le_trans (hf i).1 (by omega), (hf i).2⟩, by omega⟩, hsum⟩
      · intro ⟨⟨hf, _⟩, hsum⟩
        refine ⟨fun i ↦ ⟨?_, (hf i).2⟩, hsum⟩
        have hle : f i ≤ ∑ r : Fin j, f r :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
        omega
    · intro f hf
      simp only [F, Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hf ⊢
      omega
  rw [hsum, Set.natCount_eq_card_filter]
  calc
    F.card ≤ P.card := Finset.card_filter_le _ _
    _ = S.card ^ j := by simp [P]

private lemma orderedRep_Iic_three_sharp_nat (m : ℕ) :
    Set.orderedRep (Set.Iic m) 3 (3 * m / 2) =
      (m + 1) * ((m + 1) / 2) + ((m + 1) - (m + 1) / 2) ^ 2 := by
  classical
  set n : ℕ := 3 * m / 2
  let All : Finset (Fin 3 → ℕ) :=
    (Fintype.piFinset fun _ : Fin 3 ↦ Finset.Iic n).filter fun f ↦ ∑ i, f i = n
  let Good : Finset (Fin 3 → ℕ) := All.filter fun f ↦ ∀ i, f i ≤ m
  let Bad : Fin 3 → Finset (Fin 3 → ℕ) := fun j ↦ All.filter fun f ↦ m < f j
  have hAll_card : All.card = (n + 2).choose 2 := by
    have h1 := Set.orderedRep_eq_card_filter (Set.univ : Set ℕ) 3 n
    have h2 := Set.orderedRep_univ 3 (by omega) n
    have hfilt : (Finset.Iic n).filter (· ∈ (Set.univ : Set ℕ)) = Finset.Iic n := by
      ext x
      simp
    simpa [All, hfilt] using h1.symm.trans h2
  have hGood_card : Good.card = Set.orderedRep (Set.Iic m) 3 n := by
    rw [Set.orderedRep_eq_card_filter]
    congr 1
    ext f
    simp only [Good, All, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Iic, Set.mem_Iic]
    constructor
    · intro ⟨⟨hfn, hsum⟩, hfm⟩
      exact ⟨fun i ↦ ⟨hfn i, hfm i⟩, hsum⟩
    · intro ⟨hfi, hsum⟩
      exact ⟨⟨fun i ↦ (hfi i).1, hsum⟩, fun i ↦ (hfi i).2⟩
  have hdisj_GB : ∀ j : Fin 3, Disjoint Good (Bad j) := by
    intro j
    rw [Finset.disjoint_left]
    intro f hfG hfB
    simp only [Good, Bad, Finset.mem_filter] at hfG hfB
    have := hfG.2 j
    omega
  have hdisj_BB : ∀ j₁ j₂ : Fin 3, j₁ ≠ j₂ → Disjoint (Bad j₁) (Bad j₂) := by
    intro j₁ j₂ hne
    rw [Finset.disjoint_left]
    intro f h₁ h₂
    simp only [Bad, All, Finset.mem_filter] at h₁ h₂
    have hsum_le : f j₁ + f j₂ ≤ ∑ i : Fin 3, f i := by
      rw [← Finset.sum_pair hne]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ ↦ Nat.zero_le _)
    have h1 := h₁.2
    have h2 := h₂.2
    have hsum := h₁.1.2
    omega
  have hunion : All = Good ∪ (Bad 0 ∪ (Bad 1 ∪ Bad 2)) := by
    ext f
    simp only [Good, Bad, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hf
      by_cases h : ∀ i : Fin 3, f i ≤ m
      · exact Or.inl ⟨hf, h⟩
      · push Not at h
        rcases h with ⟨j, hj⟩
        fin_cases j
        · exact Or.inr (Or.inl ⟨hf, hj⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨hf, hj⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨hf, hj⟩))
    · rintro (⟨hf, _⟩ | ⟨hf, _⟩ | ⟨hf, _⟩ | ⟨hf, _⟩) <;> exact hf
  have hpart : All.card = Good.card + (Bad 0).card + (Bad 1).card + (Bad 2).card := by
    have hd12 : Disjoint (Bad 1) (Bad 2) := hdisj_BB 1 2 (by decide)
    have hd012 : Disjoint (Bad 0) (Bad 1 ∪ Bad 2) :=
      Finset.disjoint_union_right.mpr ⟨hdisj_BB 0 1 (by decide), hdisj_BB 0 2 (by decide)⟩
    have hdG : Disjoint Good (Bad 0 ∪ (Bad 1 ∪ Bad 2)) :=
      Finset.disjoint_union_right.mpr
        ⟨hdisj_GB 0, Finset.disjoint_union_right.mpr ⟨hdisj_GB 1, hdisj_GB 2⟩⟩
    rw [hunion, Finset.card_union_of_disjoint hdG, Finset.card_union_of_disjoint hd012,
      Finset.card_union_of_disjoint hd12]
    omega
  have hBad_card : ∀ j : Fin 3, (Bad j).card = (n - m + 1).choose 2 := by
    intro j
    by_cases hmn : m + 1 ≤ n
    · set r : ℕ := n - (m + 1)
      have hr_eq : r + 2 = n - m + 1 := by omega
      let Ref : Finset (Fin 3 → ℕ) :=
        (Fintype.piFinset fun _ : Fin 3 ↦ Finset.Iic r).filter fun g ↦ ∑ i, g i = r
      have hRef_card : Ref.card = (r + 2).choose 2 := by
        have h1 := Set.orderedRep_eq_card_filter (Set.univ : Set ℕ) 3 r
        have h2 := Set.orderedRep_univ 3 (by omega) r
        have hfilt : (Finset.Iic r).filter (· ∈ (Set.univ : Set ℕ)) = Finset.Iic r := by
          ext x
          simp
        simpa [Ref, hfilt] using h1.symm.trans h2
      have hbij : (Bad j).card = Ref.card := by
        refine Finset.card_bij (fun f _ ↦ Function.update f j (f j - (m + 1))) ?_ ?_ ?_
        · intro f hf
          simp only [Bad, All, Ref, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Iic]
            at hf ⊢
          have hfj : m + 1 ≤ f j := hf.2
          have hsum_upd : ∑ i : Fin 3, Function.update f j (f j - (m + 1)) i = r := by
            have hadd :
                (∑ i : Fin 3, Function.update f j (f j - (m + 1)) i) + (m + 1) =
                  ∑ i : Fin 3, f i := by
              rw [Finset.sum_update_of_mem (Finset.mem_univ j), Finset.sdiff_singleton_eq_erase]
              have hsplit := Finset.add_sum_erase Finset.univ f (Finset.mem_univ j)
              omega
            omega
          refine ⟨fun i ↦ ?_, hsum_upd⟩
          have hle : Function.update f j (f j - (m + 1)) i ≤
              ∑ t : Fin 3, Function.update f j (f j - (m + 1)) t :=
            Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
          omega
        · intro f₁ hf₁ f₂ hf₂ heq
          simp only [Bad, Finset.mem_filter] at hf₁ hf₂
          ext i
          by_cases hi : i = j
          · subst hi
            have h := congrFun heq i
            simp only [Function.update_self] at h
            omega
          · have h := congrFun heq i
            simpa [Function.update_of_ne hi] using h
        · intro g hg
          simp only [Ref, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Iic] at hg
          refine ⟨Function.update g j (g j + (m + 1)), ?_, ?_⟩
          · simp only [Bad, All, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Iic]
            have hsum_upd : ∑ i : Fin 3, Function.update g j (g j + (m + 1)) i = n := by
              rw [Finset.sum_update_of_mem (Finset.mem_univ j), Finset.sdiff_singleton_eq_erase]
              have hsplit := Finset.add_sum_erase Finset.univ g (Finset.mem_univ j)
              omega
            refine ⟨⟨fun i ↦ ?_, hsum_upd⟩, ?_⟩
            · have hle : Function.update g j (g j + (m + 1)) i ≤
                  ∑ t : Fin 3, Function.update g j (g j + (m + 1)) t :=
                Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
              omega
            · simp only [Function.update_self]
              omega
          · ext i
            by_cases hi : i = j
            · subst hi
              simp
            · simp [Function.update_of_ne hi]
      rw [hbij, hRef_card, hr_eq]
    · have hempty : Bad j = ∅ := by
        ext f
        simp only [Bad, All, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Iic,
          Finset.notMem_empty, iff_false]
        rintro ⟨⟨hfn, _⟩, hfj⟩
        have := hfn j
        omega
      have hle1 : n - m + 1 ≤ 1 := by omega
      rw [hempty, Finset.card_empty]
      exact (Nat.choose_eq_zero_of_lt (by omega)).symm
  have hmain : Good.card + 3 * (n - m + 1).choose 2 = (n + 2).choose 2 := by
    rw [hAll_card, hBad_card 0, hBad_card 1, hBad_card 2] at hpart
    omega
  have htwo : ∀ k : ℕ, 2 * k.choose 2 = k * (k - 1) := fun k ↦ by
    rw [Nat.choose_two_right]
    have heven : 2 ∣ k * (k - 1) := Nat.even_mul_pred_self k |>.two_dvd
    exact Nat.mul_div_cancel' heven
  have h2main : 2 * Good.card + 3 * ((n - m + 1) * (n - m)) = (n + 2) * (n + 1) := by
    have h1 : 2 * (n - m + 1).choose 2 = (n - m + 1) * (n - m) := by
      simpa using htwo (n - m + 1)
    have h2 : 2 * (n + 2).choose 2 = (n + 2) * (n + 1) := by
      simpa using htwo (n + 2)
    omega
  rw [← hGood_card]
  rcases Nat.even_or_odd' m with ⟨q, rfl | rfl⟩
  · have hn : n = 3 * q := by omega
    have hdiv : (2 * q + 1) / 2 = q := by omega
    have hsub : 2 * q + 1 - q = q + 1 := by omega
    rw [hn] at h2main
    rw [hdiv, hsub]
    have hnm : 3 * q - 2 * q = q := by omega
    rw [hnm] at h2main
    nlinarith
  · have hn : n = 3 * q + 1 := by omega
    have hdiv : (2 * q + 1 + 1) / 2 = q + 1 := by omega
    have hsub : 2 * q + 1 + 1 - (q + 1) = q + 1 := by omega
    rw [hn] at h2main
    rw [hdiv, hsub]
    have hnm : 3 * q + 1 - (2 * q + 1) = q := by omega
    rw [hnm] at h2main
    nlinarith

public section

/-- Combinatorial upper bound on the 3-fold ordered representation function of a set of natural
numbers in terms of its counting function, obtained by partitioning pairs into L-shaped slices. -/
theorem lemma_2_2_nat (A : Set ℕ) (n : ℕ) :
    Set.orderedRep A 3 n ≤
      A.natCount n * (A.natCount n / 2) + (A.natCount n - A.natCount n / 2) ^ 2 := by
  classical
  let S : Finset ℕ := (Finset.Iic n).filter (· ∈ A)
  set m : ℕ := S.card
  have hm : A.natCount n = m := Set.natCount_eq_card_filter A n
  rw [hm]
  let a : Fin m ↪o ℕ := S.orderEmbOfFin rfl
  let T : Finset (Fin m × Fin m × Fin m) :=
    Finset.univ.filter fun t ↦ a t.1 + a t.2.1 + a t.2.2 = n
  have hrep_eq : Set.orderedRep A 3 n = T.card := by
    rw [Set.orderedRep_eq_card_filter]
    symm
    refine Finset.card_bij (fun t _ ↦ ![a t.1, a t.2.1, a t.2.2]) ?_ ?_ ?_
    · intro t ht
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at ht
      simp only [Finset.mem_filter, Fintype.mem_piFinset]
      refine ⟨fun i ↦ ?_, ?_⟩
      · fin_cases i <;> exact Finset.mem_filter.mp (Finset.orderEmbOfFin_mem S rfl _)
      · simpa [Fin.sum_univ_three, add_assoc] using ht
    · intro t₁ _ t₂ _ heq
      have h0 : a t₁.1 = a t₂.1 := by simpa using congrFun heq 0
      have h1 : a t₁.2.1 = a t₂.2.1 := by simpa using congrFun heq 1
      have h2 : a t₁.2.2 = a t₂.2.2 := by simpa using congrFun heq 2
      exact Prod.ext (a.injective h0) (Prod.ext (a.injective h1) (a.injective h2))
    · intro f hf
      simp only [Finset.mem_filter, Fintype.mem_piFinset] at hf
      have hrange : ∀ i : Fin 3, ∃ j : Fin m, a j = f i := by
        intro i
        have hmem : f i ∈ Set.range a := by
          rw [Finset.range_orderEmbOfFin S rfl]
          exact Finset.mem_coe.mpr (Finset.mem_filter.mpr (hf.1 i))
        exact hmem
      rcases hrange 0 with ⟨j₀, hj₀⟩
      rcases hrange 1 with ⟨j₁, hj₁⟩
      rcases hrange 2 with ⟨j₂, hj₂⟩
      refine ⟨(j₀, j₁, j₂), ?_, ?_⟩
      · simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
        have hsum : f 0 + f 1 + f 2 = n := by
          simpa [Fin.sum_univ_three, add_assoc] using hf.2
        omega
      · ext i
        fin_cases i <;> simp [hj₀, hj₁, hj₂]
  let idx : Fin m × Fin m → Fin m := fun p ↦
    if h : p.1.1 + p.2.1 < m then p.1 else ⟨m - 1 - p.2.1, by omega⟩
  have hL_mem : ∀ (i : Fin m) (p : Fin m × Fin m),
      idx p = i → (p.1 = i ∧ p.2.1 < m - i.1) ∨ (i.1 < p.1.1 ∧ p.2.1 = m - 1 - i.1) := by
    intro i p hp
    dsimp only [idx] at hp
    split_ifs at hp with hlt
    · exact Or.inl ⟨hp, by omega⟩
    · have hval : m - 1 - p.2.1 = i.1 := congrArg Fin.val hp
      exact Or.inr ⟨by omega, by omega⟩
  have hsum_inj : ∀ (i : Fin m) {p₁ p₂ : Fin m × Fin m},
      idx p₁ = i → idx p₂ = i → a p₁.1 + a p₁.2 = a p₂.1 + a p₂.2 → p₁ = p₂ := by
    intro i p₁ p₂ h₁ h₂ heq
    rcases hL_mem i p₁ h₁ with ⟨hr₁, hc₁⟩ | ⟨hr₁, hc₁⟩ <;>
      rcases hL_mem i p₂ h₂ with ⟨hr₂, hc₂⟩ | ⟨hr₂, hc₂⟩
    · have h2 : a p₁.2 = a p₂.2 := by rw [hr₁, hr₂] at heq; omega
      exact Prod.ext (hr₁.trans hr₂.symm) (a.injective h2)
    · have hlt1 : a p₁.1 < a p₂.1 := a.strictMono (by rw [hr₁]; exact hr₂)
      have hle2 : a p₁.2 ≤ a p₂.2 :=
        a.monotone (show p₁.2 ≤ p₂.2 from Fin.le_def.mpr (by omega))
      omega
    · have hlt1 : a p₂.1 < a p₁.1 := a.strictMono (by rw [hr₂]; exact hr₁)
      have hle2 : a p₂.2 ≤ a p₁.2 :=
        a.monotone (show p₂.2 ≤ p₁.2 from Fin.le_def.mpr (by omega))
      omega
    · have hc : p₁.2 = p₂.2 := Fin.ext (by omega)
      have h1 : a p₁.1 = a p₂.1 := by rw [hc] at heq; omega
      exact Prod.ext (a.injective h1) hc
  have hfiber_le : ∀ i : Fin m,
      (T.filter fun t ↦ idx (t.1, t.2.1) = i).card ≤ min (2 * m - 2 * i.1 - 1) m := by
    intro i
    apply le_min
    · let L : Finset (Fin m × Fin m) := Finset.univ.filter fun p ↦ idx p = i
      have hT_le_L : (T.filter fun t ↦ idx (t.1, t.2.1) = i).card ≤ L.card := by
        refine Finset.card_le_card_of_injOn (fun t ↦ (t.1, t.2.1)) ?_ ?_
        · intro t ht
          simp only [Finset.mem_coe, Finset.mem_filter, L, Finset.mem_univ, true_and] at ht ⊢
          exact ht.2
        · intro t₁ ht₁ t₂ ht₂ heq
          simp only [T, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
          dsimp only at heq
          rcases Prod.mk.inj heq with ⟨h1, h2⟩
          have ha3 : a t₁.2.2 = a t₂.2.2 := by rw [h1, h2] at ht₁; omega
          exact Prod.ext h1 (Prod.ext h2 (a.injective ha3))
      have hL_le : L.card ≤ (Finset.range (2 * m - 2 * i.1 - 1)).card := by
        let φ : Fin m × Fin m → ℕ := fun p ↦
          if p.1 = i then p.2.1 else (m - i.1) + (p.1.1 - i.1 - 1)
        have hφ_eq : ∀ p : Fin m × Fin m, p.1 = i → φ p = p.2.1 := fun p hr ↦ by
          simp [φ, hr]
        have hφ_ne : ∀ p : Fin m × Fin m, i.1 < p.1.1 →
            φ p = (m - i.1) + (p.1.1 - i.1 - 1) := fun p hr ↦ by
          have hne : p.1 ≠ i := fun h ↦ by subst h; omega
          simp [φ, hne]
        refine Finset.card_le_card_of_injOn φ ?_ ?_
        · intro p hp
          simp only [L, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          simp only [Finset.mem_coe, Finset.mem_range]
          rcases hL_mem i p hp with ⟨hr, hc⟩ | ⟨hr, hc⟩
          · rw [hφ_eq p hr]
            omega
          · rw [hφ_ne p hr]
            omega
        · intro p₁ hp₁ p₂ hp₂ heq
          simp only [L, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
          rcases hL_mem i p₁ hp₁ with ⟨hr₁, hc₁⟩ | ⟨hr₁, hc₁⟩ <;>
            rcases hL_mem i p₂ hp₂ with ⟨hr₂, hc₂⟩ | ⟨hr₂, hc₂⟩
          · rw [hφ_eq p₁ hr₁, hφ_eq p₂ hr₂] at heq
            exact Prod.ext (hr₁.trans hr₂.symm) (Fin.ext heq)
          · rw [hφ_eq p₁ hr₁, hφ_ne p₂ hr₂] at heq
            omega
          · rw [hφ_ne p₁ hr₁, hφ_eq p₂ hr₂] at heq
            omega
          · rw [hφ_ne p₁ hr₁, hφ_ne p₂ hr₂] at heq
            exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
      simpa using hT_le_L.trans hL_le
    · have hle :
          (T.filter fun t ↦ idx (t.1, t.2.1) = i).card ≤
            (Finset.univ : Finset (Fin m)).card := by
        refine Finset.card_le_card_of_injOn (fun t ↦ t.2.2) (fun _ _ ↦ Finset.mem_univ _) ?_
        intro t₁ ht₁ t₂ ht₂ heq
        simp only [T, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
        dsimp only at heq
        have hsum : a t₁.1 + a t₁.2.1 = a t₂.1 + a t₂.2.1 := by
          rw [heq] at ht₁
          omega
        have hp := hsum_inj i ht₁.2 ht₂.2 hsum
        rcases Prod.mk.inj hp with ⟨h1, h2⟩
        exact Prod.ext h1 (Prod.ext h2 heq)
      simpa using hle
  rw [hrep_eq, Finset.card_eq_sum_card_fiberwise
    (f := fun t ↦ idx (t.1, t.2.1)) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  calc
    ∑ i : Fin m, (T.filter fun t ↦ idx (t.1, t.2.1) = i).card
      ≤ ∑ i : Fin m, min (2 * m - 2 * i.1 - 1) m := Finset.sum_le_sum fun i _ ↦ hfiber_le i
    _ = ∑ i ∈ Finset.range m, min (2 * m - 2 * i - 1) m :=
        Fin.sum_univ_eq_sum_range (fun i ↦ min (2 * m - 2 * i - 1) m) m
    _ = m * (m / 2) + (m - m / 2) ^ 2 := sum_range_min_odd_eq m

/-- Real-valued upper bound on the 3-fold ordered representation function in terms of the counting
function and the fractional part of its quarter square. -/
theorem lemma_2_2 (A : Set ℕ) (n : ℕ) :
    (Set.orderedRep A 3 n : ℝ) ≤
      (3 / 4 : ℝ) * (A.natCount n : ℝ) ^ 2 + Int.fract ((A.natCount n : ℝ) ^ 2 / 4) := by
  have hnat : (Set.orderedRep A 3 n : ℝ) ≤
      ((A.natCount n * (A.natCount n / 2) + (A.natCount n - A.natCount n / 2) ^ 2 : ℕ) : ℝ) := by
    exact_mod_cast lemma_2_2_nat A n
  rwa [nat_bound_eq_real] at hnat

/-- Simplified upper bound on the 3-fold ordered representation function replacing the fractional
part term with `1 / 4`. -/
theorem orderedRep_three_le_three_fourths_add_quarter (A : Set ℕ) (n : ℕ) :
    (Set.orderedRep A 3 n : ℝ) ≤ (3 / 4 : ℝ) * (A.natCount n : ℝ) ^ 2 + 1 / 4 := by
  have h1 := lemma_2_2 A n
  have h2 := fract_sq_div_four_le_quarter (A.natCount n)
  linarith

/-- Upper bound on the `k`-fold ordered representation function for `k ≥ 3` obtained by convolving
the 3-fold bound with the `(k - 3)`-fold representation function. -/
theorem orderedRep_le_three_fourths_natCount_pow (A : Set ℕ) {k : ℕ} (hk : 3 ≤ k) (n : ℕ) :
    (Set.orderedRep A k n : ℝ) ≤
      (3 / 4 : ℝ) * (A.natCount n : ℝ) ^ (k - 1) +
        (1 / 4 : ℝ) * (A.natCount n : ℝ) ^ (k - 3) := by
  have hk_eq : k = 3 + (k - 3) := by omega
  have hsplit : Set.orderedRep A k n =
      ∑ u ∈ Finset.range (n + 1), Set.orderedRep A 3 (n - u) * Set.orderedRep A (k - 3) u := by
    conv_lhs => rw [hk_eq]
    exact Set.orderedRep_add A 3 (k - 3) n
  rw [hsplit]
  push_cast
  have hterm : ∀ u ∈ Finset.range (n + 1),
      (Set.orderedRep A 3 (n - u) : ℝ) * (Set.orderedRep A (k - 3) u : ℝ) ≤
        ((3 / 4 : ℝ) * (A.natCount n : ℝ) ^ 2 + 1 / 4) * (Set.orderedRep A (k - 3) u : ℝ) := by
    intro u _
    have h3 := orderedRep_three_le_three_fourths_add_quarter A (n - u)
    have hmono : (A.natCount (n - u) : ℝ) ≤ (A.natCount n : ℝ) := by
      exact_mod_cast Set.natCount_mono A (Nat.sub_le n u)
    have hsq : (A.natCount (n - u) : ℝ) ^ 2 ≤ (A.natCount n : ℝ) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hmono 2
    have hle : (Set.orderedRep A 3 (n - u) : ℝ) ≤
        (3 / 4 : ℝ) * (A.natCount n : ℝ) ^ 2 + 1 / 4 := by
      linarith
    exact mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _)
  have hsum_le :
      (∑ u ∈ Finset.range (n + 1), (Set.orderedRep A (k - 3) u : ℝ)) ≤
        (A.natCount n : ℝ) ^ (k - 3) := by
    exact_mod_cast sum_orderedRep_le_natCount_pow A (k - 3) n
  have hnonneg : (0 : ℝ) ≤ (3 / 4 : ℝ) * (A.natCount n : ℝ) ^ 2 + 1 / 4 := by positivity
  calc
    ∑ u ∈ Finset.range (n + 1),
        (Set.orderedRep A 3 (n - u) : ℝ) * (Set.orderedRep A (k - 3) u : ℝ)
      ≤ ∑ u ∈ Finset.range (n + 1),
          ((3 / 4 : ℝ) * (A.natCount n : ℝ) ^ 2 + 1 / 4) * (Set.orderedRep A (k - 3) u : ℝ) :=
        Finset.sum_le_sum hterm
    _ = ((3 / 4 : ℝ) * (A.natCount n : ℝ) ^ 2 + 1 / 4) *
          ∑ u ∈ Finset.range (n + 1), (Set.orderedRep A (k - 3) u : ℝ) := by
        rw [← Finset.mul_sum]
    _ ≤ ((3 / 4 : ℝ) * (A.natCount n : ℝ) ^ 2 + 1 / 4) * (A.natCount n : ℝ) ^ (k - 3) :=
        mul_le_mul_of_nonneg_left hsum_le hnonneg
    _ = (3 / 4 : ℝ) * (A.natCount n : ℝ) ^ (k - 1) +
          (1 / 4 : ℝ) * (A.natCount n : ℝ) ^ (k - 3) := by
        have hpow : (A.natCount n : ℝ) ^ 2 * (A.natCount n : ℝ) ^ (k - 3) =
            (A.natCount n : ℝ) ^ (k - 1) := by
          rw [← pow_add]
          congr 1
          omega
        linarith

/-- Sharpness of the 3-fold ordered representation upper bound on initial intervals `{0, ..., m}`
evaluated at `⌊3m / 2⌋`. -/
theorem lemma_2_2_sharp (m : ℕ) :
    (Set.orderedRep (Set.Iic m) 3 (3 * m / 2) : ℝ) =
      (3 / 4 : ℝ) * ((Set.Iic m).natCount (3 * m / 2) : ℝ) ^ 2 +
        Int.fract (((Set.Iic m).natCount (3 * m / 2) : ℝ) ^ 2 / 4) := by
  have hcount : (Set.Iic m).natCount (3 * m / 2) = m + 1 := by
    rw [Set.natCount_eq_card_filter]
    have hfilt : (Finset.Iic (3 * m / 2)).filter (· ∈ Set.Iic m) = Finset.Iic m := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_Iic, Set.mem_Iic, and_iff_right_iff_imp]
      omega
    rw [hfilt, Nat.card_Iic]
  rw [hcount, ← nat_bound_eq_real (m + 1)]
  exact_mod_cast orderedRep_Iic_three_sharp_nat m

end

end Papers.arxiv_2303_01314
