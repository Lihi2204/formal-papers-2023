module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pablo Barcelo, Alexander Kozachinskiy,
   Anthony Widjaja Lin, Vladimir Podolskii, "Logical Languages Accepted by Transformer Encoders
   with Hard Attention", arXiv:2310.03817, https://arxiv.org/abs/2310.03817. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.Languages.RegularLanguage
public import Papers.arxiv_2310_03817.Defs

import Mathlib.Data.Rat.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.ModelTheory.Arithmetic.Presburger.Semilinear.Defs
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2310_03817.AHATExpressivity
import Papers.arxiv_2310_03817.Parikh

/-!
# Permutation-Closed Languages and Permutation Closures in `LTL(C, +)` and `AHAT`

This module proves unconditionally under standard Lean axioms **Corollary 2**
(`\label{cor:parikh_ahat}`, `main.tex:605-610`) and its concrete instantiations:

- `permClosed_binary_ahat_accepted`: every permutation-closed language over a binary alphabet is
  accepted by an `AHAT`.
- `permClosure_regular_ahat_accepted`: the permutation closure `perm(L)` of any regular language
  `L` over a finite alphabet is accepted by an `AHAT`.
- `majority_ahat_accepted` and `parity_ahat_accepted`: concrete instantiations for the binary
  majority and parity languages (`main.tex:610`).

The proof of `permClosure_regular_ahat_accepted` combines Parikh's Theorem
(`parikh_theorem_regular`), Ito's decomposition into proper semilinear sets
(`IsSemilinearSet.isProperSemilinearSet`), linear-algebraic basis extension over `ℚ` to express
membership in each proper linear set via integer linear inequalities and congruences on letter
counts, and Theorem 2 (`ltlcp_ahat_accepted`).

All declarations live inside `namespace Papers.arxiv_2310_03817`.
-/

public section

namespace Papers.arxiv_2310_03817

open scoped Pointwise

/-! ### 1. `LTL(C, +)` Helpers and Acceptance Transfer on Nonempty Words -/

/-- AHAT acceptance depends only on membership of nonempty words. -/
private theorem isAHATLanguage_of_nonempty_iff {α : Type*} {L L' : _root_.Language α}
    (hiff : ∀ w : List α, w ≠ [] → (w ∈ L ↔ w ∈ L')) (hL' : IsAHATLanguage L') :
    IsAHATLanguage L := by
  rw [isAHATLanguage_iff] at hL' ⊢
  obtain ⟨d, e, T, hacc⟩ := hL'
  rw [AHAT.accepts_iff] at hacc
  obtain ⟨f, p, t, h⟩ := hacc
  refine ⟨d, e, T, AHAT.accepts_iff.mpr ⟨f, p, t, fun w hw ↦ ?_⟩⟩
  rw [hiff w hw]
  exact h w hw

/-- If `L` agrees with `φ.lang` on all nonempty words, then `L` is AHAT-accepted. -/
private theorem isAHATLanguage_of_ltlcp {α : Type*} [Finite α] {L : _root_.Language α}
    (φ : LTLCP α)
    (h : ∀ (w : List α) (hw : w ≠ []),
      w ∈ L ↔ LTLCP.Sat w hw φ ⟨0, List.length_pos_of_ne_nil hw⟩) :
    IsAHATLanguage L :=
  isAHATLanguage_of_nonempty_iff (fun w hw ↦ by
    rw [mem_ltlcpLang_iff]
    exact ⟨fun hwL ↦ ⟨hw, (h w hw).mp hwL⟩, fun ⟨_, hsat⟩ ↦ (h w hw).mpr hsat⟩)
    (ltlcp_ahat_accepted φ)

/-- Finite conjunction of `LTLCP` formulas. -/
private def ltlcpBigAnd {α : Type*} : List (LTLCP α) → LTLCP α
  | [] => .top
  | φ :: φs => .and φ (ltlcpBigAnd φs)

private theorem sat_ltlcpBigAnd {α : Type*} (w : List α) (hw : w ≠ []) (i : Fin w.length)
    (φs : List (LTLCP α)) :
    LTLCP.Sat w hw (ltlcpBigAnd φs) i ↔ ∀ φ ∈ φs, LTLCP.Sat w hw φ i := by
  induction φs with
  | nil => simp [ltlcpBigAnd]
  | cons φ ψs ih => simp [ltlcpBigAnd, ih]

/-- Finite disjunction of `LTLCP` formulas. -/
private def ltlcpBigOr {α : Type*} : List (LTLCP α) → LTLCP α
  | [] => .bot
  | φ :: φs => .or φ (ltlcpBigOr φs)

private theorem sat_ltlcpBigOr {α : Type*} (w : List α) (hw : w ≠ []) (i : Fin w.length)
    (φs : List (LTLCP α)) :
    LTLCP.Sat w hw (ltlcpBigOr φs) i ↔ ∃ φ ∈ φs, LTLCP.Sat w hw φ i := by
  induction φs with
  | nil => simp [ltlcpBigOr]
  | cons φ ψs ih => simp [ltlcpBigOr, ih]

/-- Number of positions in `w` carrying symbol `a` equals `w.count a`. -/
private theorem card_filter_getElem_eq_count {α : Type*} [DecidableEq α] (w : List α) (a : α) :
    (Finset.univ.filter fun j : Fin w.length ↦ w[j.val] = a).card = w.count a := by
  induction w with
  | nil => simp
  | cons x xs ih =>
    rw [Finset.card_filter]
    change (∑ j : Fin (xs.length + 1), if (x :: xs)[j.val] = a then 1 else 0) = (x :: xs).count a
    rw [Fin.sum_univ_succ, List.count_cons]
    have htail : (∑ j : Fin xs.length, if xs[j.val] = a then 1 else 0) = xs.count a := by
      rw [← Finset.card_filter, ih]
    simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ, htail]
    by_cases h : x = a
    · subst h; simp [Nat.add_comm]
    · simp [h, beq_false_of_ne h]

/-- At position `0` of a nonempty word `w`, `→#(letter a)` equals `w.count a`. -/
private theorem countRightFin_letter_zero {α : Type*} [DecidableEq α] (w : List α) (hw : w ≠ [])
    (a : α) :
    (countRightFin (LTLCP.Sat w hw (.letter a)) ⟨0, List.length_pos_of_ne_nil hw⟩).val =
      w.count a := by
  classical
  rw [countRightFin_val]
  have hfilt : (Finset.univ.filter fun j : Fin w.length ↦
        (⟨0, List.length_pos_of_ne_nil hw⟩ : Fin w.length) ≤ j ∧
          LTLCP.Sat w hw (.letter a) j) =
      (Finset.univ.filter fun j : Fin w.length ↦ w[j.val] = a) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, LTLCP.sat_letter, Fin.le_def]
    exact ⟨And.right, fun h ↦ ⟨Nat.zero_le _, h⟩⟩
  rw [hfilt]
  exact card_filter_getElem_eq_count w a

/-- At position `0` of a nonempty word `w`, `←#⊤ = 1`. -/
private theorem countLeftFin_top_zero {α : Type*} (w : List α) (hw : w ≠ []) :
    (countLeftFin (LTLCP.Sat w hw .top) ⟨0, List.length_pos_of_ne_nil hw⟩).val = 1 := by
  classical
  rw [countLeftFin_val]
  have hsing : (Finset.univ.filter fun j : Fin w.length ↦
        j ≤ ⟨0, List.length_pos_of_ne_nil hw⟩ ∧ LTLCP.Sat w hw .top j) =
      {⟨0, List.length_pos_of_ne_nil hw⟩} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, LTLCP.sat_top, and_true,
      Finset.mem_singleton, Fin.le_def, Fin.ext_iff]
    omega
  rw [hsing, Finset.card_singleton]

/-- `LTLCP` formula checking `0 ≤ const + ∑ c : α, coeff c * |w|_c` at position `0`. -/
private noncomputable def ltlcpAffineIneq {α : Type*} [Fintype α]
    (coeff : α → ℤ) (const : ℤ) : LTLCP α :=
  let eα : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let cL : Fin (Fintype.card α + 1) → ℤ := fun j ↦ if j.val = 0 then const else 0
  let φs : Fin (Fintype.card α + 1) → LTLCP α := fun _ ↦ .top
  let dR : Fin (Fintype.card α + 1) → ℤ :=
    fun j ↦ if h : j.val < Fintype.card α then coeff (eα.symm ⟨j.val, h⟩) else 0
  let ψs : Fin (Fintype.card α + 1) → LTLCP α :=
    fun j ↦ if h : j.val < Fintype.card α then .letter (eα.symm ⟨j.val, h⟩) else .bot
  .linearIneq (Fintype.card α + 1) cL φs dR ψs

private theorem sat_ltlcpAffineIneq_zero {α : Type*} [Fintype α] (coeff : α → ℤ) (const : ℤ)
    (w : List α) (hw : w ≠ []) :
    LTLCP.Sat w hw (ltlcpAffineIneq coeff const) ⟨0, List.length_pos_of_ne_nil hw⟩ ↔
      0 ≤ const + ∑ c : α, coeff c * (parikhVec w c : ℤ) := by
  classical
  let eα : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  rw [ltlcpAffineIneq, LTLCP.sat_linearIneq]
  have hL : (∑ j : Fin (Fintype.card α + 1),
      (if j.val = 0 then const else 0) *
        ((countLeftFin (LTLCP.Sat w hw .top) ⟨0, List.length_pos_of_ne_nil hw⟩).val : ℤ)) =
      const := by
    rw [Finset.sum_eq_single (⟨0, Nat.zero_lt_succ _⟩ : Fin (Fintype.card α + 1))]
    · simp [countLeftFin_top_zero w hw]
    · intro j _ hj; have hne : j.val ≠ 0 := fun h ↦ hj (Fin.ext h); simp [hne]
    · intro h0; exact absurd (Finset.mem_univ _) h0
  have hR : (∑ j : Fin (Fintype.card α + 1),
      (if h : j.val < Fintype.card α then coeff (eα.symm ⟨j.val, h⟩) else 0) *
        ((countRightFin (LTLCP.Sat w hw
          (if h : j.val < Fintype.card α then .letter (eα.symm ⟨j.val, h⟩) else .bot))
          ⟨0, List.length_pos_of_ne_nil hw⟩).val : ℤ)) =
      ∑ c : α, coeff c * (parikhVec w c : ℤ) := by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.is_lt, ↓reduceDIte, Fin.val_last, lt_irrefl, zero_mul,
      add_zero]
    have hterm : ∀ j : Fin (Fintype.card α),
        coeff (eα.symm j) *
          ((countRightFin (LTLCP.Sat w hw (.letter (eα.symm j)))
            ⟨0, List.length_pos_of_ne_nil hw⟩).val : ℤ) =
        coeff (eα.symm j) * (parikhVec w (eα.symm j) : ℤ) := fun j ↦ by
      rw [countRightFin_letter_zero w hw (eα.symm j), parikhVec_apply]
    simp_rw [hterm]
    exact Fintype.sum_equiv eα.symm _ _ fun _ ↦ rfl
  rw [hL, hR]

/-- Unary numerical predicate testing `k % D = r`. -/
private def modUnaryPred (D r : ℕ) : UnaryNumPred :=
  ⟨fun _ _ k ↦ decide (k.val % D = r)⟩

/-- `LTLCP` formula checking `(D : ℤ) ∣ (const + ∑ c : α, coeff c * |w|_c)` at position `0`
(for `0 < D`). -/
private noncomputable def ltlcpLinearCongr {α : Type*} [Fintype α] (D : ℕ)
    (coeff : α → ℤ) (const : ℤ) : LTLCP α := by
  classical
  let validRems : List (α → Fin D) :=
    (Finset.univ.filter fun rem : α → Fin D ↦
      (D : ℤ) ∣ const + ∑ c : α, coeff c * ((rem c).val : ℤ)).toList
  exact ltlcpBigOr (validRems.map fun rem ↦
    ltlcpBigAnd ((Finset.univ : Finset α).toList.map fun c ↦
      .countRightPred (modUnaryPred D (rem c).val) (.letter c)))

private theorem sat_ltlcpLinearCongr_zero {α : Type*} [Fintype α] {D : ℕ} (hD : 0 < D)
    (coeff : α → ℤ) (const : ℤ) (w : List α) (hw : w ≠ []) :
    LTLCP.Sat w hw (ltlcpLinearCongr D coeff const) ⟨0, List.length_pos_of_ne_nil hw⟩ ↔
      (D : ℤ) ∣ const + ∑ c : α, coeff c * (parikhVec w c : ℤ) := by
  classical
  simp only [ltlcpLinearCongr, sat_ltlcpBigOr, List.mem_map, Finset.mem_toList,
    Finset.mem_filter, Finset.mem_univ, true_and]
  have hmod_sum : ∀ rem : α → Fin D, (∀ c : α, parikhVec w c % D = (rem c).val) →
      (D : ℤ) ∣ (const + ∑ c : α, coeff c * (parikhVec w c : ℤ)) -
        (const + ∑ c : α, coeff c * ((rem c).val : ℤ)) := by
    intro rem hrem
    have hdiff : (const + ∑ c : α, coeff c * (parikhVec w c : ℤ)) -
        (const + ∑ c : α, coeff c * ((rem c).val : ℤ)) =
        ∑ c : α, coeff c * ((parikhVec w c : ℤ) - ((rem c).val : ℤ)) := by
      rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      ring
    rw [hdiff]
    refine Finset.dvd_sum fun c _ ↦ dvd_mul_of_dvd_right ?_ (coeff c)
    rw [← hrem c]
    refine ⟨(parikhVec w c / D : ℕ), ?_⟩
    have hdiv : D * (parikhVec w c / D) + parikhVec w c % D = parikhVec w c :=
      Nat.div_add_mod (parikhVec w c) D
    have hdivZ : (D : ℤ) * ((parikhVec w c / D : ℕ) : ℤ) + ((parikhVec w c % D : ℕ) : ℤ) =
        (parikhVec w c : ℤ) := by exact_mod_cast hdiv
    linarith
  constructor
  · rintro ⟨_, ⟨rem, hrem_dvd, rfl⟩, hsat⟩
    rw [sat_ltlcpBigAnd] at hsat
    have hrem : ∀ c : α, parikhVec w c % D = (rem c).val := by
      intro c
      have hc := hsat (.countRightPred (modUnaryPred D (rem c).val) (.letter c))
        (List.mem_map.mpr ⟨c, Finset.mem_toList.mpr (Finset.mem_univ c), rfl⟩)
      rw [LTLCP.sat_countRightPred, modUnaryPred, decide_eq_true_eq,
        countRightFin_letter_zero w hw c, ← parikhVec_apply] at hc
      exact hc
    have hd := hmod_sum rem hrem
    have heq : const + ∑ c : α, coeff c * (parikhVec w c : ℤ) =
        ((const + ∑ c : α, coeff c * (parikhVec w c : ℤ)) -
          (const + ∑ c : α, coeff c * ((rem c).val : ℤ))) +
        (const + ∑ c : α, coeff c * ((rem c).val : ℤ)) := by ring
    rw [heq]
    exact dvd_add hd hrem_dvd
  · intro hdvd
    let rem : α → Fin D := fun c ↦ ⟨parikhVec w c % D, Nat.mod_lt _ hD⟩
    have hrem : ∀ c : α, parikhVec w c % D = (rem c).val := fun _ ↦ rfl
    have hrem_dvd : (D : ℤ) ∣ const + ∑ c : α, coeff c * ((rem c).val : ℤ) := by
      have hd := hmod_sum rem hrem
      have heq : const + ∑ c : α, coeff c * ((rem c).val : ℤ) =
          (const + ∑ c : α, coeff c * (parikhVec w c : ℤ)) -
          ((const + ∑ c : α, coeff c * (parikhVec w c : ℤ)) -
            (const + ∑ c : α, coeff c * ((rem c).val : ℤ))) := by ring
      rw [heq]
      exact dvd_sub hdvd hd
    refine ⟨_, ⟨rem, hrem_dvd, rfl⟩, ?_⟩
    rw [sat_ltlcpBigAnd]
    intro φ hφ
    rcases List.mem_map.mp hφ with ⟨c, _, rfl⟩
    rw [LTLCP.sat_countRightPred, modUnaryPred, decide_eq_true_eq,
      countRightFin_letter_zero w hw c, ← parikhVec_apply]

/-! ### 2. Corollary 2 Part 1: Permutation-Closed Languages over Binary Alphabets -/

/-- **Corollary 2, Part 2 (`\label{cor:parikh_ahat}`, `main.tex:605-608`)**: Any permutation-closed
language over a binary alphabet is accepted by an Average Hard Attention Transformer (`AHAT`). -/
theorem permClosed_binary_ahat_accepted {α : Type*} [Fintype α]
    (hcard : Fintype.card α = 2) {L : _root_.Language α} (hperm : IsPermClosed L) :
    IsAHATLanguage L := by
  classical
  have hne : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨a⟩ := hne
  have herase_card : (Finset.univ.erase a).card = 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, hcard]
  obtain ⟨b, hb_eq⟩ := Finset.card_eq_one.mp herase_card
  have hba : b ≠ a := by
    have hmem : b ∈ Finset.univ.erase a := hb_eq ▸ Finset.mem_singleton_self b
    exact (Finset.mem_erase.mp hmem).1
  have hab_cover : ∀ x : α, x = a ∨ x = b := by
    intro x
    by_cases hxa : x = a
    · exact Or.inl hxa
    · have hmem : x ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hxa, Finset.mem_univ x⟩
      rw [hb_eq, Finset.mem_singleton] at hmem
      exact Or.inr hmem
  have hlen_split : ∀ w : List α, w.count a + w.count b = w.length := by
    intro w
    have hsum := sum_parikhVec w
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), hb_eq, Finset.sum_singleton] at hsum
    simpa [parikhVec_apply] using hsum
  let Θ : UnaryNumPred :=
    ⟨fun n _ k ↦ decide (∃ u ∈ L, u.length = n ∧ u.count a = k.val)⟩
  refine isAHATLanguage_of_ltlcp (.countRightPred Θ (.letter a)) fun w hw ↦ ?_
  rw [LTLCP.sat_countRightPred]
  simp only [Θ, decide_eq_true_eq, countRightFin_letter_zero w hw a]
  constructor
  · intro hwL
    exact ⟨w, hwL, rfl, rfl⟩
  · rintro ⟨u, huL, hlen, hcnt⟩
    have hparikh : parikhVec u = parikhVec w := by
      ext x
      rcases hab_cover x with rfl | rfl
      · simp [parikhVec_apply, hcnt]
      · have hu := hlen_split u
        have hw' := hlen_split w
        simp only [parikhVec_apply]
        omega
    exact (isPermClosed_iff.mp hperm u w ((parikhVec_eq_iff_perm u w).mp hparikh)).mp huL

/-! ### 3. Proper Linear Sets in `LTL(C, +)` and Corollary 2 Part 2 -/

/-- Canonical embedding `(α → ℕ) → (α → ℚ)`. -/
private def castQ {α : Type*} (v : α → ℕ) : α → ℚ :=
  fun c ↦ (v c : ℚ)

private theorem castQ_injective {α : Type*} : Function.Injective (castQ (α := α)) := by
  intro u v h
  ext c
  exact Nat.cast_injective (congrFun h c)

private theorem castQ_add {α : Type*} (u v : α → ℕ) : castQ (u + v) = castQ u + castQ v := by
  ext c; simp [castQ]

private theorem castQ_nsmul {α : Type*} (n : ℕ) (u : α → ℕ) :
    castQ (n • u) = (n : ℚ) • castQ u := by
  ext c; simp [castQ]

/-- Elements of `AddSubmonoid.closure (P : Set (α → ℕ))` are `ℕ`-linear combinations of `P`. -/
private theorem mem_closure_finset_iff {α : Type*} (P : Finset (α → ℕ)) (m : α → ℕ) :
    m ∈ AddSubmonoid.closure (P : Set (α → ℕ)) ↔
      ∃ coeff : (α → ℕ) → ℕ, m = ∑ p ∈ P, coeff p • p := by
  classical
  constructor
  · intro hm
    induction hm using AddSubmonoid.closure_induction with
    | mem x hx =>
      have hxP : x ∈ P := hx
      refine ⟨fun p ↦ if p = x then 1 else 0, ?_⟩
      rw [Finset.sum_eq_single x]
      · simp
      · intro p _ hpx; simp [hpx]
      · intro h; exact absurd hxP h
    | zero =>
      exact ⟨fun _ ↦ 0, by simp⟩
    | add x y _ _ ihx ihy =>
      obtain ⟨cx, rfl⟩ := ihx
      obtain ⟨cy, rfl⟩ := ihy
      refine ⟨fun p ↦ cx p + cy p, ?_⟩
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun p _ ↦ (add_smul (cx p) (cy p) p).symm
  · rintro ⟨coeff, rfl⟩
    exact AddSubmonoid.sum_mem _ fun p hp ↦
      AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure hp) (coeff p)

/-- `ℕ`-linear independence of a finite set `P ⊆ α → ℕ` lifts to `ℚ`-linear independence of
`castQ '' P ⊆ α → ℚ`. -/
private theorem linearIndepOn_castQ {α : Type*} (P : Finset (α → ℕ))
    (hliN : LinearIndepOn ℕ id (P : Set (α → ℕ))) :
    LinearIndepOn ℚ id (castQ '' (P : Set (α → ℕ))) := by
  classical
  rw [linearIndepOn_iff]
  intro l hl hsum0
  rw [Finsupp.mem_supported] at hl
  let D : ℕ := ∏ x ∈ l.support, (l x).den
  have hD_pos : 0 < D := Finset.prod_pos fun x _ ↦ (l x).pos
  have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
  let z : (α → ℚ) → ℤ := fun x ↦
    if x ∈ l.support then (l x).num * ((D / (l x).den : ℕ) : ℤ) else 0
  have hz_eq : ∀ x : α → ℚ, (z x : ℚ) = (D : ℚ) * l x := by
    intro x
    by_cases hx : x ∈ l.support
    · simp only [z, hx, ↓reduceIte, Int.cast_mul, Int.cast_natCast]
      have hdvd : (l x).den ∣ D := Finset.dvd_prod_of_mem _ hx
      have hden_ne : ((l x).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (l x).pos.ne'
      have hmul : ((D / (l x).den : ℕ) : ℚ) * ((l x).den : ℚ) = (D : ℚ) := by
        exact_mod_cast Nat.div_mul_cancel hdvd
      have hrat := Rat.num_div_den (l x)
      calc ((l x).num : ℚ) * ((D / (l x).den : ℕ) : ℚ)
          = ((l x).num : ℚ) * ((D / (l x).den : ℕ) : ℚ) * ((l x).den : ℚ) / ((l x).den : ℚ) := by
              rw [mul_div_cancel_right₀ _ hden_ne]
        _ = (D : ℚ) * (((l x).num : ℚ) / ((l x).den : ℚ)) := by
              rw [mul_assoc, hmul]; ring
        _ = (D : ℚ) * l x := by rw [hrat]
    · have hl0 : l x = 0 := Finsupp.notMem_support_iff.mp hx
      simp [z, hl0]
  have hz_sum_P : ∀ c : α, ∑ p ∈ P, (z (castQ p) : ℚ) * (p c : ℚ) = 0 := by
    intro c
    have hsup_sub : l.support ⊆ P.image castQ := by
      intro x hx
      rcases hl hx with ⟨p, hp, rfl⟩
      exact Finset.mem_image.mpr ⟨p, hp, rfl⟩
    have hsum_img : ∑ x ∈ P.image castQ, (z x : ℚ) * x c =
        ∑ x ∈ l.support, (z x : ℚ) * x c := by
      symm
      refine Finset.sum_subset hsup_sub fun x _ hx ↦ ?_
      simp only [z, hx, ↓reduceIte, Int.cast_zero, zero_mul]
    change ∑ p ∈ P, (z (castQ p) : ℚ) * castQ p c = 0
    rw [← Finset.sum_image (f := fun x : α → ℚ ↦ (z x : ℚ) * x c)
      (fun p _ q _ hpq ↦ castQ_injective hpq)]
    rw [hsum_img]
    have h0c : (Finsupp.linearCombination ℚ id l) c = 0 := congrFun hsum0 c
    rw [Finsupp.linearCombination_apply] at h0c
    have hlc : (∑ x ∈ l.support, l x * x c) = 0 := by
      simpa [Finsupp.sum] using h0c
    calc ∑ x ∈ l.support, (z x : ℚ) * x c
        = ∑ x ∈ l.support, (D : ℚ) * (l x * x c) := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [hz_eq x, mul_assoc]
      _ = (D : ℚ) * ∑ x ∈ l.support, l x * x c := by rw [Finset.mul_sum]
      _ = 0 := by rw [hlc, mul_zero]
  have hsum_single : ∀ (S : Finset (α → ℕ)) (c : (α → ℕ) → ℕ) (q : α → ℕ),
      (∑ p ∈ S, Finsupp.single p (c p)) q = if q ∈ S then c q else 0 := by
    intro S c q
    induction S using Finset.induction_on with
    | empty => simp
    | insert p S hp ih =>
      rw [Finset.sum_insert hp, Finsupp.add_apply, Finsupp.single_apply, ih]
      by_cases hqp : p = q
      · subst hqp; simp [hp]
      · simp [hqp, Ne.symm hqp]
  let f : (α → ℕ) →₀ ℕ := ∑ p ∈ P, Finsupp.single p (z (castQ p)).toNat
  let g : (α → ℕ) →₀ ℕ := ∑ p ∈ P, Finsupp.single p (-z (castQ p)).toNat
  have hf_sup : f ∈ Finsupp.supported ℕ ℕ (P : Set (α → ℕ)) := by
    rw [Finsupp.mem_supported]
    intro q hq
    by_contra hqP
    apply Finsupp.mem_support_iff.mp hq
    have hqP' : q ∉ P := hqP
    simpa [f, hqP'] using hsum_single P (fun p ↦ (z (castQ p)).toNat) q
  have hg_sup : g ∈ Finsupp.supported ℕ ℕ (P : Set (α → ℕ)) := by
    rw [Finsupp.mem_supported]
    intro q hq
    by_contra hqP
    apply Finsupp.mem_support_iff.mp hq
    have hqP' : q ∉ P := hqP
    simpa [g, hqP'] using hsum_single P (fun p ↦ (-z (castQ p)).toNat) q
  have hfg_comb : Finsupp.linearCombination ℕ id f = Finsupp.linearCombination ℕ id g := by
    ext c
    have hf_val : (Finsupp.linearCombination ℕ id f) c =
        ∑ p ∈ P, (z (castQ p)).toNat * p c := by
      simp [f, map_sum, Finsupp.linearCombination_single]
    have hg_val : (Finsupp.linearCombination ℕ id g) c =
        ∑ p ∈ P, (-z (castQ p)).toNat * p c := by
      simp [g, map_sum, Finsupp.linearCombination_single]
    rw [hf_val, hg_val]
    have hQ : ((∑ p ∈ P, (z (castQ p)).toNat * p c : ℕ) : ℚ) =
        ((∑ p ∈ P, (-z (castQ p)).toNat * p c : ℕ) : ℚ) := by
      have hsplit : ∀ k : ℤ, (k : ℚ) = ((k.toNat : ℕ) : ℚ) - (((-k).toNat : ℕ) : ℚ) := by
        intro k
        have hZ : k = (k.toNat : ℤ) - ((-k).toNat : ℤ) := by omega
        exact_mod_cast hZ
      have hdiff0 : ((∑ p ∈ P, (z (castQ p)).toNat * p c : ℕ) : ℚ) -
          ((∑ p ∈ P, (-z (castQ p)).toNat * p c : ℕ) : ℚ) = 0 := by
        push_cast
        rw [← Finset.sum_sub_distrib]
        calc ∑ p ∈ P, (((z (castQ p)).toNat : ℚ) * (p c : ℚ) -
              (((-z (castQ p)).toNat : ℚ) * (p c : ℚ)))
            = ∑ p ∈ P, (z (castQ p) : ℚ) * (p c : ℚ) := by
                refine Finset.sum_congr rfl fun p _ ↦ ?_
                rw [hsplit (z (castQ p))]; ring
          _ = 0 := hz_sum_P c
      linarith
    exact Nat.cast_injective hQ
  have hfg : f = g := (linearIndepOn_iffₛ.mp hliN) f hf_sup g hg_sup hfg_comb
  ext x
  by_cases hx : x ∈ l.support
  · rcases hl hx with ⟨p, hp, rfl⟩
    have hpP : p ∈ P := hp
    have hfp : f p = (z (castQ p)).toNat := by
      simpa [f, hpP] using hsum_single P (fun q ↦ (z (castQ q)).toNat) p
    have hgp : g p = (-z (castQ p)).toNat := by
      simpa [g, hpP] using hsum_single P (fun q ↦ (-z (castQ q)).toNat) p
    have htoNat : (z (castQ p)).toNat = (-z (castQ p)).toNat := by
      rw [← hfp, ← hgp, hfg]
    have hz0 : z (castQ p) = 0 := by omega
    have hmul0 : (D : ℚ) * l (castQ p) = 0 := by rw [← hz_eq (castQ p), hz0]; simp
    exact (mul_eq_zero.mp hmul0).resolve_left hD_ne
  · exact Finsupp.notMem_support_iff.mp hx

/-- Every proper linear set in `α → ℕ` is definable by an `LTLCP α` formula evaluated at `0`. -/
private theorem properLinearSet_ltlcp {α : Type*} [Finite α] {t : Set (α → ℕ)}
    (ht : IsProperLinearSet t) :
    ∃ φ : LTLCP α, ∀ (w : List α) (hw : w ≠ []),
      parikhVec w ∈ t ↔ LTLCP.Sat w hw φ ⟨0, List.length_pos_of_ne_nil hw⟩ := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  rw [isProperLinearSet_iff] at ht
  obtain ⟨a, P, hliN, rfl⟩ := ht
  let sQ : Set (α → ℚ) := castQ '' (P : Set (α → ℕ))
  have hliQ : LinearIndepOn ℚ id sQ := linearIndepOn_castQ P hliN
  let B := Module.Basis.extend hliQ
  let ι := hliQ.extend (Set.subset_univ sQ)
  have _ : Finite ι := Module.Finite.finite_basis B
  let _ : Fintype ι := Fintype.ofFinite ι
  -- Coordinate characterization of `x ∈ a +ᵥ closure P`
  have hchar : ∀ x : α → ℕ,
      x ∈ a +ᵥ (AddSubmonoid.closure (P : Set (α → ℕ)) : Set (α → ℕ)) ↔
        (∀ b : ι, b.val ∉ sQ → B.coord b (castQ x - castQ a) = 0) ∧
        (∀ b : ι, b.val ∈ sQ → ∃ n : ℕ, B.coord b (castQ x - castQ a) = (n : ℚ)) := by
    intro x
    constructor
    · rintro ⟨m, hm, rfl⟩
      rw [SetLike.mem_coe, mem_closure_finset_iff] at hm
      obtain ⟨coeff, rfl⟩ := hm
      have hdiff : castQ (a + ∑ p ∈ P, coeff p • p) - castQ a =
          ∑ p ∈ P, (coeff p : ℚ) • castQ p := by
        rw [castQ_add, add_sub_cancel_left]
        ext c
        simp only [castQ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_sum,
          Nat.cast_mul]
      dsimp only [vadd_eq_add]
      rw [hdiff]
      have hcoord_p : ∀ (b : ι) (p : α → ℕ) (hp : p ∈ P),
          B.coord b (castQ p) = if castQ p = b.val then 1 else 0 := by
        intro b p hp
        let bp : ι := ⟨castQ p, hliQ.subset_extend (Set.subset_univ sQ) ⟨p, hp, rfl⟩⟩
        have hBp : B bp = castQ p := Module.Basis.extend_apply_self hliQ bp
        conv_lhs => rw [← hBp]
        rw [Module.Basis.coord_apply, Module.Basis.repr_self_apply]
        by_cases h : bp = b
        · subst h; simp [bp]
        · have hne : castQ p ≠ b.val := fun heq ↦ h (Subtype.ext heq)
          simp [h, hne]
      constructor
      · intro b hb
        rw [map_sum]
        refine Finset.sum_eq_zero fun p hp ↦ ?_
        rw [map_smul, hcoord_p b p hp]
        have hne : castQ p ≠ b.val := fun h ↦ hb (h ▸ ⟨p, hp, rfl⟩)
        simp [hne]
      · intro b hb
        rcases hb with ⟨p₀, hp₀, hp₀_eq⟩
        refine ⟨coeff p₀, ?_⟩
        rw [map_sum, Finset.sum_eq_single p₀]
        · rw [map_smul, hcoord_p b p₀ hp₀, hp₀_eq]; simp
        · intro p hp hne
          rw [map_smul, hcoord_p b p hp]
          have hneQ : castQ p ≠ b.val := fun h ↦ hne (castQ_injective (h.trans hp₀_eq.symm))
          simp [hneQ]
        · intro h; exact absurd hp₀ h
    · rintro ⟨hzero, hnat⟩
      let S_in : Finset ι := Finset.univ.filter fun b : ι ↦ b.val ∈ sQ
      let nOf : ι → ℕ := fun b ↦
        if h : b.val ∈ sQ then (hnat b h).choose else 0
      let pOf : ι → (α → ℕ) := fun b ↦
        if h : b.val ∈ sQ then h.choose else 0
      have hpOf_mem : ∀ b ∈ S_in, pOf b ∈ P ∧ castQ (pOf b) = b.val := by
        intro b hb
        have h : b.val ∈ sQ := (Finset.mem_filter.mp hb).2
        simp only [pOf, h, ↓reduceDIte]
        exact h.choose_spec
      have hnOf_eq : ∀ b ∈ S_in, B.coord b (castQ x - castQ a) = (nOf b : ℚ) := by
        intro b hb
        have h : b.val ∈ sQ := (Finset.mem_filter.mp hb).2
        simp only [nOf, h, ↓reduceDIte]
        exact (hnat b h).choose_spec
      let m : α → ℕ := ∑ b ∈ S_in, nOf b • pOf b
      have hm_mem : m ∈ AddSubmonoid.closure (P : Set (α → ℕ)) :=
        AddSubmonoid.sum_mem _ fun b hb ↦
          AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure (hpOf_mem b hb).1) (nOf b)
      have hcast_m : castQ m = castQ x - castQ a := by
        have hrepr := B.sum_repr (castQ x - castQ a)
        rw [← hrepr]
        have hsub : ∑ b : ι, B.repr (castQ x - castQ a) b • B b =
            ∑ b ∈ S_in, B.repr (castQ x - castQ a) b • B b := by
          symm
          refine Finset.sum_subset (Finset.subset_univ S_in) fun b _ hb ↦ ?_
          have hnot : b.val ∉ sQ := fun h ↦ hb (Finset.mem_filter.mpr ⟨Finset.mem_univ b, h⟩)
          have h0 : B.repr (castQ x - castQ a) b = 0 := hzero b hnot
          rw [h0, zero_smul]
        rw [hsub]
        ext c
        simp only [m, castQ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_sum,
          Nat.cast_mul]
        refine Finset.sum_congr rfl fun b hb ↦ ?_
        have hBb : B b = b.val := Module.Basis.extend_apply_self hliQ b
        have hcoord : B.repr (castQ x - castQ a) b = (nOf b : ℚ) := hnOf_eq b hb
        have hpq : (pOf b c : ℚ) = b.val c := congrFun (hpOf_mem b hb).2 c
        rw [hBb, hcoord, hpq]
      have hxm : a + m = x := castQ_injective (by rw [castQ_add, hcast_m, add_sub_cancel])
      exact ⟨m, hm_mem, hxm⟩
  -- Clear denominators of all coordinate functionals `B.coord b (Pi.single c 1)`
  let D : ℕ := ∏ b : ι, ∏ c : α, (B.coord b (Pi.single c (1 : ℚ))).den
  have hD_pos : 0 < D := Finset.prod_pos fun _ _ ↦ Finset.prod_pos fun _ _ ↦ Rat.pos _
  have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
  let M : ι → α → ℤ := fun b c ↦
    (B.coord b (Pi.single c (1 : ℚ))).num *
      ((D / (B.coord b (Pi.single c (1 : ℚ))).den : ℕ) : ℤ)
  have hM_eq : ∀ (b : ι) (c : α),
      (M b c : ℚ) = (D : ℚ) * B.coord b (Pi.single c (1 : ℚ)) := by
    intro b c
    let q : ℚ := B.coord b (Pi.single c (1 : ℚ))
    have hdvd_inner : q.den ∣ ∏ c' : α, (B.coord b (Pi.single c' (1 : ℚ))).den :=
      Finset.dvd_prod_of_mem _ (Finset.mem_univ c)
    have hdvd : q.den ∣ D :=
      dvd_trans hdvd_inner (Finset.dvd_prod_of_mem _ (Finset.mem_univ b))
    have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.pos.ne'
    have hmul : ((D / q.den : ℕ) : ℚ) * (q.den : ℚ) = (D : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel hdvd
    change ((q.num * ((D / q.den : ℕ) : ℤ) : ℤ) : ℚ) = (D : ℚ) * q
    push_cast
    calc (q.num : ℚ) * ((D / q.den : ℕ) : ℚ)
        = (q.num : ℚ) * ((D / q.den : ℕ) : ℚ) * (q.den : ℚ) / (q.den : ℚ) := by
            rw [mul_div_cancel_right₀ _ hden_ne]
      _ = (D : ℚ) * ((q.num : ℚ) / (q.den : ℚ)) := by rw [mul_assoc, hmul]; ring
      _ = (D : ℚ) * q := by rw [Rat.num_div_den]
  let C : ι → ℤ := fun b ↦ -∑ c : α, M b c * (a c : ℤ)
  have hD_coord : ∀ (b : ι) (x : α → ℕ),
      (D : ℚ) * B.coord b (castQ x - castQ a) =
        ((C b + ∑ c : α, M b c * (x c : ℤ) : ℤ) : ℚ) := by
    intro b x
    have hexp : castQ x - castQ a =
        ∑ c : α, ((x c : ℚ) - (a c : ℚ)) • Pi.single c (1 : ℚ) := by
      ext c
      simp [castQ, Finset.sum_apply, Pi.single_apply]
    rw [hexp, map_sum, Finset.mul_sum]
    have hterm : ∀ c : α,
        (D : ℚ) * B.coord b (((x c : ℚ) - (a c : ℚ)) • Pi.single c (1 : ℚ)) =
          (M b c : ℚ) * (x c : ℚ) - (M b c : ℚ) * (a c : ℚ) := by
      intro c
      rw [map_smul, smul_eq_mul, ← mul_assoc, mul_comm (D : ℚ), mul_assoc, ← hM_eq b c]
      ring
    simp_rw [hterm, Finset.sum_sub_distrib]
    simp only [C, Int.cast_add, Int.cast_neg, Int.cast_sum, Int.cast_mul, Int.cast_natCast]
    ring
  -- Build one `LTLCP α` formula per basis index `b : ι`
  let φOf : ι → LTLCP α := fun b ↦
    if b.val ∈ sQ then
      .and (ltlcpAffineIneq (M b) (C b)) (ltlcpLinearCongr D (M b) (C b))
    else
      .and (ltlcpAffineIneq (M b) (C b)) (ltlcpAffineIneq (fun c ↦ -M b c) (-C b))
  refine ⟨ltlcpBigAnd ((Finset.univ : Finset ι).toList.map φOf), fun w hw ↦ ?_⟩
  rw [hchar (parikhVec w), sat_ltlcpBigAnd]
  have hforall : (∀ φ ∈ (Finset.univ : Finset ι).toList.map φOf,
        LTLCP.Sat w hw φ ⟨0, List.length_pos_of_ne_nil hw⟩) ↔
      ∀ b : ι, LTLCP.Sat w hw (φOf b) ⟨0, List.length_pos_of_ne_nil hw⟩ := by
    constructor
    · intro h b
      exact h (φOf b) (List.mem_map.mpr ⟨b, Finset.mem_toList.mpr (Finset.mem_univ b), rfl⟩)
    · intro h φ hφ
      rcases List.mem_map.mp hφ with ⟨b, _, rfl⟩
      exact h b
  rw [hforall]
  have hcoord_eq : ∀ b : ι,
      (b.val ∉ sQ → (B.coord b (castQ (parikhVec w) - castQ a) = 0 ↔
        LTLCP.Sat w hw (φOf b) ⟨0, List.length_pos_of_ne_nil hw⟩)) ∧
      (b.val ∈ sQ → ((∃ n : ℕ, B.coord b (castQ (parikhVec w) - castQ a) = (n : ℚ)) ↔
        LTLCP.Sat w hw (φOf b) ⟨0, List.length_pos_of_ne_nil hw⟩)) := by
    intro b
    let Lval : ℤ := C b + ∑ c : α, M b c * (parikhVec w c : ℤ)
    have hDL : (D : ℚ) * B.coord b (castQ (parikhVec w) - castQ a) = (Lval : ℚ) :=
      hD_coord b (parikhVec w)
    constructor
    · intro hnot
      simp only [φOf, hnot, ↓reduceIte, LTLCP.sat_and, sat_ltlcpAffineIneq_zero]
      have hneg : -C b + ∑ c : α, -M b c * (parikhVec w c : ℤ) = -Lval := by
        simp only [Lval, neg_mul, Finset.sum_neg_distrib]; ring
      rw [hneg]
      constructor
      · intro h0
        have hL0 : Lval = 0 := by
          have : (Lval : ℚ) = 0 := by rw [← hDL, h0, mul_zero]
          exact_mod_cast this
        omega
      · rintro ⟨h1, h2⟩
        have hL0 : Lval = 0 := by omega
        have hmul0 : (D : ℚ) * B.coord b (castQ (parikhVec w) - castQ a) = 0 := by
          rw [hDL, hL0]; simp
        exact (mul_eq_zero.mp hmul0).resolve_left hD_ne
    · intro hin
      simp only [φOf, hin, ↓reduceIte, LTLCP.sat_and, sat_ltlcpAffineIneq_zero,
        sat_ltlcpLinearCongr_zero hD_pos]
      constructor
      · rintro ⟨n, hn⟩
        have hLn : Lval = (D : ℤ) * (n : ℤ) := by
          have : (Lval : ℚ) = ((D : ℤ) * (n : ℤ) : ℚ) := by
            rw [← hDL, hn]; push_cast; rfl
          exact_mod_cast this
        exact ⟨by change 0 ≤ Lval; rw [hLn]; positivity, ⟨n, hLn⟩⟩
      · rintro ⟨hge0, k, hk⟩
        have hk0 : 0 ≤ k := by
          have hDZ : (0 : ℤ) < (D : ℤ) := by exact_mod_cast hD_pos
          nlinarith
        refine ⟨k.toNat, ?_⟩
        have hk_eq : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hk0
        have hmul : (D : ℚ) * B.coord b (castQ (parikhVec w) - castQ a) =
            (D : ℚ) * (k.toNat : ℚ) := by
          rw [hDL]
          change ((C b + ∑ c : α, M b c * (parikhVec w c : ℤ) : ℤ) : ℚ) = _
          rw [hk, ← hk_eq]; push_cast; rfl
        exact mul_left_cancel₀ hD_ne hmul
  constructor
  · rintro ⟨h1, h2⟩ b
    by_cases hb : b.val ∈ sQ
    · exact (hcoord_eq b).2 hb |>.mp (h2 b hb)
    · exact (hcoord_eq b).1 hb |>.mp (h1 b hb)
  · intro hsat
    exact ⟨fun b hb ↦ (hcoord_eq b).1 hb |>.mpr (hsat b),
      fun b hb ↦ (hcoord_eq b).2 hb |>.mpr (hsat b)⟩

/-- **Corollary 2, Part 1 (`\label{cor:parikh_ahat}`, `main.tex:605-608`)**: The permutation closure
`perm(L)` of any regular language `L` over a finite alphabet is accepted by an Average Hard
Attention Transformer (`AHAT`). -/
theorem permClosure_regular_ahat_accepted {α : Type*} [Finite α]
    {L : _root_.Language α} (hreg : L.IsRegular) :
    IsAHATLanguage (permClosure L) := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  have hsemi : IsSemilinearSet (parikhImage L) :=
    (parikh_theorem_regular (parikhImage L)).mp ⟨L, hreg, rfl⟩
  have hprop : IsProperSemilinearSet (parikhImage L) := hsemi.isProperSemilinearSet
  rw [isProperSemilinearSet_iff] at hprop
  obtain ⟨S, hS, hEq⟩ := hprop
  have hform : ∀ t ∈ S, ∃ φ : LTLCP α, ∀ (w : List α) (hw : w ≠ []),
      parikhVec w ∈ t ↔ LTLCP.Sat w hw φ ⟨0, List.length_pos_of_ne_nil hw⟩ :=
    fun t ht ↦ properLinearSet_ltlcp (hS t ht)
  let φs : List (LTLCP α) := S.attach.toList.map fun t ↦ (hform t.val t.property).choose
  refine isAHATLanguage_of_ltlcp (ltlcpBigOr φs) fun w hw ↦ ?_
  rw [sat_ltlcpBigOr]
  have hmem_perm : w ∈ permClosure L ↔ parikhVec w ∈ parikhImage L := by
    simp only [mem_permClosure_iff, mem_parikhImage_iff]
    exact ⟨fun ⟨v, hv, h⟩ ↦ ⟨v, hv, h.symm⟩, fun ⟨v, hv, h⟩ ↦ ⟨v, hv, h.symm⟩⟩
  rw [hmem_perm, hEq, Set.mem_sUnion]
  constructor
  · rintro ⟨t, htS, hwt⟩
    have htS' : t ∈ S := htS
    refine ⟨(hform t htS').choose, ?_, (hform t htS').choose_spec w hw |>.mp hwt⟩
    exact List.mem_map.mpr ⟨⟨t, htS'⟩, Finset.mem_toList.mpr (Finset.mem_attach S ⟨t, htS'⟩), rfl⟩
  · rintro ⟨φ, hφ, hsat⟩
    rcases List.mem_map.mp hφ with ⟨⟨t, htS⟩, _, rfl⟩
    exact ⟨t, htS, (hform t htS).choose_spec w hw |>.mpr hsat⟩

/-! ### 4. Concrete Instantiations: Majority and Parity (`main.tex:610`) -/

/-- Binary majority language (`main.tex:116-117, 610`): nonempty binary words in which strictly
more than half of the positions are `true`. -/
def majorityLang : _root_.Language Bool :=
  { w | w ≠ [] ∧ w.length < 2 * w.count true }

/-- Membership characterization for `majorityLang`. -/
theorem mem_majorityLang_iff {w : List Bool} :
    w ∈ majorityLang ↔ w ≠ [] ∧ w.length < 2 * w.count true := by
  rfl

/-- Binary parity language (`main.tex:116-117, 610`): nonempty binary words with an even number
of `true` symbols. -/
def parityLang : _root_.Language Bool :=
  { w | w ≠ [] ∧ Even (w.count true) }

/-- Membership characterization for `parityLang`. -/
theorem mem_parityLang_iff {w : List Bool} :
    w ∈ parityLang ↔ w ≠ [] ∧ Even (w.count true) := by
  rfl

/-- `majorityLang` is permutation-closed. -/
theorem isPermClosed_majorityLang : IsPermClosed majorityLang := by
  rw [isPermClosed_iff]
  intro u v huv
  have hlen : u.length = v.length := huv.length_eq
  have hcnt : u.count true = v.count true := List.perm_iff_count.mp huv true
  have hne : u ≠ [] ↔ v ≠ [] := by
    simp [List.ne_nil_iff_length_pos, hlen]
  change (u ≠ [] ∧ u.length < 2 * u.count true) ↔ (v ≠ [] ∧ v.length < 2 * v.count true)
  rw [hlen, hcnt, hne]

/-- `parityLang` is permutation-closed. -/
theorem isPermClosed_parityLang : IsPermClosed parityLang := by
  rw [isPermClosed_iff]
  intro u v huv
  have hlen : u.length = v.length := huv.length_eq
  have hcnt : u.count true = v.count true := List.perm_iff_count.mp huv true
  have hne : u ≠ [] ↔ v ≠ [] := by
    simp [List.ne_nil_iff_length_pos, hlen]
  change (u ≠ [] ∧ Even (u.count true)) ↔ (v ≠ [] ∧ Even (v.count true))
  rw [hcnt, hne]

/-- **Majority is AHAT-accepted** (`main.tex:610`, immediate from Corollary 2). -/
theorem majority_ahat_accepted : IsAHATLanguage majorityLang :=
  permClosed_binary_ahat_accepted Fintype.card_bool isPermClosed_majorityLang

/-- **Parity is AHAT-accepted** (`main.tex:610`, immediate from Corollary 2). -/
theorem parity_ahat_accepted : IsAHATLanguage parityLang :=
  permClosed_binary_ahat_accepted Fintype.card_bool isPermClosed_parityLang

end Papers.arxiv_2310_03817
