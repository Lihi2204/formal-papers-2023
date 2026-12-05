module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayan Bandyapadhyay, William Lochet, Saket
   Saurabh, Jie Xue, "Minimum-Membership Geometric Set Cover, Revisited", arXiv:2305.03985,
   https://arxiv.org/abs/2305.03985. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_03985.HalfplaneExactAlgs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3.2: `k`-Stable Minimum-Size Halfplane Covers via Local Search

This module formalizes Section 3.2 (`main.tex:704-756`) and proves **Lemma 3.7**:

* `Prec`, `Preceq`, `IsKExpandable`, `IsKStable` (`main.tex:711-717`, Definition 3.6):
  region-shrinking order and `k`-stability of halfplane covers.
* `not_reenter_of_monotone_union` (`main.tex:741-748`): a removed halfplane never re-enters a
  monotone chain of irreducible halfplane covers whose union is not all of `ℝ²`.
* `strictly_expanding_minSetCover_length_le` (`main.tex:749-752`): every strictly expanding chain
  of minimum-size set covers inside `H` has length at most `|H|`.
* `timeLocalSearchStep`, `halfplaneLocalSearchLoop`, `halfplaneLocalSearch`, and `lem_localsearch`
  (**Lemma 3.7**, `main.tex:723-756`): `n^{O(k)}`-time algorithm computing a `k`-stable
  minimum-size set cover of `S` inside `H`.
-/

public section

namespace Papers.arxiv_2305_03985

open Cslib.Algorithms.Lean

/-! ### Region-Shrinking Order and `k`-Stability (`main.tex:711-717`) -/

/-- `Z ≺ Z'` iff `⋃ Z ⊂ ⋃ Z'` (strictly shrinking complement region, `main.tex:711`). -/
@[expose] def Prec (Z Z' : Finset Halfplane) : Prop :=
  hpUnion Z ⊂ hpUnion Z'

/-- `Z ⪯ Z'` iff `⋃ Z ⊆ ⋃ Z'` (`main.tex:711`). -/
@[expose] def Preceq (Z Z' : Finset Halfplane) : Prop :=
  hpUnion Z ⊆ hpUnion Z'

/-- A subset `Z ⊆ H` is *`k`-expandable* (`main.tex:715`) if there exists `Z' ⊆ H` with
`|Z \ Z'| = |Z' \ Z| ≤ k` and `Z ≺ Z'`. -/
@[expose] def IsKExpandable (H : Finset Halfplane) (k : ℕ) (Z : Finset Halfplane) : Prop :=
  ∃ Z' ⊆ H,
    (by classical exact (Z \ Z').card = (Z' \ Z).card ∧ (Z \ Z').card ≤ k) ∧
    Prec Z Z'

/-- A subset `Z ⊆ H` is *`k`-stable* (`main.tex:716`) if it is not `k`-expandable. -/
@[expose] def IsKStable (H : Finset Halfplane) (k : ℕ) (Z : Finset Halfplane) : Prop :=
  ¬ IsKExpandable H k Z

/-! ### Removed-Halfplane Permanence (`main.tex:738-748`) -/

/-- Key observation of Lemma 3.7 (`main.tex:741-748`): if `Z₀ ⪯ Z₁ ⪯ Z₂`, `H₀ ∈ Z₀`, `H₀ ∉ Z₁`,
`H₀ ∈ Z₂`, `Z₂` is irreducible, and `⋃ Z₂ ≠ ℝ²`, contradiction. -/
theorem not_reenter_of_monotone_union {Z₀ Z₁ Z₂ : Finset Halfplane} {H₀ : Halfplane}
    (h01 : Preceq Z₀ Z₁) (h12 : Preceq Z₁ Z₂)
    (hmem0 : H₀ ∈ Z₀) (hnot1 : H₀ ∉ Z₁) (hmem2 : H₀ ∈ Z₂)
    (hirr2 : IsIrreducible Z₂) (hnotU : hpUnion Z₂ ≠ Set.univ) : False := by
  classical
  obtain ⟨z, δ, hδ, hz0, hball⟩ := exists_exclusive_boundary_ball hmem2 (hirr2 H₀ hmem2) hnotU
  have hnorm_t : |H₀.tangent 0| ≤ 1 ∧ |H₀.tangent 1| ≤ 1 := by
    simp [Halfplane.tangent_eq_mkPt2, H₀.abs_a_le_one, H₀.abs_b_le_one]
  have hnorm_n : |H₀.normal 0| ≤ 1 ∧ |H₀.normal 1| ≤ 1 := by
    simp [Halfplane.normal_eq_mkPt2, H₀.abs_a_le_one, H₀.abs_b_le_one]
  let mN : ℕ := Z₁.card + 1
  let tVal : Fin mN → ℝ := fun m ↦ ((m.1 : ℝ) + 1) * (δ / (2 * (mN : ℝ) + 2))
  have hmN_pos : (0 : ℝ) < 2 * (mN : ℝ) + 2 := by positivity
  have ht_pos : ∀ m : Fin mN, 0 < tVal m := fun m ↦
    mul_pos (by positivity) (div_pos hδ hmN_pos)
  have ht_lt : ∀ m : Fin mN, tVal m < δ / 2 := fun m ↦ by
    have hm_lt : (m.1 : ℝ) + 1 < (mN : ℝ) + 1 := by
      have : m.1 < mN := m.2
      exact_mod_cast Nat.add_lt_add_right this 1
    dsimp only [tVal]
    rw [mul_div_assoc', div_lt_div_iff₀ hmN_pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith
  have ht_inj : Function.Injective tVal := fun m₁ m₂ hEq ↦ by
    have hdiv : 0 < δ / (2 * (mN : ℝ) + 2) := div_pos hδ hmN_pos
    have h1 : (m₁.1 : ℝ) + 1 = (m₂.1 : ℝ) + 1 := mul_right_cancel₀ hdiv.ne' hEq
    have h2 : (m₁.1 : ℝ) = (m₂.1 : ℝ) := by linarith
    exact Fin.ext (by exact_mod_cast h2)
  let xPt : Fin mN → Point 2 := fun m ↦ z + tVal m • H₀.tangent
  have hx_eval0 : ∀ m : Fin mN, H₀.eval (xPt m) = 0 := fun m ↦ by
    dsimp only [xPt]
    rw [Halfplane.eval_add_smul_vec, hz0, zero_add]
    have hdot : dot2 H₀.normal H₀.tangent = 0 := by
      simp only [dot2_eq_coords, Halfplane.normal_eq_mkPt2, Halfplane.tangent_eq_mkPt2,
        mkPt2_zero, mkPt2_one]; ring
    rw [hdot, mul_zero]
  have hexK : ∀ m : Fin mN, ∃ K ∈ Z₁, xPt m ∈ K := fun m ↦ by
    have hxU : xPt m ∈ hpUnion Z₁ :=
      h01 (mem_hpUnion_iff.mpr ⟨H₀, hmem0, Halfplane.mem_iff_eval.mpr (hx_eval0 m).ge⟩)
    exact mem_hpUnion_iff.mp hxU
  choose K_of hK_mem hK_in using hexK
  have hK_out : ∀ (m : Fin mN) (ε : ℝ), 0 < ε → ε < δ / 2 →
      (K_of m).eval (xPt m + ε • (-H₀.normal)) < 0 := by
    intro m ε hε0 hεlt
    let y : Point 2 := xPt m + ε • (-H₀.normal)
    have hy_box0 : |y 0 - z 0| < δ := by
      have hsub : y 0 - z 0 = tVal m * H₀.tangent 0 - ε * H₀.normal 0 := by
        simp only [y, xPt, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]; ring
      rw [hsub]
      calc |tVal m * H₀.tangent 0 - ε * H₀.normal 0|
          ≤ |tVal m * H₀.tangent 0| + |ε * H₀.normal 0| := abs_sub _ _
        _ = tVal m * |H₀.tangent 0| + ε * |H₀.normal 0| := by
            rw [abs_mul (tVal m), abs_mul ε, abs_of_pos (ht_pos m), abs_of_pos hε0]
        _ ≤ tVal m * 1 + ε * 1 :=
            add_le_add (mul_le_mul_of_nonneg_left hnorm_t.1 (ht_pos m).le)
              (mul_le_mul_of_nonneg_left hnorm_n.1 hε0.le)
        _ < δ := by linarith [ht_lt m]
    have hy_box1 : |y 1 - z 1| < δ := by
      have hsub : y 1 - z 1 = tVal m * H₀.tangent 1 - ε * H₀.normal 1 := by
        simp only [y, xPt, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]; ring
      rw [hsub]
      calc |tVal m * H₀.tangent 1 - ε * H₀.normal 1|
          ≤ |tVal m * H₀.tangent 1| + |ε * H₀.normal 1| := abs_sub _ _
        _ = tVal m * |H₀.tangent 1| + ε * |H₀.normal 1| := by
            rw [abs_mul (tVal m), abs_mul ε, abs_of_pos (ht_pos m), abs_of_pos hε0]
        _ ≤ tVal m * 1 + ε * 1 :=
            add_le_add (mul_le_mul_of_nonneg_left hnorm_t.2 (ht_pos m).le)
              (mul_le_mul_of_nonneg_left hnorm_n.2 hε0.le)
        _ < δ := by linarith [ht_lt m]
    have hy_notH0 : y ∉ H₀ := by
      rw [Halfplane.mem_iff_eval]
      dsimp only [y]
      rw [Halfplane.eval_add_smul_vec, hx_eval0 m, zero_add]
      have hdot : dot2 H₀.normal (-H₀.normal) = -1 := by
        simp only [dot2_eq_coords, PiLp.neg_apply, Halfplane.normal_eq_mkPt2, mkPt2_zero, mkPt2_one]
        linarith [H₀.norm_sq]
      rw [hdot]; linarith
    have hy_notZ2 : y ∉ hpUnion Z₂ := by
      intro hyU
      obtain ⟨J, hJZ2, hyJ⟩ := mem_hpUnion_iff.mp hyU
      by_cases hJ0 : J = H₀
      · exact hy_notH0 (hJ0 ▸ hyJ)
      · exact hball J (by rw [fsetErase_eq_erase]; exact Finset.mem_erase.mpr ⟨hJ0, hJZ2⟩)
          y hy_box0 hy_box1 hyJ
    have hy_notZ1 : y ∉ hpUnion Z₁ := fun h ↦ hy_notZ2 (h12 h)
    by_contra hge
    push Not at hge
    exact hy_notZ1 (mem_hpUnion_iff.mpr ⟨K_of m, hK_mem m, Halfplane.mem_iff_eval.mpr hge⟩)
  have hK_eval0 : ∀ m : Fin mN, (K_of m).eval (xPt m) = 0 := fun m ↦ by
    have hnn : 0 ≤ (K_of m).eval (xPt m) := Halfplane.mem_iff_eval.mp (hK_in m)
    by_contra hne
    have hpos : 0 < (K_of m).eval (xPt m) := lt_of_le_of_ne hnn (Ne.symm hne)
    let M : ℝ := |dot2 (K_of m).normal H₀.normal| + 1
    have hMpos : 0 < M := by positivity
    let ε : ℝ := min (δ / 4) ((K_of m).eval (xPt m) / (2 * M))
    have hε0 : 0 < ε := lt_min (by linarith) (div_pos hpos (by linarith))
    have hεlt : ε < δ / 2 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hlt := hK_out m ε hε0 hεlt
    rw [Halfplane.eval_add_smul_vec] at hlt
    have hneg : dot2 (K_of m).normal (-H₀.normal) = -dot2 (K_of m).normal H₀.normal := by
      simp only [dot2_eq_coords, PiLp.neg_apply]; ring
    rw [hneg] at hlt
    have hle1 : dot2 (K_of m).normal H₀.normal ≤ M :=
      (le_abs_self _).trans (by dsimp only [M]; linarith)
    have hle2 : ε * M ≤ (K_of m).eval (xPt m) / 2 := by
      have hεM : ε ≤ (K_of m).eval (xPt m) / (2 * M) := min_le_right _ _
      calc ε * M ≤ ((K_of m).eval (xPt m) / (2 * M)) * M :=
            mul_le_mul_of_nonneg_right hεM hMpos.le
        _ = (K_of m).eval (xPt m) / 2 := by field_simp
    have hle3 : ε * dot2 (K_of m).normal H₀.normal ≤ ε * M :=
      mul_le_mul_of_nonneg_left hle1 hε0.le
    linarith
  have hK_dot_pos : ∀ m : Fin mN, 0 < dot2 (K_of m).normal H₀.normal := fun m ↦ by
    have hlt := hK_out m (δ / 4) (by linarith) (by linarith)
    rw [Halfplane.eval_add_smul_vec, hK_eval0 m, zero_add] at hlt
    have hneg : dot2 (K_of m).normal (-H₀.normal) = -dot2 (K_of m).normal H₀.normal := by
      simp only [dot2_eq_coords, PiLp.neg_apply]; ring
    rw [hneg] at hlt
    nlinarith
  have hcard_lt : Fintype.card { K // K ∈ Z₁ } < Fintype.card (Fin mN) := by
    simp [mN]
  obtain ⟨m₁, m₂, hmne, hKeq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun m : Fin mN ↦ (⟨K_of m, hK_mem m⟩ : { K // K ∈ Z₁ }))
      hcard_lt
  have hKe : K_of m₁ = K_of m₂ := congrArg Subtype.val hKeq
  let K : Halfplane := K_of m₁
  have hK1 : K.eval (xPt m₁) = 0 := hK_eval0 m₁
  have hK2 : K.eval (xPt m₂) = 0 := by dsimp only [K]; rw [hKe]; exact hK_eval0 m₂
  have hKpos : 0 < dot2 K.normal H₀.normal := hK_dot_pos m₁
  have hdt : tVal m₂ - tVal m₁ ≠ 0 := sub_ne_zero.mpr (fun h ↦ hmne (ht_inj h).symm)
  have hdot_t0 : dot2 K.normal H₀.tangent = 0 := by
    have hdiff : xPt m₂ = xPt m₁ + (tVal m₂ - tVal m₁) • H₀.tangent := by
      simp only [xPt, sub_smul]; abel
    rw [hdiff, Halfplane.eval_add_smul_vec, hK1, zero_add] at hK2
    exact (mul_eq_zero.mp hK2).resolve_left hdt
  have hdet0 : K.a * H₀.b - K.b * H₀.a = 0 := by
    simp only [dot2_eq_coords, Halfplane.normal_eq_mkPt2, Halfplane.tangent_eq_mkPt2, mkPt2_zero,
      mkPt2_one] at hdot_t0
    linarith
  have hdot_sq : (dot2 K.normal H₀.normal) ^ 2 = 1 := by
    simp only [dot2_eq_coords, Halfplane.normal_eq_mkPt2, mkPt2_zero, mkPt2_one]
    have hlag : (K.a * H₀.a + K.b * H₀.b) ^ 2 + (K.a * H₀.b - K.b * H₀.a) ^ 2 =
        (K.a ^ 2 + K.b ^ 2) * (H₀.a ^ 2 + H₀.b ^ 2) := by ring
    rw [K.norm_sq, H₀.norm_sq, hdet0] at hlag
    linarith
  have hdot1 : dot2 K.normal H₀.normal = 1 := by nlinarith
  have ha_eq : K.a = H₀.a := by
    simp only [dot2_eq_coords, Halfplane.normal_eq_mkPt2, mkPt2_zero, mkPt2_one] at hdot1
    have h1 := K.norm_sq; have h2 := H₀.norm_sq
    nlinarith [sq_nonneg (K.a - H₀.a), sq_nonneg (K.b - H₀.b)]
  have hb_eq : K.b = H₀.b := by
    simp only [dot2_eq_coords, Halfplane.normal_eq_mkPt2, mkPt2_zero, mkPt2_one] at hdot1
    have h1 := K.norm_sq; have h2 := H₀.norm_sq
    nlinarith [sq_nonneg (K.a - H₀.a), sq_nonneg (K.b - H₀.b)]
  have hc_eq : K.c = H₀.c := by
    have h0 := hx_eval0 m₁
    simp only [Halfplane.eval_eq_linear, ha_eq, hb_eq] at hK1 h0
    linarith
  have hKH0 : K = H₀ := Halfplane.ext ha_eq hb_eq hc_eq
  exact hnot1 (hKH0 ▸ hK_mem m₁)

/-- Any strictly expanding chain `Z 0 ≺ Z 1 ≺ ... ≺ Z (m + 1)` of minimum-size set covers of `S`
inside `H` has length `m ≤ H.card` (`main.tex:749-752`). -/
theorem strictly_expanding_minSetCover_length_le {S : Finset (Point 2)} {H : Finset Halfplane}
    {m : ℕ} (Z : Fin (m + 1) → Finset Halfplane)
    (hmin : ∀ i : Fin (m + 1), IsMinSetCover S H (Z i))
    (hprec : ∀ (i : ℕ) (hi : i + 1 < m + 1), Prec (Z ⟨i, by omega⟩) (Z ⟨i + 1, hi⟩)) :
    m ≤ H.card := by
  classical
  by_contra hgt
  push Not at hgt
  have hnotU : ∀ (i : ℕ) (hi : i < m), hpUnion (Z ⟨i, by omega⟩) ≠ Set.univ := fun i hi hu ↦ by
    have hp := hprec i (by omega)
    rw [Prec, hu] at hp
    exact hp.2 (Set.subset_univ _)
  have hmono : ∀ (a b : ℕ) (ha : a < m + 1) (hb : b < m + 1), a ≤ b →
      Preceq (Z ⟨a, ha⟩) (Z ⟨b, hb⟩) := by
    intro a b ha hb hab
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    induction d with
    | zero => exact Set.Subset.rfl
    | succ d ih =>
      exact (ih (by omega) (by omega)).trans (hprec (a + d) (by omega)).1
  have hex_rem : ∀ i : Fin m, ∃ K ∈ H, K ∈ Z ⟨i.1, by omega⟩ ∧ K ∉ Z ⟨i.1 + 1, by omega⟩ := by
    intro i
    have hcard_eq : (Z ⟨i.1, by omega⟩).card = (Z ⟨i.1 + 1, by omega⟩).card :=
      le_antisymm ((hmin ⟨i.1, by omega⟩).2.2 _ (hmin _).1 (hmin _).2.1)
        ((hmin ⟨i.1 + 1, by omega⟩).2.2 _ (hmin _).1 (hmin _).2.1)
    have hne : Z ⟨i.1, by omega⟩ ≠ Z ⟨i.1 + 1, by omega⟩ := fun hEq ↦ by
      have hp := hprec i.1 (by omega)
      rw [Prec, hEq] at hp
      exact lt_irrefl _ hp
    have hnotSub : ¬ Z ⟨i.1, by omega⟩ ⊆ Z ⟨i.1 + 1, by omega⟩ := fun hsub ↦
      hne (Finset.eq_of_subset_of_card_le hsub hcard_eq.ge)
    obtain ⟨K, hK1, hK2⟩ := Finset.not_subset.mp hnotSub
    exact ⟨K, (hmin ⟨i.1, by omega⟩).1 hK1, hK1, hK2⟩
  choose f hfH hfin hfout using hex_rem
  have hcard_lt : Fintype.card { K // K ∈ H } < Fintype.card (Fin m) := by simp [hgt]
  obtain ⟨a, b, hab_ne, hfeq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin m ↦ (⟨f i, hfH i⟩ : { K // K ∈ H })) hcard_lt
  have hf_eq : f a = f b := congrArg Subtype.val hfeq
  wlog hlt : a.1 < b.1 generalizing a b
  · have hlt' : b.1 < a.1 := by
      have : a.1 ≠ b.1 := fun h ↦ hab_ne (Fin.ext h)
      omega
    exact this b a hab_ne.symm hfeq.symm hf_eq.symm hlt'
  have h01 : Preceq (Z ⟨a.1, by omega⟩) (Z ⟨a.1 + 1, by omega⟩) :=
    (hprec a.1 (by omega)).1
  have h12 : Preceq (Z ⟨a.1 + 1, by omega⟩) (Z ⟨b.1, by omega⟩) :=
    hmono (a.1 + 1) b.1 (by omega) (by omega) (by omega)
  have hirr : IsIrreducible (Z ⟨b.1, by omega⟩) := isMinSetCover_irreducible (hmin ⟨b.1, by omega⟩)
  exact not_reenter_of_monotone_union h01 h12 (hfin a) (hfout a) (hf_eq ▸ hfin b) hirr
    (hnotU b.1 b.2)

/-! ### `n^{O(k)}`-Time Local Search Algorithm (Lemma 3.7, `main.tex:723-756`) -/

/-- One step of `k`-swap local search: searches all `k`-tuples `rem` from `Z` and `add` from `H`
for a valid `k`-swap `Z' ⊆ H` with `Z ≺ Z'`, checked via `timeCheckSubsetUnion`. -/
noncomputable def timeLocalSearchStep (H : List Halfplane) (k : ℕ) (Z : List Halfplane) :
    TimeM ℕ (Option (List Halfplane)) :=
  if k = 0 then tickRet none
  else do
    let rems ← timeRawTuples Z k
    let adds ← timeRawTuples H k
    timeFoldl (fun acc rem ↦
      match acc with
      | some _ => tickRet acc
      | none =>
        timeFoldl (fun acc₂ add ↦
          match acc₂ with
          | some _ => tickRet acc₂
          | none => do
            let Z' ← timeFilter (fun K ↦ by
              classical
              exact tickRet (decide ((K ∈ toFset Z ∧ K ∉ toFset rem) ∨ K ∈ toFset add))) H
            let okSize : Bool := by
              classical
              exact decide ((toFset Z \ toFset Z').card = (toFset Z' \ toFset Z).card ∧
                (toFset Z \ toFset Z').card ≤ k)
            if !okSize then tickRet none
            else
              let h1 ← timeCheckSubsetUnion Z Z'
              if !h1 then tickRet none
              else
                let h2 ← timeCheckSubsetUnion Z' Z
                if !h2 then tickRet (some Z') else tickRet none)
          none adds) none rems

/-- Correctness and `n^{O(k)}` step count of one `k`-swap local search step. -/
theorem timeLocalSearchStep_spec (H : List Halfplane) (k : ℕ) (Z : List Halfplane)
    (hZlen : Z.length ≤ H.length) :
    (∀ Z', (timeLocalSearchStep H k Z).ret = some Z' →
      Z'.length ≤ H.length ∧ toFset Z' ⊆ toFset H ∧
      (by classical exact (toFset Z \ toFset Z').card = (toFset Z' \ toFset Z).card ∧
        (toFset Z \ toFset Z').card ≤ k) ∧
      Prec (toFset Z) (toFset Z')) ∧
    ((timeLocalSearchStep H k Z).ret = none → IsKStable (toFset H) k (toFset Z)) ∧
    (timeLocalSearchStep H k Z).time ≤ 30 * (H.length + 1) ^ (2 * k + 5) := by
  classical
  by_cases hk0 : k = 0
  · subst hk0
    refine ⟨fun _ h ↦ by simp [timeLocalSearchStep] at h, fun _ hExp ↦ ?_, ?_⟩
    · obtain ⟨Z', _, ⟨hcard, hle0⟩, hprec⟩ := hExp
      have h1 : toFset Z \ Z' = ∅ := Finset.card_eq_zero.mp (by omega)
      have h2 : Z' \ toFset Z = ∅ := Finset.card_eq_zero.mp (by omega)
      have hEq : toFset Z = Z' :=
        le_antisymm (Finset.sdiff_eq_empty_iff_subset.mp h1)
          (Finset.sdiff_eq_empty_iff_subset.mp h2)
      rw [Prec, hEq] at hprec
      exact lt_irrefl _ hprec
    · simp only [timeLocalSearchStep, ↓reduceIte, time_tickRet]
      have hpow : 1 ≤ (H.length + 1) ^ 5 := Nat.one_le_pow 5 (H.length + 1) (by omega)
      change 1 ≤ 30 * (H.length + 1) ^ 5
      omega
  · let candOf : List Halfplane → List Halfplane → List Halfplane := fun rem add ↦
      H.filter fun K ↦ decide ((K ∈ toFset Z ∧ K ∉ toFset rem) ∨ K ∈ toFset add)
    let isGood : List Halfplane → Prop := fun Z' ↦
      ((toFset Z \ toFset Z').card = (toFset Z' \ toFset Z).card ∧
        (toFset Z \ toFset Z').card ≤ k) ∧
      Prec (toFset Z) (toFset Z')
    let innerStep : List Halfplane → Option (List Halfplane) → List Halfplane →
        Option (List Halfplane) := fun rem acc₂ add ↦
      match acc₂ with
      | some _ => acc₂
      | none =>
        let Z' := candOf rem add
        if isGood Z' then some Z' else none
    let stepM : List Halfplane → Option (List Halfplane) → List Halfplane →
        TimeM ℕ (Option (List Halfplane)) := fun rem acc₂ add ↦
      match acc₂ with
      | some _ => tickRet acc₂
      | none => do
        let Z' ← timeFilter (fun K ↦
          tickRet (decide ((K ∈ toFset Z ∧ K ∉ toFset rem) ∨ K ∈ toFset add))) H
        let okSize : Bool := decide ((toFset Z \ toFset Z').card = (toFset Z' \ toFset Z).card ∧
          (toFset Z \ toFset Z').card ≤ k)
        if !okSize then tickRet none
        else
          let h1 ← timeCheckSubsetUnion Z Z'
          if !h1 then tickRet none
          else
            let h2 ← timeCheckSubsetUnion Z' Z
            if !h2 then tickRet (some Z') else tickRet none
    have hstepM_ret : ∀ rem acc₂ add, (stepM rem acc₂ add).ret = innerStep rem acc₂ add := by
      intro rem acc₂ add
      dsimp only [stepM, innerStep]
      cases acc₂ with
      | some _ => simp
      | none =>
        simp only [TimeM.ret_bind, ret_timeFilter, ret_tickRet]
        change (if (!(decide ((toFset Z \ toFset (candOf rem add)).card =
            (toFset (candOf rem add) \ toFset Z).card ∧
            (toFset Z \ toFset (candOf rem add)).card ≤ k))) = true then tickRet none else do
              let h1 ← timeCheckSubsetUnion Z (candOf rem add)
              if !h1 then tickRet none
              else
                let h2 ← timeCheckSubsetUnion (candOf rem add) Z
                if !h2 then tickRet (some (candOf rem add)) else tickRet none).ret =
          if isGood (candOf rem add) then some (candOf rem add) else none
        by_cases hsz : (toFset Z \ toFset (candOf rem add)).card =
            (toFset (candOf rem add) \ toFset Z).card ∧
            (toFset Z \ toFset (candOf rem add)).card ≤ k
        · have hdec : decide ((toFset Z \ toFset (candOf rem add)).card =
              (toFset (candOf rem add) \ toFset Z).card ∧
              (toFset Z \ toFset (candOf rem add)).card ≤ k) = true := decide_eq_true hsz
          simp only [hdec, Bool.not_true, Bool.false_eq_true, ↓reduceIte, TimeM.ret_bind]
          by_cases h1 : (timeCheckSubsetUnion Z (candOf rem add)).ret = true
          · have hsub1 : hpUnion (toFset Z) ⊆ hpUnion (toFset (candOf rem add)) :=
              (ret_timeCheckSubsetUnion Z (candOf rem add)).mp h1
            simp only [h1, Bool.not_true, Bool.false_eq_true, ↓reduceIte, TimeM.ret_bind]
            by_cases h2 : (timeCheckSubsetUnion (candOf rem add) Z).ret = true
            · have hsub2 : hpUnion (toFset (candOf rem add)) ⊆ hpUnion (toFset Z) :=
                (ret_timeCheckSubsetUnion (candOf rem add) Z).mp h2
              have hnotP : ¬ isGood (candOf rem add) := fun hg ↦ hg.2.2 hsub2
              simp only [h2, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ret_tickRet, hnotP]
            · have hnot2 : ¬ hpUnion (toFset (candOf rem add)) ⊆ hpUnion (toFset Z) := fun hs ↦
                h2 ((ret_timeCheckSubsetUnion (candOf rem add) Z).mpr hs)
              have hgood : isGood (candOf rem add) := ⟨hsz, hsub1, hnot2⟩
              have h2f : (timeCheckSubsetUnion (candOf rem add) Z).ret = false :=
                Bool.eq_false_iff.mpr h2
              simp only [h2f, Bool.not_false, ↓reduceIte, ret_tickRet, hgood]
          · have hnot1 : ¬ hpUnion (toFset Z) ⊆ hpUnion (toFset (candOf rem add)) := fun hs ↦
              h1 ((ret_timeCheckSubsetUnion Z (candOf rem add)).mpr hs)
            have hnotP : ¬ isGood (candOf rem add) := fun hg ↦ hnot1 hg.2.1
            have h1f : (timeCheckSubsetUnion Z (candOf rem add)).ret = false :=
              Bool.eq_false_iff.mpr h1
            simp only [h1f, Bool.not_false, ↓reduceIte, ret_tickRet, hnotP]
        · have hnotP : ¬ isGood (candOf rem add) := fun hg ↦ hsz hg.1
          have hdec : decide ((toFset Z \ toFset (candOf rem add)).card =
              (toFset (candOf rem add) \ toFset Z).card ∧
              (toFset Z \ toFset (candOf rem add)).card ≤ k) = false := decide_eq_false hsz
          simp only [hdec, Bool.not_false, ↓reduceIte, ret_tickRet, hnotP]
    have hinner : ∀ (rem : List Halfplane) (adds : List (List Halfplane))
        (acc : Option (List Halfplane)),
        (∀ Z', acc = some Z' → Z'.length ≤ H.length ∧ toFset Z' ⊆ toFset H ∧ isGood Z') →
        let res := adds.foldl (innerStep rem) acc
        (∀ Z', res = some Z' → Z'.length ≤ H.length ∧ toFset Z' ⊆ toFset H ∧ isGood Z') ∧
        (acc.isSome = true → res.isSome = true) ∧
        ((∃ add ∈ adds, isGood (candOf rem add)) → res.isSome = true) := by
      intro rem adds
      induction adds with
      | nil => intro acc hacc; exact ⟨hacc, id, fun ⟨_, h, _⟩ ↦ by cases h⟩
      | cons add rest ih =>
        intro acc hacc
        simp only [List.foldl_cons]
        have hacc' : ∀ Z', innerStep rem acc add = some Z' →
            Z'.length ≤ H.length ∧ toFset Z' ⊆ toFset H ∧ isGood Z' := by
          intro Z' hEq
          dsimp only [innerStep] at hEq
          cases acc with
          | some _ => exact hacc Z' hEq
          | none =>
            split_ifs at hEq with hg
            · cases hEq
              exact ⟨List.length_filter_le _ _,
                fun K hK ↦ mem_toFset.mpr (List.mem_of_mem_filter (mem_toFset.mp hK)), hg⟩
        have hs := ih (innerStep rem acc add) hacc'
        refine ⟨hs.1, fun ha ↦ hs.2.1 ?_, fun ⟨a, ha, hg⟩ ↦ ?_⟩
        · cases acc with
          | none => simp at ha
          | some _ => simp [innerStep]
        · rcases List.mem_cons.mp ha with rfl | hrest
          · refine hs.2.1 ?_
            cases acc with
            | some _ => simp [innerStep]
            | none => simp [innerStep, hg]
          · exact hs.2.2 ⟨a, hrest, hg⟩
    let outerStep : Option (List Halfplane) → List Halfplane → Option (List Halfplane) :=
      fun acc rem ↦ match acc with
        | some _ => acc
        | none => (timeRawTuples H k).ret.foldl (innerStep rem) none
    have houter : ∀ (rems : List (List Halfplane)) (acc : Option (List Halfplane)),
        (∀ Z', acc = some Z' → Z'.length ≤ H.length ∧ toFset Z' ⊆ toFset H ∧ isGood Z') →
        let res := rems.foldl outerStep acc
        (∀ Z', res = some Z' → Z'.length ≤ H.length ∧ toFset Z' ⊆ toFset H ∧ isGood Z') ∧
        (acc.isSome = true → res.isSome = true) ∧
        ((∃ rem ∈ rems, ∃ add ∈ (timeRawTuples H k).ret, isGood (candOf rem add)) →
          res.isSome = true) := by
      intro rems
      induction rems with
      | nil => intro acc hacc; exact ⟨hacc, id, fun ⟨_, h, _⟩ ↦ by cases h⟩
      | cons rem rest ih =>
        intro acc hacc
        simp only [List.foldl_cons]
        have hin := hinner rem (timeRawTuples H k).ret none (fun _ h ↦ by cases h)
        have hacc' : ∀ Z', outerStep acc rem = some Z' →
            Z'.length ≤ H.length ∧ toFset Z' ⊆ toFset H ∧ isGood Z' := by
          intro Z' hEq
          dsimp only [outerStep] at hEq
          cases acc with
          | some _ => exact hacc Z' hEq
          | none => exact hin.1 Z' hEq
        have hs := ih (outerStep acc rem) hacc'
        refine ⟨hs.1, fun ha ↦ hs.2.1 ?_, fun ⟨r, hr, a, ha, hg⟩ ↦ ?_⟩
        · cases acc with
          | none => simp at ha
          | some _ => simp [outerStep]
        · rcases List.mem_cons.mp hr with rfl | hrest
          · refine hs.2.1 ?_
            cases acc with
            | some _ => simp [outerStep]
            | none => exact hin.2.2 ⟨a, ha, hg⟩
          · exact hs.2.2 ⟨r, hrest, a, ha, hg⟩
    have hret_eq : (timeLocalSearchStep H k Z).ret =
        (timeRawTuples Z k).ret.foldl outerStep none := by
      unfold timeLocalSearchStep
      simp only [hk0, ↓reduceIte, TimeM.ret_bind, ret_timeFoldl]
      congr 1; funext acc rem
      cases acc with
      | some _ => simp [outerStep]
      | none =>
        dsimp only [outerStep]
        rw [ret_timeFoldl]
        congr 1; funext acc₂ add
        exact hstepM_ret rem acc₂ add
    have hmain := houter (timeRawTuples Z k).ret none (fun _ h ↦ by cases h)
    have hrawZ := timeRawTuples_spec Z k
    have hrawH := timeRawTuples_spec H k
    refine ⟨fun Z' hZ' ↦ ?_, fun hnone hExp ↦ ?_, ?_⟩
    · rw [hret_eq] at hZ'
      obtain ⟨hl, hs, hg⟩ := hmain.1 Z' hZ'
      exact ⟨hl, hs, hg.1, hg.2⟩
    · obtain ⟨Z', hZ'H, ⟨hcardEq, hcardLe⟩, hprec⟩ := hExp
      have hne_sdiff : (toFset Z \ Z').Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have h0 : (Z' \ toFset Z).card = 0 := by rw [← hcardEq, hemp]; simp
        have h2 : Z' \ toFset Z = ∅ := Finset.card_eq_zero.mp h0
        have hEq : toFset Z = Z' :=
          le_antisymm (Finset.sdiff_eq_empty_iff_subset.mp hemp)
            (Finset.sdiff_eq_empty_iff_subset.mp h2)
        rw [Prec, hEq] at hprec
        exact lt_irrefl _ hprec
      have hne_add : (Z' \ toFset Z).Nonempty := by
        rw [← Finset.card_pos, ← hcardEq, Finset.card_pos]
        exact hne_sdiff
      have hpad : ∀ {A : Finset Halfplane} {L : List Halfplane},
          A ⊆ toFset L → A.Nonempty → A.card ≤ k →
          ∃ t ∈ (timeRawTuples L k).ret, toFset t = A := by
        intro A L hAL hAne hAc
        obtain ⟨a₀, ha₀⟩ := hAne
        let base := A.toList
        let t := base ++ List.replicate (k - base.length) a₀
        have hblen : base.length = A.card := Finset.length_toList A
        have htlen : t.length = k := by simp [t, hblen]; omega
        have htset : toFset t = A := by
          ext K
          simp only [t, mem_toFset, List.mem_append, List.mem_replicate, base, Finset.mem_toList]
          constructor
          · rintro (h | ⟨_, rfl⟩)
            · exact h
            · exact ha₀
          · exact Or.inl
        refine ⟨t, ((timeRawTuples_spec L k).1 t).mpr ⟨htlen, fun K hK ↦ ?_⟩, htset⟩
        exact mem_toFset.mp (hAL (htset ▸ mem_toFset.mpr hK))
      obtain ⟨rem, hrem_in, hrem_set⟩ := hpad (Finset.sdiff_subset) hne_sdiff hcardLe
      obtain ⟨add, hadd_in, hadd_set⟩ := hpad (Finset.sdiff_subset.trans hZ'H) hne_add (by omega)
      have hcand_eq : toFset (candOf rem add) = Z' := by
        ext K
        rw [mem_toFset]
        dsimp only [candOf]
        rw [List.mem_filter]
        simp only [decide_eq_true_eq, hrem_set, hadd_set, Finset.mem_sdiff]
        constructor
        · rintro ⟨_, ⟨hKZ, hnot⟩ | ⟨hKZ', _⟩⟩
          · by_contra hnot'; exact hnot ⟨hKZ, hnot'⟩
          · exact hKZ'
        · intro hKZ'
          refine ⟨mem_toFset.mp (hZ'H hKZ'), ?_⟩
          by_cases hKZ : K ∈ toFset Z
          · exact Or.inl ⟨hKZ, fun h ↦ h.2 hKZ'⟩
          · exact Or.inr ⟨hKZ', hKZ⟩
      have hgood : isGood (candOf rem add) := by
        dsimp only [isGood]; rw [hcand_eq]; exact ⟨⟨hcardEq, hcardLe⟩, hprec⟩
      have hsome := hmain.2.2 ⟨rem, hrem_in, add, hadd_in, hgood⟩
      rw [← hret_eq, hnone] at hsome
      simp at hsome
    · unfold timeLocalSearchStep
      simp only [hk0, ↓reduceIte, TimeM.time_bind]
      have hstep_time : ∀ rem acc₂ add,
          (stepM rem acc₂ add).time ≤ 10 * (H.length + 1) ^ 4 := by
        intro rem acc₂ add
        dsimp only [stepM]
        cases acc₂ with
        | some _ =>
          simp only [time_tickRet]
          have := Nat.one_le_pow 4 (H.length + 1) (by omega); omega
        | none =>
          simp only [TimeM.time_bind]
          have hf := time_timeFilter_le (fun K : Halfplane ↦
            tickRet (decide ((K ∈ toFset Z ∧ K ∉ toFset rem) ∨ K ∈ toFset add))) H 1
            (fun _ _ ↦ by simp)
          have hlen_c : (candOf rem add).length ≤ H.length := List.length_filter_le _ _
          have hexp : H.length * (4 * (H.length + 1) ^ 3 + 1) ≤
              4 * (H.length + 1) ^ 4 + H.length := by
            have h1 : H.length * (4 * (H.length + 1) ^ 3) ≤ 4 * (H.length + 1) ^ 4 := by
              calc H.length * (4 * (H.length + 1) ^ 3)
                  = 4 * (H.length * (H.length + 1) ^ 3) := by ring
                _ ≤ 4 * ((H.length + 1) * (H.length + 1) ^ 3) :=
                    Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right _ (by omega))
                _ = 4 * (H.length + 1) ^ 4 := by rw [← pow_succ']
            have h2 : H.length * (4 * (H.length + 1) ^ 3 + 1) =
                H.length * (4 * (H.length + 1) ^ 3) + H.length := by ring
            omega
          have hrest : (if (!(decide ((toFset Z \ toFset (candOf rem add)).card =
              (toFset (candOf rem add) \ toFset Z).card ∧
              (toFset Z \ toFset (candOf rem add)).card ≤ k))) = true then tickRet none else do
              let h1 ← timeCheckSubsetUnion Z (candOf rem add)
              if (!h1) = true then tickRet none else do
                let h2 ← timeCheckSubsetUnion (candOf rem add) Z
                if (!h2) = true then tickRet (some (candOf rem add)) else tickRet none).time ≤
              8 * (H.length + 1) ^ 4 + 2 * (H.length + 1) := by
            split_ifs
            · simp only [time_tickRet]; omega
            · simp only [TimeM.time_bind]
              have hc1 := time_timeCheckSubsetUnion_le Z (candOf rem add)
              have hc1' : (timeCheckSubsetUnion Z (candOf rem add)).time ≤
                  H.length * (4 * (H.length + 1) ^ 3 + 1) :=
                hc1.trans (Nat.mul_le_mul hZlen (by
                  have := Nat.pow_le_pow_left
                    (show (candOf rem add).length + 1 ≤ H.length + 1 by omega) 3
                  omega))
              split_ifs
              · simp only [time_tickRet]; omega
              · simp only [TimeM.time_bind]
                have hc2 := time_timeCheckSubsetUnion_le (candOf rem add) Z
                have hc2' : (timeCheckSubsetUnion (candOf rem add) Z).time ≤
                    H.length * (4 * (H.length + 1) ^ 3 + 1) :=
                  hc2.trans (Nat.mul_le_mul hlen_c (by
                    have := Nat.pow_le_pow_left (show Z.length + 1 ≤ H.length + 1 by omega) 3
                    omega))
                have htail : (if (!(timeCheckSubsetUnion (candOf rem add) Z).ret) = true
                    then tickRet (some (candOf rem add)) else tickRet none).time ≤ 1 := by
                  split_ifs <;> simp
                omega
          have h00 : 2 * H.length + (8 * (H.length + 1) ^ 4 + 2 * (H.length + 1)) ≤
              10 * (H.length + 1) ^ 4 := by
            by_cases h0 : H.length = 0
            · simp [h0]
            · have : 2 ≤ H.length + 1 := by omega
              have hcub : 2 ≤ (H.length + 1) ^ 3 := by
                calc 2 ≤ 2 ^ 3 := by norm_num
                  _ ≤ (H.length + 1) ^ 3 := Nat.pow_le_pow_left this 3
              have h4' : 2 * (H.length + 1) ≤ (H.length + 1) ^ 4 := by
                have := Nat.mul_le_mul_right (H.length + 1) hcub
                rw [← pow_succ] at this; exact this
              omega
          change (timeFilter _ H).time + _ ≤ _
          have hretF : (timeFilter (fun K : Halfplane ↦
              tickRet (decide ((K ∈ toFset Z ∧ K ∉ toFset rem) ∨ K ∈ toFset add))) H).ret =
              candOf rem add := by simp [ret_timeFilter, candOf]
          rw [hretF]
          omega
      have hfold_time : (timeFoldl (fun acc rem ↦
          match acc with
          | some _ => tickRet acc
          | none => timeFoldl (stepM rem) none (timeRawTuples H k).ret)
          none (timeRawTuples Z k).ret).time ≤
          (H.length + 1) ^ k * ((H.length + 1) ^ k * (10 * (H.length + 1) ^ 4 + 1) + 1) := by
        have hlenZ : (timeRawTuples Z k).ret.length ≤ (H.length + 1) ^ k :=
          hrawZ.2.1.trans (Nat.pow_le_pow_left (by omega) k)
        have hlenH : (timeRawTuples H k).ret.length ≤ (H.length + 1) ^ k :=
          hrawH.2.1.trans (Nat.pow_le_pow_left (by omega) k)
        refine (time_timeFoldl_le _ none (timeRawTuples Z k).ret
          ((H.length + 1) ^ k * (10 * (H.length + 1) ^ 4 + 1)) fun acc rem _ ↦ ?_).trans
          (Nat.mul_le_mul_right _ hlenZ)
        cases acc with
        | some _ =>
          simp only [time_tickRet]
          have h1 : 1 ≤ (H.length + 1) ^ k := Nat.one_le_pow k _ (by omega)
          have h2 : 1 ≤ 10 * (H.length + 1) ^ 4 + 1 := by omega
          exact Nat.mul_le_mul h1 h2
        | none =>
          exact (time_timeFoldl_le (stepM rem) none (timeRawTuples H k).ret
            (10 * (H.length + 1) ^ 4) fun a₂ add _ ↦ hstep_time rem a₂ add).trans
            (Nat.mul_le_mul_right _ hlenH)
      have htZ : (timeRawTuples Z k).time ≤ 3 * (H.length + 1) ^ (k + 1) :=
        hrawZ.2.2.trans (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left (by omega) (k + 1)))
      have htH : (timeRawTuples H k).time ≤ 3 * (H.length + 1) ^ (k + 1) := hrawH.2.2
      have hpow1 : (H.length + 1) ^ (k + 1) ≤ (H.length + 1) ^ (2 * k + 5) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have hbig : (H.length + 1) ^ k *
            ((H.length + 1) ^ k * (10 * (H.length + 1) ^ 4 + 1) + 1) ≤
          13 * (H.length + 1) ^ (2 * k + 5) := by
        have h1 : 1 ≤ (H.length + 1) ^ 4 := Nat.one_le_pow 4 _ (by omega)
        have h3 : (H.length + 1) ^ k * (10 * (H.length + 1) ^ 4 + 1) + 1 ≤
            12 * (H.length + 1) ^ (k + 4) := by
          have ha : (H.length + 1) ^ k * (10 * (H.length + 1) ^ 4 + 1) ≤
              (H.length + 1) ^ k * (11 * (H.length + 1) ^ 4) :=
            Nat.mul_le_mul_left _ (by omega)
          have hb : (H.length + 1) ^ k * (11 * (H.length + 1) ^ 4) =
              11 * (H.length + 1) ^ (k + 4) := by rw [pow_add]; ring
          have hc : 1 ≤ (H.length + 1) ^ (k + 4) := Nat.one_le_pow (k + 4) _ (by omega)
          omega
        calc (H.length + 1) ^ k * ((H.length + 1) ^ k * (10 * (H.length + 1) ^ 4 + 1) + 1)
            ≤ (H.length + 1) ^ k * (12 * (H.length + 1) ^ (k + 4)) := Nat.mul_le_mul_left _ h3
          _ = 12 * (H.length + 1) ^ (2 * k + 4) := by
              rw [show 2 * k + 4 = k + (k + 4) by omega, pow_add]; ring
          _ ≤ 13 * (H.length + 1) ^ (2 * k + 5) := by
              have := Nat.pow_le_pow_right (show 1 ≤ H.length + 1 by omega)
                (show 2 * k + 4 ≤ 2 * k + 5 by omega)
              omega
      change (timeRawTuples Z k).time + ((timeRawTuples H k).time +
        (timeFoldl (fun acc rem ↦ match acc with
          | some _ => tickRet acc
          | none => timeFoldl (stepM rem) none (timeRawTuples H k).ret)
          none (timeRawTuples Z k).ret).time) ≤ _
      omega

/-- Local search loop performing at most `rem` expansion steps starting from `Z`. -/
noncomputable def halfplaneLocalSearchLoop (H : List Halfplane) (k : ℕ) :
    ℕ → List Halfplane → TimeM ℕ (List Halfplane)
  | 0, Z => tickRet Z
  | rem + 1, Z => do
    let next ← timeLocalSearchStep H k Z
    match next with
    | none => tickRet Z
    | some Z' => halfplaneLocalSearchLoop H k rem Z'

/-- **Lemma 3.7 algorithm (`main.tex:723-756`)**: computes a `k`-stable minimum-size set cover
of `S` inside `H` in `n^{O(k)}` time by starting from `halfplaneMinSizeCoverAlg` and running
at most `|H| + 1` local-search steps. -/
noncomputable def halfplaneLocalSearch (S : List (Point 2)) (H : List Halfplane) (k : ℕ) :
    TimeM ℕ (Option (List Halfplane)) := do
  let init ← halfplaneMinSizeCoverAlg S H
  match init with
  | none => tickRet none
  | some Z₀ =>
    let Z₀' ← timeFilter (fun K ↦ by classical exact tickRet (decide (K ∈ toFset Z₀))) H
    let Z ← halfplaneLocalSearchLoop H k (H.length + 1) Z₀'
    tickRet (some Z)

/-- **Lemma 3.7 (`\label{lem-localsearch}`, `main.tex:723-756`)**: If `S` can be covered by `H`,
`halfplaneLocalSearch S H k` returns a `k`-stable minimum-size set cover of `S` inside `H` in
`O((|H| + 5)^{2k + 24})` time (`n^{O(k)}`). -/
theorem lem_localsearch (S : List (Point 2)) (H : List Halfplane) (k : ℕ)
    (hcov : IsSetCover (toFset S) (toFset H)) :
    ∃ Z, (halfplaneLocalSearch S H k).ret = some Z ∧
      IsMinSetCover (toFset S) (toFset H) (toFset Z) ∧
      IsKStable (toFset H) k (toFset Z) ∧
      (halfplaneLocalSearch S H k).time ≤ 75 * (H.length + 5) ^ (2 * k + 24) := by
  classical
  have hinit := halfplaneMinSizeCoverAlg_spec S H
  obtain ⟨Z₀, hZ₀ret, hZ₀min⟩ := hinit.2.1 hcov
  let Z₀' : List Halfplane := H.filter fun K ↦ decide (K ∈ toFset Z₀)
  have hZ₀'set : toFset Z₀' = toFset Z₀ := by
    ext K; simp only [Z₀', mem_toFset, List.mem_filter, decide_eq_true_eq]
    exact ⟨And.right, fun h ↦ ⟨mem_toFset.mp (hZ₀min.1 (mem_toFset.mpr h)), h⟩⟩
  have hZ₀'min : IsMinSetCover (toFset S) (toFset H) (toFset Z₀') := hZ₀'set.symm ▸ hZ₀min
  have hZ₀'len : Z₀'.length ≤ H.length := List.length_filter_le _ _
  have hloop : ∀ (rem : ℕ) (Z : List Halfplane),
      IsMinSetCover (toFset S) (toFset H) (toFset Z) →
      Z.length ≤ H.length →
      (IsMinSetCover (toFset S) (toFset H) (toFset (halfplaneLocalSearchLoop H k rem Z).ret) ∧
       (IsKStable (toFset H) k (toFset (halfplaneLocalSearchLoop H k rem Z).ret) ∨
        ∃ chain : Fin (rem + 1) → Finset Halfplane,
          chain ⟨0, Nat.zero_lt_succ rem⟩ = toFset Z ∧
          (∀ i, IsMinSetCover (toFset S) (toFset H) (chain i)) ∧
          (∀ (i : ℕ) (hi : i + 1 < rem + 1), Prec (chain ⟨i, by omega⟩) (chain ⟨i + 1, hi⟩))) ∧
       (halfplaneLocalSearchLoop H k rem Z).time ≤
          (rem + 1) * (30 * (H.length + 1) ^ (2 * k + 5) + 1)) := by
    intro rem
    induction rem with
    | zero =>
      intro Z hZmin _
      refine ⟨by simpa [halfplaneLocalSearchLoop] using hZmin, Or.inr ?_, ?_⟩
      · refine ⟨fun _ ↦ toFset Z, rfl, fun _ ↦ hZmin, fun _ hi ↦ by omega⟩
      · simp [halfplaneLocalSearchLoop]
    | succ rem ih =>
      intro Z hZmin hZlen
      have hstep := timeLocalSearchStep_spec H k Z hZlen
      cases hnext : (timeLocalSearchStep H k Z).ret with
      | none =>
        have hst : IsKStable (toFset H) k (toFset Z) := hstep.2.1 hnext
        refine ⟨by simpa [halfplaneLocalSearchLoop, hnext] using hZmin,
          Or.inl (by simpa [halfplaneLocalSearchLoop, hnext] using hst), ?_⟩
        simp only [halfplaneLocalSearchLoop, TimeM.time_bind, hnext, time_tickRet]
        have ht := hstep.2.2
        have hm : 30 * (H.length + 1) ^ (2 * k + 5) + 1 ≤
            (rem + 1 + 1) * (30 * (H.length + 1) ^ (2 * k + 5) + 1) :=
          Nat.le_mul_of_pos_left _ (by omega)
        omega
      | some Z' =>
        obtain ⟨hZ'len, hZ'H, ⟨hcardEq, _⟩, hprec⟩ := hstep.1 Z' hnext
        have hZ'card : (toFset Z').card = (toFset Z).card := by
          have h1 := Finset.card_sdiff_add_card_inter (toFset Z) (toFset Z')
          have h2 := Finset.card_sdiff_add_card_inter (toFset Z') (toFset Z)
          rw [Finset.inter_comm] at h2
          omega
        have hZ'cov : IsSetCover (toFset S) (toFset Z') := fun p hp ↦ by
          obtain ⟨K, hKZ, hpK⟩ := hZmin.2.1 p hp
          exact mem_hpUnion_iff.mp (hprec.1 (mem_hpUnion_iff.mpr ⟨K, hKZ, hpK⟩))
        have hZ'min : IsMinSetCover (toFset S) (toFset H) (toFset Z') :=
          ⟨hZ'H, hZ'cov, fun W hWH hWcov ↦ by rw [hZ'card]; exact hZmin.2.2 W hWH hWcov⟩
        obtain ⟨hret_min, hret_or, hret_time⟩ := ih Z' hZ'min hZ'len
        refine ⟨by simpa [halfplaneLocalSearchLoop, hnext] using hret_min, ?_, ?_⟩
        · rcases hret_or with hst | ⟨ch, hch0, hchmin, hchprec⟩
          · exact Or.inl (by simpa [halfplaneLocalSearchLoop, hnext] using hst)
          · right
            let ch' : Fin (rem + 2) → Finset Halfplane := fun i ↦
              if hi : i.1 = 0 then toFset Z else ch ⟨i.1 - 1, by omega⟩
            refine ⟨ch', by simp [ch'], fun i ↦ ?_, fun i hi ↦ ?_⟩
            · dsimp only [ch']; split_ifs
              · exact hZmin
              · exact hchmin _
            · dsimp only [ch']
              by_cases hi0 : i = 0
              · subst hi0
                simp only [↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
                  Nat.add_sub_cancel, hch0]
                exact hprec
              · have h1 : ¬ i + 1 = 0 := by omega
                simp only [hi0, h1, ↓reduceDIte]
                have := hchprec (i - 1) (by omega)
                have heq2 : (⟨i - 1 + 1, by omega⟩ : Fin (rem + 1)) = ⟨i + 1 - 1, by omega⟩ := by
                  apply Fin.ext; simp; omega
                rwa [heq2] at this
        · simp only [halfplaneLocalSearchLoop, TimeM.time_bind, hnext]
          have ht := hstep.2.2
          have hmul : (rem + 1 + 1) * (30 * (H.length + 1) ^ (2 * k + 5) + 1) =
              (30 * (H.length + 1) ^ (2 * k + 5) + 1) +
              (rem + 1) * (30 * (H.length + 1) ^ (2 * k + 5) + 1) := by ring
          omega
  obtain ⟨hfinal_min, hfinal_or, hfinal_time⟩ := hloop (H.length + 1) Z₀' hZ₀'min hZ₀'len
  have hfinal_stable :
      IsKStable (toFset H) k (toFset (halfplaneLocalSearchLoop H k (H.length + 1) Z₀').ret) := by
    rcases hfinal_or with hst | ⟨ch, _, hchmin, hchprec⟩
    · exact hst
    · exfalso
      have hle := strictly_expanding_minSetCover_length_le ch hchmin hchprec
      have hc : (toFset H).card ≤ H.length := card_toFset_le H
      omega
  refine ⟨(halfplaneLocalSearchLoop H k (H.length + 1) Z₀').ret, ?_, hfinal_min, hfinal_stable, ?_⟩
  · unfold halfplaneLocalSearch
    simp only [TimeM.ret_bind, hZ₀ret, ret_timeFilter, ret_tickRet]
    rfl
  · unfold halfplaneLocalSearch
    simp only [TimeM.time_bind, hZ₀ret, ret_timeFilter, ret_tickRet, time_tickRet]
    have ht1 : (halfplaneMinSizeCoverAlg S H).time ≤ 40 * (H.length + 5) ^ 23 := hinit.2.2
    have ht2 := time_timeFilter_le (fun K : Halfplane ↦ tickRet (decide (K ∈ toFset Z₀))) H 1
      (fun _ _ ↦ by simp)
    have ht3 : (halfplaneLocalSearchLoop H k (H.length + 1) Z₀').time ≤
        (H.length + 2) * (30 * (H.length + 1) ^ (2 * k + 5) + 1) := hfinal_time
    have hbig : (H.length + 2) * (30 * (H.length + 1) ^ (2 * k + 5) + 1) ≤
        31 * (H.length + 5) ^ (2 * k + 24) := by
      have h1 : 1 ≤ (H.length + 1) ^ (2 * k + 5) := Nat.one_le_pow _ _ (by omega)
      have h2 : (H.length + 2) * (30 * (H.length + 1) ^ (2 * k + 5) + 1) ≤
          (H.length + 5) * (31 * (H.length + 5) ^ (2 * k + 5)) :=
        Nat.mul_le_mul (by omega)
          (by have := Nat.pow_le_pow_left (show H.length + 1 ≤ H.length + 5 by omega) (2 * k + 5)
              omega)
      have h3 : (H.length + 5) * (31 * (H.length + 5) ^ (2 * k + 5)) =
          31 * (H.length + 5) ^ (2 * k + 6) := by rw [pow_succ']; ring
      have h4 : (H.length + 5) ^ (2 * k + 6) ≤ (H.length + 5) ^ (2 * k + 24) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hp23 : (H.length + 5) ^ 23 ≤ (H.length + 5) ^ (2 * k + 24) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hp1 : 2 * H.length + 1 ≤ 4 * (H.length + 5) ^ (2 * k + 24) := by
      have hge : H.length + 5 ≤ (H.length + 5) ^ (2 * k + 24) := by
        calc H.length + 5 = (H.length + 5) ^ 1 := (pow_one _).symm
          _ ≤ (H.length + 5) ^ (2 * k + 24) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    change (halfplaneMinSizeCoverAlg S H).time +
      ((timeFilter (fun K : Halfplane ↦ tickRet (decide (K ∈ toFset Z₀))) H).time +
      ((halfplaneLocalSearchLoop H k (H.length + 1) Z₀').time + 1)) ≤ _
    omega

end Papers.arxiv_2305_03985
