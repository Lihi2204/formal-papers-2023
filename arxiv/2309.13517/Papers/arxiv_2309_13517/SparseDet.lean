module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guangxu Yang, Jiapeng Zhang, "Lifting
   Theorems Meet Information Complexity: Known and New Lower Bounds of Set-disjointness",
   arXiv:2309.13517, https://arxiv.org/abs/2309.13517. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Communication.Protocol
public import Papers.arxiv_2309_13517.Defs
public import Papers.arxiv_2309_13517.SparseSquare
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deterministic lower bounds for sparse unique-disjointness

This module formalizes the second half of Section 5 (`deterministic.tex:143-240`) and Theorem 1.3
(`thm: sdisk_dcc`, `introduction.tex:78-81`) of `arXiv:2309.13517`:

- Sub-squares (`Square.restrict`), square density (`Square.density`), and the long-path
  protocol-tree induction (Algorithm `algorithm:simulation`) on top of the squares, thickness
  lemma, and projection lemma from `SparseSquare`.
- Theorem `thm: sdisk_dcc` for `s-UEQUAL` (`sUEQUAL_det_lower_bound`) and `s-UDISJ`
  (`sUDISJ_det_lower_bound`, `sUDISJ_det_ecomplexity_lower_bound`): for every `ε > 0`, there is
  `c > 0` such that for all `n ≥ 1` and `1 ≤ s ≤ n^(1/2 - ε)`, every deterministic two-party
  protocol solving `s-UDISJ` communicates at least `c · s · log₂(n / s)` bits.
-/

public section

namespace Papers.arxiv_2309_13517

open Cslib.Communication Finset

section Squares

variable {s : ℕ} {B : Type*} [Fintype B] [DecidableEq B]

/-! ## Sub-squares, density, and Algorithm 2 (Finding a long path, `deterministic.tex:143-240`) -/

/-- Sub-square `Q|_{X' × Y'}` (`deterministic.tex:147-155`). -/
noncomputable def Square.restrict (Q : Square s B) (X' Y' : Set (Fin s → B)) : Square s B := by
  classical
  exact
    { coords := Q.coords
      vals := Q.vals.filter fun z ↦
        (∃ x ∈ X', AgreesOn Q.coords x z ∧ ∀ i ∉ Q.coords, x i ∈ Q.avoid i) ∧
        (∃ y ∈ Y', AgreesOn Q.coords y z ∧ ∀ i ∉ Q.coords, y i ∉ Q.avoid i)
      supported := fun z hz ↦ Q.supported z (Finset.filter_subset _ _ hz)
      avoid := Q.avoid }

theorem Square.mem_restrict_vals_iff {Q : Square s B} {X' Y' : Set (Fin s → B)}
    {z : Fin s → Option B} :
    z ∈ (Q.restrict X' Y').vals ↔ z ∈ Q.vals ∧
      (∃ x ∈ X', AgreesOn Q.coords x z ∧ ∀ i ∉ Q.coords, x i ∈ Q.avoid i) ∧
      (∃ y ∈ Y', AgreesOn Q.coords y z ∧ ∀ i ∉ Q.coords, y i ∉ Q.avoid i) := by
  unfold Square.restrict
  simp only [Finset.mem_filter]

theorem Square.restrict_inRect (Q : Square s B) (X' Y' : Set (Fin s → B)) :
    (Q.restrict X' Y').InRect X' Y' := by
  rw [Square.inRect_iff]
  intro z hz
  exact (Square.mem_restrict_vals_iff.mp hz).2

theorem Square.restrict_vals_subset (Q : Square s B) (X' Y' : Set (Fin s → B)) :
    (Q.restrict X' Y').vals ⊆ Q.vals := by
  classical
  exact Finset.filter_subset _ _

/-- Square density `E(Q) = log₂ (|S| / |B|^|I|)` (`deterministic.tex:157-162`). -/
noncomputable def Square.density (Q : Square s B) : ℝ :=
  Real.logb 2 ((Q.vals.card : ℝ) / ((Fintype.card B : ℝ) ^ Q.coords.card))

/-- When `X` is partitioned into `X₀ ∪ X₁`, at least one half preserves at least half of
`Q.vals`. -/
private theorem exists_child_alice_half {Q : Square s B} {X Y : Set (Fin s → B)}
    (hQ : Q.InRect X Y) (send : (Fin s → B) → Bool) :
    ∃ b : Bool,
      (Q.vals.card : ℝ) / 2 ≤ ((Q.restrict (X ∩ {x | send x = b}) Y).vals.card : ℝ) := by
  classical
  let S0 := (Q.restrict (X ∩ {x | send x = false}) Y).vals
  let S1 := (Q.restrict (X ∩ {x | send x = true}) Y).vals
  have hcov : Q.vals ⊆ S0 ∪ S1 := by
    intro z hz
    obtain ⟨⟨x, hxX, hxA, hxAv⟩, hy⟩ := Square.inRect_iff.mp hQ z hz
    rw [Finset.mem_union]
    cases hs : send x
    · left
      exact Square.mem_restrict_vals_iff.mpr ⟨hz, ⟨x, ⟨hxX, hs⟩, hxA, hxAv⟩, hy⟩
    · right
      exact Square.mem_restrict_vals_iff.mpr ⟨hz, ⟨x, ⟨hxX, hs⟩, hxA, hxAv⟩, hy⟩
  have hsum : Q.vals.card ≤ S0.card + S1.card :=
    (Finset.card_le_card hcov).trans (Finset.card_union_le S0 S1)
  by_cases hcmp : S1.card ≤ S0.card
  · refine ⟨false, ?_⟩
    have hnat : Q.vals.card ≤ 2 * S0.card := by omega
    have hr : (Q.vals.card : ℝ) ≤ 2 * (S0.card : ℝ) := by exact_mod_cast hnat
    linarith
  · refine ⟨true, ?_⟩
    have hnat : Q.vals.card ≤ 2 * S1.card := by omega
    have hr : (Q.vals.card : ℝ) ≤ 2 * (S1.card : ℝ) := by exact_mod_cast hnat
    linarith

private theorem exists_child_bob_half {Q : Square s B} {X Y : Set (Fin s → B)}
    (hQ : Q.InRect X Y) (send : (Fin s → B) → Bool) :
    ∃ b : Bool,
      (Q.vals.card : ℝ) / 2 ≤ ((Q.restrict X (Y ∩ {y | send y = b})).vals.card : ℝ) := by
  classical
  let S0 := (Q.restrict X (Y ∩ {y | send y = false})).vals
  let S1 := (Q.restrict X (Y ∩ {y | send y = true})).vals
  have hcov : Q.vals ⊆ S0 ∪ S1 := by
    intro z hz
    obtain ⟨hx, ⟨y, hyY, hyA, hyAv⟩⟩ := Square.inRect_iff.mp hQ z hz
    rw [Finset.mem_union]
    cases hs : send y
    · left
      exact Square.mem_restrict_vals_iff.mpr ⟨hz, hx, ⟨y, ⟨hyY, hs⟩, hyA, hyAv⟩⟩
    · right
      exact Square.mem_restrict_vals_iff.mpr ⟨hz, hx, ⟨y, ⟨hyY, hs⟩, hyA, hyAv⟩⟩
  have hsum : Q.vals.card ≤ S0.card + S1.card :=
    (Finset.card_le_card hcov).trans (Finset.card_union_le S0 S1)
  by_cases hcmp : S1.card ≤ S0.card
  · refine ⟨false, ?_⟩
    have hnat : Q.vals.card ≤ 2 * S0.card := by omega
    have hr : (Q.vals.card : ℝ) ≤ 2 * (S0.card : ℝ) := by exact_mod_cast hnat
    linarith
  · refine ⟨true, ?_⟩
    have hnat : Q.vals.card ≤ 2 * S1.card := by omega
    have hr : (Q.vals.card : ℝ) ≤ 2 * (S1.card : ℝ) := by exact_mod_cast hnat
    linarith

/-- Single simulation + thickness + optional projection step of Algorithm `algorithm:simulation`,
shared symmetrically between Alice-speaking and Bob-speaking nodes. -/
private theorem long_path_step {α r : ℝ} (hα : 0 < α) (hr2 : 2 ≤ r)
    (hB_pos : 0 < Fintype.card B)
    (hr_thick : r ≤ α / (2 * (s : ℝ)))
    (hr_proj : 20 * (s : ℝ) ≤ (2 : ℝ) ^ r)
    {X' Y' : Set (Fin s → B)} {Q : Square s B} {t d_parent : ℕ}
    {p_child : Protocol (Fin s → B) (Fin s → B) Bool}
    (hdepth_child : p_child.depth + 1 ≤ d_parent)
    (hIne : Q.coords.Nonempty) (hSne : Q.vals.Nonempty)
    (hdeg : HasAvgDegree Q.coords Q.vals (2 * α))
    (hinv : -2 * (t : ℝ) + ((s - Q.coords.card : ℕ) : ℝ) *
        (Real.logb 2 ((Fintype.card B : ℝ) / (3 * α)) - 1) ≤ Q.density)
    (hhalf : (Q.vals.card : ℝ) / 2 ≤ ((Q.restrict X' Y').vals.card : ℝ))
    (ih : ∀ Q' : Square s B,
      Q'.InRect X' Y' → Q'.coords.Nonempty → Q'.vals.Nonempty →
      HasAvgDegree Q'.coords Q'.vals (2 * α) →
      -2 * ((t + 1 : ℕ) : ℝ) + ((s - Q'.coords.card : ℕ) : ℝ) *
          (Real.logb 2 ((Fintype.card B : ℝ) / (3 * α)) - 1) ≤ Q'.density →
      (s : ℝ) * (Real.logb 2 ((Fintype.card B : ℝ) / (3 * α)) - 1) ≤
        2 * ((t + 1 + p_child.depth : ℕ) : ℝ)) :
    (s : ℝ) * (Real.logb 2 ((Fintype.card B : ℝ) / (3 * α)) - 1) ≤
      2 * ((t + d_parent : ℕ) : ℝ) := by
  have hBr : (0 : ℝ) < Fintype.card B := Nat.cast_pos.mpr hB_pos
  have hSpos : (0 : ℝ) < Q.vals.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hSne)
  let Q' := Q.restrict X' Y'
  have hQ'_in : Q'.InRect X' Y' := Q.restrict_inRect X' Y'
  have hQ'_ne : Q'.vals.Nonempty := Finset.card_pos.mp (by
    have : (0 : ℝ) < (Q'.vals.card : ℝ) := by linarith
    exact_mod_cast this)
  have hQ'_deg : HasAvgDegree Q'.coords Q'.vals α := by
    have h := hasAvgDegree_subset (by positivity : 0 ≤ 2 * α) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      hdeg (Q.restrict_vals_subset X' Y') (by linarith)
    have hmul : 2 * α * (1 / 2) = α := by ring
    rwa [hmul] at h
  -- Step 2 (Thickness): extract `r`-thick `St ⊆ Q'.vals` with `|St| ≥ |Q'.vals| / 2`.
  obtain ⟨St, hStsub, hStthick, hStcard⟩ :=
    thickness_lemma hIne hQ'_ne hα (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) hQ'_deg
  have hr_eq : (1 / 2 : ℝ) * α / (s : ℝ) = α / (2 * (s : ℝ)) := by ring
  obtain ⟨hStne, hStfib⟩ := isThick_iff.mp hStthick
  have hStthick_r : IsThick Q.coords St r :=
    isThick_iff.mpr ⟨hStne, fun i hi w hw ↦ (hr_eq ▸ hr_thick).trans (hStfib i hi w hw)⟩
  let Qt : Square s B := ⟨Q.coords, St, fun w hw ↦ Q'.supported w (hStsub hw), Q.avoid⟩
  have hQt_in : Qt.InRect X' Y' :=
    Square.inRect_iff.mpr fun w hw ↦ Square.inRect_iff.mp hQ'_in w (hStsub hw)
  have hSt_quarter : (Q.vals.card : ℝ) / 4 ≤ (St.card : ℝ) := by linarith
  have hSt_pos : (0 : ℝ) < St.card := by linarith
  have hdens_Qt : Q.density - 2 ≤ Qt.density := by
    unfold Square.density
    have hdiv : (Q.vals.card : ℝ) / ((Fintype.card B : ℝ) ^ Q.coords.card) / 4 ≤
        (St.card : ℝ) / ((Fintype.card B : ℝ) ^ Q.coords.card) := by
      rw [div_div, mul_comm, ← div_div]
      exact div_le_div_of_nonneg_right hSt_quarter (by positivity)
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hdiv
    rw [Real.logb_div (by positivity) (by norm_num : (4 : ℝ) ≠ 0),
      show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num), mul_one] at hlog
    linarith
  have hcast_parent :
      ((t + 1 + p_child.depth : ℕ) : ℝ) ≤ ((t + d_parent : ℕ) : ℝ) := by
    exact_mod_cast (show t + 1 + p_child.depth ≤ t + d_parent by omega)
  -- Case split on whether `|St| ≤ (3 α)^|I|`.
  by_cases hsmall : (St.card : ℝ) ≤ (3 * α) ^ Q.coords.card
  · have hdens_up : Qt.density ≤
        -(Q.coords.card : ℝ) * Real.logb 2 ((Fintype.card B : ℝ) / (3 * α)) := by
      unfold Square.density
      have hdiv : (St.card : ℝ) / ((Fintype.card B : ℝ) ^ Q.coords.card) ≤
          ((3 * α) / (Fintype.card B : ℝ)) ^ Q.coords.card := by
        rw [div_pow]
        exact div_le_div_of_nonneg_right hsmall (by positivity)
      have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hdiv
      rw [Real.logb_pow, Real.logb_div (by positivity) hBr.ne'] at hlog
      have hinvL : Real.logb 2 ((Fintype.card B : ℝ) / (3 * α)) =
          Real.logb 2 (Fintype.card B) - Real.logb 2 (3 * α) :=
        Real.logb_div hBr.ne' (by positivity)
      rw [hinvL]
      linarith
    have hI_le_s : Q.coords.card ≤ s := (Finset.card_le_univ _).trans_eq (Fintype.card_fin s)
    have hsub_cast : ((s - Q.coords.card : ℕ) : ℝ) = (s : ℝ) - (Q.coords.card : ℝ) :=
      Nat.cast_sub hI_le_s
    have hcast1 : ((t + 1 : ℕ) : ℝ) ≤ ((t + d_parent : ℕ) : ℝ) := by
      exact_mod_cast (show t + 1 ≤ t + d_parent by omega)
    rw [hsub_cast] at hinv
    have hnn : (0 : ℝ) ≤ Q.coords.card := Nat.cast_nonneg _
    have hstep : (s : ℝ) * (Real.logb 2 ((Fintype.card B : ℝ) / (3 * α)) - 1) ≤
        2 * ((t + 1 : ℕ) : ℝ) := by
      push_cast; linarith
    linarith
  · push Not at hsmall
    by_cases hdeg2 : HasAvgDegree Qt.coords Qt.vals (2 * α)
    · have hinv' : -2 * ((t + 1 : ℕ) : ℝ) + ((s - Qt.coords.card : ℕ) : ℝ) *
          (Real.logb 2 ((Fintype.card B : ℝ) / (3 * α)) - 1) ≤ Qt.density := by
        push_cast; linarith
      have hrec := ih Qt hQt_in hIne hStne hdeg2 hinv'
      linarith
    · have hr_I : 20 * (Qt.coords.card : ℝ) ≤ (2 : ℝ) ^ r := by
        have hle : (Qt.coords.card : ℝ) ≤ (s : ℝ) := by
          exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin s)
        linarith
      obtain ⟨Q1, hQ1_in, hQ1_sub, hQ1_ne, hQ1_deg, hQ1_card, hQ1_lt_imp⟩ :=
        sparse_projection_lemma hQt_in hα (by linarith) hStthick_r hsmall hr_I
      have hQ1_val_pos : (0 : ℝ) < Q1.vals.card := by
        have h1 : (0 : ℝ) < (3 * α) ^ (Qt.coords.card - Q1.coords.card) * (Q1.vals.card : ℝ) :=
          lt_of_lt_of_le (by positivity) hQ1_card
        exact pos_of_mul_pos_right h1 (by positivity)
      have hQ1_val_ne : Q1.vals.Nonempty := Finset.card_pos.mp (by exact_mod_cast hQ1_val_pos)
      have hnotdeg3 : ¬HasAvgDegree Qt.coords Qt.vals (3 * α) := by
        intro h3
        apply hdeg2
        rw [hasAvgDegree_iff]
        intro i hi
        have h := hasAvgDegree_iff.mp h3 i hi
        have hle : 2 * α ≤ 3 * α := by linarith
        exact (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _)).trans h
      have hQ1_lt : Q1.coords.card < Qt.coords.card := hQ1_lt_imp hnotdeg3
      set z : ℕ := Qt.coords.card - Q1.coords.card
      have hz_pos : 1 ≤ z := by omega
      have hB_pow : (Fintype.card B : ℝ) ^ Qt.coords.card =
          (Fintype.card B : ℝ) ^ z * (Fintype.card B : ℝ) ^ Q1.coords.card := by
        rw [← pow_add, show z + Q1.coords.card = Qt.coords.card by omega]
      have hratio :
          (9 / 10 : ℝ) * ((Qt.vals.card : ℝ) / (Fintype.card B : ℝ) ^ Qt.coords.card) ≤
            ((3 * α) / (Fintype.card B : ℝ)) ^ z *
              ((Q1.vals.card : ℝ) / (Fintype.card B : ℝ) ^ Q1.coords.card) := by
        rw [hB_pow, div_pow]
        have h1 : (9 / 10 : ℝ) * (Qt.vals.card : ℝ) /
            ((Fintype.card B : ℝ) ^ z * (Fintype.card B : ℝ) ^ Q1.coords.card) ≤
            (3 * α) ^ z * (Q1.vals.card : ℝ) /
            ((Fintype.card B : ℝ) ^ z * (Fintype.card B : ℝ) ^ Q1.coords.card) :=
          div_le_div_of_nonneg_right hQ1_card (by positivity)
        convert h1 using 1 <;> ring
      have hlog_inc := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hratio
      rw [Real.logb_mul (by norm_num) (by positivity),
        Real.logb_mul (by positivity) (by positivity), Real.logb_pow] at hlog_inc
      have hlog_flip : Real.logb 2 ((3 * α) / (Fintype.card B : ℝ)) =
          -Real.logb 2 ((Fintype.card B : ℝ) / (3 * α)) := by
        rw [Real.logb_div (by positivity) hBr.ne', Real.logb_div hBr.ne' (by positivity)]
        ring
      have hlog_910 : (-1 : ℝ) ≤ Real.logb 2 (9 / 10 : ℝ) := by
        have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
          (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 9 / 10)
        rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.logb_inv,
          Real.logb_self_eq_one (by norm_num)] at h1
        exact h1
      have hdens_Q1 :
          Qt.density + (z : ℝ) * (Real.logb 2 ((Fintype.card B : ℝ) / (3 * α)) - 1) ≤
            Q1.density := by
        have hz_r : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz_pos
        change Real.logb 2 (9 / 10 : ℝ) + Qt.density ≤
          (z : ℝ) * Real.logb 2 ((3 * α) / (Fintype.card B : ℝ)) + Q1.density at hlog_inc
        rw [hlog_flip] at hlog_inc
        linarith
      have hI_le_s : Qt.coords.card ≤ s := (Finset.card_le_univ _).trans_eq (Fintype.card_fin s)
      have hsub_eq : ((s - Q1.coords.card : ℕ) : ℝ) =
          ((s - Qt.coords.card : ℕ) : ℝ) + (z : ℝ) := by
        have hnat : s - Q1.coords.card = (s - Qt.coords.card) + z := by omega
        rw [hnat, Nat.cast_add]
      have hinv1 : -2 * ((t + 1 : ℕ) : ℝ) + ((s - Q1.coords.card : ℕ) : ℝ) *
          (Real.logb 2 ((Fintype.card B : ℝ) / (3 * α)) - 1) ≤ Q1.density := by
        rw [hsub_eq]
        push_cast
        linarith
      have hrec := ih Q1 hQ1_in hQ1_ne hQ1_val_ne hQ1_deg hinv1
      linarith

/-- Core long-path induction on a deterministic protocol `p` solving `s-UEQUAL`
(Algorithm `algorithm:simulation`, `deterministic.tex:164-240`): starting from any square `Q` in
`X × Y` with nonempty `coords`, nonempty `vals`, average degree `2 α`, and density invariant
`E(Q) ≥ -2 t + (s - |I|) · (log₂(|B| / (3 α)) - 1)`, the protocol subtree has depth satisfying
`2 · (t + p.depth) ≥ s · (log₂(|B| / (3 α)) - 1)`. -/
private theorem long_path_aux {α r : ℝ} (hα : 0 < α) (hr2 : 2 ≤ r)
    (hB_pos : 0 < Fintype.card B)
    (hr_thick : r ≤ α / (2 * (s : ℝ)))
    (hr_proj : 20 * (s : ℝ) ≤ (2 : ℝ) ^ r) :
    ∀ (p : Protocol (Fin s → B) (Fin s → B) Bool) (X Y : Set (Fin s → B)) (Q : Square s B)
      (t : ℕ),
      p.Solves (sUEQUALRel s B) X Y →
      Q.InRect X Y →
      Q.coords.Nonempty →
      Q.vals.Nonempty →
      HasAvgDegree Q.coords Q.vals (2 * α) →
      -2 * (t : ℝ) + ((s - Q.coords.card : ℕ) : ℝ) *
          (Real.logb 2 ((Fintype.card B : ℝ) / (3 * α)) - 1) ≤ Q.density →
      (s : ℝ) * (Real.logb 2 ((Fintype.card B : ℝ) / (3 * α)) - 1) ≤
        2 * ((t + p.depth : ℕ) : ℝ)
  | .output z, X, Y, Q, _t, hsol, hQ, hIne, hSne, hdeg, _hinv => by
    -- A leaf cannot contain a thick square with `I ≠ ∅`: apply thickness lemma + Corollary 5.6.
    obtain ⟨S', hS'sub, hthick, _⟩ :=
      thickness_lemma hIne hSne (by linarith : 0 < 2 * α) (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1) hdeg
    have hr_le : r ≤ (1 / 2) * (2 * α) / (s : ℝ) := by
      have : (1 / 2 : ℝ) * (2 * α) / (s : ℝ) = α / (s : ℝ) := by ring
      rw [this]
      have hspos : (0 : ℝ) < s := by
        obtain ⟨i, _⟩ := hIne
        exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact Fin.elim0 i)
      have : α / (2 * (s : ℝ)) ≤ α / (s : ℝ) :=
        div_le_div_of_nonneg_left hα.le hspos (by linarith)
      exact hr_thick.trans this
    obtain ⟨hS'ne, hS'fib⟩ := isThick_iff.mp hthick
    have hthick_r : IsThick Q.coords S' r :=
      isThick_iff.mpr ⟨hS'ne, fun i hi w hw ↦ hr_le.trans (hS'fib i hi w hw)⟩
    let Q' : Square s B := ⟨Q.coords, S', fun w hw ↦ Q.supported w (hS'sub hw), Q.avoid⟩
    have hQ'_in : Q'.InRect X Y :=
      Square.inRect_iff.mpr fun w hw ↦ Square.inRect_iff.mp hQ w (hS'sub hw)
    obtain ⟨⟨x₀, hx₀, y₀, hy₀, hno⟩, ⟨x₁, hx₁, y₁, hy₁, hyes⟩⟩ :=
      thick_square_not_monochromatic hQ'_in hIne hthick_r hr2
    have hz0 : z = false := (sUEQUALRel_iff.mp (hsol x₀ hx₀ y₀ hy₀)).1 hno
    have hz1 : z = true := (sUEQUALRel_iff.mp (hsol x₁ hx₁ y₁ hy₁)).2 hyes
    rw [hz0] at hz1
    exact False.elim (Bool.noConfusion hz1)
  | .alice send p₀ p₁, X, Y, Q, t, hsol, hQ, hIne, hSne, hdeg, hinv => by
    obtain ⟨b, hb⟩ := exists_child_alice_half hQ send
    have hsol_b : (cond b p₁ p₀).Solves (sUEQUALRel s B) (X ∩ {x | send x = b}) Y := by
      intro x hx y hy
      have h := hsol x hx.1 y hy
      rw [Protocol.run_alice, hx.2] at h
      cases b <;> simpa using h
    have hdepth_b : (cond b p₁ p₀).depth + 1 ≤ (Protocol.alice send p₀ p₁).depth := by
      cases b <;> simp [Protocol.depth_alice]
    refine long_path_step hα hr2 hB_pos hr_thick hr_proj hdepth_b hIne hSne hdeg hinv hb ?_
    intro Q' hQ' hQ'ne hQ'vne hQ'deg hQ'inv
    cases b
    · exact long_path_aux hα hr2 hB_pos hr_thick hr_proj p₀ _ Y Q' (t + 1)
        hsol_b hQ' hQ'ne hQ'vne hQ'deg hQ'inv
    · exact long_path_aux hα hr2 hB_pos hr_thick hr_proj p₁ _ Y Q' (t + 1)
        hsol_b hQ' hQ'ne hQ'vne hQ'deg hQ'inv
  | .bob send p₀ p₁, X, Y, Q, t, hsol, hQ, hIne, hSne, hdeg, hinv => by
    obtain ⟨b, hb⟩ := exists_child_bob_half hQ send
    have hsol_b : (cond b p₁ p₀).Solves (sUEQUALRel s B) X (Y ∩ {y | send y = b}) := by
      intro x hx y hy
      have h := hsol x hx y hy.1
      rw [Protocol.run_bob, hy.2] at h
      cases b <;> simpa using h
    have hdepth_b : (cond b p₁ p₀).depth + 1 ≤ (Protocol.bob send p₀ p₁).depth := by
      cases b <;> simp [Protocol.depth_bob]
    refine long_path_step hα hr2 hB_pos hr_thick hr_proj hdepth_b hIne hSne hdeg hinv hb ?_
    intro Q' hQ' hQ'ne hQ'vne hQ'deg hQ'inv
    cases b
    · exact long_path_aux hα hr2 hB_pos hr_thick hr_proj p₀ X _ Q' (t + 1)
        hsol_b hQ' hQ'ne hQ'vne hQ'deg hQ'inv
    · exact long_path_aux hα hr2 hB_pos hr_thick hr_proj p₁ X _ Q' (t + 1)
        hsol_b hQ' hQ'ne hQ'vne hQ'deg hQ'inv

omit [DecidableEq B] in
/-- Explicit-parameter lower bound for deterministic protocols solving `s-UEQUAL` on `B`. -/
theorem sUEQUAL_det_depth_lower_bound_of_params {α r : ℝ} (hs : 1 ≤ s) (hα : 0 < α)
    (hr2 : 2 ≤ r) (hB_pos : 0 < Fintype.card B)
    (hB_ge : 2 * α ≤ (Fintype.card B : ℝ))
    (hr_thick : r ≤ α / (2 * (s : ℝ)))
    (hr_proj : 20 * (s : ℝ) ≤ (2 : ℝ) ^ r)
    {p : Protocol (Fin s → B) (Fin s → B) Bool}
    (hp : p.Solves (sUEQUALRel s B) Set.univ Set.univ) :
    (s : ℝ) * (Real.logb 2 ((Fintype.card B : ℝ) / (3 * α)) - 1) ≤ 2 * (p.depth : ℝ) := by
  classical
  let toOpt : (Fin s → B) → (Fin s → Option B) := fun x i ↦ some (x i)
  have htoOpt_inj : Function.Injective toOpt := by
    intro x₁ x₂ h
    funext i
    exact Option.some.inj (congrFun h i)
  let Q₀ : Square s B :=
    { coords := Finset.univ
      vals := Finset.univ.image toOpt
      supported := fun z hz ↦ by
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hz
        rw [isSupportedOn_iff]
        intro i; simp [toOpt]
      avoid := fun _ ↦ Finset.univ }
  have hQ₀_in : Q₀.InRect Set.univ Set.univ := by
    rw [Square.inRect_iff]
    intro z hz
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hz
    exact ⟨⟨x, trivial, agreesOn_iff.mpr fun _ _ ↦ rfl,
            fun _ h ↦ False.elim (h (Finset.mem_univ _))⟩,
           ⟨x, trivial, agreesOn_iff.mpr fun _ _ ↦ rfl,
            fun _ h ↦ False.elim (h (Finset.mem_univ _))⟩⟩
  have hQ₀_ne : Q₀.coords.Nonempty := ⟨⟨0, hs⟩, Finset.mem_univ _⟩
  have hQ₀_card : Q₀.vals.card = (Fintype.card B) ^ s := by
    rw [Finset.card_image_of_injective _ htoOpt_inj, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin]
  have hQ₀_vne : Q₀.vals.Nonempty := Finset.card_pos.mp (by rw [hQ₀_card]; positivity)
  have hQ₀_deg : HasAvgDegree Q₀.coords Q₀.vals (2 * α) := by
    rw [hasAvgDegree_iff]
    intro i _
    let mkRest : ({j : Fin s // j ≠ i} → B) → (Fin s → Option B) :=
      fun x j ↦ if h : j = i then none else some (x ⟨j, h⟩)
    have hproj_sub : projErase i Q₀.vals ⊆ Finset.univ.image mkRest := by
      intro z hz
      obtain ⟨w, hw, rfl⟩ := mem_projErase_iff.mp hz
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hw
      refine Finset.mem_image.mpr ⟨fun j ↦ x j.1, Finset.mem_univ _, ?_⟩
      funext j
      rw [eraseCoord_apply]
      by_cases hj : j = i
      · subst hj; simp [mkRest]
      · simp [mkRest, toOpt, hj]
    have hproj_le : (projErase i Q₀.vals).card ≤ (Fintype.card B) ^ (s - 1) := by
      have hcard_ne : Fintype.card {j : Fin s // j ≠ i} = s - 1 := by
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
      calc (projErase i Q₀.vals).card
          ≤ (Finset.univ.image mkRest).card := Finset.card_le_card hproj_sub
        _ ≤ (Finset.univ : Finset ({j : Fin s // j ≠ i} → B)).card := Finset.card_image_le
        _ = (Fintype.card B) ^ (s - 1) := by
            rw [Finset.card_univ, Fintype.card_fun, hcard_ne]
    have hmul : (Fintype.card B : ℝ) * ((projErase i Q₀.vals).card : ℝ) ≤ (Q₀.vals.card : ℝ) := by
      have hnat : Fintype.card B * (projErase i Q₀.vals).card ≤ Q₀.vals.card := by
        rw [hQ₀_card]
        calc Fintype.card B * (projErase i Q₀.vals).card
            ≤ Fintype.card B * (Fintype.card B) ^ (s - 1) := Nat.mul_le_mul_left _ hproj_le
          _ = (Fintype.card B) ^ s := by
              rw [← pow_succ', show s - 1 + 1 = s by omega]
      exact_mod_cast hnat
    exact (mul_le_mul_of_nonneg_right hB_ge (Nat.cast_nonneg _)).trans hmul
  have hQ₀_dens : Q₀.density = 0 := by
    unfold Square.density
    rw [hQ₀_card, Finset.card_univ, Fintype.card_fin, Nat.cast_pow,
      div_self (by positivity : (Fintype.card B : ℝ) ^ s ≠ 0), Real.logb_one]
  have hQ₀_inv : -2 * ((0 : ℕ) : ℝ) + ((s - Q₀.coords.card : ℕ) : ℝ) *
      (Real.logb 2 ((Fintype.card B : ℝ) / (3 * α)) - 1) ≤ Q₀.density := by
    rw [hQ₀_dens, Finset.card_univ, Fintype.card_fin, Nat.sub_self]
    simp
  have hres := long_path_aux hα hr2 hB_pos hr_thick hr_proj p Set.univ Set.univ Q₀ 0
    hp hQ₀_in hQ₀_ne hQ₀_vne hQ₀_deg hQ₀_inv
  simpa using hres

omit [DecidableEq B] in
/-- Any deterministic protocol solving `s-UEQUAL` on an alphabet `B` with `|B| ≥ 2` and `s ≥ 1`
must communicate at least 1 bit. -/
theorem sUEQUAL_det_depth_ge_one (hs : 1 ≤ s) (hB2 : 2 ≤ Fintype.card B)
    {p : Protocol (Fin s → B) (Fin s → B) Bool}
    (hp : p.Solves (sUEQUALRel s B) Set.univ Set.univ) : 1 ≤ p.depth := by
  classical
  obtain ⟨b₀, b₁, hne⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card B)
  cases p with
  | output z =>
    let x₀ : Fin s → B := fun _ ↦ b₀
    let y₀ : Fin s → B := fun _ ↦ b₁
    let y₁ : Fin s → B := fun i ↦ if i = ⟨0, hs⟩ then b₀ else b₁
    have hno : (x₀, y₀) ∈ sUEQUALNo s B := mem_sUEQUALNo_iff.mpr fun _ h ↦ hne h
    have hyes : (x₀, y₁) ∈ sUEQUALYes s B := mem_sUEQUALYes_iff.mpr
      ⟨⟨0, hs⟩, by simp [x₀, y₁], fun j hj h ↦ by
        simp only [x₀, y₁, hj, ↓reduceIte] at h
        exact hne h⟩
    have hz0 : z = false := (sUEQUALRel_iff.mp (hp x₀ trivial y₀ trivial)).1 hno
    have hz1 : z = true := (sUEQUALRel_iff.mp (hp x₀ trivial y₁ trivial)).2 hyes
    rw [hz0] at hz1
    exact False.elim (Bool.noConfusion hz1)
  | alice _ _ _ => simp
  | bob _ _ _ => simp

end Squares

section MainTheorem

/-- Helper: for any `δ > 0`, `240 · log₂ n ≤ n ^ δ` for all sufficiently large `n ≥ 2`. -/
private theorem exists_nat_logb_le_rpow {δ : ℝ} (hδ : 0 < δ) :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n → 240 * Real.logb 2 (n : ℝ) ≤ (n : ℝ) ^ δ := by
  have ho := isLittleO_log_rpow_atTop hδ
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hev := Filter.eventually_atTop.mp (ho.def (by positivity : 0 < Real.log 2 / 240))
  obtain ⟨M, hM⟩ := hev
  refine ⟨max 2 (Nat.ceil M), le_max_left _ _, fun n hn ↦ ?_⟩
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (le_max_left 2 _).trans hn
  have hMn : M ≤ (n : ℝ) := (Nat.le_ceil M).trans (by exact_mod_cast (le_max_right _ _).trans hn)
  have hbound := hM (n : ℝ) hMn
  rw [Real.norm_of_nonneg (Real.log_nonneg (by linarith)),
    Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) δ)] at hbound
  rw [Real.logb, div_eq_mul_inv]
  have h1 : 240 * Real.log (n : ℝ) ≤ Real.log 2 * (n : ℝ) ^ δ := by
    have := mul_le_mul_of_nonneg_left hbound (by norm_num : (0 : ℝ) ≤ 240)
    have hsimp : 240 * (Real.log 2 / 240 * (n : ℝ) ^ δ) = Real.log 2 * (n : ℝ) ^ δ := by ring
    linarith
  calc 240 * (Real.log (n : ℝ) * (Real.log 2)⁻¹)
      = (240 * Real.log (n : ℝ)) * (Real.log 2)⁻¹ := by ring
    _ ≤ (Real.log 2 * (n : ℝ) ^ δ) * (Real.log 2)⁻¹ :=
        mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hlog2.le)
    _ = (n : ℝ) ^ δ := by field_simp [hlog2.ne']

/-- Helper: if `n ≥ 2`, `1 ≤ s`, and `s ≤ n ^ (1/2 - δ)` with `δ > 0`, then `2 * s ≤ n`. -/
private theorem two_mul_le_of_le_rpow {n s : ℕ} {δ : ℝ} (hn : 2 ≤ n) (hδ : 0 < δ)
    (hs_le : (s : ℝ) ≤ (n : ℝ) ^ ((1 / 2 : ℝ) - δ)) : 2 * s ≤ n := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hpow_le : (n : ℝ) ^ ((1 / 2 : ℝ) - δ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have hsq : (s : ℝ) ^ 2 ≤ (n : ℝ) := by
    calc (s : ℝ) ^ 2
        ≤ ((n : ℝ) ^ (1 / 2 : ℝ)) ^ 2 := by
          have hs' : (s : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := hs_le.trans hpow_le
          exact pow_le_pow_left₀ (Nat.cast_nonneg s) hs' 2
      _ = (n : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          norm_num
  have hnat : s * s ≤ n := by
    have : ((s * s : ℕ) : ℝ) ≤ (n : ℝ) := by push_cast; linarith
    exact_mod_cast this
  by_cases hs2 : 2 ≤ s
  · have : 2 * s ≤ s * s := Nat.mul_le_mul_right s hs2
    omega
  · omega

/-- Theorem 1.3 (`thm: sdisk_dcc`, `introduction.tex:78-81`, `deterministic.tex`) for `s-UEQUAL`:
for any constant `ε > 0`, there is `c > 0` such that for every `n ≥ 1` and `1 ≤ s ≤ n^(1/2 - ε)`,
every deterministic protocol solving `s-UEQUAL` on `Fin (n / s)` has depth at least
`c · s · log₂(n / s)`. -/
theorem sUEQUAL_det_lower_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ (n s : ℕ), 1 ≤ n → 1 ≤ s →
      (s : ℝ) ≤ (n : ℝ) ^ ((1 / 2 : ℝ) - ε) →
      ∀ p : Protocol (Fin s → Fin (n / s)) (Fin s → Fin (n / s)) Bool,
        p.Solves (sUEQUALRel s (Fin (n / s))) Set.univ Set.univ →
        c * (s : ℝ) * Real.logb 2 ((n : ℝ) / (s : ℝ)) ≤ (p.depth : ℝ) := by
  let δ : ℝ := min ε (1 / 4)
  have hδ : 0 < δ := lt_min hε (by norm_num)
  obtain ⟨N₀, hN₀2, hN₀⟩ := exists_nat_logb_le_rpow hδ
  let M : ℝ := (N₀ : ℝ) * Real.logb 2 (N₀ : ℝ) + 1
  have hM_pos : 0 < M := by
    have hlog_nn : 0 ≤ Real.logb 2 (N₀ : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ N₀))
    positivity
  refine ⟨min (δ / 2) (1 / M), lt_min (by positivity) (by positivity),
    fun n s hn1 hs1 hs_le p hp ↦ ?_⟩
  have hs_le_δ : (s : ℝ) ≤ (n : ℝ) ^ ((1 / 2 : ℝ) - δ) := by
    have hn1r : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    exact hs_le.trans (Real.rpow_le_rpow_of_exponent_le hn1r (by linarith [min_le_left ε (1 / 4)]))
  by_cases hn_eq1 : n = 1
  · subst hn_eq1
    have hs_eq1 : s = 1 := by
      have : (s : ℝ) ≤ 1 := by simpa using hs_le_δ
      have : s ≤ 1 := by exact_mod_cast this
      omega
    subst hs_eq1
    simp
  have hn2 : 2 ≤ n := by omega
  have h2s : 2 * s ≤ n := two_mul_le_of_le_rpow hn2 hδ hs_le_δ
  have hb2 : 2 ≤ n / s := (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
  by_cases hlarge : N₀ ≤ n
  · -- Large `n ≥ N₀`: apply the long-path theorem with `r = 10 log₂ n`, `α = 2 s r`.
    let r : ℝ := 10 * Real.logb 2 (n : ℝ)
    let α : ℝ := 2 * (s : ℝ) * r
    have hlogn_ge1 : 1 ≤ Real.logb 2 (n : ℝ) := by
      have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
        (by norm_num : (0 : ℝ) < 2) (by exact_mod_cast hn2 : (2 : ℝ) ≤ n)
      rwa [Real.logb_self_eq_one (by norm_num)] at h
    have hr2 : 2 ≤ r := by dsimp [r]; linarith
    have hα : 0 < α := by
      have hspos : (0 : ℝ) < s := Nat.cast_pos.mpr hs1
      dsimp [α]; positivity
    have hr_thick : r ≤ α / (2 * (s : ℝ)) := by
      have hspos : (0 : ℝ) < s := Nat.cast_pos.mpr hs1
      dsimp [α]; field_simp [hspos.ne']; rfl
    have h2r_eq : (2 : ℝ) ^ r = (n : ℝ) ^ (10 : ℕ) := by
      dsimp [r]
      rw [mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_logb (by norm_num) (by norm_num) (by positivity),
        show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hr_proj : 20 * (s : ℝ) ≤ (2 : ℝ) ^ r := by
      rw [h2r_eq]
      have hs_le_n : (s : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : s ≤ n)
      have hn2r : (2 : ℝ) ≤ n := by exact_mod_cast hn2
      have hpow : (20 : ℝ) * (n : ℝ) ≤ (n : ℝ) ^ (10 : ℕ) := by
        have h9 : (2 : ℝ) ^ (9 : ℕ) ≤ (n : ℝ) ^ (9 : ℕ) :=
          pow_le_pow_left₀ (by norm_num) hn2r 9
        have h20 : (20 : ℝ) ≤ (n : ℝ) ^ (9 : ℕ) := by norm_num at h9; linarith
        calc (20 : ℝ) * (n : ℝ) ≤ (n : ℝ) ^ (9 : ℕ) * (n : ℝ) :=
              mul_le_mul_of_nonneg_right h20 (by positivity)
          _ = (n : ℝ) ^ (10 : ℕ) := by rw [← pow_succ]
      linarith
    -- Lower bound `b = n / s ≥ n / (2 * s)` and `b / (3 * α) ≥ 2 * n ^ δ`.
    have hb_ge_half : (n : ℝ) / (2 * (s : ℝ)) ≤ ((n / s : ℕ) : ℝ) := by
      have hdiv_add : n ≤ (n / s + 1) * s := by
        have := Nat.div_add_mod n s
        have hmod : n % s < s := Nat.mod_lt n (by omega)
        nlinarith
      have hle_two : n / s + 1 ≤ 2 * (n / s) := by omega
      have h2 : n ≤ 2 * (n / s) * s := by nlinarith
      have h2r : (n : ℝ) ≤ 2 * ((n / s : ℕ) : ℝ) * (s : ℝ) := by exact_mod_cast h2
      have hspos : (0 : ℝ) < s := Nat.cast_pos.mpr hs1
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (s : ℝ))]
      linarith
    have hlog_bound := hN₀ n hlarge
    have hs_sq : (s : ℝ) ^ 2 ≤ (n : ℝ) ^ (1 - 2 * δ) := by
      calc (s : ℝ) ^ 2
          ≤ ((n : ℝ) ^ ((1 / 2 : ℝ) - δ)) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg s) hs_le_δ 2
        _ = (n : ℝ) ^ (1 - 2 * δ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
            congr 1; ring
    have hratio_ge : 2 * (n : ℝ) ^ δ ≤ ((n / s : ℕ) : ℝ) / (3 * α) := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 3 * α)]
      have h3α : 3 * α = 60 * (s : ℝ) * Real.logb 2 (n : ℝ) := by dsimp [α, r]; ring
      rw [h3α]
      have hspos : (0 : ℝ) < s := Nat.cast_pos.mpr hs1
      have hprod : 2 * (n : ℝ) ^ δ * (60 * (s : ℝ) * Real.logb 2 (n : ℝ)) * (2 * (s : ℝ)) ≤
          (n : ℝ) := by
        calc 2 * (n : ℝ) ^ δ * (60 * (s : ℝ) * Real.logb 2 (n : ℝ)) * (2 * (s : ℝ))
            = (240 * Real.logb 2 (n : ℝ)) * (n : ℝ) ^ δ * (s : ℝ) ^ 2 := by ring
          _ ≤ (n : ℝ) ^ δ * (n : ℝ) ^ δ * (n : ℝ) ^ (1 - 2 * δ) := by
              have h1 : (240 * Real.logb 2 (n : ℝ)) * (n : ℝ) ^ δ ≤
                  (n : ℝ) ^ δ * (n : ℝ) ^ δ :=
                mul_le_mul_of_nonneg_right hlog_bound (by positivity)
              exact mul_le_mul h1 hs_sq (by positivity) (by positivity)
          _ = (n : ℝ) := by
              rw [← Real.rpow_add (by positivity), ← Real.rpow_add (by positivity)]
              have hexp : δ + δ + (1 - 2 * δ) = 1 := by ring
              rw [hexp, Real.rpow_one]
      have hstep : 2 * (n : ℝ) ^ δ * (60 * (s : ℝ) * Real.logb 2 (n : ℝ)) ≤
          (n : ℝ) / (2 * (s : ℝ)) :=
        (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (s : ℝ))).mpr hprod
      exact hstep.trans hb_ge_half
    have hB_ge : 2 * α ≤ (Fintype.card (Fin (n / s)) : ℝ) := by
      rw [Fintype.card_fin]
      have hn_pow_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ δ :=
        Real.one_le_rpow (by exact_mod_cast hn1) hδ.le
      have h1 : 3 * α ≤ ((n / s : ℕ) : ℝ) := by
        have := (le_div_iff₀ (by positivity : (0 : ℝ) < 3 * α)).mp hratio_ge
        nlinarith
      linarith
    have hmain := sUEQUAL_det_depth_lower_bound_of_params hs1 hα hr2
      (by rw [Fintype.card_fin]; omega) hB_ge hr_thick hr_proj hp
    rw [Fintype.card_fin] at hmain
    have hlog_ge : δ * Real.logb 2 ((n : ℝ) / (s : ℝ)) ≤
        Real.logb 2 (((n / s : ℕ) : ℝ) / (3 * α)) - 1 := by
      have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
        (by positivity : 0 < 2 * (n : ℝ) ^ δ) hratio_ge
      rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_self_eq_one (by norm_num),
        Real.logb_rpow_eq_mul_logb_of_pos (by positivity)] at h1
      have hdiv_le : (n : ℝ) / (s : ℝ) ≤ (n : ℝ) :=
        div_le_self (by positivity) (by exact_mod_cast hs1)
      have hlog_mono : Real.logb 2 ((n : ℝ) / (s : ℝ)) ≤ Real.logb 2 (n : ℝ) :=
        Real.logb_le_logb_of_le (by norm_num) (by positivity) hdiv_le
      nlinarith
    have hbound_δ : (δ / 2) * (s : ℝ) * Real.logb 2 ((n : ℝ) / (s : ℝ)) ≤ (p.depth : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hlog_ge (Nat.cast_nonneg s)
      linarith
    have hlog_ns_nn : 0 ≤ Real.logb 2 ((n : ℝ) / (s : ℝ)) := by
      apply Real.logb_nonneg (by norm_num)
      rw [one_le_div (by positivity : (0 : ℝ) < s)]
      exact_mod_cast (by omega : s ≤ n)
    calc min (δ / 2) (1 / M) * (s : ℝ) * Real.logb 2 ((n : ℝ) / (s : ℝ))
        ≤ (δ / 2) * (s : ℝ) * Real.logb 2 ((n : ℝ) / (s : ℝ)) := by
          gcongr; exact min_le_left _ _
      _ ≤ (p.depth : ℝ) := hbound_δ
  · -- Small `n < N₀`: `p.depth ≥ 1` while `s · log₂(n / s) ≤ N₀ · log₂ N₀ < M`.
    have hdep1 : (1 : ℝ) ≤ (p.depth : ℝ) := by
      exact_mod_cast sUEQUAL_det_depth_ge_one hs1 (by rw [Fintype.card_fin]; exact hb2) hp
    have hns_le : (s : ℝ) * Real.logb 2 ((n : ℝ) / (s : ℝ)) ≤ M := by
      have hs_le_N₀ : (s : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast (by omega : s ≤ N₀)
      have hdiv_le_N₀ : (n : ℝ) / (s : ℝ) ≤ (N₀ : ℝ) := by
        have h1 : (n : ℝ) / (s : ℝ) ≤ (n : ℝ) := div_le_self (by positivity) (by exact_mod_cast hs1)
        have h2 : (n : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast (by omega : n ≤ N₀)
        exact h1.trans h2
      have hlog_le : Real.logb 2 ((n : ℝ) / (s : ℝ)) ≤ Real.logb 2 (N₀ : ℝ) :=
        Real.logb_le_logb_of_le (by norm_num) (by positivity) hdiv_le_N₀
      have hlog_nn : 0 ≤ Real.logb 2 ((n : ℝ) / (s : ℝ)) := by
        apply Real.logb_nonneg (by norm_num)
        rw [one_le_div (by positivity : (0 : ℝ) < s)]
        exact_mod_cast (by omega : s ≤ n)
      have hprod : (s : ℝ) * Real.logb 2 ((n : ℝ) / (s : ℝ)) ≤
          (N₀ : ℝ) * Real.logb 2 (N₀ : ℝ) :=
        mul_le_mul hs_le_N₀ hlog_le hlog_nn (Nat.cast_nonneg N₀)
      dsimp [M]; linarith
    have hlog_nn : 0 ≤ Real.logb 2 ((n : ℝ) / (s : ℝ)) := by
      apply Real.logb_nonneg (by norm_num)
      rw [one_le_div (by positivity : (0 : ℝ) < s)]
      exact_mod_cast (by omega : s ≤ n)
    calc min (δ / 2) (1 / M) * (s : ℝ) * Real.logb 2 ((n : ℝ) / (s : ℝ))
        ≤ (1 / M) * ((s : ℝ) * Real.logb 2 ((n : ℝ) / (s : ℝ))) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ ≤ (1 / M) * M := mul_le_mul_of_nonneg_left hns_le (by positivity)
      _ = 1 := one_div_mul_cancel hM_pos.ne'
      _ ≤ (p.depth : ℝ) := hdep1

/-- Theorem 1.3 (`thm: sdisk_dcc`, `introduction.tex:78-81`): for any constant `ε > 0`, there is
`c > 0` such that for every `n ≥ 1` and `1 ≤ s ≤ n^(1/2 - ε)`, every deterministic protocol
solving `s`-sparse unique-disjointness (`s-UDISJ`) communicates at least `c · s · log₂(n / s)`
bits. -/
theorem sUDISJ_det_lower_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ (n s : ℕ), 1 ≤ n → 1 ≤ s →
      (s : ℝ) ≤ (n : ℝ) ^ ((1 / 2 : ℝ) - ε) →
      ∀ p : Protocol (Fin n → Bool) (Fin n → Bool) Bool,
        p.Solves (sUDISJRel s n) (sparseStrings s n) (sparseStrings s n) →
        c * (s : ℝ) * Real.logb 2 ((n : ℝ) / (s : ℝ)) ≤ (p.depth : ℝ) := by
  obtain ⟨c, hc, hbound⟩ := sUEQUAL_det_lower_bound hε
  refine ⟨c, hc, fun n s hn1 hs1 hs_le p hp ↦ ?_⟩
  have hmul : s * (n / s) ≤ n := Nat.mul_div_le n s
  have hred := sUEQUAL_ecomplexity_le_sUDISJ hmul
  have hle : Protocol.ecomplexity (sUEQUALRel s (Fin (n / s))) Set.univ Set.univ ≤ p.depth :=
    hred.trans (Protocol.ecomplexity_le_depth hp)
  obtain ⟨q, hq_sol, hq_dep⟩ := Protocol.ecomplexity_le_iff.mp hle
  calc c * (s : ℝ) * Real.logb 2 ((n : ℝ) / (s : ℝ))
      ≤ (q.depth : ℝ) := hbound n s hn1 hs1 hs_le q hq_sol
    _ ≤ (p.depth : ℝ) := by exact_mod_cast hq_dep

/-- `Protocol.ecomplexity` formulation of Theorem 1.3 (`thm: sdisk_dcc`). -/
theorem sUDISJ_det_ecomplexity_lower_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ (n s d : ℕ), 1 ≤ n → 1 ≤ s →
      (s : ℝ) ≤ (n : ℝ) ^ ((1 / 2 : ℝ) - ε) →
      Protocol.ecomplexity (sUDISJRel s n) (sparseStrings s n) (sparseStrings s n) ≤ d →
      c * (s : ℝ) * Real.logb 2 ((n : ℝ) / (s : ℝ)) ≤ (d : ℝ) := by
  obtain ⟨c, hc, hbound⟩ := sUDISJ_det_lower_bound hε
  refine ⟨c, hc, fun n s d hn1 hs1 hs_le hd ↦ ?_⟩
  obtain ⟨p, hp_sol, hp_dep⟩ := Protocol.ecomplexity_le_iff.mp hd
  exact (hbound n s hn1 hs1 hs_le p hp_sol).trans (by exact_mod_cast hp_dep)

/-- Clean bit-by-bit Alice-sends-all protocol computing any Boolean function on
`(Fin m → Bool) × Y`. -/
private def sendVecAlice {Y : Type*} :
    ∀ {m : ℕ}, ((Fin m → Bool) → Y → Bool) → Protocol (Fin m → Bool) Y Bool
  | 0, f => .bob (fun y ↦ f Fin.elim0 y) (.output false) (.output true)
  | _ + 1, f =>
    .alice (fun x ↦ x 0)
      ((sendVecAlice (fun rest y ↦ f (Fin.cons false rest) y)).comap (fun x i ↦ x i.succ) id)
      ((sendVecAlice (fun rest y ↦ f (Fin.cons true rest) y)).comap (fun x i ↦ x i.succ) id)

private theorem run_sendVecAlice {Y : Type*} :
    ∀ {m : ℕ} (f : (Fin m → Bool) → Y → Bool) (x : Fin m → Bool) (y : Y),
      (sendVecAlice f).run x y = f x y
  | 0, f, x, y => by
    have hx : x = Fin.elim0 := funext fun i ↦ Fin.elim0 i
    subst hx
    cases h : f Fin.elim0 y <;> simp [sendVecAlice, h]
  | m + 1, f, x, y => by
    cases h0 : x 0 <;>
    · simp only [sendVecAlice, Protocol.run_alice, h0, Bool.cond_false, Bool.cond_true,
        Protocol.run_comap, id_eq, run_sendVecAlice]
      congr 1
      funext i
      refine Fin.cases ?_ (fun _ ↦ rfl) i
      simpa using h0.symm

/-- Non-degenerate joint-hypothesis witness for Theorem 1.3 (`sUDISJ_det_lower_bound`):
`ε = 1/4`, `n = 16`, `s = 2` satisfy `1 ≤ 16`, `1 ≤ 2`, `2 ≤ 16 ^ (1/2 - 1/4)`, and there exists
a concrete deterministic protocol solving `2-UDISJ` on length-16 strings. -/
theorem sUDISJ_det_lower_bound_witness :
    ∃ p : Protocol (Fin 16 → Bool) (Fin 16 → Bool) Bool,
      (0 : ℝ) < 1 / 4 ∧ 1 ≤ 16 ∧ 1 ≤ 2 ∧
      (2 : ℝ) ≤ (16 : ℝ) ^ ((1 / 2 : ℝ) - 1 / 4) ∧
      p.Solves (sUDISJRel 2 16) (sparseStrings 2 16) (sparseStrings 2 16) := by
  refine ⟨sendVecAlice (fun x y ↦ decide (∃ k : Fin 16, x k = true ∧ y k = true)),
    by norm_num, by omega, by omega, ?_, ?_⟩
  · rw [show ((1 / 2 : ℝ) - 1 / 4) = 1 / 4 by norm_num,
      show (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) by norm_num,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  · intro x _ y _
    rw [run_sendVecAlice, sUDISJRel_iff]
    refine ⟨fun hno ↦ ?_, fun hyes ↦ ?_⟩
    · simp only [decide_eq_false_iff_not, not_exists]
      exact (mem_sUDISJNo_iff.mp hno).2.2
    · obtain ⟨_, _, k, hk, _⟩ := mem_sUDISJYes_iff.mp hyes
      simp only [decide_eq_true_eq]
      exact ⟨k, hk⟩

end MainTheorem

end Papers.arxiv_2309_13517
