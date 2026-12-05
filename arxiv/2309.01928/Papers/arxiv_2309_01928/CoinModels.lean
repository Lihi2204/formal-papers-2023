module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laszlo E. Szabo, Marton Gomori, Zalan
   Gyenis, "Questionable and Unquestionable in Quantum Mechanics", arXiv:2309.01928 (v1),
   https://arxiv.org/abs/2309.01928v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_01928.StatePolytope
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Fractional-Vertex Errata Counterexample, Biased Coin Models, and Appendix 2 (`arXiv:2309.01928v1`)

This module formalizes:
1. The $2$-measurement, $2$-outcome counterexample (`twoMeasTwoOutcomeSetup`,
   `fractionalPhiVertex`) showing that when $\mathfrak{P} \ne \emptyset$, Lemma 4 fails because
   $\varphi(M, S)$ admits fractional extreme points.
2. The continuous and discrete biased-coin models of Section 3.1 (Figure 1 `\label{coin}`) and
Appendix 2 (`biasedCoinSetup`, `coinVec`, `continuousCoinStates`,
   `discreteCoinStates`, `not_convex_discreteCoinStates`, `not_convex_twoPointComposedStates`).
3. Non-membership of the zero vector in $\varphi(M, S)$ for any setup with $N \ge 1$
   (`zero_not_mem_phiPolytope`, Appendix 3).

## Formalization Notes

See `README.md#formalization-notes` for the full analysis of `twoMeasTwoOutcomeSetup` and
`fractionalPhiVertex`
refuting Lemma 4 when $\mathfrak{P} \ne \emptyset$.
-/

@[expose] public section

namespace Papers.arxiv_2309_01928

/-! ### Source Discrepancy Counterexample for Lemma 4 When $\mathfrak{P} \ne \emptyset$ -/

/-- The $2$-measurement, $2$-outcome operational setup with $\mathfrak{I} = \emptyset$
($N = 2$, $m_1 = m_2 = 2$, $\mathfrak{P} = \{\{0, 1\}\}$). -/
@[reducible]
def twoMeasTwoOutcomeSetup : OperationalSetup where
  numMeas := 2
  numOutcomes := fun _ ↦ 2
  numOutcomes_pos := fun _ ↦ by decide
  impossibleMeas := ∅
  impossibleMeas_card := by simp
  impossibleMeas_upward := by simp

/-- The first outcome of measurement $0$ in `twoMeasTwoOutcomeSetup`. -/
abbrev x00 : twoMeasTwoOutcomeSetup.OutcomeIdx := ⟨0, 0⟩
/-- The second outcome of measurement $0$ in `twoMeasTwoOutcomeSetup`. -/
abbrev x01 : twoMeasTwoOutcomeSetup.OutcomeIdx := ⟨0, 1⟩
/-- The first outcome of measurement $1$ in `twoMeasTwoOutcomeSetup`. -/
abbrev x10 : twoMeasTwoOutcomeSetup.OutcomeIdx := ⟨1, 0⟩
/-- The second outcome of measurement $1$ in `twoMeasTwoOutcomeSetup`. -/
abbrev x11 : twoMeasTwoOutcomeSetup.OutcomeIdx := ⟨1, 1⟩

lemma mem_possibleOutcomeConj_pair00 :
    ({x00, x10} : Finset twoMeasTwoOutcomeSetup.OutcomeIdx) ∈
      twoMeasTwoOutcomeSetup.possibleOutcomeConj := by
  rw [OperationalSetup.mem_possibleOutcomeConj]; decide

lemma mem_possibleOutcomeConj_pair01 :
    ({x00, x11} : Finset twoMeasTwoOutcomeSetup.OutcomeIdx) ∈
      twoMeasTwoOutcomeSetup.possibleOutcomeConj := by
  rw [OperationalSetup.mem_possibleOutcomeConj]; decide

/-- The joint outcome conjunction $\{x_{0,0}, x_{1,0}\}$ in `twoMeasTwoOutcomeSetup`. -/
abbrev conj00 : twoMeasTwoOutcomeSetup.possibleOutcomeConj :=
  ⟨{x00, x10}, mem_possibleOutcomeConj_pair00⟩

lemma conj00_val :
    conj00.1 = ({⟨0, 0⟩, ⟨1, 0⟩} : Finset twoMeasTwoOutcomeSetup.OutcomeIdx) := rfl

/-- The joint outcome conjunction $\{x_{0,0}, x_{1,1}\}$ in `twoMeasTwoOutcomeSetup`. -/
abbrev conj01 : twoMeasTwoOutcomeSetup.possibleOutcomeConj :=
  ⟨{x00, x11}, mem_possibleOutcomeConj_pair01⟩

lemma conj01_val :
    conj01.1 = ({⟨0, 0⟩, ⟨1, 1⟩} : Finset twoMeasTwoOutcomeSetup.OutcomeIdx) := rfl

/-- The fractional extreme point of `twoMeasTwoOutcomeSetup.phiPolytope` witnessing the erratum in
Lemma 4 when $\mathfrak{P} \ne \emptyset$: all four single-outcome coordinates equal $1/2$, the
two joint-outcome coordinates $\{x_{0,0}, x_{1,0}\}$ and $\{x_{0,0}, x_{1,1}\}$ equal $1/2$, and
all remaining conjunction coordinates equal $0$. -/
noncomputable def fractionalPhiVertex : twoMeasTwoOutcomeSetup.StateVec
  | Sum.inl _ => 1 / 2
  | Sum.inr s =>
    if s.1 = ({⟨0, 0⟩, ⟨1, 0⟩} : Finset twoMeasTwoOutcomeSetup.OutcomeIdx) ∨
       s.1 = ({⟨0, 0⟩, ⟨1, 1⟩} : Finset twoMeasTwoOutcomeSetup.OutcomeIdx)
    then 1 / 2 else 0

@[simp, grind =]
lemma fractionalPhiVertex_inl (x : twoMeasTwoOutcomeSetup.OutcomeIdx) :
    fractionalPhiVertex (Sum.inl x) = 1 / 2 := rfl

@[simp, grind =]
lemma fractionalPhiVertex_inr (s : twoMeasTwoOutcomeSetup.possibleOutcomeConj) :
    fractionalPhiVertex (Sum.inr s) =
      if s.1 = ({⟨0, 0⟩, ⟨1, 0⟩} : Finset twoMeasTwoOutcomeSetup.OutcomeIdx) ∨
         s.1 = ({⟨0, 0⟩, ⟨1, 1⟩} : Finset twoMeasTwoOutcomeSetup.OutcomeIdx)
      then 1 / 2 else 0 := rfl

/-- `fractionalPhiVertex` is not $\{0, 1\}$-valued. -/
theorem fractionalPhiVertex_not_isBinaryVec :
    ¬ twoMeasTwoOutcomeSetup.IsBinaryVec fractionalPhiVertex := by
  rw [OperationalSetup.IsBinaryVec_def]
  intro hbin
  have h := hbin (Sum.inl x00)
  simp only [fractionalPhiVertex_inl] at h
  rcases h with h0 | h1
  · norm_num at h0
  · norm_num at h1

private lemma notMem_conflictConj_pair00 :
    ({x00, x10} : Finset twoMeasTwoOutcomeSetup.OutcomeIdx) ∉
      twoMeasTwoOutcomeSetup.conflictConj := by
  rw [OperationalSetup.mem_conflictConj, OperationalSetup.mem_possibleOutcomeConj]; decide

private lemma notMem_conflictConj_pair01 :
    ({x00, x11} : Finset twoMeasTwoOutcomeSetup.OutcomeIdx) ∉
      twoMeasTwoOutcomeSetup.conflictConj := by
  rw [OperationalSetup.mem_conflictConj, OperationalSetup.mem_possibleOutcomeConj]; decide

private lemma mem_fiberOutcomeConj_pair00 :
    conj00.1 ∈ twoMeasTwoOutcomeSetup.fiberOutcomeConj ({0, 1} : Finset (Fin 2)) := by
  rw [OperationalSetup.mem_fiberOutcomeConj]
  refine ⟨conj00.2, notMem_conflictConj_pair00, ?_⟩
  rw [OperationalSetup.conjMeasOf_def]; decide

private lemma mem_fiberOutcomeConj_pair01 :
    conj01.1 ∈ twoMeasTwoOutcomeSetup.fiberOutcomeConj ({0, 1} : Finset (Fin 2)) := by
  rw [OperationalSetup.mem_fiberOutcomeConj]
  refine ⟨conj01.2, notMem_conflictConj_pair01, ?_⟩
  rw [OperationalSetup.conjMeasOf_def]; decide

private lemma conj00_ne_conj01 : conj00 ≠ conj01 := by
  intro h
  have h1 : ({x00, x10} : Finset twoMeasTwoOutcomeSetup.OutcomeIdx) = {x00, x11} :=
    congr_arg Subtype.val h
  revert h1; decide

/-- `fractionalPhiVertex` belongs to `twoMeasTwoOutcomeSetup.phiPolytope`. -/
theorem fractionalPhiVertex_mem_phiPolytope :
    fractionalPhiVertex ∈ twoMeasTwoOutcomeSetup.phiPolytope := by
  rw [OperationalSetup.mem_phiPolytope_iff, OperationalSetup.mem_lPolytope_iff,
    OperationalSetup.SubconjMono_def]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro x; simp only [fractionalPhiVertex_inl]; constructor <;> norm_num
  · intro s; simp only [fractionalPhiVertex_inr]; split_ifs <;> norm_num
  · intro s x _ _; simp only [fractionalPhiVertex_inl, fractionalPhiVertex_inr]
    split_ifs <;> norm_num
  · intro s s' _ _
    have hs'_card : 2 ≤ s'.1.card := (OperationalSetup.mem_possibleOutcomeConj.1 s'.2).1
    have hs_card : 3 ≤ s.1.card := by omega
    have hcard00 : ({x00, x10} : Finset twoMeasTwoOutcomeSetup.OutcomeIdx).card = 2 := by decide
    have hcard01 : ({x00, x11} : Finset twoMeasTwoOutcomeSetup.OutcomeIdx).card = 2 := by decide
    have hne1 : s.1 ≠ ({x00, x10} : Finset twoMeasTwoOutcomeSetup.OutcomeIdx) :=
      fun h ↦ by rw [h] at hs_card; omega
    have hne2 : s.1 ≠ ({x00, x11} : Finset twoMeasTwoOutcomeSetup.OutcomeIdx) :=
      fun h ↦ by rw [h] at hs_card; omega
    have hs0 : fractionalPhiVertex (Sum.inr s) = 0 := by
      simp [fractionalPhiVertex_inr, hne1, hne2]
    rw [hs0]; simp only [fractionalPhiVertex_inr]; split_ifs <;> norm_num
  · intro r
    change ∑ i : Fin 2, (1 / 2 : ℝ) = 1
    norm_num [Fin.sum_univ_two]
  · intro P hP
    have hP_card : 2 ≤ P.card := (OperationalSetup.mem_possibleMeas.1 hP).1
    have hP_univ : P = ({0, 1} : Finset (Fin 2)) := by
      have hle := Finset.card_le_univ P
      have hcard_univ : Fintype.card (Fin twoMeasTwoOutcomeSetup.numMeas) = 2 := rfl
      rw [Finset.eq_univ_of_card P (by omega)]; decide
    subst hP_univ
    let fib : Finset twoMeasTwoOutcomeSetup.possibleOutcomeConj :=
      Finset.univ.filter (fun s : twoMeasTwoOutcomeSetup.possibleOutcomeConj ↦
        s.1 ∈ twoMeasTwoOutcomeSetup.fiberOutcomeConj ({0, 1} : Finset (Fin 2)))
    have hsub : ({conj00, conj01} : Finset twoMeasTwoOutcomeSetup.possibleOutcomeConj) ⊆ fib := by
      intro s hs
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ s, ?_⟩
      rcases Finset.mem_insert.1 hs with rfl | hs
      · exact mem_fiberOutcomeConj_pair00
      · rw [Finset.mem_singleton.1 hs]; exact mem_fiberOutcomeConj_pair01
    have hzero : ∀ s ∈ fib,
        s ∉ ({conj00, conj01} : Finset twoMeasTwoOutcomeSetup.possibleOutcomeConj) →
        fractionalPhiVertex (Sum.inr s) = 0 := by
      intro s _ hs_not
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs_not
      have h1 : s.1 ≠ ({x00, x10} : Finset twoMeasTwoOutcomeSetup.OutcomeIdx) :=
        fun h ↦ hs_not.1 (Subtype.ext h)
      have h2 : s.1 ≠ ({x00, x11} : Finset twoMeasTwoOutcomeSetup.OutcomeIdx) :=
        fun h ↦ hs_not.2 (Subtype.ext h)
      simp [fractionalPhiVertex_inr, h1, h2]
    change ∑ s ∈ fib, fractionalPhiVertex (Sum.inr s) = 1
    rw [← Finset.sum_subset hsub hzero, Finset.sum_pair conj00_ne_conj01]
    have hc00 : fractionalPhiVertex (Sum.inr conj00) = 1 / 2 := by
      simp [fractionalPhiVertex_inr, conj00]
    have hc01 : fractionalPhiVertex (Sum.inr conj01) = 1 / 2 := by
      simp [fractionalPhiVertex_inr, conj01]
    linarith
  · intro s hs
    have h1 : s.1 ≠ ({x00, x10} : Finset twoMeasTwoOutcomeSetup.OutcomeIdx) :=
      fun h ↦ notMem_conflictConj_pair00 (h ▸ hs)
    have h2 : s.1 ≠ ({x00, x11} : Finset twoMeasTwoOutcomeSetup.OutcomeIdx) :=
      fun h ↦ notMem_conflictConj_pair01 (h ▸ hs)
    simp [fractionalPhiVertex_inr, h1, h2]

/-- `fractionalPhiVertex` is an extreme point of `twoMeasTwoOutcomeSetup.phiPolytope`, showing that
when $\mathfrak{P} \ne \emptyset$, $\varphi(M, S)$ can have non-binary extreme points. -/
theorem fractionalPhiVertex_mem_extremePoints_phiPolytope :
    fractionalPhiVertex ∈ twoMeasTwoOutcomeSetup.phiPolytope.extremePoints ℝ := by
  rw [mem_extremePoints]
  refine ⟨fractionalPhiVertex_mem_phiPolytope, ?_⟩
  intro f₁ hf₁ f₂ hf₂ ⟨a, c, ha, hc, hac, hcomb⟩
  have hf₁_phi := OperationalSetup.mem_phiPolytope_iff.1 hf₁
  have hf₂_phi := OperationalSetup.mem_phiPolytope_iff.1 hf₂
  have hf₁_l := OperationalSetup.mem_lPolytope_iff.1 hf₁_phi.1
  have hf₂_l := OperationalSetup.mem_lPolytope_iff.1 hf₂_phi.1
  have hinr_zero : ∀ s : twoMeasTwoOutcomeSetup.possibleOutcomeConj,
      s ≠ conj00 → s ≠ conj01 → f₁ (Sum.inr s) = 0 ∧ f₂ (Sum.inr s) = 0 := by
    intro s hs00 hs01
    have h1 : s.1 ≠ ({x00, x10} : Finset twoMeasTwoOutcomeSetup.OutcomeIdx) :=
      fun h ↦ hs00 (Subtype.ext h)
    have h2 : s.1 ≠ ({x00, x11} : Finset twoMeasTwoOutcomeSetup.OutcomeIdx) :=
      fun h ↦ hs01 (Subtype.ext h)
    have hfv : fractionalPhiVertex (Sum.inr s) = 0 := by
      simp [fractionalPhiVertex_inr, h1, h2]
    have hcs := congr_fun hcomb (Sum.inr s)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hfv] at hcs
    have hnonneg₁ : 0 ≤ f₁ (Sum.inr s) := hf₁_l.2.1 s
    have hnonneg₂ : 0 ≤ f₂ (Sum.inr s) := hf₂_l.2.1 s
    have hc_nonneg : 0 ≤ c * f₂ (Sum.inr s) := mul_nonneg (le_of_lt hc) hnonneg₂
    have ha_nonneg : 0 ≤ a * f₁ (Sum.inr s) := mul_nonneg (le_of_lt ha) hnonneg₁
    have hf₁0 : f₁ (Sum.inr s) = 0 := by
      by_contra hne
      have : 0 < a * f₁ (Sum.inr s) := mul_pos ha (lt_of_le_of_ne hnonneg₁ (Ne.symm hne))
      linarith
    have hf₂0 : f₂ (Sum.inr s) = 0 := by
      by_contra hne
      have : 0 < c * f₂ (Sum.inr s) := mul_pos hc (lt_of_le_of_ne hnonneg₂ (Ne.symm hne))
      linarith
    exact ⟨hf₁0, hf₂0⟩
  let P01 : Finset (Fin 2) := {0, 1}
  have hP01 : P01 ∈ twoMeasTwoOutcomeSetup.possibleMeas := by
    rw [OperationalSetup.mem_possibleMeas]; decide
  let fib : Finset twoMeasTwoOutcomeSetup.possibleOutcomeConj :=
    Finset.univ.filter (fun s : twoMeasTwoOutcomeSetup.possibleOutcomeConj ↦
      s.1 ∈ twoMeasTwoOutcomeSetup.fiberOutcomeConj P01)
  have hsub : ({conj00, conj01} : Finset twoMeasTwoOutcomeSetup.possibleOutcomeConj) ⊆ fib := by
    intro s hs
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ s, ?_⟩
    rcases Finset.mem_insert.1 hs with rfl | hs
    · exact mem_fiberOutcomeConj_pair00
    · rw [Finset.mem_singleton.1 hs]; exact mem_fiberOutcomeConj_pair01
  have hfib_sum : ∀ g : twoMeasTwoOutcomeSetup.StateVec,
      g ∈ twoMeasTwoOutcomeSetup.phiPolytope →
      (∀ s : twoMeasTwoOutcomeSetup.possibleOutcomeConj,
        s ≠ conj00 → s ≠ conj01 → g (Sum.inr s) = 0) →
      g (Sum.inr conj00) + g (Sum.inr conj01) = 1 := by
    intro g hg hg0
    have hsum1 : ∑ s ∈ fib, g (Sum.inr s) = 1 :=
      (OperationalSetup.mem_phiPolytope_iff.1 hg).2.2.1 P01 hP01
    have hzero : ∀ s ∈ fib,
        s ∉ ({conj00, conj01} : Finset twoMeasTwoOutcomeSetup.possibleOutcomeConj) →
        g (Sum.inr s) = 0 := by
      intro s _ hs_not
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs_not
      exact hg0 s hs_not.1 hs_not.2
    rw [← Finset.sum_subset hsub hzero, Finset.sum_pair conj00_ne_conj01] at hsum1
    exact hsum1
  have hsum₁ := hfib_sum f₁ hf₁ (fun s h1 h2 ↦ (hinr_zero s h1 h2).1)
  have hsum₂ := hfib_sum f₂ hf₂ (fun s h1 h2 ↦ (hinr_zero s h1 h2).2)
  have hle₁_00 := hf₁_l.2.2.le_single conj00 (by decide : x00 ∈ conj00.1)
  have hle₁_01 := hf₁_l.2.2.le_single conj01 (by decide : x00 ∈ conj01.1)
  have hle₂_00 := hf₂_l.2.2.le_single conj00 (by decide : x00 ∈ conj00.1)
  have hle₂_01 := hf₂_l.2.2.le_single conj01 (by decide : x00 ∈ conj01.1)
  have hge₁_x00 : 1 / 2 ≤ f₁ (Sum.inl x00) := by linarith
  have hge₂_x00 : 1 / 2 ≤ f₂ (Sum.inl x00) := by linarith
  have hcomb_x00 := congr_fun hcomb (Sum.inl x00)
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, fractionalPhiVertex_inl] at hcomb_x00
  have hc_ge := mul_le_mul_of_nonneg_left hge₂_x00 (le_of_lt hc)
  have habc_half : a * (1 / 2) + c * (1 / 2) = (1 / 2 : ℝ) := by
    linear_combination (1 / 2 : ℝ) * hac
  have hf₁_x00 : f₁ (Sum.inl x00) = 1 / 2 := by
    by_contra hne
    have hgt : 1 / 2 < f₁ (Sum.inl x00) := lt_of_le_of_ne hge₁_x00 (Ne.symm hne)
    have : a * (1 / 2) < a * f₁ (Sum.inl x00) := mul_lt_mul_of_pos_left hgt ha
    linarith
  have hf₁_c00 : f₁ (Sum.inr conj00) = 1 / 2 := by linarith
  have hf₁_c01 : f₁ (Sum.inr conj01) = 1 / 2 := by linarith
  have hmeas0 : f₁ (Sum.inl x00) + f₁ (Sum.inl x01) = 1 := by
    simpa [Fin.sum_univ_two] using hf₁_phi.2.1 0
  have hf₁_x01 : f₁ (Sum.inl x01) = 1 / 2 := by linarith
  have hle₁_x10 := hf₁_l.2.2.le_single conj00 (by decide : x10 ∈ conj00.1)
  have hle₁_x11 := hf₁_l.2.2.le_single conj01 (by decide : x11 ∈ conj01.1)
  have hmeas1 : f₁ (Sum.inl x10) + f₁ (Sum.inl x11) = 1 := by
    simpa [Fin.sum_univ_two] using hf₁_phi.2.1 1
  have hf₁_x10 : f₁ (Sum.inl x10) = 1 / 2 := by linarith
  have hf₁_x11 : f₁ (Sum.inl x11) = 1 / 2 := by linarith
  have hf₁_eq : f₁ = fractionalPhiVertex := by
    ext (⟨r, i⟩ | s)
    · rw [fractionalPhiVertex_inl]
      fin_cases r <;> fin_cases i <;> assumption
    · by_cases hs00 : s = conj00
      · subst hs00
        have hc00 : fractionalPhiVertex (Sum.inr conj00) = 1 / 2 := by
          simp [fractionalPhiVertex_inr, conj00]
        linarith
      · by_cases hs01 : s = conj01
        · subst hs01
          have hc01 : fractionalPhiVertex (Sum.inr conj01) = 1 / 2 := by
            simp [fractionalPhiVertex_inr, conj01]
          linarith
        · have h1 : s.1 ≠ ({x00, x10} : Finset twoMeasTwoOutcomeSetup.OutcomeIdx) :=
            fun h ↦ hs00 (Subtype.ext h)
          have h2 : s.1 ≠ ({x00, x11} : Finset twoMeasTwoOutcomeSetup.OutcomeIdx) :=
            fun h ↦ hs01 (Subtype.ext h)
          have hfv : fractionalPhiVertex (Sum.inr s) = 0 := by
            simp [fractionalPhiVertex_inr, h1, h2]
          rw [hfv]
          exact (hinr_zero s hs00 hs01).1
  refine ⟨hf₁_eq, ?_⟩
  ext idx
  have hci := congr_fun hcomb idx
  rw [hf₁_eq] at hci
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hci
  have hdiff : c * (f₂ idx - fractionalPhiVertex idx) = 0 := by
    linear_combination hci - fractionalPhiVertex idx * hac
  have h0 : f₂ idx - fractionalPhiVertex idx = 0 :=
    (mul_eq_zero.1 hdiff).resolve_left (ne_of_gt hc)
  linarith

/-! ### Section 3.1 Biased Coin Models (Figure 1) and Appendix 2 -/

/-- The operational setup of the biased coin (Section 3.1, Figure 1 `\label{coin}`, and Appendix 2):
a single measurement ($N = 1$, tossing the coin) with two outcomes ($m_1 = 2$, Heads and Tails) and
$\mathfrak{I} = \emptyset$. -/
@[reducible]
def biasedCoinSetup : OperationalSetup where
  numMeas := 1
  numOutcomes := fun _ ↦ 2
  numOutcomes_pos := fun _ ↦ by decide
  impossibleMeas := ∅
  impossibleMeas_card := by simp
  impossibleMeas_upward := by simp

/-- The Heads outcome index $(0, 0)$ of `biasedCoinSetup`. -/
abbrev coinHeadsIdx : biasedCoinSetup.OutcomeIdx := ⟨0, 0⟩

/-- The Tails outcome index $(0, 1)$ of `biasedCoinSetup`. -/
abbrev coinTailsIdx : biasedCoinSetup.OutcomeIdx := ⟨0, 1⟩

lemma coinHeadsIdx_ne_coinTailsIdx : coinHeadsIdx ≠ coinTailsIdx := by decide

/-- The biased coin setup has $M = 2$ single measurement outcomes (Heads and Tails). -/
@[simp]
theorem biasedCoinSetup_totalOutcomes : biasedCoinSetup.totalOutcomes = 2 := by
  rw [OperationalSetup.totalOutcomes_def]; decide

/-- The biased coin setup has $|S| = 1$ outcome conjunction (Heads and Tails together). -/
@[simp]
theorem biasedCoinSetup_card_possibleOutcomeConj :
    biasedCoinSetup.possibleOutcomeConj.card = 1 := by
  have heq : biasedCoinSetup.possibleOutcomeConj = {{coinHeadsIdx, coinTailsIdx}} := by
    ext s
    rw [OperationalSetup.mem_possibleOutcomeConj, Finset.mem_singleton]
    constructor
    · rintro ⟨hcard, _⟩
      have hle : s.card ≤ Fintype.card biasedCoinSetup.OutcomeIdx := Finset.card_le_univ s
      have hcard_univ : Fintype.card biasedCoinSetup.OutcomeIdx = 2 := by decide
      rw [Finset.eq_univ_of_card s (by omega)]; decide
    · rintro rfl; decide
  rw [heq, Finset.card_singleton]

/-- The biased coin setup has $\mathfrak{P} = \emptyset$ (no conjunction of two distinct
measurements). -/
@[simp]
theorem biasedCoinSetup_possibleMeas_eq_empty :
    biasedCoinSetup.possibleMeas = ∅ := by
  rw [OperationalSetup.possibleMeas_def]; decide

/-- The vertices of the biased coin state polytope $\varphi(M, S)$ are precisely its binary
vertices $(1, 0, 0)$ and $(0, 1, 0)$. -/
theorem extremePoints_biasedCoinSetup_phiPolytope :
    biasedCoinSetup.phiPolytope.extremePoints ℝ = biasedCoinSetup.binaryVertices :=
  biasedCoinSetup.extremePoints_phiPolytope_eq_binaryVertices_of_possibleMeas_empty
    biasedCoinSetup_possibleMeas_eq_empty

/-- The state vector $\vec{Z} = (z_H, z_T, 0) \in \mathbb{R}^3$ of the biased coin assigning
relative frequency $z_H$ to Heads, $z_T$ to Tails, and $0$ to their conjunction. -/
def coinVec (zH zT : ℝ) : biasedCoinSetup.StateVec
  | Sum.inl ⟨_, i⟩ => if i = 0 then zH else zT
  | Sum.inr _ => 0

@[simp, grind =]
lemma coinVec_inl (zH zT : ℝ) (r : Fin biasedCoinSetup.numMeas)
    (i : Fin (biasedCoinSetup.numOutcomes r)) :
    coinVec zH zT (Sum.inl ⟨r, i⟩) = if i = 0 then zH else zT := rfl

lemma coinVec_heads (zH zT : ℝ) : coinVec zH zT (Sum.inl coinHeadsIdx) = zH := rfl

lemma coinVec_tails (zH zT : ℝ) : coinVec zH zT (Sum.inl coinTailsIdx) = zT := rfl

@[simp, grind =]
lemma coinVec_inr (zH zT : ℝ) (s : biasedCoinSetup.possibleOutcomeConj) :
    coinVec zH zT (Sum.inr s) = 0 := rfl

@[simp]
lemma coinVec_inj {zH₁ zT₁ zH₂ zT₂ : ℝ} :
    coinVec zH₁ zT₁ = coinVec zH₂ zT₂ ↔ zH₁ = zH₂ ∧ zT₁ = zT₂ := by
  constructor
  · intro h
    exact ⟨by simpa using congr_fun h (Sum.inl coinHeadsIdx),
      by simpa using congr_fun h (Sum.inl coinTailsIdx)⟩
  · rintro ⟨rfl, rfl⟩; rfl

lemma coinVec_add (zH₁ zT₁ zH₂ zT₂ : ℝ) :
    coinVec zH₁ zT₁ + coinVec zH₂ zT₂ = coinVec (zH₁ + zH₂) (zT₁ + zT₂) := by
  ext (⟨r, i⟩ | s)
  · dsimp only [Pi.add_apply, coinVec]; split_ifs <;> rfl
  · simp [coinVec]

lemma coinVec_smul (a zH zT : ℝ) :
    a • coinVec zH zT = coinVec (a * zH) (a * zT) := by
  ext (⟨r, i⟩ | s)
  · dsimp only [Pi.smul_apply, smul_eq_mul, coinVec]; split_ifs <;> rfl
  · simp [coinVec]

/-- Characterization of biased coin state vectors $(z_H, z_T, 0)$ in $\varphi(M, S)$:
`coinVec zH zT ∈ biasedCoinSetup.phiPolytope` iff $z_H \ge 0$, $z_T \ge 0$, and $z_H + z_T = 1$. -/
theorem coinVec_mem_phiPolytope_iff (zH zT : ℝ) :
    coinVec zH zT ∈ biasedCoinSetup.phiPolytope ↔ 0 ≤ zH ∧ 0 ≤ zT ∧ zH + zT = 1 := by
  rw [OperationalSetup.mem_phiPolytope_iff, OperationalSetup.mem_lPolytope_iff,
    OperationalSetup.SubconjMono_def]
  constructor
  · intro hf
    exact ⟨by simpa using (hf.1.1 coinHeadsIdx).1, by simpa using (hf.1.1 coinTailsIdx).1,
      by simpa [Fin.sum_univ_two, coinVec] using hf.2.1 0⟩
  · rintro ⟨hH, hT, hsum⟩
    refine ⟨⟨?_, fun _ ↦ by simp, ?_, fun _ _ _ _ ↦ by simp⟩, ?_, ?_, fun _ _ ↦ by simp⟩
    · rintro ⟨_, i⟩; dsimp only [coinVec]; split_ifs <;> exact ⟨by linarith, by linarith⟩
    · rintro s ⟨_, i⟩ _ _; dsimp only [coinVec]; split_ifs <;> linarith
    · intro r; fin_cases r; simpa [Fin.sum_univ_two, coinVec] using hsum
    · intro P hP
      rw [biasedCoinSetup_possibleMeas_eq_empty] at hP
      exact False.elim (Finset.notMem_empty P hP)

/-- The Heads-biased coin state $\vec{Z}_H = (0.8, 0.2, 0)$ (Section 3.1, line 1133). -/
noncomputable def coinStateH : biasedCoinSetup.StateVec := coinVec (4 / 5) (1 / 5)

lemma coinStateH_def : coinStateH = coinVec (4 / 5) (1 / 5) := rfl

/-- The Tails-biased coin state $\vec{Z}_T = (0.2, 0.8, 0)$ (Section 3.1, line 1137). -/
noncomputable def coinStateT : biasedCoinSetup.StateVec := coinVec (1 / 5) (4 / 5)

lemma coinStateT_def : coinStateT = coinVec (1 / 5) (4 / 5) := rfl

/-- The fair coin state $\vec{Z}_F = (0.5, 0.5, 0)$ (Section 3.1, line 1152). -/
noncomputable def coinStateF : biasedCoinSetup.StateVec := coinVec (1 / 2) (1 / 2)

lemma coinStateF_def : coinStateF = coinVec (1 / 2) (1 / 2) := rfl

/-- $\vec{Z}_H \in \varphi(M, S)$. -/
theorem coinStateH_mem_phiPolytope : coinStateH ∈ biasedCoinSetup.phiPolytope := by
  rw [coinStateH, coinVec_mem_phiPolytope_iff]; norm_num

/-- $\vec{Z}_T \in \varphi(M, S)$. -/
theorem coinStateT_mem_phiPolytope : coinStateT ∈ biasedCoinSetup.phiPolytope := by
  rw [coinStateT, coinVec_mem_phiPolytope_iff]; norm_num

/-- $\vec{Z}_F \in \varphi(M, S)$. -/
theorem coinStateF_mem_phiPolytope : coinStateF ∈ biasedCoinSetup.phiPolytope := by
  rw [coinStateF, coinVec_mem_phiPolytope_iff]; norm_num

/-- The set $\varPhi = [\vec{Z}_H, \vec{Z}_T]$ of physically possible states of the continuously
adjustable biased coin (Section 3.1, left of Figure 1). -/
noncomputable def continuousCoinStates : Set biasedCoinSetup.StateVec :=
  segment ℝ coinStateH coinStateT

/-- The continuous biased-coin state space $\varPhi = [\vec{Z}_H, \vec{Z}_T]$ is convex. -/
theorem convex_continuousCoinStates : Convex ℝ continuousCoinStates :=
  convex_segment coinStateH coinStateT

/-- The continuous biased-coin state space $\varPhi = [\vec{Z}_H, \vec{Z}_T]$ is contained in
$\varphi(M, S)$. -/
theorem continuousCoinStates_subset_phiPolytope :
    continuousCoinStates ⊆ biasedCoinSetup.phiPolytope :=
  biasedCoinSetup.convex_phiPolytope.segment_subset
    coinStateH_mem_phiPolytope coinStateT_mem_phiPolytope

/-- The set $\varPhi = \{\vec{Z}_H, \vec{Z}_F, \vec{Z}_T\}$ of physically possible states of the
three-slot biased coin (Section 3.1, right of Figure 1, equation (39)
`\label{eq:coin-diszkret}`). -/
noncomputable def discreteCoinStates : Set biasedCoinSetup.StateVec :=
  {coinStateH, coinStateF, coinStateT}

/-- The discrete three-slot biased-coin state space is contained in $\varphi(M, S)$. -/
theorem discreteCoinStates_subset_phiPolytope :
    discreteCoinStates ⊆ biasedCoinSetup.phiPolytope := by
  rintro z (rfl | rfl | h)
  · exact coinStateH_mem_phiPolytope
  · exact coinStateF_mem_phiPolytope
  · rw [Set.mem_singleton_iff.1 h]
    exact coinStateT_mem_phiPolytope

/-- The equal-weight convex combination $\frac{1}{2}\vec{Z}_H + \frac{1}{2}\vec{Z}_T$ equals the
fair state $\vec{Z}_F = (0.5, 0.5, 0)$ (Section 3.1, line 1159). -/
theorem midpoint_coinStateH_coinStateT :
    (1 / 2 : ℝ) • coinStateH + (1 / 2 : ℝ) • coinStateT = coinStateF := by
  rw [coinStateH, coinStateT, coinStateF, coinVec_smul, coinVec_smul, coinVec_add]
  congr 1 <;> norm_num

/-- The equal-weight convex combination $\frac{1}{2}\vec{Z}_H + \frac{1}{2}\vec{Z}_T$ belongs to
the discrete state set $\varPhi = \{\vec{Z}_H, \vec{Z}_F, \vec{Z}_T\}$. -/
theorem midpoint_mem_discreteCoinStates :
    (1 / 2 : ℝ) • coinStateH + (1 / 2 : ℝ) • coinStateT ∈ discreteCoinStates := by
  rw [midpoint_coinStateH_coinStateT]
  exact Or.inr (Or.inl rfl)

/-- The convex combination $\frac{2}{3}\vec{Z}_H + \frac{1}{3}\vec{Z}_T$ equals $(0.6, 0.4, 0)$. -/
theorem twoThirds_coinStateH_add_oneThird_coinStateT :
    (2 / 3 : ℝ) • coinStateH + (1 / 3 : ℝ) • coinStateT = coinVec (3 / 5) (2 / 5) := by
  rw [coinStateH, coinStateT, coinVec_smul, coinVec_smul, coinVec_add]
  congr 1 <;> norm_num

/-- The convex combination $\frac{2}{3}\vec{Z}_H + \frac{1}{3}\vec{Z}_T = (0.6, 0.4, 0)$ does not
belong to the discrete state set $\varPhi = \{\vec{Z}_H, \vec{Z}_F, \vec{Z}_T\}$. -/
theorem twoThirds_coinStateH_add_oneThird_coinStateT_not_mem_discreteCoinStates :
    (2 / 3 : ℝ) • coinStateH + (1 / 3 : ℝ) • coinStateT ∉ discreteCoinStates := by
  rw [twoThirds_coinStateH_add_oneThird_coinStateT, discreteCoinStates]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  rintro (h | h | h)
  · rw [coinStateH, coinVec_inj] at h; norm_num at h
  · rw [coinStateF, coinVec_inj] at h; norm_num at h
  · rw [coinStateT, coinVec_inj] at h; norm_num at h

/-- The discrete three-slot biased-coin state space is not convex (Section 3.1 and Appendix 2). -/
theorem not_convex_discreteCoinStates : ¬ Convex ℝ discreteCoinStates := by
  intro hconv
  exact twoThirds_coinStateH_add_oneThird_coinStateT_not_mem_discreteCoinStates
    (hconv (Or.inl rfl) (Or.inr (Or.inr rfl)) (by norm_num) (by norm_num) (by norm_num))

/-- The two-point state space $^{(\mathscr{D}+\mathscr{S})}\varPhi = \{\vec{Z}_H, \vec{Z}_T\}$ of
the composed device-plus-coin system in Appendix 2 is not convex. -/
theorem not_convex_twoPointComposedStates :
    ¬ Convex ℝ ({coinStateH, coinStateT} : Set biasedCoinSetup.StateVec) := by
  intro hconv
  have hmem := hconv (Or.inl rfl) (Or.inr rfl) (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
    (by norm_num) (by norm_num) (by norm_num)
  rw [midpoint_coinStateH_coinStateT] at hmem
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  rcases hmem with h | h
  · rw [coinStateF, coinStateH, coinVec_inj] at h; norm_num at h
  · rw [coinStateF, coinStateT, coinVec_inj] at h; norm_num at h

/-- The state polytope $\varphi(M, S)$ does not contain the zero vector whenever the setup has at
least one measurement ($N \ge 1$, Appendix 3). -/
theorem zero_not_mem_phiPolytope {S : OperationalSetup} (hm : 0 < S.numMeas) :
    (0 : S.StateVec) ∉ S.phiPolytope := by
  intro h0
  rw [OperationalSetup.mem_phiPolytope_iff] at h0
  have h_sum := h0.2.1 ⟨0, hm⟩
  simp at h_sum

end Papers.arxiv_2309_01928
