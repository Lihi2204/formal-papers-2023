module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vishnu Murali, Ashutosh Trivedi, Majid
   Zamani, "Co-Buchi Barrier Certificates for Discrete-time Dynamical Systems",
   arXiv:2311.07695v1, https://arxiv.org/abs/2311.07695. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_07695.SumOfSquares
public import Papers.arxiv_2311_07695.Lifting

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Verified Examples, Case Studies, Strict Separation, and Intended-Domain Witnesses

This module formalizes concrete examples, room-temperature case studies, the strict separation of
CBBCs from the state triplet approach, and non-degenerate continuous-space intended-domain
non-vacuity witnesses for all headline structures and theorems of Murali, Trivedi, and Zamani,
*Co-Büchi Barrier Certificates for Discrete-time Dynamical Systems* (`arXiv:2311.07695v1`).

## Main results

- `Papers.arxiv_2311_07695.example31_no_standard_barrier` and
  `Papers.arxiv_2311_07695.example31_visitsAtMost_two`: Example 1 (`ex:bar_visit_finite`,
  `main.tex:323-330`).
- `Papers.arxiv_2311_07695.roomTempVisit_isCoBuchiBarrier` and
  `Papers.arxiv_2311_07695.roomTempVisit_visitsAtMost_four`: Case Study 6.1
  (`subsec:case_study_fin`, `main.tex:554-573`), verifying the paper's printed degree-2 polynomial
  CBBC across the entire continuous interval `[17, 40]`.
- `Papers.arxiv_2311_07695.roomTempAut_isProductCoBuchiBarrier` and
  `Papers.arxiv_2311_07695.roomTempAut_traces_le_uca`: Case Study 6.2
  (`subsec:case_studies_aut`, `main.tex:575-610`) across `[17, 40]`.
- `Papers.arxiv_2311_07695.example71StateTripletProof`: Example 3 (`main.tex:714-747`),
  providing a concrete continuous-space intended-domain witness for Theorem 4 (`lifting_theorem`).
- `Papers.arxiv_2311_07695.example72NBA_language`,
  `Papers.arxiv_2311_07695.example72_no_stateTripletProof`, and
  `Papers.arxiv_2311_07695.example72_has_productCBBC`: Example 4 (`main.tex:752-766`),
  proving that CBBCs strictly generalize the state triplet approach.
- `Papers.arxiv_2311_07695.sosVisitWitness_nonempty` and
  `Papers.arxiv_2311_07695.sosProductWitness_nonempty`: concrete continuous-space polynomial
  non-vacuity witnesses for Lemma 1 (`CoBuchiSOSCertificate`) and repaired Lemma 2
  (`ProductSOSCertificate`).
-/

public section

open Filter Set MvPolynomial
open Cslib Cslib.Automata Cslib.Automata.NA Cslib.Automata.ωAcceptor

namespace Papers.arxiv_2311_07695

/-! ### Example 1 (`ex:bar_visit_finite`, `main.tex:323-330`) -/

/-- The finite-state system of Example 1 (`main.tex:324`): `\Xx = {0, 1, 5}`, `\Xx_0 = {0}`,
`f(0) = 1`, `f(1) = 5`, `f(5) = 5`. -/
noncomputable def example31System : DiscreteSystem ℝ where
  stateSet := {0, 1, 5}
  init := {0}
  init_subset := by intro x hx; left; exact hx
  step x := if x = 0 then 1 else 5
  step_mapsTo := by
    intro x _
    by_cases h : x = 0 <;> simp [h]

/-- Target region `\Xx_{VF} = {0, 1}` of Example 1 (`main.tex:325`). -/
def example31VisitSet : Set ℝ := {0, 1}

/-- No standard barrier certificate (Definition 2.1) can verify Example 1 because `0 ∈ \Xx_0 ∩
\Xx_{VF}` (`main.tex:326`). -/
theorem example31_no_standard_barrier :
    ¬ ∃ B : ℝ → ℝ, IsBarrierCertificate example31System example31VisitSet B := by
  rintro ⟨B, hB⟩
  have hle : B 0 ≤ 0 := hB.init_nonpos 0 rfl
  have hgt : 0 < B 0 := hB.unsafe_pos 0 (Or.inl rfl)
  linarith

/-- Exact rational form of the degree-2 polynomial CBBC in Example 1 (`main.tex:329`, where
the source prints rounded decimals and `xy` for `xi`):
`B(x, i) = -(1/6)i^2 - x + (5/6)i + (1/3)x i - 2/3`. -/
noncomputable def example31CBBC (x : ℝ) (i : ℕ) : ℝ :=
  -(1 / 6 : ℝ) * (i : ℝ) ^ 2 - x + (5 / 6 : ℝ) * (i : ℝ) + (1 / 3 : ℝ) * x * (i : ℝ) -
    (2 / 3 : ℝ)

/-- `example31CBBC` satisfies Definition 3.1 with `k = 2`. -/
theorem example31_isCoBuchiBarrier :
    IsCoBuchiBarrier example31System example31VisitSet 2 example31CBBC where
  init_not_mem x hx := by
    exfalso
    exact hx.2 (Or.inl hx.1)
  init_mem x hx := by
    have hx0 : x = 0 := hx.1
    subst hx0
    unfold example31CBBC
    norm_num
  exceed_pos x hx := by
    rcases hx with rfl | rfl <;> (unfold example31CBBC; norm_num)
  step_not_mem x hx i hi hnot := by
    rcases hx with rfl | rfl | rfl
    · exfalso
      apply hnot
      simp [example31System, example31VisitSet]
    · have hi' : (i : ℝ) ≤ 2 := by exact_mod_cast hi
      have hstep : example31System.step 1 = 5 := by simp [example31System]
      rw [hstep]
      unfold example31CBBC
      linarith
    · have hstep : example31System.step 5 = 5 := by simp [example31System]
      rw [hstep]
      linarith
  step_mem x hx i hi hmem := by
    rcases hx with rfl | rfl | rfl
    · have hcase : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      have hstep : example31System.step 0 = 1 := by simp [example31System]
      rw [hstep]
      rcases hcase with rfl | rfl | rfl <;> (unfold example31CBBC; norm_num)
    · exfalso
      simp [example31System, example31VisitSet] at hmem
    · exfalso
      simp [example31System, example31VisitSet] at hmem

/-- Every state sequence of Example 1 visits `{0, 1}` at most twice (`main.tex:329`). -/
theorem example31_visitsAtMost_two {xs : ωSequence ℝ} (hxs : example31System.IsStateSeq xs) :
    VisitsAtMost xs example31VisitSet 2 :=
  visitsAtMost_of_isCoBuchiBarrier example31_isCoBuchiBarrier hxs

/-! ### Case Study 6.1: Room-temperature finite visits (`subsec:case_study_fin`, `main.tex:554-573`)
-/

/-- The room-temperature model of Case Study 6.1 (`main.tex:556-559`):
`x(t + 1) = (1 - 5 * 0.04) x(t) + 5 * 0.04 * 17 = (4/5) x(t) + 17/5` on `[17, 40]` with
`\Xx_0 = [30, 35]`. -/
noncomputable def roomTempVisitSystem : DiscreteSystem ℝ where
  stateSet := Set.Icc 17 40
  init := Set.Icc 30 35
  init_subset := by rintro x ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
  step x := (4 / 5 : ℝ) * x + (17 / 5 : ℝ)
  step_mapsTo := by rintro x ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩

/-- Target region `\Xx_{VF} = [27, 35]` of Case Study 6.1 (`main.tex:559`). -/
def roomTempVisitSet : Set ℝ := Set.Icc 27 35

/-- The exact degree-2 polynomial CBBC reported in Case Study 6.1 (`main.tex:563`):
`B(x, i) = 0.224 i^2 - 3.7247 i + 0.0999 x i - 0.000018`. -/
noncomputable def roomTempVisitCBBC (x : ℝ) (i : ℕ) : ℝ :=
  (224 / 1000 : ℝ) * (i : ℝ) ^ 2 - (37247 / 10000 : ℝ) * (i : ℝ) +
    (999 / 10000 : ℝ) * x * (i : ℝ) - (18 / 1000000 : ℝ)

/-- Verification of Case Study 6.1 (`main.tex:561-566`): the exact printed CBBC satisfies
Definition 3.1 with `k = 4` across the entire continuous interval `[17, 40]`. -/
theorem roomTempVisit_isCoBuchiBarrier :
    IsCoBuchiBarrier roomTempVisitSystem roomTempVisitSet 4 roomTempVisitCBBC where
  init_not_mem x hx := by
    exfalso
    exact hx.2 ⟨by linarith [hx.1.1], hx.1.2⟩
  init_mem x hx := by
    have hx2 : x ≤ 35 := hx.1.2
    unfold roomTempVisitCBBC
    norm_num
    linarith
  exceed_pos x hx := by
    have hx1 : 27 ≤ x := hx.1
    unfold roomTempVisitCBBC
    norm_num
    linarith
  step_not_mem x hx i _ _ := by
    have hx1 : 17 ≤ x := hx.1
    have hi0 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
    change roomTempVisitCBBC ((4 / 5 : ℝ) * x + (17 / 5 : ℝ)) i - roomTempVisitCBBC x i ≤ 0
    unfold roomTempVisitCBBC
    have hdiff :
        (224 / 1000 : ℝ) * (i : ℝ) ^ 2 - (37247 / 10000 : ℝ) * (i : ℝ) +
          (999 / 10000 : ℝ) * ((4 / 5 : ℝ) * x + (17 / 5 : ℝ)) * (i : ℝ) - (18 / 1000000 : ℝ) -
        ((224 / 1000 : ℝ) * (i : ℝ) ^ 2 - (37247 / 10000 : ℝ) * (i : ℝ) +
          (999 / 10000 : ℝ) * x * (i : ℝ) - (18 / 1000000 : ℝ)) =
        -(999 / 50000 : ℝ) * (x - 17) * (i : ℝ) := by ring
    rw [hdiff]
    nlinarith
  step_mem x _ i hi hmem := by
    have hfx1 : 27 ≤ (4 / 5 : ℝ) * x + (17 / 5 : ℝ) := hmem.1
    have hfx2 : (4 / 5 : ℝ) * x + (17 / 5 : ℝ) ≤ 35 := hmem.2
    change roomTempVisitCBBC ((4 / 5 : ℝ) * x + (17 / 5 : ℝ)) (i + 1) -
      roomTempVisitCBBC x i ≤ 0
    have hcase : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
    rcases hcase with rfl | rfl | rfl | rfl | rfl <;> (unfold roomTempVisitCBBC; norm_num; linarith)

/-- Every trajectory of the Case Study 6.1 room-temperature system visits `[27, 35]` at most `4`
times (`main.tex:561-566`). -/
theorem roomTempVisit_visitsAtMost_four {xs : ωSequence ℝ}
    (hxs : roomTempVisitSystem.IsStateSeq xs) :
    VisitsAtMost xs roomTempVisitSet 4 :=
  visitsAtMost_of_isCoBuchiBarrier roomTempVisit_isCoBuchiBarrier hxs

/-! ### Case Study 6.2: Room-temperature UCA verification (`subsec:case_studies_aut`,
`main.tex:575-610`) -/

/-- Three-letter observation alphabet `{a, b, c}` for Case Study 6.2 (`main.tex:596-601`). -/
inductive RoomLabel : Type
  /-- High temperature `(28, 40]`. -/
  | a
  /-- Medium temperature `[25, 28]`. -/
  | b
  /-- Low temperature `[17, 25)`. -/
  | c
  deriving DecidableEq

/-- The room-temperature model of Case Study 6.2 (`main.tex:577-578`):
`x(t + 1) = (3/5) x(t) + 34/5` on `[17, 40]` with `\Xx_0 = [30, 35]`. -/
noncomputable def roomTempAutSystem : DiscreteSystem ℝ where
  stateSet := Set.Icc 17 40
  init := Set.Icc 30 35
  init_subset := by rintro x ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
  step x := (3 / 5 : ℝ) * x + (34 / 5 : ℝ)
  step_mapsTo := by rintro x ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩

/-- Piecewise labeling map of Case Study 6.2 (`main.tex:596-601`). -/
noncomputable def roomTempAutLabel (x : ℝ) : RoomLabel :=
  if 28 < x then RoomLabel.a else if 25 ≤ x then RoomLabel.b else RoomLabel.c

/-- Automaton `\Aa_c` from Figure 6 (`fig:aut_case_study`, `main.tex:581-593`):
`0 --b--> 1`, `1 --a,b,c--> 0`, `0 --a,c--> 0`, `Q_0 = {0}`, `Q_{Acc} = {1}`. -/
def roomTempAut : NA.Buchi (Fin 2) RoomLabel where
  Tr q σ q' := (q = 0 ∧ σ = RoomLabel.b ∧ q' = 1) ∨
    (q = 0 ∧ (σ = RoomLabel.a ∨ σ = RoomLabel.c) ∧ q' = 0) ∨
    (q = 1 ∧ q' = 0)
  start := {0}
  accept := {1}

/-- Degree-3 polynomial CBBC for Case Study 6.2 (`main.tex:609`, with exact unrounded coefficient
`-0.01768 = -0.4 * 0.0442` on `x i ℓ`). -/
noncomputable def roomTempAutCBBC (x : ℝ) (q : Fin 2) (ℓ : ℕ) : ℝ :=
  -(311 / 1000000 : ℝ) * (ℓ : ℝ) ^ 3 -
    (1768 / 100000 : ℝ) * x * ((q : ℕ) : ℝ) * (ℓ : ℝ) +
    (727 / 10000 : ℝ) * (ℓ : ℝ) ^ 2 +
    (442 / 10000 : ℝ) * x * (ℓ : ℝ) +
    (30096 / 100000 : ℝ) * ((q : ℕ) : ℝ) * (ℓ : ℝ) -
    (ℓ : ℝ) - (1 / 1000 : ℝ)

/-- Verification of Case Study 6.2: `roomTempAutCBBC` satisfies Definition 4.1 with `k = 4` across
the entire continuous interval `[17, 40]`. -/
theorem roomTempAut_isProductCoBuchiBarrier :
    IsProductCoBuchiBarrier roomTempAutSystem roomTempAutLabel roomTempAut 4 roomTempAutCBBC where
  init_not_acc x _ q hq := by
    have hq0 : q = 0 := hq.1
    subst hq0
    unfold roomTempAutCBBC
    norm_num
  init_acc _ _ q hq := by
    exfalso
    have h0 : q = 0 := hq.1
    have h1 : q = 1 := hq.2
    exact absurd (h0.symm.trans h1) (by decide)
  exceed_pos x hx q hq := by
    have hq1 : q = 1 := hq
    subst hq1
    have hx1 : 17 ≤ x := hx.1
    unfold roomTempAutCBBC
    norm_num
    linarith
  step_not_acc x hx ℓ _ q q' htr hnot := by
    have hx1 : 17 ≤ x := hx.1
    have hℓ0 : (0 : ℝ) ≤ (ℓ : ℝ) := Nat.cast_nonneg ℓ
    rcases htr with ⟨_, _, rfl⟩ | ⟨rfl, _, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd rfl hnot
    · change roomTempAutCBBC ((3 / 5 : ℝ) * x + (34 / 5 : ℝ)) 0 ℓ ≤ roomTempAutCBBC x 0 ℓ
      have hdiff :
          roomTempAutCBBC ((3 / 5 : ℝ) * x + (34 / 5 : ℝ)) 0 ℓ - roomTempAutCBBC x 0 ℓ =
          -(442 / 25000 : ℝ) * (x - 17) * (ℓ : ℝ) := by
        unfold roomTempAutCBBC
        norm_num
        ring
      nlinarith
    · change roomTempAutCBBC ((3 / 5 : ℝ) * x + (34 / 5 : ℝ)) 0 ℓ ≤ roomTempAutCBBC x 1 ℓ
      have hdiff :
          roomTempAutCBBC ((3 / 5 : ℝ) * x + (34 / 5 : ℝ)) 0 ℓ - roomTempAutCBBC x 1 ℓ =
          -(4 / 10000 : ℝ) * (ℓ : ℝ) := by
        unfold roomTempAutCBBC
        norm_num
        ring
      nlinarith
  step_acc x _ ℓ hℓ q q' htr hacc := by
    rcases htr with ⟨rfl, hlab, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩
    · have hx_bounds : 25 ≤ x ∧ x ≤ 28 := by
        unfold roomTempAutLabel at hlab
        split_ifs at hlab with h1 h2
        exact ⟨h2, not_lt.mp h1⟩
      change roomTempAutCBBC ((3 / 5 : ℝ) * x + (34 / 5 : ℝ)) 1 (ℓ + 1) ≤ roomTempAutCBBC x 0 ℓ
      have hcase : ℓ = 0 ∨ ℓ = 1 ∨ ℓ = 2 ∨ ℓ = 3 ∨ ℓ = 4 := by omega
      rcases hcase with rfl | rfl | rfl | rfl | rfl <;>
        (unfold roomTempAutCBBC; norm_num; linarith [hx_bounds.1, hx_bounds.2])
    · exfalso
      have h01 : (0 : Fin 2) = 1 := hacc
      exact absurd h01 (by decide)
    · exfalso
      have h01 : (0 : Fin 2) = 1 := hacc
      exact absurd h01 (by decide)

/-- All traces of the Case Study 6.2 room-temperature system are accepted by the UCA
`toUCA roomTempAut` (`main.tex:606-610`). -/
theorem roomTempAut_traces_le_uca :
    roomTempAutSystem.traces roomTempAutLabel ≤ language (toUCA roomTempAut) :=
  traces_le_uca_of_isProductCoBuchiBarrier roomTempAut_isProductCoBuchiBarrier

/-! ### Example 3 (`fig:aut_eg_1`, `fig:aut_eg_4`, `main.tex:714-747`): witness for Theorem 4 -/

/-- Two-letter alphabet `{a, b}` used in Examples 3 and 4 (`main.tex:715, 753`). -/
inductive ABLabel : Type
  /-- Label `a`. -/
  | a
  /-- Label `b`. -/
  | b
  deriving DecidableEq

/-- NBA `\Aa_{b_1}` from Figure 1 (`fig:aut_eg_1`, `main.tex:136-150, 715`):
`0 --b--> 1`, `1 --b--> 1`, `1 --a--> 2`, `2 --a,b--> 2`, `Q_0 = {0}`, `Q_{Acc} = {2}`. -/
def example71NBA : NA.Buchi (Fin 3) ABLabel where
  Tr q σ q' := (q = 0 ∧ σ = ABLabel.b ∧ q' = 1) ∨
    (q = 1 ∧ σ = ABLabel.b ∧ q' = 1) ∨
    (q = 1 ∧ σ = ABLabel.a ∧ q' = 2) ∨
    (q = 2 ∧ q' = 2)
  start := {0}
  accept := {2}

/-- Concrete continuous dynamical system on `[-1, 1]` staying in the `b`-region `[-1, 0]` while
having a nonempty `a`-region `(0, 1]`. -/
noncomputable def example71System : DiscreteSystem ℝ where
  stateSet := Set.Icc (-1) 1
  init := Set.Icc (-1) 0
  init_subset := by rintro x ⟨h1, h2⟩; exact ⟨h1, by linarith⟩
  step x := (1 / 2 : ℝ) * x - (1 / 2 : ℝ)
  step_mapsTo := by rintro x ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩

/-- Labeling map partitioning `[-1, 1]` into `\Xx_b = [-1, 0]` and `\Xx_a = (0, 1]`. -/
noncomputable def example71Label (x : ℝ) : ABLabel :=
  if x ≤ 0 then ABLabel.b else ABLabel.a

/-- Concrete `StateTripletProof` for Example 3, demonstrating joint non-vacuity of Theorem 4
(`lifting_theorem` and `lifting_theorem_unroll`) on a continuous-space system (`main.tex:738-743`).
-/
noncomputable def example71StateTripletProof :
    StateTripletProof example71System example71Label example71NBA where
  count := 1
  triplets _ :=
    { q₁ := Sum.inl 0
      q₂ := Sum.inl 1
      q₃ := Sum.inl 2
      a := ABLabel.b
      b := ABLabel.a
      tr₁ := unroll_tr_inl_inl.mpr
        ⟨by intro h; exact absurd (show (0 : Fin 3) = 2 from h) (by decide),
          Or.inl ⟨rfl, rfl, rfl⟩⟩
      tr₂ := unroll_tr_inl_inl.mpr
        ⟨by intro h; exact absurd (show (1 : Fin 3) = 2 from h) (by decide),
          Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))⟩ }
  barriers _ := id
  valid _ := isTripletBarrier_iff.mpr
    ⟨fun x _ hlab ↦ by
        unfold example71Label at hlab
        split_ifs at hlab with h
        exact h,
     fun x _ hlab ↦ by
        unfold example71Label at hlab
        split_ifs at hlab with h
        exact not_le.mp h,
     fun x hx ↦ by
        have h1 : -1 ≤ x := hx.1
        change ((1 / 2 : ℝ) * x - (1 / 2 : ℝ)) - x ≤ 0
        linarith⟩
  cuts_all_simple q₀ μs qf ss hex hq₀ hqf hnd := by
    obtain ⟨q₀', hq₀', rfl⟩ := mem_unroll_start_iff.mp hq₀
    have hq0_eq : q₀' = 0 := hq₀'
    subst hq0_eq
    obtain ⟨qf', rfl, _⟩ := mem_unroll_accept_iff.mp hqf
    cases hex with
    | @stepL _ p₁ _ μ₀ μs₁ ss₁ htr₁ hex₁ =>
      cases p₁ with
      | inr r =>
        have h02 : (0 : Fin 3) = 2 := (unroll_tr_inl_inr.mp htr₁).1
        exact absurd h02 (by decide)
      | inl q₁ =>
        have htr₁' := (unroll_tr_inl_inl.mp htr₁).2
        have h1 : μ₀ = ABLabel.b ∧ q₁ = 1 := by
          rcases htr₁' with ⟨_, hμ, hq⟩ | ⟨h01, _, _⟩ | ⟨h01, _, _⟩ | ⟨h02, _⟩
          · exact ⟨hμ, hq⟩
          · exact absurd h01 (by decide)
          · exact absurd h01 (by decide)
          · exact absurd h02 (by decide)
        rcases h1 with ⟨rfl, rfl⟩
        cases hex₁ with
        | @stepL _ p₂ _ μ₁ μs₂ ss₂ htr₂ hex₂ =>
          cases p₂ with
          | inr r =>
            have h12 : (1 : Fin 3) = 2 := (unroll_tr_inl_inr.mp htr₂).1
            exact absurd h12 (by decide)
          | inl q₂ =>
            have htr₂' := (unroll_tr_inl_inl.mp htr₂).2
            rcases htr₂' with ⟨h10, _, _⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨h12, _⟩
            · exact absurd h10 (by decide)
            · exfalso
              have hnd₁ : (Sum.inl 1 :: ss₂).Nodup := (List.nodup_cons.mp hnd).2
              have hmem : Sum.inl (1 : Fin 3) ∈ ss₂ := by
                have hhd := hex₂.head
                rw [← hhd]
                exact List.head_mem hex₂.ss_ne_nil
              exact (List.nodup_cons.mp hnd₁).1 hmem
            · refine ⟨0, StateTriplet.occursIn_iff.mpr ⟨0, by simp, ?_, rfl, rfl, rfl, rfl, ?_⟩⟩
              · have := hex₂.length_ss_pos
                simp; omega
              · simpa using hex₂.start
            · exact absurd h12 (by decide)

/-! ### Example 4 (`fig:aut_eg_2`, `main.tex:752-766`): strict separation from state triplets -/

/-- NBA `\Aa_{b_2}` from Figure 10 (`fig:aut_eg_2`, `main.tex:752-766`): single state `q_0`,
`Q_0 = Q_{Acc} = {q_0}`, single self-loop on label `a`. -/
def example72NBA : NA.Buchi Unit ABLabel where
  Tr _ σ _ := σ = ABLabel.a
  start := {()}
  accept := {()}

/-- `\Aa_{b_2}` recognizes the singleton language `{a^ω}` (`main.tex:754`). -/
theorem example72NBA_language :
    language example72NBA = ωLanguage.ofSet {ωSequence.const ABLabel.a} := by
  apply ωLanguage.mem_ext
  intro w
  rw [mem_language]
  change (∃ ρ : ωSequence Unit, example72NBA.Run w ρ ∧ ∃ᶠ t in atTop, ρ t ∈ example72NBA.accept) ↔
    w = ωSequence.const ABLabel.a
  constructor
  · rintro ⟨ρ, hrun, _⟩
    ext t
    exact hrun.trans t
  · rintro rfl
    refine ⟨ωSequence.const (), ⟨rfl, fun _ ↦ rfl⟩, ?_⟩
    exact Filter.Frequently.of_forall fun _ ↦ rfl

/-- No system can be verified against `\Aa_{b_2}` using the state triplet approach
(`main.tex:755-756`), because `unroll example72NBA` has a simple path of length `1` from initial
to accepting state containing zero state triplets. -/
theorem example72_no_stateTripletProof (X : Type*) (S : DiscreteSystem X) (L : X → ABLabel) :
    IsEmpty (StateTripletProof S L example72NBA) := by
  refine ⟨fun P ↦ ?_⟩
  have hreach : ReachableFromAccept example72NBA () :=
    reachableFromAccept_of_tr (A := example72NBA) rfl rfl
  let qf : UnrollState example72NBA := Sum.inr ⟨(), hreach⟩
  have htr : (unroll example72NBA).Tr (Sum.inl ()) ABLabel.a qf :=
    unroll_tr_inl_inr.mpr ⟨rfl, rfl⟩
  have hex := LTS.Execution.of_tr htr
  have hnd : ([Sum.inl (), qf] : List (UnrollState example72NBA)).Nodup := by
    simp [qf]
  obtain ⟨i, hocc⟩ :=
    P.cuts_all_simple (Sum.inl ()) [ABLabel.a] qf [Sum.inl (), qf] hex
      (mem_unroll_start_iff.mpr ⟨(), rfl, rfl⟩)
      (mem_unroll_accept_iff.mpr ⟨⟨(), hreach⟩, rfl, rfl⟩) hnd
  obtain ⟨j, hμ, _, _, _, _, _, _⟩ := StateTriplet.occursIn_iff.mp hocc
  simp at hμ

/-- Concrete continuous dynamical system starting in the `a`-region `[1, 2]` and leaving it in
finite time under `f(x) = x / 2` (`main.tex:755`). -/
noncomputable def example72System : DiscreteSystem ℝ where
  stateSet := Set.Icc 0 2
  init := Set.Icc 1 2
  init_subset := by rintro x ⟨h1, h2⟩; exact ⟨by linarith, h2⟩
  step x := (1 / 2 : ℝ) * x
  step_mapsTo := by rintro x ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩

/-- Labeling map assigning `a` to `[1, 2]` and `b` to `[0, 1)`. -/
noncomputable def example72Label (x : ℝ) : ABLabel :=
  if 1 ≤ x then ABLabel.a else ABLabel.b

/-- Strict separation witness (`main.tex:80, 755-756`): `example72System` cannot be verified by the
state triplet approach (by `example72_no_stateTripletProof`), yet admits a product CBBC with
`k = 5` proving that no trace lies in `L(\Aa_{b_2}) = {a^ω}`. -/
theorem example72_has_productCBBC :
    ∃ (k : ℕ) (B : ℝ → Unit → ℕ → ℝ),
      IsProductCoBuchiBarrier example72System example72Label example72NBA k B ∧
        ∀ w ∈ example72System.traces example72Label, w ∉ language example72NBA := by
  let B : ℝ → Unit → ℕ → ℝ := fun x _ ℓ ↦ x + (1 / 2 : ℝ) * (ℓ : ℝ) - (5 / 2 : ℝ)
  have hB : IsProductCoBuchiBarrier example72System example72Label example72NBA 5 B :=
    { init_not_acc := fun _ _ q hq ↦ absurd rfl hq.2
      init_acc := fun x hx _ _ ↦ by
        have hx2 : x ≤ 2 := hx.2
        simp only [B, Nat.cast_one]
        linarith
      exceed_pos := fun x hx _ _ ↦ by
        have hx1 : 0 ≤ x := hx.1
        simp only [B, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
        linarith
      step_not_acc := fun _ _ _ _ _ _ _ hnot ↦ absurd rfl hnot
      step_acc := fun x _ ℓ _ _ _ htr _ ↦ by
        have hlab : example72Label x = ABLabel.a := htr
        have hx1 : 1 ≤ x := by
          unfold example72Label at hlab
          split_ifs at hlab with h
          exact h
        change (1 / 2 : ℝ) * x + (1 / 2 : ℝ) * ((ℓ + 1 : ℕ) : ℝ) - (5 / 2 : ℝ) ≤
          x + (1 / 2 : ℝ) * (ℓ : ℝ) - (5 / 2 : ℝ)
        push_cast
        linarith }
  exact ⟨5, B, hB, traces_disjoint_buchi_of_isProductCoBuchiBarrier hB⟩

/-! ### Continuous-space polynomial non-vacuity witnesses for Lemma 1 & repaired Lemma 2 -/

private theorem isSumSq_const_nonneg {σ : Type*} {c : ℝ} (hc : 0 ≤ c) :
    IsSumSq (MvPolynomial.C c : MvPolynomial σ ℝ) := by
  have hsq : MvPolynomial.C (Real.sqrt c) * MvPolynomial.C (Real.sqrt c) =
      (MvPolynomial.C c : MvPolynomial σ ℝ) := by
    rw [← map_mul, Real.mul_self_sqrt hc]
  have h0 := IsSumSq.sq_add (MvPolynomial.C (Real.sqrt c) : MvPolynomial σ ℝ) IsSumSq.zero
  rw [add_zero, hsq] at h0
  exact h0

/-- Continuous-space polynomial system on `[0, 1] ∪ [2, 3]` with `f(x) = x / 4`, `\Xx_0 = \Xx_{VF}
= [2, 3]` witnessing joint non-vacuity of Lemma 1 (`CoBuchiSOSCertificate`). -/
theorem sosVisitWitness_nonempty :
    ∃ (S : DiscreteSystem (Fin 1 → ℝ)) (visitSet : Set (Fin 1 → ℝ))
      (fPoly : Fin 1 → MvPolynomial (Fin 1) ℝ) (g0N : Fin 1 → MvPolynomial (Fin 1) ℝ)
      (g0V gV gN : Fin 2 → MvPolynomial (Fin 1) ℝ) (B : MvPolynomial (CoBuchiVar 1) ℝ),
      Nonempty (CoBuchiSOSCertificate S visitSet 1 fPoly g0N g0V gV gN B) ∧
        (∀ xs, S.IsStateSeq xs → VisitsAtMost xs visitSet 1) := by
  let x₀ : MvPolynomial (Fin 1) ℝ := MvPolynomial.X 0
  let gV : Fin 2 → MvPolynomial (Fin 1) ℝ := ![x₀ - MvPolynomial.C 2, MvPolynomial.C 3 - x₀]
  let gN : Fin 2 → MvPolynomial (Fin 1) ℝ := ![x₀, MvPolynomial.C 1 - x₀]
  let g0N : Fin 1 → MvPolynomial (Fin 1) ℝ := ![MvPolynomial.C (-1)]
  let fPoly : Fin 1 → MvPolynomial (Fin 1) ℝ := ![MvPolynomial.C (1 / 4 : ℝ) * x₀]
  let S : DiscreteSystem (Fin 1 → ℝ) :=
    { stateSet := BasicSemialgebraic gN ∪ BasicSemialgebraic gV
      init := BasicSemialgebraic gV
      init_subset := Set.subset_union_right
      step x := fun _ ↦ (1 / 4 : ℝ) * x 0
      step_mapsTo := by
        intro x hx
        left
        rw [mem_basicSemialgebraic_iff]
        have hx_le : 0 ≤ x 0 ∧ x 0 ≤ 3 := by
          rcases hx with hN | hV
          · have h0 := mem_basicSemialgebraic_iff.mp hN 0
            have h1 := mem_basicSemialgebraic_iff.mp hN 1
            simp only [gN, x₀, Matrix.cons_val_zero, Matrix.cons_val_one, map_sub,
              MvPolynomial.eval_X, MvPolynomial.eval_C] at h0 h1
            exact ⟨h0, by linarith⟩
          · have h0 := mem_basicSemialgebraic_iff.mp hV 0
            have h1 := mem_basicSemialgebraic_iff.mp hV 1
            simp only [gV, x₀, Matrix.cons_val_zero, Matrix.cons_val_one, map_sub,
              MvPolynomial.eval_X, MvPolynomial.eval_C] at h0 h1
            exact ⟨by linarith, by linarith⟩
        intro r
        fin_cases r <;> (simp [gN, x₀]; linarith [hx_le.1, hx_le.2]) }
  let visitSet : Set (Fin 1 → ℝ) := BasicSemialgebraic gV
  let xVar : MvPolynomial (CoBuchiVar 1) ℝ := MvPolynomial.X (Sum.inl 0)
  let iVar : MvPolynomial (CoBuchiVar 1) ℝ := MvPolynomial.X (Sum.inr default)
  let B : MvPolynomial (CoBuchiVar 1) ℝ := xVar + MvPolynomial.C 3 * iVar - MvPolynomial.C 7
  have h1_sos : IsSumSq (1 : MvPolynomial (CoBuchiVar 1) ℝ) := by
    have h0 := isSumSq_const_nonneg (σ := CoBuchiVar 1) (show (0 : ℝ) ≤ 1 by norm_num)
    rwa [map_one] at h0
  have h3_sos : IsSumSq (MvPolynomial.C (3 : ℝ) : MvPolynomial (CoBuchiVar 1) ℝ) :=
    isSumSq_const_nonneg (by norm_num)
  have hlam0N_sos : IsSumSq ((xVar + 1) * (xVar + 1)) := by
    have h0 := IsSumSq.sq_add (xVar + 1) IsSumSq.zero
    rw [add_zero] at h0
    exact h0
  have hsubst : ∀ c : ℝ, substCounter c B = xVar + MvPolynomial.C (3 * c - 7) := by
    intro c
    simp only [B, xVar, iVar, map_sub, map_add, map_mul, substCounter_X_inl, substCounter_X_inr,
      substCounter_C]
    ring
  have hsubstStep : ∀ c : ℝ,
      substStepCounter fPoly c B = MvPolynomial.C (1 / 4 : ℝ) * xVar + MvPolynomial.C (3 * c - 7) :=
    by
      intro c
      simp only [B, xVar, iVar, fPoly, x₀, map_sub, map_add, map_mul, substStepCounter_X_inl,
        substStepCounter_X_inr, substStepCounter_C, Matrix.cons_val_zero, liftState1_X,
        liftState1_C]
      ring
  have hdisj : Disjoint (BasicSemialgebraic gN) (BasicSemialgebraic gV) := by
    rw [Set.disjoint_left]
    intro x hN hV
    have h1 := mem_basicSemialgebraic_iff.mp hN 1
    have h0 := mem_basicSemialgebraic_iff.mp hV 0
    simp only [gN, gV, x₀, Matrix.cons_val_zero, Matrix.cons_val_one, map_sub,
      MvPolynomial.eval_X, MvPolynomial.eval_C] at h0 h1
    linarith
  have hcert : CoBuchiSOSCertificate S visitSet 1 fPoly g0N gV gV gN B :=
    { step_eq := fun x _ ↦ by
        funext j
        fin_cases j
        simp [S, fPoly, x₀]
      init_not_mem_eq := by
        ext x
        simp only [S, visitSet, Set.sdiff_self, Set.mem_empty_iff_false, false_iff,
          mem_basicSemialgebraic_iff, not_forall]
        refine ⟨0, ?_⟩
        simp [g0N]
      init_mem_eq := Set.inter_self _
      visitSet_eq := rfl
      state_not_mem_eq := by
        change (BasicSemialgebraic gN ∪ BasicSemialgebraic gV) \ BasicSemialgebraic gV =
          BasicSemialgebraic gN
        exact Set.union_sdiff_cancel_right (Set.disjoint_iff.mp hdisj)
      eps := 1 / 2
      eps_pos := by norm_num
      lam0N := ![(xVar + 1) * (xVar + 1)]
      lam0N_sos := fun r ↦ by fin_cases r; exact hlam0N_sos
      lam0V := ![0, 1]
      lam0V_sos := fun r ↦ by
        fin_cases r
        · exact IsSumSq.zero
        · exact h1_sos
      lamVEnd := ![1, 0]
      lamVEnd_sos := fun r ↦ by
        fin_cases r
        · exact h1_sos
        · exact IsSumSq.zero
      lamN := fun _ ↦ ![MvPolynomial.C 3, 0]
      lamN_sos := fun _ r ↦ by
        fin_cases r
        · exact h3_sos
        · exact IsSumSq.zero
      lamV := fun _ ↦ ![MvPolynomial.C 3, 0]
      lamV_sos := fun _ r ↦ by
        fin_cases r
        · exact h3_sos
        · exact IsSumSq.zero
      cond1 := by
        rw [hsubst]
        have heq : -(xVar + MvPolynomial.C (3 * 0 - 7)) -
            ∑ r : Fin 1, (![(xVar + 1) * (xVar + 1)] : Fin 1 → MvPolynomial (CoBuchiVar 1) ℝ) r *
              liftState1 (g0N r) =
            (xVar + MvPolynomial.C (1 / 2 : ℝ)) * (xVar + MvPolynomial.C (1 / 2 : ℝ)) +
              MvPolynomial.C (31 / 4 : ℝ) := by
          simp only [Fin.sum_univ_one, Matrix.cons_val_zero, g0N, liftState1_C]
          have h31 : MvPolynomial.C (31 / 4 : ℝ) =
              (MvPolynomial.C (7 : ℝ) + 1 - MvPolynomial.C (1 / 4 : ℝ) :
                MvPolynomial (CoBuchiVar 1) ℝ) := by
            rw [← map_one MvPolynomial.C, ← map_add, ← map_sub]
            congr 1
            norm_num
          have hsq : MvPolynomial.C (1 / 2 : ℝ) * MvPolynomial.C (1 / 2 : ℝ) =
              (MvPolynomial.C (1 / 4 : ℝ) : MvPolynomial (CoBuchiVar 1) ℝ) := by
            rw [← map_mul]; congr 1; norm_num
          have h2 : MvPolynomial.C (1 / 2 : ℝ) + MvPolynomial.C (1 / 2 : ℝ) =
              (1 : MvPolynomial (CoBuchiVar 1) ℝ) := by
            rw [← map_add, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, map_one]
          have hm1 : MvPolynomial.C (-1 : ℝ) = -(1 : MvPolynomial (CoBuchiVar 1) ℝ) := by
            rw [map_neg, map_one]
          have h0 : MvPolynomial.C (3 * (0 : ℝ) - 7) =
              -(MvPolynomial.C (7 : ℝ) : MvPolynomial (CoBuchiVar 1) ℝ) := by
            rw [← map_neg]; congr 1; norm_num
          rw [h31, hm1, h0]
          linear_combination -xVar * h2 - hsq
        rw [heq]
        exact IsSumSq.sq_add (xVar + MvPolynomial.C (1 / 2 : ℝ))
          (isSumSq_const_nonneg (by norm_num))
      cond2 := by
        rw [hsubst]
        convert isSumSq_const_nonneg (σ := CoBuchiVar 1) (c := (1 : ℝ)) (by norm_num) using 1
        rw [Fin.sum_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, one_mul, zero_add, gV, x₀]
        rw [map_sub liftState1, liftState1_C, liftState1_X]
        change -(xVar + MvPolynomial.C (3 * 1 - 7)) - (MvPolynomial.C 3 - xVar) = MvPolynomial.C 1
        rw [show MvPolynomial.C (3 * (1 : ℝ) - 7) = -MvPolynomial.C 4 by
          rw [← map_neg]; congr 1; norm_num]
        rw [show MvPolynomial.C (4 : ℝ) = MvPolynomial.C 3 + MvPolynomial.C 1 by
          rw [← map_add]; congr 1; norm_num]
        ring
      cond3 := by
        rw [hsubst]
        convert isSumSq_const_nonneg (σ := CoBuchiVar 1) (c := (1 / 2 : ℝ)) (by norm_num) using 1
        rw [Fin.sum_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, one_mul, add_zero, gV, x₀]
        rw [map_sub liftState1, liftState1_C, liftState1_X]
        change xVar + MvPolynomial.C (3 * ((1 + 1 : ℕ) : ℝ) - 7) - (xVar - MvPolynomial.C 2) -
          MvPolynomial.C (1 / 2) = MvPolynomial.C (1 / 2)
        rw [show MvPolynomial.C (3 * ((1 + 1 : ℕ) : ℝ) - 7) = -MvPolynomial.C 1 by
          rw [← map_neg]; congr 1; norm_num]
        rw [show MvPolynomial.C (2 : ℝ) =
            MvPolynomial.C 1 + MvPolynomial.C (1 / 2) + MvPolynomial.C (1 / 2) by
          rw [← map_add, ← map_add]; congr 1; norm_num]
        ring
      cond4 := fun ℓ ↦ by
        rw [hsubst, hsubstStep]
        convert IsSumSq.zero using 1
        rw [Fin.sum_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, add_zero, gN, x₀,
          compPoly_X, fPoly]
        rw [map_mul liftState1, liftState1_C, liftState1_X]
        change -(MvPolynomial.C (1 / 4) * xVar + MvPolynomial.C (3 * ((ℓ : ℕ) : ℝ) - 7)) +
          (xVar + MvPolynomial.C (3 * ((ℓ : ℕ) : ℝ) - 7)) -
          MvPolynomial.C 3 * (MvPolynomial.C (1 / 4) * xVar) = 0
        have h1 : MvPolynomial.C (1 / 4 : ℝ) + MvPolynomial.C 3 * MvPolynomial.C (1 / 4 : ℝ) =
            (1 : MvPolynomial (CoBuchiVar 1) ℝ) := by
          rw [← map_mul, ← map_add, show (1 / 4 : ℝ) + 3 * (1 / 4) = 1 by norm_num, map_one]
        linear_combination -xVar * h1
      cond5 := fun ℓ ↦ by
        rw [hsubst, hsubstStep]
        convert h3_sos using 1
        rw [Fin.sum_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, add_zero, gV, x₀]
        rw [map_sub (compPoly fPoly), compPoly_X, compPoly_C, map_sub liftState1, liftState1_C]
        simp only [fPoly, Matrix.cons_val_zero]
        rw [map_mul liftState1, liftState1_C, liftState1_X]
        change -(MvPolynomial.C (1 / 4) * xVar +
            MvPolynomial.C (3 * (((ℓ : ℕ) + 1 : ℕ) : ℝ) - 7)) +
          (xVar + MvPolynomial.C (3 * ((ℓ : ℕ) : ℝ) - 7)) -
          MvPolynomial.C 3 * (MvPolynomial.C (1 / 4) * xVar - MvPolynomial.C 2) =
          MvPolynomial.C 3
        have h1 : MvPolynomial.C (1 / 4 : ℝ) + MvPolynomial.C 3 * MvPolynomial.C (1 / 4 : ℝ) =
            (1 : MvPolynomial (CoBuchiVar 1) ℝ) := by
          rw [← map_mul, ← map_add, show (1 / 4 : ℝ) + 3 * (1 / 4) = 1 by norm_num, map_one]
        have h2 : (MvPolynomial.C (3 * ((ℓ : ℕ) : ℝ) - 7) -
            MvPolynomial.C (3 * (((ℓ : ℕ) + 1 : ℕ) : ℝ) - 7) +
            MvPolynomial.C 3 * MvPolynomial.C 2 : MvPolynomial (CoBuchiVar 1) ℝ) =
            MvPolynomial.C (3 : ℝ) := by
          rw [← map_mul, ← map_sub, ← map_add]
          congr 1
          push_cast
          ring
        linear_combination -xVar * h1 + h2 }
  exact ⟨S, visitSet, fPoly, g0N, gV, gV, gN, B, ⟨hcert⟩,
    fun _ hxs ↦ visitsAtMost_of_isCoBuchiBarrier (isCoBuchiBarrier_of_sos hcert) hxs⟩

/-- Concrete continuous-space polynomial witness showing joint non-vacuity of repaired Lemma 2
(`ProductSOSCertificate`) and `isProductCoBuchiBarrier_of_sos`. -/
theorem sosProductWitness_nonempty :
    ∃ (S : DiscreteSystem (Fin 1 → ℝ)) (L : (Fin 1 → ℝ) → ABLabel)
      (A : NA.Buchi (Fin 2) ABLabel) (fPoly : Fin 1 → MvPolynomial (Fin 1) ℝ)
      (g : Fin 2 → MvPolynomial (Fin 1) ℝ) (g0 : Fin 2 → MvPolynomial (Fin 1) ℝ)
      (gLabel : ABLabel → Fin 2 → MvPolynomial (Fin 1) ℝ)
      (B : MvPolynomial (Fin 1 ⊕ Fin 2) ℝ),
      Nonempty (ProductSOSCertificate S L A 1 fPoly g g0 (fun _ ↦ 2) gLabel B) ∧
        S.traces L ≤ language (toBoundedUCA A 1) := by
  let x₀ : MvPolynomial (Fin 1) ℝ := MvPolynomial.X 0
  let g : Fin 2 → MvPolynomial (Fin 1) ℝ := ![x₀, MvPolynomial.C 3 - x₀]
  let gA : Fin 2 → MvPolynomial (Fin 1) ℝ := ![x₀ - MvPolynomial.C 2, MvPolynomial.C 3 - x₀]
  let fPoly : Fin 1 → MvPolynomial (Fin 1) ℝ := ![MvPolynomial.C (1 / 4 : ℝ) * x₀]
  let S' : DiscreteSystem (Fin 1 → ℝ) :=
    { stateSet := BasicSemialgebraic g
      init := BasicSemialgebraic gA
      init_subset := by
        intro x hx
        rw [mem_basicSemialgebraic_iff]
        have h0 := mem_basicSemialgebraic_iff.mp hx 0
        have h1 := mem_basicSemialgebraic_iff.mp hx 1
        simp only [gA, x₀, Matrix.cons_val_zero, Matrix.cons_val_one, map_sub,
          MvPolynomial.eval_X, MvPolynomial.eval_C] at h0 h1
        intro r
        fin_cases r <;> (simp [g, x₀]; linarith)
      step x := fun _ ↦ (1 / 4 : ℝ) * x 0
      step_mapsTo := by
        intro x hx
        rw [mem_basicSemialgebraic_iff]
        have h0 := mem_basicSemialgebraic_iff.mp hx 0
        have h1 := mem_basicSemialgebraic_iff.mp hx 1
        simp only [g, x₀, Matrix.cons_val_zero, Matrix.cons_val_one, map_sub,
          MvPolynomial.eval_X, MvPolynomial.eval_C] at h0 h1
        intro r
        fin_cases r <;> (simp [g, x₀]; linarith) }
  let L : (Fin 1 → ℝ) → ABLabel := fun _ ↦ ABLabel.a
  let gLabel : ABLabel → Fin 2 → MvPolynomial (Fin 1) ℝ := fun σ ↦
    match σ with
    | ABLabel.a => g
    | ABLabel.b => ![MvPolynomial.C (-1), MvPolynomial.C (-1)]
  let A : NA.Buchi (Fin 2) ABLabel :=
    { Tr := fun _ σ q' ↦ σ = ABLabel.a ∧ q' = 0
      start := {1}
      accept := {1} }
  let xVar : MvPolynomial (Fin 1 ⊕ Fin 2) ℝ := MvPolynomial.X (Sum.inl 0)
  let lVar : MvPolynomial (Fin 1 ⊕ Fin 2) ℝ := MvPolynomial.X (Sum.inr 1)
  let B : MvPolynomial (Fin 1 ⊕ Fin 2) ℝ := xVar + MvPolynomial.C 5 * lVar - MvPolynomial.C 8
  have h1_sos : IsSumSq (1 : MvPolynomial (Fin 1 ⊕ Fin 2) ℝ) := by
    have h0 := isSumSq_const_nonneg (σ := Fin 1 ⊕ Fin 2) (show (0 : ℝ) ≤ 1 by norm_num)
    rwa [map_one] at h0
  have hsubst : ∀ qVal cVal : ℝ,
      substAutCounter qVal cVal B = xVar + MvPolynomial.C (5 * cVal - 8) := by
    intro qVal cVal
    simp only [B, xVar, lVar, map_sub, map_add, map_mul, substAutCounter_X_inl,
      substAutCounter_X_inr_one, substAutCounter_C]
    ring
  have hsubstStep : ∀ qVal cVal : ℝ,
      substStepAutCounter fPoly qVal cVal B =
        MvPolynomial.C (1 / 4 : ℝ) * xVar + MvPolynomial.C (5 * cVal - 8) := by
    intro qVal cVal
    simp only [B, xVar, lVar, fPoly, x₀, map_sub, map_add, map_mul, substStepAutCounter_X_inl,
      substStepAutCounter_X_inr_one, substStepAutCounter_C, Matrix.cons_val_zero, liftState2_X,
      liftState2_C]
    ring
  have hcert : ProductSOSCertificate S' L A 1 fPoly g gA (fun _ ↦ 2) gLabel B :=
    { step_eq := fun x _ ↦ by funext j; fin_cases j; simp [S', fPoly, x₀]
      stateSet_eq := rfl
      init_eq := rfl
      label_eq := fun σ ↦ by
        cases σ with
        | a => ext x; simp [S', L, gLabel]
        | b =>
          ext x
          simp only [S', L, gLabel, Set.mem_ofPred_eq, reduceCtorEq, and_false, false_iff,
            mem_basicSemialgebraic_iff, not_forall]
          exact ⟨0, by simp⟩
      eps := 1
      eps_pos := zero_lt_one
      lam0 := fun _ ↦ ![0, 1]
      lam0_sos := fun _ r ↦ by
        fin_cases r
        · exact IsSumSq.zero
        · exact h1_sos
      lamX := fun _ ↦ ![1, 0]
      lamX_sos := fun _ r ↦ by
        fin_cases r
        · exact h1_sos
        · exact IsSumSq.zero
      lamLabel := fun _ _ _ _ ↦ ![MvPolynomial.C (3 / 4 : ℝ), 0]
      lamLabel_sos := fun _ _ _ _ r ↦ by
        fin_cases r
        · exact isSumSq_const_nonneg (by norm_num)
        · exact IsSumSq.zero
      cond1 := fun q hq ↦ absurd hq.1 hq.2
      cond2 := fun q _ ↦ by
        rw [hsubst]
        convert IsSumSq.zero using 1
        rw [Fin.sum_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, one_mul, zero_add, gA, x₀]
        rw [map_sub liftState2, liftState2_C, liftState2_X]
        change -(xVar + MvPolynomial.C (5 * 1 - 8)) - (MvPolynomial.C 3 - xVar) = 0
        rw [show MvPolynomial.C (5 * (1 : ℝ) - 8) = -MvPolynomial.C 3 by
          rw [← map_neg]; congr 1; norm_num]
        ring
      cond3 := fun q _ ↦ by
        rw [hsubst]
        convert isSumSq_const_nonneg (σ := Fin 1 ⊕ Fin 2) (c := (1 : ℝ)) (by norm_num) using 1
        rw [Fin.sum_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, one_mul, add_zero, g, x₀,
          liftState2_X]
        change xVar + MvPolynomial.C (5 * ((1 + 1 : ℕ) : ℝ) - 8) - xVar - MvPolynomial.C 1 =
          MvPolynomial.C 1
        rw [show MvPolynomial.C (5 * ((1 + 1 : ℕ) : ℝ) - 8) =
            MvPolynomial.C 1 + MvPolynomial.C 1 by
          rw [← map_add]; congr 1; norm_num]
        ring
      cond4 := fun σ ℓ q q' htr _ ↦ by
        rcases htr with ⟨rfl, rfl⟩
        rw [hsubst, hsubstStep]
        convert IsSumSq.zero using 1
        rw [Fin.sum_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, add_zero, gLabel, g, x₀,
          liftState2_X]
        change (xVar + MvPolynomial.C (5 * ((ℓ : ℕ) : ℝ) - 8)) -
          (MvPolynomial.C (1 / 4) * xVar + MvPolynomial.C (5 * ((ℓ : ℕ) : ℝ) - 8)) -
          MvPolynomial.C (3 / 4) * xVar = 0
        have h1 : MvPolynomial.C (1 / 4 : ℝ) + MvPolynomial.C (3 / 4 : ℝ) =
            (1 : MvPolynomial (Fin 1 ⊕ Fin 2) ℝ) := by
          rw [← map_add, show (1 / 4 : ℝ) + 3 / 4 = 1 by norm_num, map_one]
        linear_combination -xVar * h1
      cond5 := fun _ _ _ q' htr hacc ↦ by
        have h0 : q' = 0 := htr.2
        have h1 : q' = 1 := hacc
        exact absurd (h0.symm.trans h1) (by decide) }
  exact ⟨S', L, A, fPoly, g, gA, gLabel, B, ⟨hcert⟩,
    traces_le_boundedUCA_of_isProductCoBuchiBarrier (isProductCoBuchiBarrier_of_sos hcert)⟩

end Papers.arxiv_2311_07695
