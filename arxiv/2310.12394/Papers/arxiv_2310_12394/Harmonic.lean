module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephen Arndt, Josh Ascher, Kirk Pruhs, "An
   $O(\log n)$-Competitive Posted-Price Algorithm for Online Matching on the Line",
   arXiv:2310.12394, https://arxiv.org/abs/2310.12394. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Monad
public import Papers.arxiv_2310_12394.Defs
public import Papers.arxiv_2310_12394.HarmonicPotential
public import Papers.arxiv_2310_12394.LineMatching

import CslibFrontier.Probability.PMF.Expect
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.ENNReal.BigOperators
import Mathlib.Basic.ENNReal.Operations
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Harmonic Algorithm on the Line and Unconditional Proof of Lemma `lemma:EV_ideal`

This module defines the Harmonic algorithm on the pseudo-distance metric (`harmonicStep`,
`harmonicRun`) and proves Lemma `lemma:EV_ideal` (`main.tex:587-589`, Gupta–Lewi 2012)
unconditionally under standard Lean axioms via the component-wise sorted logarithmic potential.

## Main definitions

* `harmonicStep`, `harmonicRun`: one step and full execution of Harmonic on pseudo-distance `pd`.
* `harmonicBaseConst`: explicit constant $C_0(n) = 4(1 + 3 \log n) = O(\log n)$.

## Main results

* `mem_support_harmonicRun_inv`: when a component-preserving optimal matching exists, Harmonic
  stays inside connected components and assigns pairwise distinct available servers.
* `harmonicRun_expected_pseudoCost_le`: expected pseudo-distance cost of Harmonic is at most
  `2 * (1 + 3 * Real.log n) * OPT_pd`.
* `harmonic_expected_cost_le`: unconditional proof of Lemma `lemma:EV_ideal` (`main.tex:587-589`),
  showing $\mathbb{E}[\mathrm{cost}(\mathrm{Harmonic})] \le C_0(n) \cdot Z$.
-/

public section

namespace Papers.arxiv_2310_12394

open scoped ENNReal

/-! ### Harmonic Algorithm (`harmonicStep` and `harmonicRun`) -/

section HarmonicAlg

variable {n : ℕ}

/-- One step of the Harmonic algorithm on available server set `A` with pseudo-distance parameter
`Z` (`main.tex:248-260`). -/
public noncomputable def harmonicStep (S : ServerConfig n) (Z : ℝ) (A : Finset (Fin n))
    (r : Fin n) : PMF (Fin n) :=
  if r ∈ A then
    PMF.pure r
  else
    match leftNeighbor A r, rightNeighbor A r with
    | some L, some R =>
      twoPointPMF L R (harmonicRightProb (pseudoDist S Z L r) (pseudoDist S Z r R))
    | some L, none => PMF.pure L
    | none, some R => PMF.pure R
    | none, none => PMF.pure r

/-- When `r ∈ A`, `harmonicStep` deterministically assigns `r`. -/
public theorem harmonicStep_of_mem (S : ServerConfig n) (Z : ℝ) {A : Finset (Fin n)} {r : Fin n}
    (hr : r ∈ A) : harmonicStep S Z A r = PMF.pure r := by
  simp [harmonicStep, hr]

/-- When `r ∉ A` and `r` has left neighbor `L` and right neighbor `R` in `A`, `harmonicStep` is
the two-point distribution between `L` and `R` with right probability `harmonicRightProb`. -/
public theorem harmonicStep_of_neighbors (S : ServerConfig n) (Z : ℝ) {A : Finset (Fin n)}
    {r L R : Fin n} (hr : r ∉ A) (hL : leftNeighbor A r = some L)
    (hR : rightNeighbor A r = some R) :
    harmonicStep S Z A r =
      twoPointPMF L R (harmonicRightProb (pseudoDist S Z L r) (pseudoDist S Z r R)) := by
  simp [harmonicStep, hr, hL, hR]

/-- When `r ∉ A`, `leftNeighbor A r = none`, and `rightNeighbor A r = some R`, `harmonicStep`
deterministically assigns `R`. -/
public theorem harmonicStep_of_left_none (S : ServerConfig n) (Z : ℝ) {A : Finset (Fin n)}
    {r R : Fin n} (hr : r ∉ A) (hL : leftNeighbor A r = none)
    (hR : rightNeighbor A r = some R) :
    harmonicStep S Z A r = PMF.pure R := by
  simp [harmonicStep, hr, hL, hR]

/-- When `r ∉ A`, `leftNeighbor A r = some L`, and `rightNeighbor A r = none`, `harmonicStep`
deterministically assigns `L`. -/
public theorem harmonicStep_of_right_none (S : ServerConfig n) (Z : ℝ) {A : Finset (Fin n)}
    {r L : Fin n} (hr : r ∉ A) (hL : leftNeighbor A r = some L)
    (hR : rightNeighbor A r = none) :
    harmonicStep S Z A r = PMF.pure L := by
  simp [harmonicStep, hr, hL, hR]

/-- Every server in the support of `harmonicStep S Z A r` is a neighbor of `r` in `A`: no server
in `A` lies strictly between `r` and `s` (and if `r ∈ A`, then `s = r`). -/
public theorem mem_support_harmonicStep_neighbor (S : ServerConfig n) (Z : ℝ) {A : Finset (Fin n)}
    (hA : A.Nonempty) {r s : Fin n} (hs : s ∈ (harmonicStep S Z A r).support) :
    (r ∈ A → s = r) ∧
    (∀ u ∈ A, ¬ (r < u ∧ u < s) ∧ ¬ (s < u ∧ u < r)) := by
  unfold harmonicStep at hs
  split_ifs at hs with hr
  · rw [PMF.mem_support_pure_iff] at hs
    subst hs
    exact ⟨fun _ ↦ rfl, fun u _ ↦ ⟨fun ⟨h1, h2⟩ ↦ lt_irrefl _ (lt_trans h1 h2),
      fun ⟨h1, h2⟩ ↦ lt_irrefl _ (lt_trans h1 h2)⟩⟩
  · refine ⟨fun h ↦ (hr h).elim, ?_⟩
    cases hL : leftNeighbor A r with
    | none =>
      cases hR : rightNeighbor A r with
      | none =>
        exfalso; rcases hA with ⟨a, ha⟩
        exact hr ((le_antisymm (rightNeighbor_eq_none_iff.mp hR a ha)
          (leftNeighbor_eq_none_iff.mp hL a ha)) ▸ ha)
      | some R =>
        simp only [hL, hR, PMF.mem_support_pure_iff] at hs; subst hs
        rcases rightNeighbor_eq_some_iff.mp hR with ⟨_, hrR, hRmin⟩
        exact fun u hu ↦ ⟨fun ⟨hru, huR⟩ ↦ not_lt.mpr (hRmin u hu hru) huR,
          fun ⟨hRu, hur⟩ ↦ lt_irrefl _ (lt_trans hrR (lt_trans hRu hur))⟩
    | some L =>
      cases hR : rightNeighbor A r with
      | none =>
        simp only [hL, hR, PMF.mem_support_pure_iff] at hs; subst hs
        rcases leftNeighbor_eq_some_iff.mp hL with ⟨_, hLr, hLmax⟩
        exact fun u hu ↦ ⟨fun ⟨hru, huL⟩ ↦ lt_irrefl _ (lt_trans hLr (lt_trans hru huL)),
          fun ⟨hLu, hur⟩ ↦ not_lt.mpr (hLmax u hu hur) hLu⟩
      | some R =>
        simp only [hL, hR] at hs
        rcases leftNeighbor_eq_some_iff.mp hL with ⟨_, hLr, hLmax⟩
        rcases rightNeighbor_eq_some_iff.mp hR with ⟨_, hrR, hRmin⟩
        rcases mem_support_twoPointPMF hs with rfl | rfl
        · exact fun u hu ↦ ⟨fun ⟨hru, huL⟩ ↦ lt_irrefl _ (lt_trans hLr (lt_trans hru huL)),
            fun ⟨hLu, hur⟩ ↦ not_lt.mpr (hLmax u hu hur) hLu⟩
        · exact fun u hu ↦ ⟨fun ⟨hru, huR⟩ ↦ not_lt.mpr (hRmin u hu hru) huR,
            fun ⟨hRu, hur⟩ ↦ lt_irrefl _ (lt_trans hrR (lt_trans hRu hur))⟩

/-- Every server in the support of `harmonicStep S Z A r` lies in `A` (when `A.Nonempty`). -/
public theorem mem_support_harmonicStep_mem (S : ServerConfig n) (Z : ℝ) {A : Finset (Fin n)}
    (hA : A.Nonempty) (r s : Fin n) (hs : s ∈ (harmonicStep S Z A r).support) :
    s ∈ A := by
  unfold harmonicStep at hs
  split_ifs at hs with hr
  · rw [PMF.mem_support_pure_iff] at hs
    exact hs ▸ hr
  · cases hL : leftNeighbor A r with
    | none =>
      cases hR : rightNeighbor A r with
      | none =>
        exfalso
        rcases hA with ⟨a, ha⟩
        have h1 := leftNeighbor_eq_none_iff.mp hL a ha
        have h2 := rightNeighbor_eq_none_iff.mp hR a ha
        exact hr ((le_antisymm h2 h1) ▸ ha)
      | some R =>
        simp only [hL, hR, PMF.mem_support_pure_iff] at hs
        exact hs ▸ (rightNeighbor_eq_some_iff.mp hR).1
    | some L =>
      cases hR : rightNeighbor A r with
      | none =>
        simp only [hL, hR, PMF.mem_support_pure_iff] at hs
        exact hs ▸ (leftNeighbor_eq_some_iff.mp hL).1
      | some R =>
        simp only [hL, hR] at hs
        rcases mem_support_twoPointPMF hs with rfl | rfl
        · exact (leftNeighbor_eq_some_iff.mp hL).1
        · exact (rightNeighbor_eq_some_iff.mp hR).1

/-- If `r`'s connected component contains an available server in `A`, then `harmonicStep` stays
strictly within `A` and within `r`'s connected component. -/
public theorem mem_support_harmonicStep_sameComp (S : ServerConfig n) (Z : ℝ)
    {A : Finset (Fin n)} {r s : Fin n}
    (hcomp : ∃ a₀ ∈ A, SameComp S Z r a₀)
    (hs : s ∈ (harmonicStep S Z A r).support) :
    s ∈ A ∧ SameComp S Z r s := by
  rcases hcomp with ⟨a₀, ha₀A, ha₀c⟩
  have hsA : s ∈ A := mem_support_harmonicStep_mem S Z ⟨a₀, ha₀A⟩ r s hs
  refine ⟨hsA, ?_⟩
  unfold harmonicStep at hs
  split_ifs at hs with hr
  · rw [PMF.mem_support_pure_iff] at hs
    exact hs ▸ sameComp_refl S Z r
  · have hne0 : a₀ ≠ r := fun heq ↦ hr (heq ▸ ha₀A)
    cases hL : leftNeighbor A r with
    | none =>
      have hlt0 : r < a₀ := lt_of_le_of_ne (leftNeighbor_eq_none_iff.mp hL a₀ ha₀A) hne0.symm
      cases hR : rightNeighbor A r with
      | none =>
        exact absurd (rightNeighbor_eq_none_iff.mp hR a₀ ha₀A) (not_le.mpr hlt0)
      | some R =>
        simp only [hL, hR, PMF.mem_support_pure_iff] at hs
        subst hs
        rcases rightNeighbor_eq_some_iff.mp hR with ⟨_, hrR, hRmin⟩
        exact (sameComp_of_between S Z (le_of_lt hrR) (hRmin a₀ ha₀A hlt0) ha₀c).1
    | some L =>
      cases hR : rightNeighbor A r with
      | none =>
        have hlt0 : a₀ < r := lt_of_le_of_ne (rightNeighbor_eq_none_iff.mp hR a₀ ha₀A) hne0
        simp only [hL, hR, PMF.mem_support_pure_iff] at hs
        subst hs
        rcases leftNeighbor_eq_some_iff.mp hL with ⟨_, hLr, hLmax⟩
        exact sameComp_symm S Z
          (sameComp_of_between S Z (hLmax a₀ ha₀A hlt0) (le_of_lt hLr) (sameComp_symm S Z ha₀c)).2
      | some R =>
        simp only [hL, hR] at hs
        rcases leftNeighbor_eq_some_iff.mp hL with ⟨_, hLr, hLmax⟩
        rcases rightNeighbor_eq_some_iff.mp hR with ⟨_, hrR, hRmin⟩
        have hAtLeastOne : SameComp S Z L r ∨ SameComp S Z r R := by
          rcases lt_or_gt_of_ne hne0 with hlt | hgt
          · left
            exact (sameComp_of_between S Z (hLmax a₀ ha₀A hlt) (le_of_lt hLr)
              (sameComp_symm S Z ha₀c)).2
          · right
            exact (sameComp_of_between S Z (le_of_lt hrR) (hRmin a₀ ha₀A hgt) ha₀c).1
        by_cases hLc : SameComp S Z L r
        · by_cases hRc : SameComp S Z r R
          · rcases mem_support_twoPointPMF hs with rfl | rfl
            · exact sameComp_symm S Z hLc
            · exact hRc
          · have hRt : pseudoDist S Z r R = ⊤ := not_not.mp ((sameComp_iff S Z r R).not.mp hRc)
            rw [hRt, harmonicRightProb_top_right ((sameComp_iff S Z L r).mp hLc), twoPointPMF_zero,
              PMF.mem_support_pure_iff] at hs
            exact hs ▸ sameComp_symm S Z hLc
        · have hRc : SameComp S Z r R := hAtLeastOne.resolve_left hLc
          have hLt : pseudoDist S Z L r = ⊤ := not_not.mp ((sameComp_iff S Z L r).not.mp hLc)
          rw [hLt, harmonicRightProb_top_left ((sameComp_iff S Z r R).mp hRc), twoPointPMF_one,
            PMF.mem_support_pure_iff] at hs
          exact hs ▸ hRc

/-- Full execution of Harmonic on a sequence of `t` server requests `req : Fin t → Fin n`,
returning the `PMF` over assignment sequences `γ : Fin t → Fin n`. -/
public noncomputable def harmonicRun (S : ServerConfig n) (Z : ℝ) :
    {t : ℕ} → (Fin t → Fin n) → PMF (Fin t → Fin n)
  | 0, _ => PMF.pure Fin.elim0
  | t + 1, req =>
    (harmonicRun S Z (fun q : Fin t ↦ req q.castSucc)).bind fun γ ↦
      let A : Finset (Fin n) := Finset.univ \ Finset.univ.image γ
      (harmonicStep S Z A (req (Fin.last t))).map fun s ↦
        Fin.snoc (α := fun _ ↦ Fin n) γ s

/-- Base case of `harmonicRun`: on `0` requests, returns `PMF.pure Fin.elim0`. -/
public theorem harmonicRun_zero (S : ServerConfig n) (Z : ℝ) (req : Fin 0 → Fin n) :
    harmonicRun S Z req = PMF.pure Fin.elim0 := by
  unfold harmonicRun; rfl

/-- Step recursion of `harmonicRun` on `t + 1` requests. -/
public theorem harmonicRun_succ (S : ServerConfig n) (Z : ℝ) {t : ℕ} (req : Fin (t + 1) → Fin n) :
    harmonicRun S Z req =
      (harmonicRun S Z (fun q : Fin t ↦ req q.castSucc)).bind fun γ ↦
        PMF.map (fun s ↦ Fin.snoc (α := fun _ ↦ Fin n) γ s)
          (harmonicStep S Z (Finset.univ \ Finset.univ.image γ) (req (Fin.last t))) := by
  conv_lhs => unfold harmonicRun

/-- Support invariant of `harmonicRun`: if there is a component-preserving injective matching `φ`
for `req`, then every `γ` in the support of `harmonicRun` is injective and component-preserving. -/
public theorem mem_support_harmonicRun_inv (S : ServerConfig n) (Z : ℝ) {t : ℕ}
    (req : Fin t → Fin n) (φ : Fin t ↪ Fin n)
    (hφ : ∀ q : Fin t, SameComp S Z (req q) (φ q))
    {γ : Fin t → Fin n} (hγ : γ ∈ (harmonicRun S Z req).support) :
    Function.Injective γ ∧ ∀ q : Fin t, SameComp S Z (req q) (γ q) := by
  classical
  induction t with
  | zero =>
    exact ⟨fun a ↦ Fin.elim0 a, fun q ↦ Fin.elim0 q⟩
  | succ t ih =>
    unfold harmonicRun at hγ
    rw [PMF.mem_support_bind_iff] at hγ
    rcases hγ with ⟨γ₀, hγ₀, hs⟩
    rw [PMF.mem_support_map_iff] at hs
    rcases hs with ⟨s, hs_supp, rfl⟩
    let φ₀ : Fin t ↪ Fin n := (Fin.castSuccEmb (n := t)).trans φ
    rcases ih (fun q : Fin t ↦ req q.castSucc) φ₀ (fun q ↦ hφ q.castSucc) hγ₀ with
      ⟨hinj₀, hcomp₀⟩
    let A : Finset (Fin n) := Finset.univ \ Finset.univ.image γ₀
    let K : Finset (Fin n) := Finset.univ.filter (SameComp S Z (req (Fin.last t)))
    have hcomp_avail : ∃ a₀ ∈ A, SameComp S Z (req (Fin.last t)) a₀ := by
      let T : Finset (Fin t) :=
        Finset.univ.filter (fun q : Fin t ↦ SameComp S Z (req (Fin.last t)) (req q.castSucc))
      have himg_γ : (Finset.univ.image γ₀) ∩ K = T.image γ₀ := by
        ext x
        simp only [K, T, Finset.mem_inter, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
          true_and]
        constructor
        · rintro ⟨⟨q, rfl⟩, hcx⟩
          exact ⟨q, sameComp_trans S Z hcx (sameComp_symm S Z (hcomp₀ q)), rfl⟩
        · rintro ⟨q, hcq, rfl⟩
          exact ⟨⟨q, rfl⟩, sameComp_trans S Z hcq (hcomp₀ q)⟩
      have himg_φ : T.image φ₀ ⊆ K.erase (φ (Fin.last t)) := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨q, hqT, rfl⟩
        have hcq : SameComp S Z (req (Fin.last t)) (req q.castSucc) :=
          (Finset.mem_filter.mp hqT).2
        refine Finset.mem_erase.mpr ⟨?_, ?_⟩
        · intro heq
          exact Fin.castSucc_ne_last q (φ.injective heq)
        · exact Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, sameComp_trans S Z hcq (hφ q.castSucc)⟩
      have hcard_lt : ((Finset.univ.image γ₀) ∩ K).card < K.card := by
        rw [himg_γ, Finset.card_image_of_injective _ hinj₀,
          ← Finset.card_image_of_injective T φ₀.injective]
        have hle := Finset.card_le_card himg_φ
        have hmemK : φ (Fin.last t) ∈ K :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hφ (Fin.last t)⟩
        have herase : (K.erase (φ (Fin.last t))).card + 1 = K.card :=
          Finset.card_erase_add_one hmemK
        omega
      have hne : (K \ Finset.univ.image γ₀).Nonempty := by
        rw [← Finset.card_pos]
        have hsd := Finset.card_sdiff_add_card_inter K (Finset.univ.image γ₀)
        rw [Finset.inter_comm] at hsd
        omega
      rcases hne with ⟨a₀, ha₀⟩
      rcases Finset.mem_sdiff.mp ha₀ with ⟨ha₀K, ha₀not⟩
      exact ⟨a₀, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ha₀not⟩,
        (Finset.mem_filter.mp ha₀K).2⟩
    rcases mem_support_harmonicStep_sameComp S Z hcomp_avail hs_supp with ⟨hsA, hsc⟩
    have hsnot : ∀ q : Fin t, γ₀ q ≠ s := by
      intro q heq
      have := (Finset.mem_sdiff.mp hsA).2
      exact this (Finset.mem_image.mpr ⟨q, Finset.mem_univ q, heq⟩)
    refine ⟨?_, ?_⟩
    · intro a b hab
      refine Fin.lastCases ?_ (fun i ↦ ?_) a hab
      · refine Fin.lastCases ?_ (fun j ↦ ?_) b
        · intro _; rfl
        · intro heq
          simp only [Fin.snoc_last, Fin.snoc_castSucc] at heq
          exact (hsnot j heq.symm).elim
      · refine Fin.lastCases ?_ (fun j ↦ ?_) b
        · intro heq
          simp only [Fin.snoc_last, Fin.snoc_castSucc] at heq
          exact (hsnot i heq).elim
        · intro heq
          simp only [Fin.snoc_castSucc] at heq
          exact congrArg Fin.castSucc (hinj₀ heq)
    · intro q
      refine Fin.lastCases ?_ (fun i ↦ ?_) q
      · simpa only [Fin.snoc_last] using hsc
      · simpa only [Fin.snoc_castSucc] using hcomp₀ i

end HarmonicAlg

/-! ### Component-Sum Potential and Unconditional Proof of Lemma `lemma:EV_ideal` -/

section EVIdeal

variable {n : ℕ}

/-- Explicit constant `C₀(n) = 4 * (1 + 3 * log n)` for the Harmonic bound (`lemma:EV_ideal`). -/
@[expose] public noncomputable def harmonicBaseConst (n : ℕ) : ℝ :=
  4 * (1 + 3 * Real.log n)

/-- Formula for `harmonicBaseConst n`. -/
public theorem harmonicBaseConst_eq_log (n : ℕ) :
    harmonicBaseConst n = 4 * (1 + 3 * Real.log n) := rfl

/-- `harmonicBaseConst n ≥ 0` for all `n : ℕ` (in fact `≥ 4` for `n ≥ 1`). -/
public theorem harmonicBaseConst_nonneg (n : ℕ) : 0 ≤ harmonicBaseConst n := by
  unfold harmonicBaseConst
  rcases n with _ | m
  · simp
  · have hlog : 0 ≤ Real.log ((m + 1 : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast Nat.succ_pos m)
    linarith

/-- Leftmost server in the connected component of `i` at threshold `Z`. -/
public noncomputable def compRoot (S : ServerConfig n) (Z : ℝ) (i : Fin n) : Fin n :=
  (@Finset.filter (Fin n) (SameComp S Z i) (Classical.decPred _) Finset.univ).min'
    ⟨i, (@Finset.mem_filter (Fin n) (SameComp S Z i) (Classical.decPred _) Finset.univ i).mpr
      ⟨Finset.mem_univ i, sameComp_refl S Z i⟩⟩

/-- `compRoot S Z i` lies in the same component as `i` and is `≤` every server in that component. -/
public theorem compRoot_spec (S : ServerConfig n) (Z : ℝ) (i : Fin n) :
    SameComp S Z i (compRoot S Z i) ∧ ∀ j : Fin n, SameComp S Z i j → compRoot S Z i ≤ j := by
  unfold compRoot
  let F := @Finset.filter (Fin n) (SameComp S Z i) (Classical.decPred _) Finset.univ
  have hmemF : ∀ j : Fin n, j ∈ F ↔ SameComp S Z i j := by
    intro j
    rw [@Finset.mem_filter (Fin n) (SameComp S Z i) (Classical.decPred _) Finset.univ j]
    simp
  have hne : F.Nonempty := ⟨i, (hmemF i).mpr (sameComp_refl S Z i)⟩
  have hmem := Finset.min'_mem F hne
  refine ⟨(hmemF _).mp hmem, fun j hj ↦ ?_⟩
  exact Finset.min'_le F j ((hmemF j).mpr hj)

/-- Two servers have the same `compRoot` iff they lie in the same component. -/
public theorem compRoot_eq_iff (S : ServerConfig n) (Z : ℝ) (i j : Fin n) :
    compRoot S Z i = compRoot S Z j ↔ SameComp S Z i j := by
  constructor
  · intro heq
    have hi := (compRoot_spec S Z i).1
    have hj := (compRoot_spec S Z j).1
    rw [heq] at hi
    exact sameComp_trans S Z hi (sameComp_symm S Z hj)
  · intro hij
    have hi := compRoot_spec S Z i
    have hj := compRoot_spec S Z j
    exact le_antisymm
      (hi.2 (compRoot S Z j) (sameComp_trans S Z hij hj.1))
      (hj.2 (compRoot S Z i) (sameComp_trans S Z (sameComp_symm S Z hij) hi.1))

/-- The set of all servers in component `c`. -/
public noncomputable def compSet (S : ServerConfig n) (Z : ℝ) (c : Fin n) : Finset (Fin n) :=
  @Finset.filter (Fin n) (fun j ↦ compRoot S Z j = c) (Classical.decPred _) Finset.univ

/-- Membership characterization for `compSet`. -/
public theorem mem_compSet_iff (S : ServerConfig n) (Z : ℝ) (c j : Fin n) :
    j ∈ compSet S Z c ↔ compRoot S Z j = c := by
  unfold compSet
  rw [@Finset.mem_filter (Fin n) (fun j ↦ compRoot S Z j = c) (Classical.decPred _) Finset.univ j]
  simp

/-- The set of all component roots. -/
private noncomputable def compRoots (S : ServerConfig n) (Z : ℝ) : Finset (Fin n) :=
  @Finset.filter (Fin n) (fun c : Fin n ↦ compRoot S Z c = c) (Classical.decPred _) Finset.univ

private theorem mem_compRoots_iff (S : ServerConfig n) (Z : ℝ) (c : Fin n) :
    c ∈ compRoots S Z ↔ compRoot S Z c = c := by
  unfold compRoots
  rw [@Finset.mem_filter (Fin n) (fun c ↦ compRoot S Z c = c) (Classical.decPred _) Finset.univ c]
  simp

/-- Coordinate embedding inside component `c`: `embed S Z c i = (pseudoDist S Z c i).toReal`. -/
public noncomputable def compEmbed (S : ServerConfig n) (Z : ℝ) (c i : Fin n) : ℝ :=
  (pseudoDist S Z c i).toReal

/-- Inside component `c`, `compEmbed S Z c` faithfully realizes `pseudoDist` as Euclidean 1D
distance. -/
private theorem compEmbed_diff {S : ServerConfig n} {Z : ℝ} {c i j : Fin n}
    (hc : compRoot S Z c = c)
    (hi : i ∈ compSet S Z c) (hj : j ∈ compSet S Z c) (hij : i ≤ j) :
    compEmbed S Z c j - compEmbed S Z c i = (pseudoDist S Z i j).toReal := by
  have hri : compRoot S Z i = c := (mem_compSet_iff S Z c i).mp hi
  have hrj : compRoot S Z j = c := (mem_compSet_iff S Z c j).mp hj
  have hci : SameComp S Z c i := (compRoot_eq_iff S Z c i).mp (hc.trans hri.symm)
  have hcj : SameComp S Z c j := (compRoot_eq_iff S Z c j).mp (hc.trans hrj.symm)
  have hle_ci : c ≤ i := by
    rw [← hc]
    exact (compRoot_spec S Z c).2 i hci
  have hij_comp : SameComp S Z i j := sameComp_trans S Z (sameComp_symm S Z hci) hcj
  have hadd := pseudoDist_add S Z hle_ci hij
  have htoReal : (pseudoDist S Z c j).toReal =
      (pseudoDist S Z c i).toReal + (pseudoDist S Z i j).toReal := by
    rw [← hadd, ENNReal.toReal_add ((sameComp_iff S Z c i).mp hci)
      ((sameComp_iff S Z i j).mp hij_comp)]
  unfold compEmbed
  linarith

/-- Component-wise sorted logarithmic potential between available sets `A` and `O`. -/
private noncomputable def compPot (S : ServerConfig n) (Z : ℝ) (c : Fin n)
    (A O : Finset (Fin n)) : ℝ :=
  if h : (A ∩ compSet S Z c).card = (O ∩ compSet S Z c).card then
    sortedPot (Real.exp 1 * ((n : ℝ) * Z))
      (fun k : Fin (A ∩ compSet S Z c).card ↦
        compEmbed S Z c ((A ∩ compSet S Z c).orderEmbOfFin rfl k))
      (fun k : Fin (A ∩ compSet S Z c).card ↦
        compEmbed S Z c ((O ∩ compSet S Z c).orderEmbOfFin h.symm k))
  else 0

/-- Total potential summed over all component roots `c`. -/
private noncomputable def totalPot (S : ServerConfig n) (Z : ℝ)
    (A O : Finset (Fin n)) : ℝ :=
  ∑ c ∈ compRoots S Z, compPot S Z c A O

/-- `totalPot S Z A A = 0`. -/
private theorem totalPot_self (S : ServerConfig n) (Z : ℝ) (A : Finset (Fin n)) :
    totalPot S Z A A = 0 := by
  unfold totalPot
  refine Finset.sum_eq_zero fun c _ ↦ ?_
  unfold compPot
  rw [dite_eq_left_of_eq_true (eq_true rfl), sortedPot_eq_sum]
  simp

/-- `totalPot S Z A O ≥ 0` whenever `0 < Z` and `1 ≤ n`. -/
private theorem totalPot_nonneg (S : ServerConfig n) {Z : ℝ} (hZ : 0 < Z) (hn : 0 < n)
    (A O : Finset (Fin n)) : 0 ≤ totalPot S Z A O := by
  have hD : 0 < (n : ℝ) * Z := by positivity
  unfold totalPot
  refine Finset.sum_nonneg fun c hc ↦ ?_
  unfold compPot
  split_ifs with hcard
  · refine Finset.sum_nonneg fun k _ ↦ ?_
    have hcroot : compRoot S Z c = c := (mem_compRoots_iff S Z c).mp hc
    have hA_mem : (A ∩ compSet S Z c).orderEmbOfFin rfl k ∈ compSet S Z c :=
      (Finset.mem_inter.mp (Finset.orderEmbOfFin_mem (A ∩ compSet S Z c) rfl k)).2
    have hO_mem : (O ∩ compSet S Z c).orderEmbOfFin hcard.symm k ∈ compSet S Z c :=
      (Finset.mem_inter.mp (Finset.orderEmbOfFin_mem (O ∩ compSet S Z c) hcard.symm k)).2
    have hA_fin : SameComp S Z c ((A ∩ compSet S Z c).orderEmbOfFin rfl k) :=
      (compRoot_eq_iff S Z c _).mp (hcroot.trans ((mem_compSet_iff S Z c _).mp hA_mem).symm)
    have hO_fin : SameComp S Z c ((O ∩ compSet S Z c).orderEmbOfFin hcard.symm k) :=
      (compRoot_eq_iff S Z c _).mp (hcroot.trans ((mem_compSet_iff S Z c _).mp hO_mem).symm)
    have hA_bd : compEmbed S Z c ((A ∩ compSet S Z c).orderEmbOfFin rfl k) ≤ (n : ℝ) * Z :=
      pseudoDist_toReal_le_mul_Z S (le_of_lt hZ) ((sameComp_iff S Z _ _).mp hA_fin)
    have hO_bd : compEmbed S Z c ((O ∩ compSet S Z c).orderEmbOfFin hcard.symm k) ≤ (n : ℝ) * Z :=
      pseudoDist_toReal_le_mul_Z S (le_of_lt hZ) ((sameComp_iff S Z _ _).mp hO_fin)
    have hA_nn : 0 ≤ compEmbed S Z c ((A ∩ compSet S Z c).orderEmbOfFin rfl k) :=
      ENNReal.toReal_nonneg
    have hO_nn : 0 ≤ compEmbed S Z c ((O ∩ compSet S Z c).orderEmbOfFin hcard.symm k) :=
      ENNReal.toReal_nonneg
    refine potF_nonneg hD (abs_nonneg _) ?_
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  · exact le_rfl

/-- Single-step potential inequality for `harmonicStep`: combining Sub-step 1 (OPT replaces `oStar`
by `r`) and Sub-step 2 (Harmonic picks `s ∈ A ∩ K`), the expected half-pseudo-cost plus expected
potential change is bounded by `(1 + 3 * log n) * pd(r, oStar)`. -/
private theorem harmonicStep_potential_drift {S : ServerConfig n} {Z : ℝ} (hZ : 0 < Z)
    {A O : Finset (Fin n)} {r oStar : Fin n}
    (hoStar : oStar ∈ O) (hcomp : SameComp S Z r oStar)
    (hbal : ∀ c : Fin n, (A ∩ compSet S Z c).card = (O ∩ compSet S Z c).card) :
    (1 / 2 : ℝ) * ∑ s : Fin n, (harmonicStep S Z A r s).toReal * (pseudoDist S Z r s).toReal +
      (∑ s : Fin n, (harmonicStep S Z A r s).toReal *
        totalPot S Z (A.erase s) (O.erase oStar)) - totalPot S Z A O ≤
      (1 + 3 * Real.log n) * (pseudoDist S Z r oStar).toReal := by
  classical
  have hn_pos : 0 < n := Nat.pos_of_ne_zero (fun h0 ↦ by subst h0; exact Fin.elim0 r)
  let D : ℝ := (n : ℝ) * Z
  let δ : ℝ := Z / (n : ℝ) ^ 2
  let M : ℝ := Real.exp 1 * D
  have hD : 0 < D := by positivity
  have hδ : 0 < δ := by positivity
  have hM : 0 < M := mul_pos (Real.exp_pos 1) hD
  have hlog_eq : Real.log (M / δ) = 1 + 3 * Real.log n := by
    have hn_r : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
    have hdiv : M / δ = Real.exp 1 * ((n : ℝ) ^ 3) := by
      dsimp only [M, D, δ]
      field_simp [ne_of_gt hZ, ne_of_gt hn_r]
    rw [hdiv, Real.log_mul (ne_of_gt (Real.exp_pos 1)) (ne_of_gt (pow_pos hn_r 3)),
      Real.log_exp, Real.log_pow]
    ring
  let c0 : Fin n := compRoot S Z r
  have hc0_root : compRoot S Z c0 = c0 := by
    have h1 := (compRoot_spec S Z r).1
    exact (compRoot_eq_iff S Z c0 r).mpr (sameComp_symm S Z h1)
  have hrK : r ∈ compSet S Z c0 := (mem_compSet_iff S Z c0 r).mpr rfl
  have hoK : oStar ∈ compSet S Z c0 :=
    (mem_compSet_iff S Z c0 oStar).mpr ((compRoot_eq_iff S Z r oStar).mpr hcomp).symm
  let AK : Finset (Fin n) := A ∩ compSet S Z c0
  let OK : Finset (Fin n) := O ∩ compSet S Z c0
  have hoOK : oStar ∈ OK := Finset.mem_inter.mpr ⟨hoStar, hoK⟩
  have hOK_pos : 0 < OK.card := Finset.card_pos.mpr ⟨oStar, hoOK⟩
  have hAK_eq_OK : AK.card = OK.card := hbal c0
  obtain ⟨m, hm⟩ : ∃ m : ℕ, OK.card = m + 1 := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hOK_pos)
  have hAK_card : AK.card = m + 1 := hAK_eq_OK.trans hm
  have hAK_ne : AK.Nonempty := Finset.card_pos.mp (by omega)
  have hcomp_avail : ∃ a₀ ∈ A, SameComp S Z r a₀ := by
    rcases hAK_ne with ⟨a₀, ha₀⟩
    rcases Finset.mem_inter.mp ha₀ with ⟨ha₀A, ha₀K⟩
    exact ⟨a₀, ha₀A, (compRoot_eq_iff S Z r a₀).mp ((mem_compSet_iff S Z c0 a₀).mp ha₀K).symm⟩
  -- For every `s ∈ (harmonicStep S Z A r).support`, `totalPot` changes ONLY in component `c0`
  have hpot_diff_support : ∀ s ∈ (harmonicStep S Z A r).support,
      totalPot S Z (A.erase s) (O.erase oStar) - totalPot S Z A O =
        compPot S Z c0 (A.erase s) (O.erase oStar) - compPot S Z c0 A O := by
    intro s hs
    rcases mem_support_harmonicStep_sameComp S Z hcomp_avail hs with ⟨_, hsc⟩
    have hsK : s ∈ compSet S Z c0 :=
      (mem_compSet_iff S Z c0 s).mpr ((compRoot_eq_iff S Z r s).mpr hsc).symm
    unfold totalPot
    rw [← Finset.sum_sub_distrib]
    have hc0_mem : c0 ∈ compRoots S Z := (mem_compRoots_iff S Z c0).mpr hc0_root
    rw [← Finset.add_sum_erase _ _ hc0_mem]
    have hrest : ∑ c ∈ (compRoots S Z).erase c0,
        (compPot S Z c (A.erase s) (O.erase oStar) - compPot S Z c A O) = 0 := by
      refine Finset.sum_eq_zero fun c hc ↦ ?_
      have hne : c ≠ c0 := (Finset.mem_erase.mp hc).1
      have hs_not : s ∉ compSet S Z c := fun hmem ↦
        hne (((mem_compSet_iff S Z c s).mp hmem).symm.trans ((mem_compSet_iff S Z c0 s).mp hsK))
      have ho_not : oStar ∉ compSet S Z c := fun hmem ↦
        hne (((mem_compSet_iff S Z c oStar).mp hmem).symm.trans
          ((mem_compSet_iff S Z c0 oStar).mp hoK))
      have hA_same : A.erase s ∩ compSet S Z c = A ∩ compSet S Z c := by
        ext x; simp only [Finset.mem_inter, Finset.mem_erase]
        exact ⟨fun ⟨⟨_, hxA⟩, hxK⟩ ↦ ⟨hxA, hxK⟩,
          fun ⟨hxA, hxK⟩ ↦ ⟨⟨fun heq ↦ hs_not (heq ▸ hxK), hxA⟩, hxK⟩⟩
      have hO_same : O.erase oStar ∩ compSet S Z c = O ∩ compSet S Z c := by
        ext x; simp only [Finset.mem_inter, Finset.mem_erase]
        exact ⟨fun ⟨⟨_, hxO⟩, hxK⟩ ↦ ⟨hxO, hxK⟩,
          fun ⟨hxO, hxK⟩ ↦ ⟨⟨fun heq ↦ ho_not (heq ▸ hxK), hxO⟩, hxK⟩⟩
      have hcongr : ∀ (P1 P2 Q1 Q2 : Finset (Fin n)), P1 = P2 → Q1 = Q2 →
          (if h : P1.card = Q1.card then
              sortedPot (Real.exp 1 * (↑n * Z))
                (fun k ↦ compEmbed S Z c (P1.orderEmbOfFin rfl k))
                (fun k ↦ compEmbed S Z c (Q1.orderEmbOfFin h.symm k))
            else 0) =
          (if h : P2.card = Q2.card then
              sortedPot (Real.exp 1 * (↑n * Z))
                (fun k ↦ compEmbed S Z c (P2.orderEmbOfFin rfl k))
                (fun k ↦ compEmbed S Z c (Q2.orderEmbOfFin h.symm k))
            else 0) := by
        intro P1 P2 Q1 Q2 hP hQ; subst hP; subst hQ; rfl
      unfold compPot
      rw [hcongr _ _ _ _ hA_same hO_same, sub_self]
    linarith
  have hsum1_step : ∑ s : Fin n, (harmonicStep S Z A r s).toReal = 1 := by
    have hts := PMF.tsum_coe (harmonicStep S Z A r)
    rw [tsum_fintype] at hts
    rw [← ENNReal.toReal_sum (fun s _ ↦ PMF.apply_ne_top _ s), hts, ENNReal.toReal_one]
  have hexp_pot :
      (∑ s : Fin n, (harmonicStep S Z A r s).toReal *
        totalPot S Z (A.erase s) (O.erase oStar)) - totalPot S Z A O =
      ∑ s : Fin n, (harmonicStep S Z A r s).toReal *
        (compPot S Z c0 (A.erase s) (O.erase oStar) - compPot S Z c0 A O) := by
    have hrew : (∑ s : Fin n, (harmonicStep S Z A r s).toReal *
          totalPot S Z (A.erase s) (O.erase oStar)) - totalPot S Z A O =
        ∑ s : Fin n, (harmonicStep S Z A r s).toReal *
          (totalPot S Z (A.erase s) (O.erase oStar) - totalPot S Z A O) := by
      have : totalPot S Z A O =
          ∑ s : Fin n, (harmonicStep S Z A r s).toReal * totalPot S Z A O := by
        rw [← Finset.sum_mul, hsum1_step, one_mul]
      conv_lhs => rw [this]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ by ring
    rw [hrew]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    by_cases hs : s ∈ (harmonicStep S Z A r).support
    · rw [hpot_diff_support s hs]
    · have h0 : harmonicStep S Z A r s = 0 := not_not.mp ((PMF.mem_support_iff _ _).not.mp hs)
      simp [h0]
  rw [add_sub_assoc, hexp_pot]
  -- Set up sorted arrays `a, o` in component `c0`
  let a : Fin (m + 1) → ℝ := fun k ↦ compEmbed S Z c0 (AK.orderEmbOfFin hAK_card k)
  let o : Fin (m + 1) → ℝ := fun k ↦ compEmbed S Z c0 (OK.orderEmbOfFin hm k)
  have hEmbed_mono : ∀ {x y : Fin n}, x ∈ compSet S Z c0 → y ∈ compSet S Z c0 → x ≤ y →
      compEmbed S Z c0 x ≤ compEmbed S Z c0 y := by
    intro x y hx hy hxy
    have hdiff := compEmbed_diff hc0_root hx hy hxy
    linarith [ENNReal.toReal_nonneg (a := pseudoDist S Z x y)]
  have hEmbed_rng : ∀ {x : Fin n}, x ∈ compSet S Z c0 → 0 ≤ compEmbed S Z c0 x ∧
      compEmbed S Z c0 x ≤ D := by
    intro x hx
    have hcx : SameComp S Z c0 x :=
      (compRoot_eq_iff S Z c0 x).mp (hc0_root.trans ((mem_compSet_iff S Z c0 x).mp hx).symm)
    exact ⟨ENNReal.toReal_nonneg,
      pseudoDist_toReal_le_mul_Z S (le_of_lt hZ) ((sameComp_iff S Z _ _).mp hcx)⟩
  have ha_mono : Monotone a := fun i j hij ↦
    hEmbed_mono (Finset.mem_inter.mp (Finset.orderEmbOfFin_mem AK hAK_card i)).2
      (Finset.mem_inter.mp (Finset.orderEmbOfFin_mem AK hAK_card j)).2
      ((AK.orderEmbOfFin hAK_card).monotone hij)
  have ho_mono : Monotone o := fun i j hij ↦
    hEmbed_mono (Finset.mem_inter.mp (Finset.orderEmbOfFin_mem OK hm i)).2
      (Finset.mem_inter.mp (Finset.orderEmbOfFin_mem OK hm j)).2
      ((OK.orderEmbOfFin hm).monotone hij)
  have ha_rng : ∀ k, 0 ≤ a k ∧ a k ≤ D := fun k ↦
    hEmbed_rng (Finset.mem_inter.mp (Finset.orderEmbOfFin_mem AK hAK_card k)).2
  have ho_rng : ∀ k, 0 ≤ o k ∧ o k ≤ D := fun k ↦
    hEmbed_rng (Finset.mem_inter.mp (Finset.orderEmbOfFin_mem OK hm k)).2
  have hoStar_rng : oStar ∈ Set.range (OK.orderEmbOfFin hm) := by
    rwa [Finset.range_orderEmbOfFin]
  rcases hoStar_rng with ⟨u, hu⟩
  let xr : ℝ := compEmbed S Z c0 r
  let o' : Fin (m + 1) → ℝ := insertSorted (o ∘ u.succAbove) xr
  rcases insertSorted_spec (ho_mono.comp u.strictMono_succAbove.monotone) xr with
    ⟨v, ho'_mono, ho'v, hdel⟩
  change Monotone o' at ho'_mono
  change o' v = xr at ho'v
  change ∀ k : Fin m, o' (v.succAbove k) = o (u.succAbove k) at hdel
  have ho'_rng : ∀ k, 0 ≤ o' k ∧ o' k ≤ D := by
    intro k
    by_cases hkv : k = v
    · rw [hkv, ho'v]; exact hEmbed_rng hrK
    · rcases Fin.exists_succAbove_eq hkv with ⟨j, rfl⟩
      rw [hdel j]; exact ho_rng (u.succAbove j)
  have hsep : ∀ x y, (x ∈ Set.range o ∨ x = o' v) → (y ∈ Set.range o ∨ y = o' v) →
      x = y ∨ δ ≤ |x - y| := by
    have hmem_src : ∀ z, (z ∈ Set.range o ∨ z = o' v) →
        ∃ i ∈ compSet S Z c0, compEmbed S Z c0 i = z := by
      intro z hz
      rcases hz with ⟨k, rfl⟩ | rfl
      · exact ⟨OK.orderEmbOfFin hm k,
          (Finset.mem_inter.mp (Finset.orderEmbOfFin_mem OK hm k)).2, rfl⟩
      · exact ⟨r, hrK, ho'v.symm⟩
    intro x y hx hy
    rcases hmem_src x hx with ⟨ix, hix, rfl⟩
    rcases hmem_src y hy with ⟨iy, hiy, rfl⟩
    by_cases hxy : ix = iy
    · exact Or.inl (by rw [hxy])
    · right
      have hsame : SameComp S Z ix iy :=
        (compRoot_eq_iff S Z ix iy).mp
          (((mem_compSet_iff S Z c0 ix).mp hix).trans ((mem_compSet_iff S Z c0 iy).mp hiy).symm)
      have habs : |compEmbed S Z c0 ix - compEmbed S Z c0 iy| = (pseudoDist S Z ix iy).toReal := by
        rcases le_total ix iy with hle | hle
        · rw [abs_sub_comm, compEmbed_diff hc0_root hix hiy hle,
            abs_of_nonneg ENNReal.toReal_nonneg]
        · rw [compEmbed_diff hc0_root hiy hix hle, abs_of_nonneg ENNReal.toReal_nonneg,
            pseudoDist_comm]
      rw [habs]
      have hge := ENNReal.toReal_mono ((sameComp_iff S Z _ _).mp hsame)
        (ofReal_minGap_le_pseudoDist S Z hxy)
      rwa [ENNReal.toReal_ofReal (le_of_lt hδ)] at hge
  -- Sub-step 1 bound
  have hsub1 : sortedPot M a o' - sortedPot M a o ≤ (1 + 3 * Real.log n) *
      (pseudoDist S Z r oStar).toReal := by
    have hrep := sortedPot_replace_le hD hδ ho_mono ho'_mono ha_rng ho_rng ho'_rng hdel hsep
    have hdist_ro : |o' v - o u| = (pseudoDist S Z r oStar).toReal := by
      rw [ho'v]
      change |compEmbed S Z c0 r - compEmbed S Z c0 (OK.orderEmbOfFin hm u)| = _
      rw [hu]
      rcases le_total r oStar with hle | hle
      · rw [abs_sub_comm, compEmbed_diff hc0_root hrK hoK hle,
          abs_of_nonneg ENNReal.toReal_nonneg]
      · rw [compEmbed_diff hc0_root hoK hrK hle, abs_of_nonneg ENNReal.toReal_nonneg,
          pseudoDist_comm]
    rwa [hlog_eq, hdist_ro] at hrep
  -- Relate `compPot` before and after to `sortedPot`
  have hcast_emb : ∀ {m1 m2 : ℕ} (P Q : Finset (Fin n)) (hPQ : P = Q)
      (h1 : P.card = m1) (h2 : Q.card = m2) (heq : m2 = m1) (j : Fin m2),
      P.orderEmbOfFin h1 (finCongr heq j) = Q.orderEmbOfFin h2 j := by
    intro m1 m2 P Q hPQ h1 h2 heq j; subst hPQ; subst heq; rfl
  have hcompPot_before : compPot S Z c0 A O = sortedPot M a o := by
    unfold compPot
    rw [dite_eq_left_of_eq_true (eq_true hAK_eq_OK), sortedPot_eq_sum, sortedPot_eq_sum]
    let e : Fin (m + 1) ≃ Fin AK.card := finCongr hAK_card.symm
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [e]
    rw [hcast_emb AK AK rfl rfl hAK_card hAK_card.symm k,
      hcast_emb OK OK rfl hAK_eq_OK.symm hm hAK_card.symm k]
  have hcompPot_after : ∀ {i_s : Fin (m + 1)},
      compPot S Z c0 (A.erase (AK.orderEmbOfFin hAK_card i_s)) (O.erase oStar) =
        sortedPot M (a ∘ i_s.succAbove) (o' ∘ v.succAbove) := by
    intro i_s
    let s := AK.orderEmbOfFin hAK_card i_s
    have hsAK : s ∈ AK := Finset.orderEmbOfFin_mem AK hAK_card i_s
    have hA_er : A.erase s ∩ compSet S Z c0 = AK.erase s := by
      ext x; simp only [AK, Finset.mem_inter, Finset.mem_erase]; tauto
    have hO_er : O.erase oStar ∩ compSet S Z c0 = OK.erase oStar := by
      ext x; simp only [OK, Finset.mem_inter, Finset.mem_erase]; tauto
    have hA_er_card : (AK.erase s).card = m := by
      rw [Finset.card_erase_of_mem hsAK, hAK_card]; rfl
    have hO_er_card : (OK.erase oStar).card = m := by
      rw [Finset.card_erase_of_mem hoOK, hm]; rfl
    have hcard_er : (A.erase s ∩ compSet S Z c0).card = (O.erase oStar ∩ compSet S Z c0).card := by
      rw [hA_er, hO_er, hA_er_card, hO_er_card]
    unfold compPot
    rw [dite_eq_left_of_eq_true (eq_true hcard_er), sortedPot_eq_sum, sortedPot_eq_sum]
    have hcard_eq : (A.erase s ∩ compSet S Z c0).card = m := by rw [hA_er, hA_er_card]
    let e : Fin m ≃ Fin (A.erase s ∩ compSet S Z c0).card := finCongr hcard_eq.symm
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [e]
    have hA_emb : (A.erase s ∩ compSet S Z c0).orderEmbOfFin rfl (finCongr hcard_eq.symm k) =
        AK.orderEmbOfFin hAK_card (i_s.succAbove k) := by
      rw [hcast_emb _ _ hA_er rfl hA_er_card hcard_eq.symm k]
      exact orderEmbOfFin_erase AK hAK_card i_s k
    have hO_emb : (O.erase oStar ∩ compSet S Z c0).orderEmbOfFin hcard_er.symm
        (finCongr hcard_eq.symm k) = OK.orderEmbOfFin hm (u.succAbove k) := by
      rw [hcast_emb _ _ hO_er hcard_er.symm hO_er_card hcard_eq.symm k]
      have her := orderEmbOfFin_erase OK hm u k
      simpa [hu] using her
    change potF M |compEmbed S Z c0 _ - compEmbed S Z c0 _| = _
    rw [hA_emb, hO_emb]
    simp only [Function.comp_apply, a, hdel k, o]
  -- Sub-step 2 bound
  suffices hsub2 :
      (1 / 2 : ℝ) * ∑ s : Fin n, (harmonicStep S Z A r s).toReal * (pseudoDist S Z r s).toReal +
        (∑ s : Fin n, (harmonicStep S Z A r s).toReal *
          compPot S Z c0 (A.erase s) (O.erase oStar)) ≤ sortedPot M a o' by
    have hsplit :
        ∑ s : Fin n, (harmonicStep S Z A r s).toReal *
          (compPot S Z c0 (A.erase s) (O.erase oStar) - compPot S Z c0 A O) =
        (∑ s : Fin n, (harmonicStep S Z A r s).toReal *
          compPot S Z c0 (A.erase s) (O.erase oStar)) - sortedPot M a o := by
      have : ∑ s : Fin n, (harmonicStep S Z A r s).toReal *
            (compPot S Z c0 (A.erase s) (O.erase oStar) - compPot S Z c0 A O) =
          (∑ s : Fin n, (harmonicStep S Z A r s).toReal *
            compPot S Z c0 (A.erase s) (O.erase oStar)) -
            (∑ s : Fin n, (harmonicStep S Z A r s).toReal) * compPot S Z c0 A O := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun s _ ↦ by ring
      rw [this, hsum1_step, one_mul, hcompPot_before]
    rw [hsplit]
    linarith
  have hpure_sum : ∀ (x : Fin n) (g : Fin n → ℝ),
      ∑ s : Fin n, (PMF.pure x s).toReal * g s = g x := by
    intro x g
    rw [Finset.sum_eq_single x]
    · simp
    · intro b _ hbx; simp [PMF.pure_apply, hbx]
    · intro hx; exact (hx (Finset.mem_univ x)).elim
  unfold harmonicStep
  split_ifs with hrA
  · have hrAK : r ∈ AK := Finset.mem_inter.mpr ⟨hrA, hrK⟩
    have hr_rng : r ∈ Set.range (AK.orderEmbOfFin hAK_card) := by rwa [Finset.range_orderEmbOfFin]
    rcases hr_rng with ⟨ir, hir⟩
    rw [hpure_sum, hpure_sum, pseudoDist_self, ENNReal.toReal_zero, mul_zero, zero_add]
    rw [← hir, hcompPot_after (i_s := ir)]
    have hair : a ir = o' v := by simp [a, hir, ho'v, xr]
    rcases le_total v ir with hvi | hiv
    · have hle := sortedPot_erase_left_le M ha_mono ho'_mono hvi (le_of_eq hair)
      rw [hair, sub_self, potF_zero] at hle
      linarith
    · have hle := sortedPot_erase_right_le M D ha_mono ho'_mono hiv (le_of_eq hair.symm)
      rw [hair, sub_self, potF_zero] at hle
      linarith
  · have hrAK : r ∉ AK := fun h ↦ hrA (Finset.mem_inter.mp h).1
    have hL_in_AK : ∀ L, leftNeighbor A r = some L → SameComp S Z L r →
        leftNeighbor AK r = some L := by
      intro L hL hLc
      rcases leftNeighbor_eq_some_iff.mp hL with ⟨hLA, hLr, hLmax⟩
      have hLK : L ∈ compSet S Z c0 :=
        (mem_compSet_iff S Z c0 L).mpr ((compRoot_eq_iff S Z L r).mpr hLc)
      exact leftNeighbor_eq_some_iff.mpr
        ⟨Finset.mem_inter.mpr ⟨hLA, hLK⟩, hLr,
          fun x hx hxr ↦ hLmax x (Finset.mem_inter.mp hx).1 hxr⟩
    have hR_in_AK : ∀ R, rightNeighbor A r = some R → SameComp S Z r R →
        rightNeighbor AK r = some R := by
      intro R hR hRc
      rcases rightNeighbor_eq_some_iff.mp hR with ⟨hRA, hrR, hRmin⟩
      have hRK : R ∈ compSet S Z c0 :=
        (mem_compSet_iff S Z c0 R).mpr ((compRoot_eq_iff S Z r R).mpr hRc).symm
      exact rightNeighbor_eq_some_iff.mpr
        ⟨Finset.mem_inter.mpr ⟨hRA, hRK⟩, hrR,
          fun x hx hrx ↦ hRmin x (Finset.mem_inter.mp hx).1 hrx⟩
    have hL_AK_none : ∀ L, leftNeighbor A r = some L → ¬ SameComp S Z L r →
        leftNeighbor AK r = none := by
      intro L hL hLnc
      rcases leftNeighbor_eq_some_iff.mp hL with ⟨_, hLr, hLmax⟩
      rw [leftNeighbor_eq_none_iff]
      intro x hx
      rcases Finset.mem_inter.mp hx with ⟨hxA, hxK⟩
      by_contra hlt
      have hxr : x < r := lt_of_not_ge hlt
      have hxL : x ≤ L := hLmax x hxA hxr
      have hxc : SameComp S Z x r :=
        (compRoot_eq_iff S Z x r).mp ((mem_compSet_iff S Z c0 x).mp hxK)
      exact hLnc (sameComp_of_between S Z hxL (le_of_lt hLr) hxc).2
    have hR_AK_none : ∀ R, rightNeighbor A r = some R → ¬ SameComp S Z r R →
        rightNeighbor AK r = none := by
      intro R hR hRnc
      rcases rightNeighbor_eq_some_iff.mp hR with ⟨_, hrR, hRmin⟩
      rw [rightNeighbor_eq_none_iff]
      intro x hx
      rcases Finset.mem_inter.mp hx with ⟨hxA, hxK⟩
      by_contra hlt
      have hrx : r < x := lt_of_not_ge hlt
      have hRx : R ≤ x := hRmin x hxA hrx
      have hxc : SameComp S Z r x :=
        (compRoot_eq_iff S Z r x).mp ((mem_compSet_iff S Z c0 x).mp hxK).symm
      exact hRnc (sameComp_of_between S Z (le_of_lt hrR) hRx hxc).1
    have hpure_left_bound : ∀ {L : Fin n}, leftNeighbor AK r = some L →
        rightNeighbor AK r = none →
        (1 / 2 : ℝ) * (pseudoDist S Z r L).toReal +
          compPot S Z c0 (A.erase L) (O.erase oStar) ≤ sortedPot M a o' := by
      intro L hLAK hRAK
      have hLlast := leftNeighbor_eq_last_of_right_none hAK_card hrAK hRAK
      have hLeq : L = AK.orderEmbOfFin hAK_card (Fin.last m) :=
        Option.some.inj (hLAK.symm.trans hLlast)
      have hLK : L ∈ compSet S Z c0 := (Finset.mem_inter.mp (leftNeighbor_eq_some_iff.mp hLAK).1).2
      have hLr : L < r := (leftNeighbor_eq_some_iff.mp hLAK).2.1
      have hcomp_eq : compPot S Z c0 (A.erase L) (O.erase oStar) =
          sortedPot M (a ∘ (Fin.last m).succAbove) (o' ∘ v.succAbove) := by
        rw [hLeq]; exact hcompPot_after (i_s := Fin.last m)
      rw [hcomp_eq]
      have hdiff_pd : o' v - a (Fin.last m) = (pseudoDist S Z r L).toReal := by
        rw [ho'v, pseudoDist_comm]
        change compEmbed S Z c0 r - compEmbed S Z c0 (AK.orderEmbOfFin hAK_card (Fin.last m)) = _
        rw [← hLeq]
        exact compEmbed_diff hc0_root hLK hrK (le_of_lt hLr)
      have hle_pot := sortedPot_erase_left_le M ha_mono ho'_mono (Fin.le_last v) (by
        rw [← sub_nonneg, hdiff_pd]; exact ENNReal.toReal_nonneg)
      have hpd_le_D : (pseudoDist S Z r L).toReal ≤ D :=
        pseudoDist_toReal_le_mul_Z S (le_of_lt hZ)
          ((sameComp_iff S Z _ _).mp
            (sameComp_symm S Z ((compRoot_eq_iff S Z L r).mp ((mem_compSet_iff S Z c0 L).mp hLK))))
      have hpd_nn : 0 ≤ (pseudoDist S Z r L).toReal := ENNReal.toReal_nonneg
      have hlin := le_potF hD hpd_nn hpd_le_D
      rw [hdiff_pd] at hle_pot
      linarith
    have hpure_right_bound : ∀ {R : Fin n}, leftNeighbor AK r = none →
        rightNeighbor AK r = some R →
        (1 / 2 : ℝ) * (pseudoDist S Z r R).toReal +
          compPot S Z c0 (A.erase R) (O.erase oStar) ≤ sortedPot M a o' := by
      intro R hLAK hRAK
      have hRfirst := rightNeighbor_eq_first_of_left_none hAK_card hrAK hLAK
      have hReq : R = AK.orderEmbOfFin hAK_card (0 : Fin (m + 1)) :=
        Option.some.inj (hRAK.symm.trans hRfirst)
      have hRK : R ∈ compSet S Z c0 := (Finset.mem_inter.mp (rightNeighbor_eq_some_iff.mp hRAK).1).2
      have hrR : r < R := (rightNeighbor_eq_some_iff.mp hRAK).2.1
      have hcomp_eq : compPot S Z c0 (A.erase R) (O.erase oStar) =
          sortedPot M (a ∘ (0 : Fin (m + 1)).succAbove) (o' ∘ v.succAbove) := by
        rw [hReq]; exact hcompPot_after (i_s := (0 : Fin (m + 1)))
      rw [hcomp_eq]
      have hdiff_pd : a (0 : Fin (m + 1)) - o' v = (pseudoDist S Z r R).toReal := by
        rw [ho'v]
        change compEmbed S Z c0 (AK.orderEmbOfFin hAK_card (0 : Fin (m + 1))) -
          compEmbed S Z c0 r = _
        rw [← hReq]
        exact compEmbed_diff hc0_root hrK hRK (le_of_lt hrR)
      have hle_pot := sortedPot_erase_right_le M D ha_mono ho'_mono (Fin.zero_le v) (by
        rw [← sub_nonneg, hdiff_pd]; exact ENNReal.toReal_nonneg)
      have hpd_le_D : (pseudoDist S Z r R).toReal ≤ D :=
        pseudoDist_toReal_le_mul_Z S (le_of_lt hZ)
          ((sameComp_iff S Z _ _).mp
            ((compRoot_eq_iff S Z r R).mp ((mem_compSet_iff S Z c0 R).mp hRK).symm))
      have hpd_nn : 0 ≤ (pseudoDist S Z r R).toReal := ENNReal.toReal_nonneg
      have hlin := le_potF hD hpd_nn hpd_le_D
      rw [hdiff_pd] at hle_pot
      linarith
    cases hL : leftNeighbor A r with
    | none =>
      have hLAK : leftNeighbor AK r = none :=
        leftNeighbor_eq_none_iff.mpr fun x hx ↦
          leftNeighbor_eq_none_iff.mp hL x (Finset.mem_inter.mp hx).1
      cases hR : rightNeighbor A r with
      | none =>
        exfalso
        rcases hAK_ne with ⟨x, hx⟩
        have h1 := leftNeighbor_eq_none_iff.mp hL x (Finset.mem_inter.mp hx).1
        have h2 := rightNeighbor_eq_none_iff.mp hR x (Finset.mem_inter.mp hx).1
        exact hrA ((le_antisymm h2 h1) ▸ (Finset.mem_inter.mp hx).1)
      | some R =>
        simp only [hpure_sum]
        have hRc : SameComp S Z r R := by
          rcases hAK_ne with ⟨x, hx⟩
          rcases Finset.mem_inter.mp hx with ⟨hxA, hxK⟩
          have hxr : r < x := lt_of_le_of_ne (leftNeighbor_eq_none_iff.mp hL x hxA)
            (fun heq ↦ hrA (heq ▸ hxA))
          rcases rightNeighbor_eq_some_iff.mp hR with ⟨_, hrR, hRmin⟩
          exact (sameComp_of_between S Z (le_of_lt hrR) (hRmin x hxA hxr)
            ((compRoot_eq_iff S Z r x).mp ((mem_compSet_iff S Z c0 x).mp hxK).symm)).1
        exact hpure_right_bound hLAK (hR_in_AK R hR hRc)
    | some L =>
      cases hR : rightNeighbor A r with
      | none =>
        simp only [hpure_sum]
        have hRAK : rightNeighbor AK r = none :=
          rightNeighbor_eq_none_iff.mpr fun x hx ↦
            rightNeighbor_eq_none_iff.mp hR x (Finset.mem_inter.mp hx).1
        have hLc : SameComp S Z L r := by
          rcases hAK_ne with ⟨x, hx⟩
          rcases Finset.mem_inter.mp hx with ⟨hxA, hxK⟩
          have hxr : x < r := lt_of_le_of_ne (rightNeighbor_eq_none_iff.mp hR x hxA)
            (fun heq ↦ hrA (heq ▸ hxA))
          rcases leftNeighbor_eq_some_iff.mp hL with ⟨_, hLr, hLmax⟩
          exact (sameComp_of_between S Z (hLmax x hxA hxr) (le_of_lt hLr)
            ((compRoot_eq_iff S Z x r).mp ((mem_compSet_iff S Z c0 x).mp hxK))).2
        exact hpure_left_bound (hL_in_AK L hL hLc) hRAK
      | some R =>
        dsimp only
        rcases leftNeighbor_eq_some_iff.mp hL with ⟨_, hLr, hLmax⟩
        rcases rightNeighbor_eq_some_iff.mp hR with ⟨_, hrR, hRmin⟩
        have hAtLeastOne : SameComp S Z L r ∨ SameComp S Z r R := by
          rcases hAK_ne with ⟨x, hx⟩
          rcases Finset.mem_inter.mp hx with ⟨hxA, hxK⟩
          have hne : x ≠ r := fun heq ↦ hrA (heq ▸ hxA)
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · left
            exact (sameComp_of_between S Z (hLmax x hxA hlt) (le_of_lt hLr)
              ((compRoot_eq_iff S Z x r).mp ((mem_compSet_iff S Z c0 x).mp hxK))).2
          · right
            exact (sameComp_of_between S Z (le_of_lt hrR) (hRmin x hxA hgt)
              ((compRoot_eq_iff S Z r x).mp ((mem_compSet_iff S Z c0 x).mp hxK).symm)).1
        by_cases hLc : SameComp S Z L r
        · by_cases hRc : SameComp S Z r R
          · have hLAK := hL_in_AK L hL hLc
            have hRAK := hR_in_AK R hR hRc
            rcases neighbors_adjacent_orderEmb hAK_card hrAK hLAK hRAK with
              ⟨i_nat, hi, hAiL, hAiR⟩
            let iL : Fin (m + 1) := ⟨i_nat, Nat.lt_of_succ_lt hi⟩
            let iR : Fin (m + 1) := ⟨i_nat + 1, hi⟩
            have hLK : L ∈ compSet S Z c0 :=
              (Finset.mem_inter.mp (leftNeighbor_eq_some_iff.mp hLAK).1).2
            have hRK : R ∈ compSet S Z c0 :=
              (Finset.mem_inter.mp (rightNeighbor_eq_some_iff.mp hRAK).1).2
            have hL0 : 0 < pseudoDist S Z L r := pseudoDist_pos_of_ne S hZ (ne_of_lt hLr)
            have hR0 : 0 < pseudoDist S Z r R := pseudoDist_pos_of_ne S hZ (ne_of_lt hrR)
            have hLnt : pseudoDist S Z L r ≠ ⊤ := (sameComp_iff S Z L r).mp hLc
            have hRnt : pseudoDist S Z r R ≠ ⊤ := (sameComp_iff S Z r R).mp hRc
            let ℓ : ℝ := (pseudoDist S Z L r).toReal
            let d : ℝ := (pseudoDist S Z r R).toReal
            have hℓpos : 0 < ℓ := ENNReal.toReal_pos (ne_of_gt hL0) hLnt
            have hdpos : 0 < d := ENNReal.toReal_pos (ne_of_gt hR0) hRnt
            have hℓdpos : 0 < ℓ + d := add_pos hℓpos hdpos
            let pR : ℝ := harmonicRightProb (pseudoDist S Z L r) (pseudoDist S Z r R)
            have hpR_eq : pR = ℓ / (ℓ + d) := harmonicRightProb_eq_div hL0 hLnt hR0 hRnt
            have hpR0 : 0 ≤ pR := harmonicRightProb_nonneg _ _
            have hpR1 : pR ≤ 1 := harmonicRightProb_le_one _ _
            have h1mpR : 1 - pR = d / (ℓ + d) := by rw [hpR_eq]; field_simp; ring
            rw [sum_twoPointPMF_mul L R hpR0 hpR1, sum_twoPointPMF_mul L R hpR0 hpR1]
            have hpd_rL : (pseudoDist S Z r L).toReal = ℓ := by rw [pseudoDist_comm]
            have hpd_rR : (pseudoDist S Z r R).toReal = d := rfl
            rw [hpd_rL, hpd_rR, ← hAiL, ← hAiR,
              hcompPot_after (i_s := iL), hcompPot_after (i_s := iR)]
            have hdiff_L : o' v - a iL = ℓ := by
              rw [ho'v]
              change compEmbed S Z c0 r - compEmbed S Z c0 (AK.orderEmbOfFin hAK_card iL) = _
              rw [hAiL]; exact compEmbed_diff hc0_root hLK hrK (le_of_lt hLr)
            have hdiff_R : a iR - o' v = d := by
              rw [ho'v]
              change compEmbed S Z c0 (AK.orderEmbOfFin hAK_card iR) - compEmbed S Z c0 r = _
              rw [hAiR]; exact compEmbed_diff hc0_root hrK hRK (le_of_lt hrR)
            have hdiff_LR : a iR - a iL = ℓ + d := by linarith
            have halg : (1 / 2 : ℝ) * ((1 - pR) * ℓ + pR * d) = ℓ * d / (ℓ + d) := by
              rw [h1mpR, hpR_eq]; field_simp; ring
            rw [halg]
            have hcomb_eq :
                (1 - pR) * sortedPot M (a ∘ iL.succAbove) (o' ∘ v.succAbove) +
                  pR * sortedPot M (a ∘ iR.succAbove) (o' ∘ v.succAbove) - sortedPot M a o' =
                (1 - pR) * (sortedPot M (a ∘ iL.succAbove) (o' ∘ v.succAbove) - sortedPot M a o') +
                  pR * (sortedPot M (a ∘ iR.succAbove) (o' ∘ v.succAbove) - sortedPot M a o') := by
              ring
            rcases le_or_gt v iL with hvi | hiv
            · have h1 := sortedPot_erase_left_le M ha_mono ho'_mono hvi (by linarith)
              have h2 := sortedPot_erase_right_of_le hD ha_mono ho'_mono ha_rng ho'_rng hi hvi
                (by linarith)
              rw [hdiff_L] at h1
              rw [hdiff_LR, hdiff_L] at h2
              have hdrift' : pR * potF M (ℓ + d) - potF M ℓ ≤ -(ℓ * d / (ℓ + d)) := by
                rw [hpR_eq]; exact potF_harmonic_drift hM hℓpos hdpos
              have hcomb :
                  (1 - pR) * (sortedPot M (a ∘ iL.succAbove) (o' ∘ v.succAbove) -
                      sortedPot M a o') +
                  pR * (sortedPot M (a ∘ iR.succAbove) (o' ∘ v.succAbove) - sortedPot M a o') ≤
                  pR * potF M (ℓ + d) - potF M ℓ := by
                have hc1 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hpR1)
                have hc2 := mul_le_mul_of_nonneg_left h2 hpR0
                linarith
              linarith
            · have hivR : iR ≤ v := Fin.mk_le_mk.mpr (Nat.succ_le_of_lt hiv)
              have h1 := sortedPot_erase_right_le M D ha_mono ho'_mono hivR (by linarith)
              have h2 := sortedPot_erase_left_of_ge hD ha_mono ho'_mono ha_rng ho'_rng hi hivR
                (by linarith)
              rw [hdiff_R] at h1
              rw [hdiff_LR, hdiff_R] at h2
              have hdrift' : (1 - pR) * potF M (ℓ + d) - potF M d ≤ -(ℓ * d / (ℓ + d)) := by
                have hdrift := potF_harmonic_drift hM hdpos hℓpos
                rw [add_comm d ℓ] at hdrift
                have hcomm_mul : d * ℓ / (ℓ + d) = ℓ * d / (ℓ + d) := by ring
                rw [h1mpR, ← hcomm_mul]; exact hdrift
              have hcomb :
                  (1 - pR) * (sortedPot M (a ∘ iL.succAbove) (o' ∘ v.succAbove) -
                      sortedPot M a o') +
                  pR * (sortedPot M (a ∘ iR.succAbove) (o' ∘ v.succAbove) - sortedPot M a o') ≤
                  (1 - pR) * potF M (ℓ + d) - potF M d := by
                have hc1 := mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hpR1)
                have hc2 := mul_le_mul_of_nonneg_left h1 hpR0
                linarith
              linarith
          · have hRt : pseudoDist S Z r R = ⊤ := not_not.mp ((sameComp_iff S Z r R).not.mp hRc)
            rw [hRt, harmonicRightProb_top_right ((sameComp_iff S Z L r).mp hLc),
              twoPointPMF_zero, hpure_sum, hpure_sum]
            exact hpure_left_bound (hL_in_AK L hL hLc) (hR_AK_none R hR hRc)
        · have hRc : SameComp S Z r R := hAtLeastOne.resolve_left hLc
          have hLt : pseudoDist S Z L r = ⊤ := not_not.mp ((sameComp_iff S Z L r).not.mp hLc)
          rw [hLt, harmonicRightProb_top_left ((sameComp_iff S Z r R).mp hRc),
            twoPointPMF_one, hpure_sum, hpure_sum]
          exact hpure_right_bound (hL_AK_none L hL hLc) (hR_in_AK R hR hRc)

/-- Inductive expectation inequality for `harmonicRun` against any component-preserving injective
matching `φ : Fin t ↪ Fin n`: expected pseudo-distance cost is at most
`2 * (1 + 3 * log n) * ∑ pd(req q, φ q)`. -/
public theorem harmonicRun_expected_pseudoCost_le {S : ServerConfig n} {Z : ℝ} (hZ : 0 < Z)
    {t : ℕ} (req : Fin t → Fin n) (φ : Fin t ↪ Fin n)
    (hφ : ∀ q : Fin t, SameComp S Z (req q) (φ q)) :
    ∑ γ : Fin t → Fin n, ((harmonicRun S Z req) γ).toReal *
        (∑ q : Fin t, (pseudoDist S Z (req q) (γ q)).toReal) ≤
      2 * (1 + 3 * Real.log n) * ∑ q : Fin t, (pseudoDist S Z (req q) (φ q)).toReal := by
  classical
  suffices hind :
      (1 / 2 : ℝ) * ∑ γ : Fin t → Fin n, ((harmonicRun S Z req) γ).toReal *
          (∑ q : Fin t, (pseudoDist S Z (req q) (γ q)).toReal) +
        ∑ γ : Fin t → Fin n, ((harmonicRun S Z req) γ).toReal *
          totalPot S Z (Finset.univ \ Finset.univ.image γ)
            (Finset.univ \ Finset.univ.image φ) ≤
        (1 + 3 * Real.log n) * ∑ q : Fin t, (pseudoDist S Z (req q) (φ q)).toReal by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · cases t with
      | zero => simp
      | succ k => exact Fin.elim0 (req 0)
    · have hpot_nn : 0 ≤ ∑ γ : Fin t → Fin n, ((harmonicRun S Z req) γ).toReal *
          totalPot S Z (Finset.univ \ Finset.univ.image γ)
            (Finset.univ \ Finset.univ.image φ) :=
        Finset.sum_nonneg fun γ _ ↦
          mul_nonneg ENNReal.toReal_nonneg (totalPot_nonneg S hZ hn _ _)
      linarith
  induction t with
  | zero =>
    have hpot0 : totalPot S Z (Finset.univ \ Finset.univ.image (Fin.elim0 : Fin 0 → Fin n))
        (Finset.univ \ Finset.univ.image φ) = 0 := by
      have h1 : Finset.univ.image (Fin.elim0 : Fin 0 → Fin n) = ∅ := by simp
      have h2 : Finset.univ.image φ = ∅ := by simp
      rw [h1, h2]
      exact totalPot_self S Z _
    have hsum_pot : ∑ γ : Fin 0 → Fin n, ((PMF.pure Fin.elim0) γ).toReal *
        totalPot S Z (Finset.univ \ Finset.univ.image γ)
          (Finset.univ \ Finset.univ.image φ) = 0 := by
      rw [Finset.sum_eq_single Fin.elim0]
      · simp only [PMF.pure_apply_self, ENNReal.toReal_one, one_mul, hpot0]
      · intro b _ hb; exact (hb (Subsingleton.elim b Fin.elim0)).elim
      · intro h; exact (h (Finset.mem_univ _)).elim
    unfold harmonicRun
    rw [hsum_pot]
    simp
  | succ t ih =>
    let req₀ : Fin t → Fin n := fun q ↦ req q.castSucc
    let φ₀ : Fin t ↪ Fin n := (Fin.castSuccEmb (n := t)).trans φ
    have hih := ih req₀ φ₀ (fun q ↦ hφ q.castSucc)
    let O₀ : Finset (Fin n) := Finset.univ \ Finset.univ.image φ₀
    let O₁ : Finset (Fin n) := Finset.univ \ Finset.univ.image φ
    have hoStar_mem : φ (Fin.last t) ∈ O₀ := by
      simp only [O₀, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_image, true_and, not_exists]
      intro q hq
      exact Fin.castSucc_ne_last q (φ.injective hq)
    have hO₁_eq : O₁ = O₀.erase (φ (Fin.last t)) := by
      ext x
      simp only [O₁, O₀, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, Finset.mem_image,
        true_and, not_exists, φ₀, Function.Embedding.trans_apply, Fin.castSuccEmb_apply]
      constructor
      · intro h
        exact ⟨fun heq ↦ h (Fin.last t) heq.symm, fun q hq ↦ h q.castSucc hq⟩
      · rintro ⟨hne, hprev⟩ q hq
        refine Fin.lastCases ?_ (fun j ↦ ?_) q hq
        · intro hlast; exact hne hlast.symm
        · intro hcast; exact hprev j hcast
    unfold harmonicRun
    rw [Cslib.Probability.PMF.sum_bind_mul, Cslib.Probability.PMF.sum_bind_mul]
    have hcost_expand :
        ∑ γ₀ : Fin t → Fin n, ((harmonicRun S Z req₀) γ₀).toReal *
          (∑ γ : Fin (t + 1) → Fin n,
            (((harmonicStep S Z (Finset.univ \ Finset.univ.image γ₀) (req (Fin.last t))).map
              (fun s ↦ Fin.snoc (α := fun _ ↦ Fin n) γ₀ s)) γ).toReal *
              (∑ q : Fin (t + 1), (pseudoDist S Z (req q) (γ q)).toReal)) =
        (∑ γ₀ : Fin t → Fin n, ((harmonicRun S Z req₀) γ₀).toReal *
          (∑ q : Fin t, (pseudoDist S Z (req₀ q) (γ₀ q)).toReal)) +
        ∑ γ₀ : Fin t → Fin n, ((harmonicRun S Z req₀) γ₀).toReal *
          (∑ s : Fin n,
            (harmonicStep S Z (Finset.univ \ Finset.univ.image γ₀) (req (Fin.last t)) s).toReal *
              (pseudoDist S Z (req (Fin.last t)) s).toReal) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun γ₀ _ ↦ ?_
      rw [Cslib.Probability.PMF.sum_map_mul]
      have hstep_sum :
          ∑ s : Fin n,
            (harmonicStep S Z (Finset.univ \ Finset.univ.image γ₀) (req (Fin.last t)) s).toReal *
              (∑ q : Fin (t + 1),
                (pseudoDist S Z (req q) (Fin.snoc (α := fun _ ↦ Fin n) γ₀ s q)).toReal) =
          (∑ q : Fin t, (pseudoDist S Z (req₀ q) (γ₀ q)).toReal) +
            ∑ s : Fin n,
              (harmonicStep S Z (Finset.univ \ Finset.univ.image γ₀) (req (Fin.last t)) s).toReal *
                (pseudoDist S Z (req (Fin.last t)) s).toReal := by
        have hsum1 : ∑ s : Fin n,
            (harmonicStep S Z (Finset.univ \ Finset.univ.image γ₀)
              (req (Fin.last t)) s).toReal = 1 := by
          have hts := PMF.tsum_coe
            (harmonicStep S Z (Finset.univ \ Finset.univ.image γ₀) (req (Fin.last t)))
          rw [tsum_fintype] at hts
          rw [← ENNReal.toReal_sum (fun s _ ↦ PMF.apply_ne_top _ s), hts, ENNReal.toReal_one]
        have hsplit : ∀ s : Fin n,
            ∑ q : Fin (t + 1),
                (pseudoDist S Z (req q) (Fin.snoc (α := fun _ ↦ Fin n) γ₀ s q)).toReal =
              (∑ q : Fin t, (pseudoDist S Z (req₀ q) (γ₀ q)).toReal) +
                (pseudoDist S Z (req (Fin.last t)) s).toReal := by
          intro s
          rw [Fin.sum_univ_castSucc]
          simp [req₀, Fin.snoc_castSucc, Fin.snoc_last]
        simp_rw [hsplit, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hsum1, one_mul]
      rw [hstep_sum, mul_add]
    have hpot_expand :
        ∑ γ₀ : Fin t → Fin n, ((harmonicRun S Z req₀) γ₀).toReal *
          (∑ γ : Fin (t + 1) → Fin n,
            (((harmonicStep S Z (Finset.univ \ Finset.univ.image γ₀) (req (Fin.last t))).map
              (fun s ↦ Fin.snoc (α := fun _ ↦ Fin n) γ₀ s)) γ).toReal *
              totalPot S Z (Finset.univ \ Finset.univ.image γ) O₁) =
        ∑ γ₀ : Fin t → Fin n, ((harmonicRun S Z req₀) γ₀).toReal *
          (∑ s : Fin n,
            (harmonicStep S Z (Finset.univ \ Finset.univ.image γ₀) (req (Fin.last t)) s).toReal *
              totalPot S Z ((Finset.univ \ Finset.univ.image γ₀).erase s)
                (O₀.erase (φ (Fin.last t)))) := by
      refine Finset.sum_congr rfl fun γ₀ _ ↦ ?_
      rw [Cslib.Probability.PMF.sum_map_mul]
      congr 1
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hA_er : Finset.univ \ Finset.univ.image (Fin.snoc (α := fun _ ↦ Fin n) γ₀ s) =
          (Finset.univ \ Finset.univ.image γ₀).erase s := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, Finset.mem_image,
          true_and, not_exists]
        constructor
        · intro h
          exact ⟨fun heq ↦ h (Fin.last t) (by simp [heq]),
            fun q hq ↦ h q.castSucc (by simpa [Fin.snoc_castSucc] using hq)⟩
        · rintro ⟨hne, hprev⟩ q hq
          refine Fin.lastCases ?_ (fun j ↦ ?_) q hq
          · intro hlast; simp only [Fin.snoc_last] at hlast; exact hne hlast.symm
          · intro hcast; simp only [Fin.snoc_castSucc] at hcast; exact hprev j hcast
      rw [hA_er, hO₁_eq]
    rw [hcost_expand, hpot_expand]
    have hdrift_all :
        ∑ γ₀ : Fin t → Fin n, ((harmonicRun S Z req₀) γ₀).toReal *
          ((1 / 2 : ℝ) * (∑ s : Fin n,
            (harmonicStep S Z (Finset.univ \ Finset.univ.image γ₀) (req (Fin.last t)) s).toReal *
              (pseudoDist S Z (req (Fin.last t)) s).toReal) +
          (∑ s : Fin n,
            (harmonicStep S Z (Finset.univ \ Finset.univ.image γ₀) (req (Fin.last t)) s).toReal *
              totalPot S Z ((Finset.univ \ Finset.univ.image γ₀).erase s)
                (O₀.erase (φ (Fin.last t)))) -
          totalPot S Z (Finset.univ \ Finset.univ.image γ₀) O₀) ≤
        (1 + 3 * Real.log n) * (pseudoDist S Z (req (Fin.last t)) (φ (Fin.last t))).toReal := by
      have hsum1 : ∑ γ₀ : Fin t → Fin n, ((harmonicRun S Z req₀) γ₀).toReal = 1 := by
        have hts := PMF.tsum_coe (harmonicRun S Z req₀)
        rw [tsum_fintype] at hts
        rw [← ENNReal.toReal_sum (fun x _ ↦ PMF.apply_ne_top _ x), hts, ENNReal.toReal_one]
      have hstep_le : ∀ γ₀ : Fin t → Fin n,
          ((harmonicRun S Z req₀) γ₀).toReal *
            ((1 / 2 : ℝ) * (∑ s : Fin n,
              (harmonicStep S Z (Finset.univ \ Finset.univ.image γ₀)
                (req (Fin.last t)) s).toReal *
                (pseudoDist S Z (req (Fin.last t)) s).toReal) +
            (∑ s : Fin n,
              (harmonicStep S Z (Finset.univ \ Finset.univ.image γ₀)
                (req (Fin.last t)) s).toReal *
                totalPot S Z ((Finset.univ \ Finset.univ.image γ₀).erase s)
                  (O₀.erase (φ (Fin.last t)))) -
            totalPot S Z (Finset.univ \ Finset.univ.image γ₀) O₀) ≤
          ((harmonicRun S Z req₀) γ₀).toReal *
            ((1 + 3 * Real.log n) *
              (pseudoDist S Z (req (Fin.last t)) (φ (Fin.last t))).toReal) := by
        intro γ₀
        by_cases hγ₀ : γ₀ ∈ (harmonicRun S Z req₀).support
        · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          rcases mem_support_harmonicRun_inv S Z req₀ φ₀ (fun q ↦ hφ q.castSucc) hγ₀ with
            ⟨hinj₀, hcomp₀⟩
          have hbal : ∀ c : Fin n,
              ((Finset.univ \ Finset.univ.image γ₀) ∩ compSet S Z c).card =
                (O₀ ∩ compSet S Z c).card := by
            intro c
            let K := compSet S Z c
            have hA_eq : (Finset.univ \ Finset.univ.image γ₀) ∩ K = K \ Finset.univ.image γ₀ := by
              ext x
              simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and]; tauto
            have hO_eq : O₀ ∩ K = K \ Finset.univ.image φ₀ := by
              ext x
              simp only [O₀, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and]; tauto
            rw [hA_eq, hO_eq]
            have hsd1 := Finset.card_sdiff_add_card_inter K (Finset.univ.image γ₀)
            have hsd2 := Finset.card_sdiff_add_card_inter K (Finset.univ.image φ₀)
            let T := Finset.univ.filter (fun q : Fin t ↦ req₀ q ∈ K)
            have h1 : K ∩ Finset.univ.image γ₀ = T.image γ₀ := by
              ext x
              simp only [T, K, Finset.mem_inter, Finset.mem_image, Finset.mem_filter,
                Finset.mem_univ, true_and, mem_compSet_iff]
              constructor
              · rintro ⟨hx, q, rfl⟩
                exact ⟨q, ((compRoot_eq_iff S Z (req₀ q) (γ₀ q)).mpr (hcomp₀ q)).trans hx, rfl⟩
              · rintro ⟨q, hq, rfl⟩
                exact ⟨((compRoot_eq_iff S Z (req₀ q) (γ₀ q)).mpr (hcomp₀ q)).symm.trans hq, q, rfl⟩
            have h2 : K ∩ Finset.univ.image φ₀ = T.image φ₀ := by
              ext x
              simp only [T, K, Finset.mem_inter, Finset.mem_image, Finset.mem_filter,
                Finset.mem_univ, true_and, mem_compSet_iff]
              constructor
              · rintro ⟨hx, q, rfl⟩
                exact ⟨q, ((compRoot_eq_iff S Z (req₀ q) (φ₀ q)).mpr (hφ q.castSucc)).trans hx, rfl⟩
              · rintro ⟨q, hq, rfl⟩
                exact ⟨((compRoot_eq_iff S Z (req₀ q) (φ₀ q)).mpr (hφ q.castSucc)).symm.trans hq,
                  q, rfl⟩
            have hcard_eq : (K ∩ Finset.univ.image γ₀).card = (K ∩ Finset.univ.image φ₀).card := by
              rw [h1, h2, Finset.card_image_of_injective T hinj₀,
                Finset.card_image_of_injective T φ₀.injective]
            omega
          exact harmonicStep_potential_drift hZ hoStar_mem (hφ (Fin.last t)) hbal
        · have h0 : (harmonicRun S Z req₀) γ₀ = 0 :=
            not_not.mp ((PMF.mem_support_iff _ _).not.mp hγ₀)
          simp [h0]
      calc ∑ γ₀ : Fin t → Fin n, _
          ≤ ∑ γ₀ : Fin t → Fin n, ((harmonicRun S Z req₀) γ₀).toReal *
              ((1 + 3 * Real.log n) *
                (pseudoDist S Z (req (Fin.last t)) (φ (Fin.last t))).toReal) :=
            Finset.sum_le_sum fun γ₀ _ ↦ hstep_le γ₀
        _ = (1 + 3 * Real.log n) * (pseudoDist S Z (req (Fin.last t)) (φ (Fin.last t))).toReal := by
            rw [← Finset.sum_mul, hsum1, one_mul]
    have hrearr :
        ∑ γ₀ : Fin t → Fin n, ((harmonicRun S Z req₀) γ₀).toReal *
          ((1 / 2 : ℝ) * (∑ s : Fin n,
            (harmonicStep S Z (Finset.univ \ Finset.univ.image γ₀) (req (Fin.last t)) s).toReal *
              (pseudoDist S Z (req (Fin.last t)) s).toReal) +
          (∑ s : Fin n,
            (harmonicStep S Z (Finset.univ \ Finset.univ.image γ₀) (req (Fin.last t)) s).toReal *
              totalPot S Z ((Finset.univ \ Finset.univ.image γ₀).erase s)
                (O₀.erase (φ (Fin.last t)))) -
          totalPot S Z (Finset.univ \ Finset.univ.image γ₀) O₀) =
        (1 / 2 : ℝ) * (∑ γ₀ : Fin t → Fin n, ((harmonicRun S Z req₀) γ₀).toReal *
          (∑ s : Fin n,
            (harmonicStep S Z (Finset.univ \ Finset.univ.image γ₀) (req (Fin.last t)) s).toReal *
              (pseudoDist S Z (req (Fin.last t)) s).toReal)) +
        (∑ γ₀ : Fin t → Fin n, ((harmonicRun S Z req₀) γ₀).toReal *
          (∑ s : Fin n,
            (harmonicStep S Z (Finset.univ \ Finset.univ.image γ₀) (req (Fin.last t)) s).toReal *
              totalPot S Z ((Finset.univ \ Finset.univ.image γ₀).erase s)
                (O₀.erase (φ (Fin.last t))))) -
        ∑ γ₀ : Fin t → Fin n, ((harmonicRun S Z req₀) γ₀).toReal *
          totalPot S Z (Finset.univ \ Finset.univ.image γ₀) O₀ := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun γ₀ _ ↦ by ring
    rw [hrearr] at hdrift_all
    rw [Fin.sum_univ_castSucc (fun q : Fin (t + 1) ↦ (pseudoDist S Z (req q) (φ q)).toReal)]
    have hih' :
        (1 / 2 : ℝ) * ∑ γ₀ : Fin t → Fin n, ((harmonicRun S Z req₀) γ₀).toReal *
            (∑ q : Fin t, (pseudoDist S Z (req₀ q) (γ₀ q)).toReal) +
          ∑ γ₀ : Fin t → Fin n, ((harmonicRun S Z req₀) γ₀).toReal *
            totalPot S Z (Finset.univ \ Finset.univ.image γ₀) O₀ ≤
          (1 + 3 * Real.log n) *
            ∑ q : Fin t, (pseudoDist S Z (req q.castSucc) (φ q.castSucc)).toReal := hih
    linarith

/-- Unconditional proof of **Lemma `lemma:EV_ideal`** (`main.tex:587-589`, Gupta–Lewi 2012):
for any server configuration `S`, threshold `Z > 0`, and request prefix `req : Fin t → Fin n`
(`t ≤ n`) satisfying `OPT(req) < Z`, the expected real-distance cost of running Harmonic on the
pseudo-distance metric is at most `harmonicBaseConst n * Z = 4 * (1 + 3 * log n) * Z`. -/
public theorem harmonic_expected_cost_le {S : ServerConfig n} {Z : ℝ} (hZ : 0 < Z)
    {t : ℕ} (req : Fin t → Fin n) (ht : t ≤ n)
    (hopt : optPrefixCost S.loc (S.loc ∘ req) ht < Z) :
    ∑ γ : Fin t → Fin n, ((harmonicRun S Z req) γ).toReal *
        (∑ q : Fin t, S.dist (req q) (γ q)) ≤
      harmonicBaseConst n * Z := by
  classical
  rcases exists_optPrefixCost_eq S.loc (S.loc ∘ req) ht with ⟨φ, hφ_eq⟩
  have hφ_comp : ∀ q : Fin t, SameComp S Z (req q) (φ q) := by
    intro q
    have hle : S.dist (req q) (φ q) ≤ injMatchCost S.loc (S.loc ∘ req) φ := by
      rw [ServerConfig.dist_eq_abs_sub, injMatchCost_eq_sum]
      exact Finset.single_le_sum (fun j _ ↦ abs_nonneg (S.loc (req j) - S.loc (φ j)))
        (Finset.mem_univ q)
    exact (sameComp_iff S Z _ _).mpr
      (pseudoDist_ne_top_of_dist_lt S (lt_of_le_of_lt (hφ_eq ▸ hle) hopt))
  have hreal_le_pd :
      ∑ γ : Fin t → Fin n, ((harmonicRun S Z req) γ).toReal *
          (∑ q : Fin t, S.dist (req q) (γ q)) ≤
      ∑ γ : Fin t → Fin n, ((harmonicRun S Z req) γ).toReal *
          (∑ q : Fin t, (pseudoDist S Z (req q) (γ q)).toReal) := by
    refine Finset.sum_le_sum fun γ _ ↦ ?_
    by_cases hγ : γ ∈ (harmonicRun S Z req).support
    · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      rcases mem_support_harmonicRun_inv S Z req φ hφ_comp hγ with ⟨_, hcompγ⟩
      exact Finset.sum_le_sum fun q _ ↦
        dist_le_pseudoDist_toReal S Z ((sameComp_iff S Z _ _).mp (hcompγ q))
    · have h0 : (harmonicRun S Z req) γ = 0 := not_not.mp ((PMF.mem_support_iff _ _).not.mp hγ)
      simp [h0]
  have hopt_pd : ∑ q : Fin t, (pseudoDist S Z (req q) (φ q)).toReal ≤ 2 * Z := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have ht0 : t = 0 := Nat.le_zero.mp ht
      subst ht0; simp; linarith
    · have hn_r : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      calc ∑ q : Fin t, (pseudoDist S Z (req q) (φ q)).toReal
          ≤ ∑ q : Fin t, (S.dist (req q) (φ q) + Z / (n : ℝ)) := by
            refine Finset.sum_le_sum fun q _ ↦ ?_
            have h1 := pseudoDist_toReal_le S (le_of_lt hZ) ((sameComp_iff S Z _ _).mp (hφ_comp q))
            have hspan : max (req q).1 (φ q).1 - min (req q).1 (φ q).1 ≤ n := by
              have : max (req q).1 (φ q).1 < n := max_lt (req q).2 (φ q).2
              omega
            have h2 : ((max (req q).1 (φ q).1 - min (req q).1 (φ q).1 : ℕ) : ℝ) *
                (Z / (n : ℝ) ^ 2) ≤ (n : ℝ) * (Z / (n : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hspan) (by positivity)
            have h3 : (n : ℝ) * (Z / (n : ℝ) ^ 2) = Z / (n : ℝ) := by
              field_simp [ne_of_gt hn_r]
            linarith
        _ = injMatchCost S.loc (S.loc ∘ req) φ + (t : ℝ) * (Z / (n : ℝ)) := by
            rw [Finset.sum_add_distrib, injMatchCost_eq_sum]
            simp [ServerConfig.dist_eq_abs_sub]
        _ ≤ Z + (n : ℝ) * (Z / (n : ℝ)) := by
            have ht_r : (t : ℝ) ≤ (n : ℝ) := by exact_mod_cast ht
            have hmul : (t : ℝ) * (Z / (n : ℝ)) ≤ (n : ℝ) * (Z / (n : ℝ)) :=
              mul_le_mul_of_nonneg_right ht_r (by positivity)
            linarith
        _ = 2 * Z := by field_simp [ne_of_gt hn_r]; ring
  have hbound := harmonicRun_expected_pseudoCost_le hZ req φ hφ_comp
  have hC_nn : 0 ≤ 1 + 3 * Real.log n := by
    have := harmonicBaseConst_nonneg n
    unfold harmonicBaseConst at this
    linarith
  calc ∑ γ : Fin t → Fin n, ((harmonicRun S Z req) γ).toReal *
          (∑ q : Fin t, S.dist (req q) (γ q))
      ≤ ∑ γ : Fin t → Fin n, ((harmonicRun S Z req) γ).toReal *
          (∑ q : Fin t, (pseudoDist S Z (req q) (γ q)).toReal) := hreal_le_pd
    _ ≤ 2 * (1 + 3 * Real.log n) * ∑ q : Fin t, (pseudoDist S Z (req q) (φ q)).toReal := hbound
    _ ≤ 2 * (1 + 3 * Real.log n) * (2 * Z) := by nlinarith
    _ = harmonicBaseConst n * Z := by unfold harmonicBaseConst; ring

end EVIdeal

end Papers.arxiv_2310_12394
