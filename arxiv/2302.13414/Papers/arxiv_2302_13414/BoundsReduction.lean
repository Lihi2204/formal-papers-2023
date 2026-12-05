module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kristóf Bérczi, Lydia Mirabel Mendoza-Cadena, and Kitti Varga, "Newton-type algorithms for
inverse optimization II: weighted span objective", arXiv:2302.13414 (2023-02-26),
https://arxiv.org/abs/2302.13414. Original paper copyright (c) 2023 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Data.Finset.Sort
public import Papers.arxiv_2302_13414.Feasibility

import Mathlib.Tactic.Linarith

/-!
# Parameter Interval Guessing and `(SPEC-LU)` Reduction (Sections 3.1–3.2)

Reduction of a general bound-constrained minimum-cost inverse optimization instance
`(S, ℱ, F*, c, ℓ, u, span_w)` to at most `(|S \ F*| + 1) · (|F*| + 1) ≤ (n + 1)^2` structured
interval subproblems via partitioning `(-∞, min_{s} w(s)u(s)]` and `[max_{s} w(s)ℓ(s), +∞)`
and shifting fixed clamped coordinates `S₀` out of `c`, from Sections 3.1–3.2 of Kristóf Bérczi,
Lydia Mirabel Mendoza-Cadena, and Kitti Varga, *Newton-type algorithms for inverse optimization II:
weighted span objective* (`arXiv:2302.13414`, 2023-02-26).

## Main declarations

- `Papers.arxiv_2302_13414.IsSpecInterval`: four-inequality `(SPEC-LU)` interval consistency
  predicate (`lin ≤ uin`, `lout ≤ uout`, `lout ≤ lin`, `uout ≤ uin`).
- `Papers.arxiv_2302_13414.uMin`, `Papers.arxiv_2302_13414.lMax`: global weighted upper bound
  `min_{s ∈ S} w(s)u(s)` and lower bound `max_{s ∈ S} w(s)ℓ(s)`.
- `Papers.arxiv_2302_13414.outerIntervals`, `Papers.arxiv_2302_13414.innerIntervals`,
  `Papers.arxiv_2302_13414.subproblemPairs`: finite interval partitions for `Δ` and `δ + Δ`
  covering all valid `(Δ, δ + Δ)` pairs in `≤ (|S \ F*| + 1) * (|F*| + 1) ≤ (n + 1)^2` pairs.
- `Papers.arxiv_2302_13414.subS₀`, `Papers.arxiv_2302_13414.subBounds`,
  `Papers.arxiv_2302_13414.subFix`, `Papers.arxiv_2302_13414.subCost`,
  `Papers.arxiv_2302_13414.liftDev`: fixed-coordinate set `S₀`, tightened `(SPEC-LU)` bounds,
  cost-shifted objective `c'`, and unshifted deviation recovery.
- `Papers.arxiv_2302_13414.liftDev_eq_canonDev`,
  `Papers.arxiv_2302_13414.isFeasibleDeviation_liftDev_iff`,
  `Papers.arxiv_2302_13414.weightedSpan_liftDev_le`,
  `Papers.arxiv_2302_13414.exists_subproblemPair_of_optimal`: exact faithfulness and span
  preservation across the interval reduction.

## Source correspondence

- `main_part_2.tex`, Section 3.1 (`sec:guess`, lines 331–365) and
  Section 3.2 (`sec:bounds`, lines 367–405).

## Formalization Notes

- In Section 3.1 (`main_part_2.tex`, lines 335–364), the literal coordinate bound overwrites and
  omitted outer half-line intervals are repaired here by leaving `ℓ, u` unmutated, including
  the outer intervals `(-∞, min_{S \ F*} wℓ]` / `[max_{F*} wu, +∞)`, fixing `\ell` to `u` in
  `I_{δ+Δ}`, and shifting `c` by `subFix` on `S₀`. See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2302_13414

/-! ### Interval consistency predicate -/

section SpecInterval

variable {S : Type*}

/-- Core interval ordering condition for `(SPEC-LU)` parameters:
`lin ≤ uin`, `lout ≤ uout`, `lout ≤ lin`, and `uout ≤ uin`. -/
def IsSpecInterval (b : SpecLUBounds S) : Prop :=
  botLeTop b.lin b.uin ∧
    botLeTop b.lout b.uout ∧
    b.lout ≤ b.lin ∧
    b.uout ≤ b.uin

lemma isSpecInterval_def (b : SpecLUBounds S) :
    IsSpecInterval b =
      (botLeTop b.lin b.uin ∧
        botLeTop b.lout b.uout ∧
        b.lout ≤ b.lin ∧
        b.uout ≤ b.uin) := rfl

@[simp, grind =] lemma isSpecInterval_iff {b : SpecLUBounds S} :
    IsSpecInterval b ↔
      botLeTop b.lin b.uin ∧
        botLeTop b.lout b.uout ∧
        b.lout ≤ b.lin ∧
        b.uout ≤ b.uin := Iff.rfl

/-- Every `IsSpecLU` instance satisfies `IsSpecInterval`. -/
theorem IsSpecLU.isSpecInterval [DecidableEq S] {b : SpecLUBounds S} {FStar : Finset S}
    (hb : IsSpecLU b FStar) : IsSpecInterval b :=
  ⟨hb.1, hb.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2⟩

/-- Coordinatewise bound consistency `b.lower ≤ b.upper` from `IsSpecInterval`. -/
theorem botLeTop_specInterval [DecidableEq S] {b : SpecLUBounds S} (hb : IsSpecInterval b)
    (FStar : Finset S) {w : S → ℝ} (hw : ∀ s, 0 < w s) (s : S) :
    botLeTop (b.lower FStar w s) (b.upper FStar w s) := by
  have hbLU : IsSpecLU ⟨∅, b.lin, b.lout, b.uin, b.uout⟩ FStar := by
    simp [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2]
  by_cases hs₀ : s ∈ b.S₀
  · rw [SpecLUBounds.lower_of_mem_S₀ _ _ _ hs₀, SpecLUBounds.upper_of_mem_S₀ _ _ _ hs₀,
      botLeTop_coe_coe]
  · have hlow : b.lower FStar w s =
        (⟨∅, b.lin, b.lout, b.uin, b.uout⟩ : SpecLUBounds S).lower FStar w s := by
      by_cases hsF : s ∈ FStar
      · rw [SpecLUBounds.lower_of_mem_FStar _ _ _ hs₀ hsF,
          SpecLUBounds.lower_of_mem_FStar _ _ _ (by simp) hsF]
      · rw [SpecLUBounds.lower_of_notMem _ _ _ hs₀ hsF,
          SpecLUBounds.lower_of_notMem _ _ _ (by simp) hsF]
    have hupp : b.upper FStar w s =
        (⟨∅, b.lin, b.lout, b.uin, b.uout⟩ : SpecLUBounds S).upper FStar w s := by
      by_cases hsF : s ∈ FStar
      · rw [SpecLUBounds.upper_of_mem_FStar _ _ _ hs₀ hsF,
          SpecLUBounds.upper_of_mem_FStar _ _ _ (by simp) hsF]
      · rw [SpecLUBounds.upper_of_notMem _ _ _ hs₀ hsF,
          SpecLUBounds.upper_of_notMem _ _ _ (by simp) hsF]
    rw [hlow, hupp]
    exact botLeTop_specLU hbLU hw s

end SpecInterval

/-! ### Sorted interval partitions -/

section IntervalPartition

/-- Tail intervals `[a₀, a₁], ..., [a_{k}, U]` generated by a sorted list of reals. -/
def outerTail (a₀ : ℝ) : List ℝ → WithTop ℝ → List (WithBot ℝ × WithTop ℝ)
  | [], U => [((a₀ : WithBot ℝ), U)]
  | a₁ :: rest, U => ((a₀ : WithBot ℝ), (a₁ : WithTop ℝ)) :: outerTail a₁ rest U

/-- Partition of `(-∞, U]` by a sorted list of real breakpoints into `as.length + 1` intervals. -/
def outerIntervals : List ℝ → WithTop ℝ → List (WithBot ℝ × WithTop ℝ)
  | [], U => [(⊥, U)]
  | a₀ :: rest, U => (⊥, (a₀ : WithTop ℝ)) :: outerTail a₀ rest U

/-- Tail intervals `[b₀, b₁], ..., [b_k, +∞)` generated by a sorted list of reals. -/
def innerTail (b₀ : ℝ) : List ℝ → List (WithBot ℝ × WithTop ℝ)
  | [] => [((b₀ : WithBot ℝ), ⊤)]
  | b₁ :: rest => ((b₀ : WithBot ℝ), (b₁ : WithTop ℝ)) :: innerTail b₁ rest

/-- Partition of `[L, +∞)` by a sorted list of real breakpoints into `bs.length + 1` intervals. -/
def innerIntervals (L : WithBot ℝ) : List ℝ → List (WithBot ℝ × WithTop ℝ)
  | [] => [(L, ⊤)]
  | b₀ :: rest => (L, (b₀ : WithTop ℝ)) :: innerTail b₀ rest

@[simp] lemma outerTail_length (a₀ : ℝ) (as : List ℝ) (U : WithTop ℝ) :
    (outerTail a₀ as U).length = as.length + 1 := by
  induction as generalizing a₀ with
  | nil => rfl
  | cons a₁ rest ih => simp [outerTail, ih]

@[simp] lemma outerIntervals_length (as : List ℝ) (U : WithTop ℝ) :
    (outerIntervals as U).length = as.length + 1 := by
  cases as with
  | nil => rfl
  | cons a₀ rest => simp [outerIntervals]

@[simp] lemma innerTail_length (b₀ : ℝ) (bs : List ℝ) :
    (innerTail b₀ bs).length = bs.length + 1 := by
  induction bs generalizing b₀ with
  | nil => rfl
  | cons b₁ rest ih => simp [innerTail, ih]

@[simp] lemma innerIntervals_length (L : WithBot ℝ) (bs : List ℝ) :
    (innerIntervals L bs).length = bs.length + 1 := by
  cases bs with
  | nil => rfl
  | cons b₀ rest => simp [innerIntervals]

private lemma outerTail_mem_props (a₀ : ℝ) (rest : List ℝ) (U : WithTop ℝ)
    (hp : (a₀ :: rest).Pairwise (· ≤ ·)) (hb : ∀ a ∈ a₀ :: rest, (a : WithTop ℝ) ≤ U)
    {lo : WithBot ℝ} {hi : WithTop ℝ} (hmem : (lo, hi) ∈ outerTail a₀ rest U) :
    botLeTop lo hi ∧ ((a₀ : WithBot ℝ) ≤ lo) ∧ hi ≤ U ∧
      (∀ a ∈ a₀ :: rest, (a : WithBot ℝ) ≤ lo ∨ hi ≤ (a : WithTop ℝ)) := by
  induction rest generalizing a₀ lo hi with
  | nil =>
    simp only [outerTail, List.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩
    refine ⟨?_, le_rfl, le_rfl, fun a ha ↦ ?_⟩
    · have ha₀ : (a₀ : WithTop ℝ) ≤ hi := hb a₀ (by simp)
      cases hi with
      | top => simp
      | coe u =>
        rw [botLeTop_coe_coe]
        exact WithTop.coe_le_coe.mp ha₀
    · simp only [List.mem_singleton] at ha
      subst ha
      exact Or.inl le_rfl
  | cons a₁ rest' ih =>
    have ha₀₁ : a₀ ≤ a₁ := (List.pairwise_cons.mp hp).1 a₁ (by simp)
    have hp' : (a₁ :: rest').Pairwise (· ≤ ·) := (List.pairwise_cons.mp hp).2
    have hb' : ∀ a ∈ a₁ :: rest', (a : WithTop ℝ) ≤ U := fun a ha ↦ hb a (by simp [ha])
    simp only [outerTail, List.mem_cons, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | hmem'
    · refine ⟨botLeTop_coe_coe _ _ |>.mpr ha₀₁, le_rfl, hb a₁ (by simp), fun a ha ↦ ?_⟩
      simp only [List.mem_cons] at ha
      rcases ha with rfl | ha'
      · exact Or.inl le_rfl
      · right
        rcases ha' with rfl | ha''
        · exact le_rfl
        · exact WithTop.coe_le_coe.mpr ((List.pairwise_cons.mp hp').1 a ha'')
    · obtain ⟨h1, h2, h3, h4⟩ := ih a₁ hp' hb' hmem'
      refine ⟨h1, (WithBot.coe_le_coe.mpr ha₀₁).trans h2, h3, fun a ha ↦ ?_⟩
      simp only [List.mem_cons] at ha
      rcases ha with rfl | ha'
      · exact Or.inl ((WithBot.coe_le_coe.mpr ha₀₁).trans h2)
      · exact h4 a (List.mem_cons.mpr ha')

/-- Soundness and breakpoint-splitting properties for `outerIntervals`. -/
theorem outerIntervals_mem_props (as : List ℝ) (U : WithTop ℝ)
    (hp : as.Pairwise (· ≤ ·)) (hb : ∀ a ∈ as, (a : WithTop ℝ) ≤ U)
    {lo : WithBot ℝ} {hi : WithTop ℝ} (hmem : (lo, hi) ∈ outerIntervals as U) :
    botLeTop lo hi ∧ hi ≤ U ∧
      ∀ a ∈ as, (a : WithBot ℝ) ≤ lo ∨ hi ≤ (a : WithTop ℝ) := by
  cases as with
  | nil =>
    simp only [outerIntervals, List.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩
    exact ⟨botLeTop_bot hi, le_rfl, fun _ ha ↦ by simp at ha⟩
  | cons a₀ rest =>
    simp only [outerIntervals, List.mem_cons, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | hmem'
    · refine ⟨botLeTop_bot _, hb a₀ (by simp), fun a ha ↦ Or.inr ?_⟩
      simp only [List.mem_cons] at ha
      rcases ha with rfl | ha'
      · exact le_rfl
      · exact WithTop.coe_le_coe.mpr ((List.pairwise_cons.mp hp).1 a ha')
    · obtain ⟨h1, _, h3, h4⟩ := outerTail_mem_props a₀ rest U hp hb hmem'
      exact ⟨h1, h3, h4⟩

private lemma exists_outerTail_mem (a₀ : ℝ) (rest : List ℝ) (U : WithTop ℝ) {x : ℝ}
    (hx₀ : a₀ ≤ x) (hxU : leTop x U) :
    ∃ p ∈ outerTail a₀ rest U, inBound p.1 p.2 x := by
  induction rest generalizing a₀ with
  | nil =>
    exact ⟨((a₀ : WithBot ℝ), U), by simp [outerTail],
      ⟨(botLe_coe a₀ x).mpr hx₀, hxU⟩⟩
  | cons a₁ rest' ih =>
    by_cases hxa : x ≤ a₁
    · exact ⟨((a₀ : WithBot ℝ), (a₁ : WithTop ℝ)), by simp [outerTail],
        ⟨(botLe_coe a₀ x).mpr hx₀, (leTop_coe x a₁).mpr hxa⟩⟩
    · obtain ⟨p, hp, hpb⟩ := ih a₁ (le_of_not_ge hxa)
      exact ⟨p, by simp [outerTail, hp], hpb⟩

/-- Every `x` with `x ≤ U` belongs to some interval of `outerIntervals as U`. -/
theorem exists_outerIntervals_mem (as : List ℝ) (U : WithTop ℝ) {x : ℝ} (hxU : leTop x U) :
    ∃ p ∈ outerIntervals as U, inBound p.1 p.2 x := by
  cases as with
  | nil => exact ⟨(⊥, U), by simp [outerIntervals], ⟨botLe_bot x, hxU⟩⟩
  | cons a₀ rest =>
    by_cases hxa : x ≤ a₀
    · exact ⟨(⊥, (a₀ : WithTop ℝ)), by simp [outerIntervals],
        ⟨botLe_bot x, (leTop_coe x a₀).mpr hxa⟩⟩
    · obtain ⟨p, hp, hpb⟩ := exists_outerTail_mem a₀ rest U (le_of_not_ge hxa) hxU
      exact ⟨p, by simp [outerIntervals, hp], hpb⟩

private lemma innerTail_mem_props (b₀ : ℝ) (rest : List ℝ)
    (hp : (b₀ :: rest).Pairwise (· ≤ ·))
    {lo : WithBot ℝ} {hi : WithTop ℝ} (hmem : (lo, hi) ∈ innerTail b₀ rest) :
    botLeTop lo hi ∧ ((b₀ : WithBot ℝ) ≤ lo) ∧
      (∀ b ∈ b₀ :: rest, (b : WithBot ℝ) ≤ lo ∨ hi ≤ (b : WithTop ℝ)) := by
  induction rest generalizing b₀ lo hi with
  | nil =>
    simp only [innerTail, List.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩
    refine ⟨botLeTop_top _, le_rfl, fun b hb ↦ ?_⟩
    simp only [List.mem_singleton] at hb
    subst hb
    exact Or.inl le_rfl
  | cons b₁ rest' ih =>
    have hb₀₁ : b₀ ≤ b₁ := (List.pairwise_cons.mp hp).1 b₁ (by simp)
    have hp' : (b₁ :: rest').Pairwise (· ≤ ·) := (List.pairwise_cons.mp hp).2
    simp only [innerTail, List.mem_cons, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | hmem'
    · refine ⟨botLeTop_coe_coe _ _ |>.mpr hb₀₁, le_rfl, fun b hb ↦ ?_⟩
      simp only [List.mem_cons] at hb
      rcases hb with rfl | hb'
      · exact Or.inl le_rfl
      · right
        rcases hb' with rfl | hb''
        · exact le_rfl
        · exact WithTop.coe_le_coe.mpr ((List.pairwise_cons.mp hp').1 b hb'')
    · obtain ⟨h1, h2, h3⟩ := ih b₁ hp' hmem'
      refine ⟨h1, (WithBot.coe_le_coe.mpr hb₀₁).trans h2, fun b hb ↦ ?_⟩
      simp only [List.mem_cons] at hb
      rcases hb with rfl | hb'
      · exact Or.inl ((WithBot.coe_le_coe.mpr hb₀₁).trans h2)
      · exact h3 b (List.mem_cons.mpr hb')

/-- Soundness and breakpoint-splitting properties for `innerIntervals`. -/
theorem innerIntervals_mem_props (L : WithBot ℝ) (bs : List ℝ)
    (hp : bs.Pairwise (· ≤ ·)) (hb : ∀ b ∈ bs, L ≤ (b : WithBot ℝ))
    {lo : WithBot ℝ} {hi : WithTop ℝ} (hmem : (lo, hi) ∈ innerIntervals L bs) :
    botLeTop lo hi ∧ L ≤ lo ∧
      ∀ b ∈ bs, (b : WithBot ℝ) ≤ lo ∨ hi ≤ (b : WithTop ℝ) := by
  cases bs with
  | nil =>
    simp only [innerIntervals, List.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩
    exact ⟨botLeTop_top lo, le_rfl, fun _ hbm ↦ by simp at hbm⟩
  | cons b₀ rest =>
    simp only [innerIntervals, List.mem_cons, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | hmem'
    · refine ⟨?_, le_rfl, fun b hbm ↦ Or.inr ?_⟩
      · have hb₀ := hb b₀ (by simp)
        cases lo with
        | bot => simp
        | coe l =>
          rw [botLeTop_coe_coe]
          exact WithBot.coe_le_coe.mp hb₀
      · simp only [List.mem_cons] at hbm
        rcases hbm with rfl | hbm'
        · exact le_rfl
        · exact WithTop.coe_le_coe.mpr ((List.pairwise_cons.mp hp).1 b hbm')
    · obtain ⟨h1, h2, h3⟩ := innerTail_mem_props b₀ rest hp hmem'
      exact ⟨h1, (hb b₀ (by simp)).trans h2, h3⟩

private lemma exists_innerTail_mem (b₀ : ℝ) (rest : List ℝ) {x : ℝ} (hbx : b₀ ≤ x) :
    ∃ p ∈ innerTail b₀ rest, inBound p.1 p.2 x := by
  induction rest generalizing b₀ with
  | nil =>
    exact ⟨((b₀ : WithBot ℝ), ⊤), by simp [innerTail], ⟨(botLe_coe b₀ x).mpr hbx, leTop_top x⟩⟩
  | cons b₁ rest' ih =>
    by_cases hxb : x ≤ b₁
    · exact ⟨((b₀ : WithBot ℝ), (b₁ : WithTop ℝ)), by simp [innerTail],
        ⟨(botLe_coe b₀ x).mpr hbx, (leTop_coe x b₁).mpr hxb⟩⟩
    · obtain ⟨p, hp, hpb⟩ := ih b₁ (le_of_not_ge hxb)
      exact ⟨p, by simp [innerTail, hp], hpb⟩

/-- Every `x` with `L ≤ x` belongs to some interval of `innerIntervals L bs`. -/
theorem exists_innerIntervals_mem (L : WithBot ℝ) (bs : List ℝ) {x : ℝ} (hLx : botLe L x) :
    ∃ p ∈ innerIntervals L bs, inBound p.1 p.2 x := by
  cases bs with
  | nil => exact ⟨(L, ⊤), by simp [innerIntervals], ⟨hLx, leTop_top x⟩⟩
  | cons b₀ rest =>
    by_cases hxb : x ≤ b₀
    · exact ⟨(L, (b₀ : WithTop ℝ)), by simp [innerIntervals],
        ⟨hLx, (leTop_coe x b₀).mpr hxb⟩⟩
    · obtain ⟨p, hp, hpb⟩ := exists_innerTail_mem b₀ rest (le_of_not_ge hxb)
      exact ⟨p, by simp [innerIntervals, hp], hpb⟩

end IntervalPartition

/-! ### Global bounds, subproblem generation, and lifting equivalence -/

section SubproblemReduction

variable {S : Type*}

/-- Global weighted upper threshold `min_{s ∈ S} w(s) u(s)`. -/
noncomputable def uMin [Fintype S] [Nonempty S] (w : S → ℝ) (u : S → WithTop ℝ) : WithTop ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun s ↦ scaleTop (w s) (u s))

/-- Global weighted lower threshold `max_{s ∈ S} w(s) ℓ(s)`. -/
noncomputable def lMax [Fintype S] [Nonempty S] (w : S → ℝ) (ℓ : S → WithBot ℝ) : WithBot ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun s ↦ scaleBot (w s) (ℓ s))

lemma uMin_def [Fintype S] [Nonempty S] (w : S → ℝ) (u : S → WithTop ℝ) :
    uMin w u = Finset.univ.inf' Finset.univ_nonempty (fun s ↦ scaleTop (w s) (u s)) := rfl

lemma lMax_def [Fintype S] [Nonempty S] (w : S → ℝ) (ℓ : S → WithBot ℝ) :
    lMax w ℓ = Finset.univ.sup' Finset.univ_nonempty (fun s ↦ scaleBot (w s) (ℓ s)) := rfl

/-- `uMin w u ≤ scaleTop (w s) (u s)` for every `s : S`. -/
theorem uMin_le [Fintype S] [Nonempty S] (w : S → ℝ) (u : S → WithTop ℝ) (s : S) :
    uMin w u ≤ scaleTop (w s) (u s) :=
  Finset.inf'_le (fun s ↦ scaleTop (w s) (u s)) (Finset.mem_univ s)

/-- `scaleBot (w s) (ℓ s) ≤ lMax w ℓ` for every `s : S`. -/
theorem le_lMax [Fintype S] [Nonempty S] (w : S → ℝ) (ℓ : S → WithBot ℝ) (s : S) :
    scaleBot (w s) (ℓ s) ≤ lMax w ℓ :=
  Finset.le_sup' (fun s ↦ scaleBot (w s) (ℓ s)) (Finset.mem_univ s)

/-- Finite breakpoint `Finset ℝ` for `Δ` on `S \ F*` within `(-∞, uMin]`. -/
noncomputable def outBreakFinset [Fintype S] [Nonempty S] [DecidableEq S]
    (FStar : Finset S) (w : S → ℝ) (ℓ : S → WithBot ℝ) (u : S → WithTop ℝ) : Finset ℝ := by
  classical
  exact (Finset.univ \ FStar).biUnion fun s ↦
    match scaleBot (w s) (ℓ s) with
    | ⊥ => ∅
    | (a : ℝ) => if (a : WithTop ℝ) ≤ uMin w u then {a} else ∅

/-- Finite breakpoint `Finset ℝ` for `δ + Δ` on `F*` within `[lMax, +∞)`. -/
noncomputable def inBreakFinset [Fintype S] [Nonempty S]
    (FStar : Finset S) (w : S → ℝ) (ℓ : S → WithBot ℝ) (u : S → WithTop ℝ) : Finset ℝ := by
  classical
  exact FStar.biUnion fun s ↦
    match scaleTop (w s) (u s) with
    | ⊤ => ∅
    | (b : ℝ) => if lMax w ℓ ≤ (b : WithBot ℝ) then {b} else ∅

/-- Valid paired intervals `((loOut, hiOut), (loIn, hiIn))` covering all optimal `(Δ, δ + Δ)`. -/
noncomputable def subproblemPairs [Fintype S] [Nonempty S] [DecidableEq S]
    (FStar : Finset S) (w : S → ℝ) (ℓ : S → WithBot ℝ) (u : S → WithTop ℝ) :
    List ((WithBot ℝ × WithTop ℝ) × (WithBot ℝ × WithTop ℝ)) := by
  classical
  let outList := outerIntervals (outBreakFinset FStar w ℓ u).sort (uMin w u)
  let inList := innerIntervals (lMax w ℓ) (inBreakFinset FStar w ℓ u).sort
  exact (outList.flatMap fun pOut ↦ inList.map fun pIn ↦ (pOut, pIn)).filter
    fun ((loOut, hiOut), (loIn, hiIn)) ↦
      decide (botLeTop (max loIn loOut) hiIn ∧ botLeTop loOut (min hiOut hiIn))

private lemma length_flatMap_map_le {α β γ : Type*} (xs : List α) (ys : List β)
    (f : α → β → γ) :
    (xs.flatMap fun x ↦ ys.map fun y ↦ f x y).length = xs.length * ys.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp [List.flatMap_cons, List.length_append, ih, Nat.succ_mul]
    ring

/-- Length bound `(card (S \ F*) + 1) * (card F* + 1)` and `≤ (card S + 1)^2` for
`subproblemPairs`. -/
theorem subproblemPairs_length_le [Fintype S] [Nonempty S] [DecidableEq S]
    (FStar : Finset S) (w : S → ℝ) (ℓ : S → WithBot ℝ) (u : S → WithTop ℝ) :
    (subproblemPairs FStar w ℓ u).length ≤
        ((Finset.univ \ FStar).card + 1) * (FStar.card + 1) ∧
      (subproblemPairs FStar w ℓ u).length ≤ (Fintype.card S + 1) ^ 2 := by
  classical
  have hout_card : (outBreakFinset FStar w ℓ u).card ≤ (Finset.univ \ FStar).card := by
    refine Finset.card_biUnion_le.trans ?_
    calc
      ∑ s ∈ Finset.univ \ FStar, (match scaleBot (w s) (ℓ s) with
          | ⊥ => (∅ : Finset ℝ)
          | (a : ℝ) => if (a : WithTop ℝ) ≤ uMin w u then {a} else ∅).card
        ≤ ∑ _ ∈ Finset.univ \ FStar, 1 := by
          refine Finset.sum_le_sum fun s _ ↦ ?_
          cases hsc : scaleBot (w s) (ℓ s) with
          | bot => simp
          | coe a => by_cases h : (a : WithTop ℝ) ≤ uMin w u <;> simp [h]
      _ = (Finset.univ \ FStar).card := by simp
  have hin_card : (inBreakFinset FStar w ℓ u).card ≤ FStar.card := by
    refine Finset.card_biUnion_le.trans ?_
    calc
      ∑ s ∈ FStar, (match scaleTop (w s) (u s) with
          | ⊤ => (∅ : Finset ℝ)
          | (b : ℝ) => if lMax w ℓ ≤ (b : WithBot ℝ) then {b} else ∅).card
        ≤ ∑ _ ∈ FStar, 1 := by
          refine Finset.sum_le_sum fun s _ ↦ ?_
          cases hsc : scaleTop (w s) (u s) with
          | top => simp
          | coe b => by_cases h : lMax w ℓ ≤ (b : WithBot ℝ) <;> simp [h]
      _ = FStar.card := by simp
  have hlen_filter : (subproblemPairs FStar w ℓ u).length ≤
      (((outBreakFinset FStar w ℓ u).sort (· ≤ ·)).length + 1) *
        (((inBreakFinset FStar w ℓ u).sort (· ≤ ·)).length + 1) := by
    dsimp only [subproblemPairs]
    refine (List.length_filter_le _ _).trans_eq ?_
    rw [length_flatMap_map_le, outerIntervals_length, innerIntervals_length]
  rw [Finset.length_sort, Finset.length_sort] at hlen_filter
  have h1 : (subproblemPairs FStar w ℓ u).length ≤
      ((Finset.univ \ FStar).card + 1) * (FStar.card + 1) :=
    hlen_filter.trans (Nat.mul_le_mul (Nat.add_le_add_right hout_card 1)
      (Nat.add_le_add_right hin_card 1))
  have hle1 : (Finset.univ \ FStar).card + 1 ≤ Fintype.card S + 1 :=
    Nat.add_le_add_right ((Finset.card_le_univ _).trans_eq Finset.card_univ) 1
  have hle2 : FStar.card + 1 ≤ Fintype.card S + 1 :=
    Nat.add_le_add_right ((Finset.card_le_univ FStar).trans_eq Finset.card_univ) 1
  have h2 : (subproblemPairs FStar w ℓ u).length ≤ (Fintype.card S + 1) ^ 2 := by
    calc
      (subproblemPairs FStar w ℓ u).length ≤
          ((Finset.univ \ FStar).card + 1) * (FStar.card + 1) := h1
      _ ≤ (Fintype.card S + 1) * (Fintype.card S + 1) := Nat.mul_le_mul hle1 hle2
      _ = (Fintype.card S + 1) ^ 2 := (sq _).symm
  exact ⟨h1, h2⟩

/-- Fixed clamped coordinates `S₀` for an interval pair `((loOut, hiOut), (loIn, hiIn))`. -/
noncomputable def subS₀ [Fintype S] [DecidableEq S] (FStar : Finset S) (w : S → ℝ)
    (ℓ : S → WithBot ℝ) (u : S → WithTop ℝ) (loIn : WithBot ℝ) (hiOut : WithTop ℝ) :
    Finset S := by
  classical
  exact Finset.univ.filter fun s ↦
    if s ∈ FStar then
      match scaleTop (w s) (u s) with
      | ⊤ => False
      | (b : ℝ) => (b : WithBot ℝ) ≤ loIn
    else
      match scaleBot (w s) (ℓ s) with
      | ⊥ => False
      | (a : ℝ) => hiOut ≤ (a : WithTop ℝ)

/-- Tightened `(SPEC-LU)` bounds associated with an interval pair. -/
noncomputable def subBounds [Fintype S] [DecidableEq S] (FStar : Finset S) (w : S → ℝ)
    (ℓ : S → WithBot ℝ) (u : S → WithTop ℝ)
    (loOut : WithBot ℝ) (hiOut : WithTop ℝ) (loIn : WithBot ℝ) (hiIn : WithTop ℝ) :
    SpecLUBounds S :=
  ⟨subS₀ FStar w ℓ u loIn hiOut, max loIn loOut, loOut, hiIn, min hiOut hiIn⟩

/-- Fixed clamped coordinate value `pFix(s)` (`u(s)` on `F*`, `ℓ(s)` on `S \ F*`). -/
noncomputable def subFix [DecidableEq S] (FStar : Finset S) (ℓ : S → WithBot ℝ)
    (u : S → WithTop ℝ) (s : S) : ℝ :=
  if s ∈ FStar then
    match u s with
    | ⊤ => 0
    | (b : ℝ) => b
  else
    match ℓ s with
    | ⊥ => 0
    | (a : ℝ) => a

/-- Shifted cost function `c'(s) = c(s) - [s ∈ S₀] pFix(s)`. -/
noncomputable def subCost [Fintype S] [DecidableEq S] (FStar : Finset S) (c w : S → ℝ)
    (ℓ : S → WithBot ℝ) (u : S → WithTop ℝ) (loIn : WithBot ℝ) (hiOut : WithTop ℝ)
    (s : S) : ℝ :=
  c s - if s ∈ subS₀ FStar w ℓ u loIn hiOut then subFix FStar ℓ u s else 0

/-- Unshifted deviation vector reconstructed from `(d, D)` on a subproblem. -/
noncomputable def liftDev [Fintype S] [DecidableEq S] (FStar : Finset S) (w : S → ℝ)
    (ℓ : S → WithBot ℝ) (u : S → WithTop ℝ) (loOut : WithBot ℝ) (hiOut : WithTop ℝ)
    (loIn : WithBot ℝ) (hiIn : WithTop ℝ) (d D : ℝ) (s : S) : ℝ :=
  let bSub := subBounds FStar w ℓ u loOut hiOut loIn hiIn
  if s ∈ bSub.S₀ then subFix FStar ℓ u s
  else canonDev FStar w (bSub.lower FStar w) (bSub.upper FStar w) d D s

lemma subS₀_mem_iff [Fintype S] [DecidableEq S] (FStar : Finset S) (w : S → ℝ)
    (ℓ : S → WithBot ℝ) (u : S → WithTop ℝ) (loIn : WithBot ℝ) (hiOut : WithTop ℝ)
    (s : S) :
    s ∈ subS₀ FStar w ℓ u loIn hiOut ↔
      (if s ∈ FStar then
        match scaleTop (w s) (u s) with
        | ⊤ => False
        | (b : ℝ) => (b : WithBot ℝ) ≤ loIn
      else
        match scaleBot (w s) (ℓ s) with
        | ⊥ => False
        | (a : ℝ) => hiOut ≤ (a : WithTop ℝ)) := by
  classical
  simp [subS₀]

lemma subBounds_S₀ [Fintype S] [DecidableEq S] (FStar : Finset S) (w : S → ℝ)
    (ℓ : S → WithBot ℝ) (u : S → WithTop ℝ) (loOut : WithBot ℝ) (hiOut : WithTop ℝ)
    (loIn : WithBot ℝ) (hiIn : WithTop ℝ) :
    (subBounds FStar w ℓ u loOut hiOut loIn hiIn).S₀ = subS₀ FStar w ℓ u loIn hiOut := rfl

lemma subBounds_lin [Fintype S] [DecidableEq S] (FStar : Finset S) (w : S → ℝ)
    (ℓ : S → WithBot ℝ) (u : S → WithTop ℝ) (loOut : WithBot ℝ) (hiOut : WithTop ℝ)
    (loIn : WithBot ℝ) (hiIn : WithTop ℝ) :
    (subBounds FStar w ℓ u loOut hiOut loIn hiIn).lin = max loIn loOut := rfl

lemma subBounds_lout [Fintype S] [DecidableEq S] (FStar : Finset S) (w : S → ℝ)
    (ℓ : S → WithBot ℝ) (u : S → WithTop ℝ) (loOut : WithBot ℝ) (hiOut : WithTop ℝ)
    (loIn : WithBot ℝ) (hiIn : WithTop ℝ) :
    (subBounds FStar w ℓ u loOut hiOut loIn hiIn).lout = loOut := rfl

lemma subBounds_uin [Fintype S] [DecidableEq S] (FStar : Finset S) (w : S → ℝ)
    (ℓ : S → WithBot ℝ) (u : S → WithTop ℝ) (loOut : WithBot ℝ) (hiOut : WithTop ℝ)
    (loIn : WithBot ℝ) (hiIn : WithTop ℝ) :
    (subBounds FStar w ℓ u loOut hiOut loIn hiIn).uin = hiIn := rfl

lemma subBounds_uout [Fintype S] [DecidableEq S] (FStar : Finset S) (w : S → ℝ)
    (ℓ : S → WithBot ℝ) (u : S → WithTop ℝ) (loOut : WithBot ℝ) (hiOut : WithTop ℝ)
    (loIn : WithBot ℝ) (hiIn : WithTop ℝ) :
    (subBounds FStar w ℓ u loOut hiOut loIn hiIn).uout = min hiOut hiIn := rfl

/-- Every pair in `subproblemPairs` induces a valid `IsSpecInterval` and controls all
elements' clamping regimes. -/
theorem subproblemPairs_spec [Fintype S] [Nonempty S] [DecidableEq S]
    (FStar : Finset S) (w : S → ℝ) (ℓ : S → WithBot ℝ) (u : S → WithTop ℝ)
    {loOut loIn : WithBot ℝ} {hiOut hiIn : WithTop ℝ}
    (hmem : ((loOut, hiOut), (loIn, hiIn)) ∈ subproblemPairs FStar w ℓ u) :
    IsSpecInterval (subBounds FStar w ℓ u loOut hiOut loIn hiIn) ∧
      hiOut ≤ uMin w u ∧
      lMax w ℓ ≤ loIn ∧
      (∀ s ∈ FStar, s ∉ subS₀ FStar w ℓ u loIn hiOut →
        (hiIn : WithTop ℝ) ≤ scaleTop (w s) (u s)) ∧
      (∀ s ∉ FStar, s ∉ subS₀ FStar w ℓ u loIn hiOut →
        scaleBot (w s) (ℓ s) ≤ loOut) := by
  classical
  dsimp only [subproblemPairs] at hmem
  simp only [List.mem_filter, List.mem_flatMap, List.mem_map, decide_eq_true_eq] at hmem
  rcases hmem with ⟨⟨pOut, hout, pIn, hin, hpair⟩, ⟨h1, h2⟩⟩
  obtain ⟨rfl⟩ : pOut = (loOut, hiOut) := congrArg Prod.fst hpair
  obtain ⟨rfl⟩ : pIn = (loIn, hiIn) := congrArg Prod.snd hpair
  have hout_p := outerIntervals_mem_props ((outBreakFinset FStar w ℓ u).sort (· ≤ ·))
    (uMin w u) (Finset.pairwise_sort _ _) (fun a ha ↦ by
      rw [Finset.mem_sort] at ha
      dsimp only [outBreakFinset] at ha
      rw [Finset.mem_biUnion] at ha
      obtain ⟨s, _, hs⟩ := ha
      cases hsc : scaleBot (w s) (ℓ s) with
      | bot => simp [hsc] at hs
      | coe a' =>
        simp only [hsc] at hs
        split_ifs at hs with hle
        · simp only [Finset.mem_singleton] at hs
          rwa [hs]
        · simp at hs) hout
  have hin_p := innerIntervals_mem_props (lMax w ℓ) ((inBreakFinset FStar w ℓ u).sort (· ≤ ·))
    (Finset.pairwise_sort _ _) (fun b hb ↦ by
      rw [Finset.mem_sort] at hb
      dsimp only [inBreakFinset] at hb
      rw [Finset.mem_biUnion] at hb
      obtain ⟨s, _, hs⟩ := hb
      cases hsc : scaleTop (w s) (u s) with
      | top => simp [hsc] at hs
      | coe b' =>
        simp only [hsc] at hs
        split_ifs at hs with hle
        · simp only [Finset.mem_singleton] at hs
          rwa [hs]
        · simp at hs) hin
  refine ⟨⟨h1, h2, le_max_right loIn loOut, min_le_right hiOut hiIn⟩,
    hout_p.2.1, hin_p.2.1, fun s hsF hs₀ ↦ ?_, fun s hsF hs₀ ↦ ?_⟩
  · rw [subS₀_mem_iff] at hs₀
    simp only [hsF, ↓reduceIte] at hs₀
    cases hsc : scaleTop (w s) (u s) with
    | top => simp
    | coe b =>
      rw [hsc] at hs₀
      by_cases hLb : lMax w ℓ ≤ (b : WithBot ℝ)
      · have hb_in : b ∈ (inBreakFinset FStar w ℓ u).sort (· ≤ ·) := by
          rw [Finset.mem_sort]
          dsimp only [inBreakFinset]
          rw [Finset.mem_biUnion]
          exact ⟨s, hsF, by simp [hsc, hLb]⟩
        rcases hin_p.2.2 b hb_in with hble | hle
        · exact absurd hble hs₀
        · exact hle
      · rw [not_le] at hLb
        exact absurd (lt_of_lt_of_le hLb hin_p.2.1).le hs₀
  · rw [subS₀_mem_iff] at hs₀
    simp only [hsF, ↓reduceIte] at hs₀
    cases hsc : scaleBot (w s) (ℓ s) with
    | bot => simp
    | coe a =>
      rw [hsc] at hs₀
      by_cases haU : (a : WithTop ℝ) ≤ uMin w u
      · have ha_in : a ∈ (outBreakFinset FStar w ℓ u).sort (· ≤ ·) := by
          rw [Finset.mem_sort]
          dsimp only [outBreakFinset]
          rw [Finset.mem_biUnion]
          exact ⟨s, Finset.mem_sdiff.mpr ⟨Finset.mem_univ s, hsF⟩, by simp [hsc, haU]⟩
        rcases hout_p.2.2 a ha_in with hle | hale
        · exact hle
        · exact absurd hale hs₀
      · rw [not_le] at haU
        have hlt : hiOut < (a : WithTop ℝ) := lt_of_le_of_lt hout_p.2.1 haU
        exact absurd hlt.le hs₀

/-- `liftDev` agrees pointwise with `canonDev FStar w ℓ u δ Δ` when `(δ, Δ)` lies in the
subproblem's `(SPEC-LU)` parameter box. -/
theorem liftDev_eq_canonDev [Fintype S] [Nonempty S] [DecidableEq S]
    {FStar : Finset S} {w : S → ℝ} (hw : ∀ s, 0 < w s)
    {ℓ : S → WithBot ℝ} {u : S → WithTop ℝ} (hlu : ∀ s, botLeTop (ℓ s) (u s))
    {loOut loIn : WithBot ℝ} {hiOut hiIn : WithTop ℝ}
    (hmem : ((loOut, hiOut), (loIn, hiIn)) ∈ subproblemPairs FStar w ℓ u)
    {δ Δ : ℝ} (hin : inBound (subBounds FStar w ℓ u loOut hiOut loIn hiIn).lin
      (subBounds FStar w ℓ u loOut hiOut loIn hiIn).uin (δ + Δ))
    (hout : inBound (subBounds FStar w ℓ u loOut hiOut loIn hiIn).lout
      (subBounds FStar w ℓ u loOut hiOut loIn hiIn).uout Δ) :
    liftDev FStar w ℓ u loOut hiOut loIn hiIn δ Δ = canonDev FStar w ℓ u δ Δ := by
  obtain ⟨_, hiU, Llo, hIn_free, hOut_free⟩ := subproblemPairs_spec FStar w ℓ u hmem
  let bSub := subBounds FStar w ℓ u loOut hiOut loIn hiIn
  have hin' : inBound (max loIn loOut) hiIn (δ + Δ) := hin
  have hout' : inBound loOut (min hiOut hiIn) Δ := hout
  have hloIn_x : botLe loIn (δ + Δ) := le_trans (le_max_left loIn loOut) hin'.1
  have hΔ_hiOut : leTop Δ hiOut := le_trans hout'.2 (min_le_left hiOut hiIn)
  have hLx : botLe (lMax w ℓ) (δ + Δ) := le_trans Llo hloIn_x
  have hΔU : leTop Δ (uMin w u) := le_trans hΔ_hiOut hiU
  funext s
  dsimp only [liftDev]
  by_cases hs₀ : s ∈ bSub.S₀
  · have hs₀' : s ∈ subS₀ FStar w ℓ u loIn hiOut := hs₀
    simp only [subBounds_S₀] at hs₀' ⊢
    simp only [hs₀', ↓reduceIte]
    rw [subS₀_mem_iff] at hs₀'
    by_cases hsF : s ∈ FStar
    · simp only [hsF, ↓reduceIte] at hs₀'
      cases hu : u s with
      | top => simp [hu, scaleTop_top] at hs₀'
      | coe ub =>
        have hsc : scaleTop (w s) (u s) = ((w s * ub : ℝ) : WithTop ℝ) := by
          rw [hu, scaleTop_coe]
        rw [hsc] at hs₀'
        have hub_le_x : ub ≤ (δ + Δ) / w s := by
          rw [le_div_iff₀ (hw s), mul_comm]
          exact WithBot.coe_le_coe.mp (hs₀'.trans hloIn_x)
        have hsubF : subFix FStar ℓ u s = ub := by simp [subFix, hsF, hu]
        rw [hsubF, canonDev_of_mem w ℓ u δ Δ hsF, hu]
        have hlu' : botLeTop (ℓ s) (ub : WithTop ℝ) := hu ▸ hlu s
        exact (clampBound_eq_coe_of_top_le hlu' hub_le_x).symm
    · simp only [hsF, ↓reduceIte] at hs₀'
      cases hl : ℓ s with
      | bot => simp [hl, scaleBot_bot] at hs₀'
      | coe la =>
        have hsc : scaleBot (w s) (ℓ s) = ((w s * la : ℝ) : WithBot ℝ) := by
          rw [hl, scaleBot_coe]
        rw [hsc] at hs₀'
        have hΔ_le_la : Δ / w s ≤ la := by
          rw [div_le_iff₀ (hw s), mul_comm]
          exact WithTop.coe_le_coe.mp (hΔ_hiOut.trans hs₀')
        have hsubF : subFix FStar ℓ u s = la := by simp [subFix, hsF, hl]
        rw [hsubF, canonDev_of_notMem w ℓ u δ Δ hsF, hl]
        have hlu' : botLeTop (la : WithBot ℝ) (u s) := hl ▸ hlu s
        exact (clampBound_eq_coe_of_le_bot hlu' hΔ_le_la).symm
  · have hs₀' : s ∉ subS₀ FStar w ℓ u loIn hiOut := hs₀
    simp only [subBounds_S₀] at hs₀' ⊢
    simp only [hs₀', ↓reduceIte]
    by_cases hsF : s ∈ FStar
    · rw [canonDev_specLU_of_mem_FStar hw hin (Finset.mem_sdiff.mpr ⟨hsF, hs₀'⟩),
        canonDev_of_mem w ℓ u δ Δ hsF]
      refine (clampBound_eq_self_of_inBound ⟨?_, ?_⟩).symm
      · rw [← botLe_scaleBot_iff (hw s)]
        exact (le_lMax w ℓ s).trans hLx
      · rw [← leTop_scaleTop_iff (hw s)]
        exact (hin'.2).trans (hIn_free s hsF hs₀')
    · have hsU : s ∉ FStar ∪ bSub.S₀ := by
        rw [Finset.mem_union]; rintro (h | h) <;> [exact hsF h; exact hs₀ h]
      rw [canonDev_specLU_of_notMem hw hout hsU, canonDev_of_notMem w ℓ u δ Δ hsF]
      refine (clampBound_eq_self_of_inBound ⟨?_, ?_⟩).symm
      · rw [← botLe_scaleBot_iff (hw s)]
        exact (hOut_free s hsF hs₀').trans hout'.1
      · rw [← leTop_scaleTop_iff (hw s)]
        exact hΔU.trans (uMin_le w u s)

/-- Exact feasibility equivalence between a shifted `(SPEC-LU)` subproblem's canonical vector
and the reconstructed unshifted deviation vector `liftDev`. -/
theorem isFeasibleDeviation_liftDev_iff [Fintype S] [Nonempty S] [DecidableEq S]
    {ℱ : Set (Finset S)} {FStar : Finset S} {c w : S → ℝ} (hw : ∀ s, 0 < w s)
    {ℓ : S → WithBot ℝ} {u : S → WithTop ℝ} (hlu : ∀ s, botLeTop (ℓ s) (u s))
    {loOut loIn : WithBot ℝ} {hiOut hiIn : WithTop ℝ}
    (hmem : ((loOut, hiOut), (loIn, hiIn)) ∈ subproblemPairs FStar w ℓ u)
    {δ Δ : ℝ} (hin : inBound (subBounds FStar w ℓ u loOut hiOut loIn hiIn).lin
      (subBounds FStar w ℓ u loOut hiOut loIn hiIn).uin (δ + Δ))
    (hout : inBound (subBounds FStar w ℓ u loOut hiOut loIn hiIn).lout
      (subBounds FStar w ℓ u loOut hiOut loIn hiIn).uout Δ) :
    let bSub := subBounds FStar w ℓ u loOut hiOut loIn hiIn
    let cSub := subCost FStar c w ℓ u loIn hiOut
    IsFeasibleDeviation ℱ FStar cSub (bSub.lower FStar w) (bSub.upper FStar w)
        (canonDev FStar w (bSub.lower FStar w) (bSub.upper FStar w) δ Δ) ↔
      IsFeasibleDeviation ℱ FStar c ℓ u (liftDev FStar w ℓ u loOut hiOut loIn hiIn δ Δ) := by
  intro bSub cSub
  have hcost_eq : (fun s ↦ cSub s -
      canonDev FStar w (bSub.lower FStar w) (bSub.upper FStar w) δ Δ s) =
      (fun s ↦ c s - liftDev FStar w ℓ u loOut hiOut loIn hiIn δ Δ s) := by
    funext s
    dsimp only [cSub, subCost, liftDev, bSub, subBounds_S₀]
    by_cases hs : s ∈ subS₀ FStar w ℓ u loIn hiOut
    · rw [canonDev_specLU_of_mem_S₀ _ FStar w δ Δ hs]
      simp [hs]
    · simp [hs]
  have hcanon := liftDev_eq_canonDev hw hlu hmem hin hout
  have hspec := (subproblemPairs_spec FStar w ℓ u hmem).1
  rw [isFeasibleDeviation_iff, isFeasibleDeviation_iff, hcost_eq]
  constructor
  · intro ⟨hopt, _⟩
    refine ⟨hopt, ?_⟩
    rw [hcanon]
    exact inBound_canonDev FStar w hlu δ Δ
  · intro ⟨hopt, _⟩
    exact ⟨hopt, inBound_canonDev FStar w (botLeTop_specInterval hspec FStar hw) δ Δ⟩

/-- The reconstructed unshifted deviation vector `liftDev` has `weightedSpan w ≤ δ`. -/
theorem weightedSpan_liftDev_le [Fintype S] [Nonempty S] [DecidableEq S]
    {FStar : Finset S} {w : S → ℝ} (hw : ∀ s, 0 < w s)
    {ℓ : S → WithBot ℝ} {u : S → WithTop ℝ}
    {loOut loIn : WithBot ℝ} {hiOut hiIn : WithTop ℝ}
    (hmem : ((loOut, hiOut), (loIn, hiIn)) ∈ subproblemPairs FStar w ℓ u)
    {δ Δ : ℝ} (hδ : 0 ≤ δ)
    (hin : inBound (subBounds FStar w ℓ u loOut hiOut loIn hiIn).lin
      (subBounds FStar w ℓ u loOut hiOut loIn hiIn).uin (δ + Δ))
    (hout : inBound (subBounds FStar w ℓ u loOut hiOut loIn hiIn).lout
      (subBounds FStar w ℓ u loOut hiOut loIn hiIn).uout Δ) :
    weightedSpan w (liftDev FStar w ℓ u loOut hiOut loIn hiIn δ Δ) ≤ δ := by
  obtain ⟨_, hiU, Llo, _, _⟩ := subproblemPairs_spec FStar w ℓ u hmem
  let bSub := subBounds FStar w ℓ u loOut hiOut loIn hiIn
  have hin' : inBound (max loIn loOut) hiIn (δ + Δ) := hin
  have hout' : inBound loOut (min hiOut hiIn) Δ := hout
  have hloIn_x : botLe loIn (δ + Δ) := le_trans (le_max_left loIn loOut) hin'.1
  have hΔ_hiOut : leTop Δ hiOut := le_trans hout'.2 (min_le_left hiOut hiIn)
  have hLx : botLe (lMax w ℓ) (δ + Δ) := le_trans Llo hloIn_x
  have hΔU : leTop Δ (uMin w u) := le_trans hΔ_hiOut hiU
  have hbounds : ∀ s, Δ ≤ w s * liftDev FStar w ℓ u loOut hiOut loIn hiIn δ Δ s ∧
      w s * liftDev FStar w ℓ u loOut hiOut loIn hiIn δ Δ s ≤ δ + Δ := by
    intro s
    dsimp only [liftDev]
    by_cases hs₀ : s ∈ bSub.S₀
    · have hs₀' : s ∈ subS₀ FStar w ℓ u loIn hiOut := hs₀
      simp only [subBounds_S₀] at hs₀' ⊢
      simp only [hs₀', ↓reduceIte]
      rw [subS₀_mem_iff] at hs₀'
      by_cases hsF : s ∈ FStar
      · simp only [hsF, ↓reduceIte] at hs₀'
        cases hu : u s with
        | top => simp [hu, scaleTop_top] at hs₀'
        | coe ub =>
          have hsubF : subFix FStar ℓ u s = ub := by simp [subFix, hsF, hu]
          rw [hsubF]
          have hsc : scaleTop (w s) (u s) = ((w s * ub : ℝ) : WithTop ℝ) := by
            rw [hu, scaleTop_coe]
          rw [hsc] at hs₀'
          have hlo : Δ ≤ w s * ub := by
            have h1 := hΔU.trans (uMin_le w u s)
            rw [hsc] at h1
            exact WithTop.coe_le_coe.mp h1
          have hhi : w s * ub ≤ δ + Δ := by
            have h1 := hs₀'.trans hloIn_x
            exact WithBot.coe_le_coe.mp h1
          exact ⟨hlo, hhi⟩
      · simp only [hsF, ↓reduceIte] at hs₀'
        cases hl : ℓ s with
        | bot => simp [hl, scaleBot_bot] at hs₀'
        | coe la =>
          have hsubF : subFix FStar ℓ u s = la := by simp [subFix, hsF, hl]
          rw [hsubF]
          have hsc : scaleBot (w s) (ℓ s) = ((w s * la : ℝ) : WithBot ℝ) := by
            rw [hl, scaleBot_coe]
          rw [hsc] at hs₀'
          have hlo : Δ ≤ w s * la := by
            have h1 := hΔ_hiOut.trans hs₀'
            exact WithTop.coe_le_coe.mp h1
          have hhi : w s * la ≤ δ + Δ := by
            have h1 := (le_lMax w ℓ s).trans hLx
            rw [hsc] at h1
            exact WithBot.coe_le_coe.mp h1
          exact ⟨hlo, hhi⟩
    · have hs₀' : s ∉ subS₀ FStar w ℓ u loIn hiOut := hs₀
      simp only [subBounds_S₀] at hs₀' ⊢
      simp only [hs₀', ↓reduceIte]
      by_cases hsF : s ∈ FStar
      · rw [canonDev_specLU_of_mem_FStar hw hin (Finset.mem_sdiff.mpr ⟨hsF, hs₀'⟩),
          mul_div_cancel₀ _ (hw s).ne']
        exact ⟨by linarith, le_rfl⟩
      · have hsU : s ∉ FStar ∪ bSub.S₀ := by
          rw [Finset.mem_union]; rintro (h | h) <;> [exact hsF h; exact hs₀ h]
        rw [canonDev_specLU_of_notMem hw hout hsU, mul_div_cancel₀ _ (hw s).ne']
        exact ⟨le_rfl, by linarith⟩
  have hspan := weightedSpan_le_of_bounds (fun s ↦ (hbounds s).1) (fun s ↦ (hbounds s).2)
  linarith

/-- Any nonnegative span parameter `δ` and shift `Δ` satisfying `leTop Δ (uMin w u)` and
`botLe (lMax w ℓ) (δ + Δ)` lie inside some interval pair in `subproblemPairs FStar w ℓ u`. -/
theorem exists_subproblemPair_of_optimal [Fintype S] [Nonempty S] [DecidableEq S]
    (FStar : Finset S) (w : S → ℝ) (ℓ : S → WithBot ℝ) (u : S → WithTop ℝ)
    {δ Δ : ℝ} (hδ : 0 ≤ δ) (hΔU : leTop Δ (uMin w u)) (hLx : botLe (lMax w ℓ) (δ + Δ)) :
    ∃ p ∈ subproblemPairs FStar w ℓ u,
      let bSub := subBounds FStar w ℓ u p.1.1 p.1.2 p.2.1 p.2.2
      inBound bSub.lin bSub.uin (δ + Δ) ∧ inBound bSub.lout bSub.uout Δ := by
  classical
  obtain ⟨pOut, hpOut, hΔp⟩ := exists_outerIntervals_mem
    ((outBreakFinset FStar w ℓ u).sort (· ≤ ·)) (uMin w u) hΔU
  obtain ⟨pIn, hpIn, hxp⟩ := exists_innerIntervals_mem
    (lMax w ℓ) ((inBreakFinset FStar w ℓ u).sort (· ≤ ·)) hLx
  have hlin_x : botLe (max pIn.1 pOut.1) (δ + Δ) :=
    max_le hxp.1 (hΔp.1.trans (WithBot.coe_le_coe.mpr (by linarith)))
  have hΔ_uout : leTop Δ (min pOut.2 pIn.2) :=
    le_min hΔp.2 ((WithTop.coe_le_coe.mpr (by linarith)).trans hxp.2)
  have h1 : botLeTop (max pIn.1 pOut.1) pIn.2 :=
    botLeTop_of_inBound ⟨hlin_x, hxp.2⟩
  have h2 : botLeTop pOut.1 (min pOut.2 pIn.2) :=
    botLeTop_of_inBound ⟨hΔp.1, hΔ_uout⟩
  have hmem : (pOut, pIn) ∈ subproblemPairs FStar w ℓ u := by
    dsimp only [subproblemPairs]
    simp only [List.mem_filter, List.mem_flatMap, List.mem_map, decide_eq_true_eq]
    exact ⟨⟨pOut, hpOut, pIn, hpIn, rfl⟩, h1, h2⟩
  exact ⟨(pOut, pIn), hmem, ⟨hlin_x, hxp.2⟩, ⟨hΔp.1, hΔ_uout⟩⟩

end SubproblemReduction

end Papers.arxiv_2302_13414
