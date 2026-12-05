module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Mucciconi, Makiko Sasada, Tomohiro
   Sasamoto, Hayate Suda, "Relationships between two linearizations of the box-ball system:
   Kerov–Kirillov–Reshetikhin bijection and slot configuration", arXiv:2301.00132,
   https://arxiv.org/abs/2301.00132. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Young.Interlacing
public import Papers.arxiv_2301_00132.CarrierInvariants

/-!
# Rigged Configurations, Vacancies, Singular Rows, and Admissibility

Defines rank-one rigged configurations `RiggedConfig`, vacancy numbers `vacancy` ($p_k$),
largest-entry singular rows `RiggedConfig.IsSingularRow` (alongside verbatim
`IsFirstEntrySingular`), extremal singular lengths, admissibility, and discrete concavity.
-/

@[expose] public section

namespace YoungDiagram

/-- Compatibility alias for `PaperLib.YoungDiagram.colPrefixSum`. -/
abbrev colPrefixSum := PaperLib.YoungDiagram.colPrefixSum

/-- Compatibility alias for `PaperLib.YoungDiagram.incrementCol`. -/
abbrev incrementCol := PaperLib.YoungDiagram.incrementCol

/-- Compatibility alias for `PaperLib.YoungDiagram.interlacedUpIndex`. -/
noncomputable abbrev interlacedUpIndex := PaperLib.YoungDiagram.interlacedUpIndex

/-- Compatibility alias for `PaperLib.YoungDiagram.interlacedDownIndex`. -/
noncomputable abbrev interlacedDownIndex := PaperLib.YoungDiagram.interlacedDownIndex

end YoungDiagram

namespace Papers.arxiv_2301_00132

/-! ### 1. Canonical `RiggedConfig` Structure -/

/-- A (rank-one) **rigged configuration** $(\mu, \mathbf{J})$, consisting of a Young diagram
`shape` and a family of weakly increasing integer rigging lists `riggings k` for `k ≥ 1` of length
`shape.rowMult k` bounded below by `-k` (normalized by `riggings 0 = []`). -/
structure RiggedConfig where
  /-- The underlying Young diagram $\mu$. -/
  shape : YoungDiagram
  /-- The rigging array $J_k = (J_{k,1}, \dots, J_{k, m_k})$ for each length $k \in \mathbb{N}$. -/
  riggings : ℕ → List ℤ
  /-- Normalization at length $0$: $J_0$ is empty. -/
  riggings_zero : riggings 0 = []
  /-- For every $k \ge 1$, the length of $J_k$ equals the row multiplicity $m_k(\mu)$. -/
  length_riggings : ∀ k, 1 ≤ k → (riggings k).length = shape.rowMult k
  /-- Every rigging list $J_k$ is weakly increasing: $J_{k,1} \le \cdots \le J_{k, m_k}$. -/
  pairwise_le : ∀ k, (riggings k).Pairwise (· ≤ ·)
  /-- Every rigging entry in $J_k$ ($k \ge 1$) satisfies $-k \le r$. -/
  lower_bound : ∀ k, 1 ≤ k → ∀ r ∈ riggings k, -(k : ℤ) ≤ r

/-- Extensionality for `RiggedConfig`: two rigged configurations are equal iff their shapes and
rigging families agree. -/
@[ext]
theorem RiggedConfig.ext {rc₁ rc₂ : RiggedConfig}
    (hshape : rc₁.shape = rc₂.shape)
    (hrig : ∀ k, rc₁.riggings k = rc₂.riggings k) : rc₁ = rc₂ := by
  cases rc₁; cases rc₂; congr 1; exact funext hrig

@[simp, grind =]
theorem RiggedConfig.riggings_zero_eq (rc : RiggedConfig) : rc.riggings 0 = [] :=
  rc.riggings_zero

/-- Unconditional length identity: `(rc.riggings k).length = rc.shape.rowMult k` for all `k : ℕ`. -/
@[simp, grind =]
theorem RiggedConfig.length_riggings_all (rc : RiggedConfig) (k : ℕ) :
    (rc.riggings k).length = rc.shape.rowMult k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [rc.riggings_zero, List.length_nil, YoungDiagram.rowMult_zero]
  · exact rc.length_riggings k hk

/-- Beyond the top row length `rc.shape.rowLen 0`, all rigging lists vanish. -/
@[simp, grind =]
theorem RiggedConfig.riggings_eq_nil_of_rowLen_zero_lt {rc : RiggedConfig} {k : ℕ}
    (hk : rc.shape.rowLen 0 < k) : rc.riggings k = [] := by
  rw [← List.length_eq_zero_iff, rc.length_riggings_all,
    YoungDiagram.rowMult_eq_zero_of_rowLen_zero_lt hk]

/-- Decidable equality on `RiggedConfig`, checked via `shape.cells` and `riggings` up to
`shape.rowLen 0`. -/
instance instDecidableEqRiggedConfig : DecidableEq RiggedConfig := fun rc₁ rc₂ ↦
  if hcells : rc₁.shape.cells = rc₂.shape.cells then
    have hshape : rc₁.shape = rc₂.shape := by ext c; rw [hcells]
    if hrig : ((List.range (rc₁.shape.rowLen 0 + 1)).all fun k ↦
        decide (rc₁.riggings k = rc₂.riggings k)) = true then
      isTrue <| RiggedConfig.ext hshape fun k ↦ by
        by_cases hkle : k ≤ rc₁.shape.rowLen 0
        · rw [List.all_eq_true] at hrig
          exact of_decide_eq_true (hrig k (List.mem_range.mpr (by omega)))
        · have hlt₁ : rc₁.shape.rowLen 0 < k := Nat.lt_of_not_ge hkle
          have hlt₂ : rc₂.shape.rowLen 0 < k := hshape ▸ hlt₁
          rw [rc₁.riggings_eq_nil_of_rowLen_zero_lt hlt₁,
            rc₂.riggings_eq_nil_of_rowLen_zero_lt hlt₂]
    else
      isFalse fun heq ↦ hrig <| by
        rw [List.all_eq_true]
        exact fun k _ ↦ decide_eq_true (heq ▸ rfl)
  else
    isFalse fun heq ↦ hcells (congrArg (fun r ↦ r.shape.cells) heq)

/-- The empty rigged configuration $(\varnothing, \varnothing)$. -/
def RiggedConfig.empty : RiggedConfig where
  shape := ⊥
  riggings := fun _ ↦ []
  riggings_zero := rfl
  length_riggings := fun k _ ↦ by simp
  pairwise_le := fun _ ↦ List.Pairwise.nil
  lower_bound := fun _ _ _ hr ↦ nomatch hr

theorem RiggedConfig.empty_def :
    RiggedConfig.empty = ⟨⊥, fun _ ↦ [], rfl,
      fun k _ ↦ by simp, fun _ ↦ List.Pairwise.nil, fun _ _ _ hr ↦ nomatch hr⟩ := rfl

@[simp, grind =] theorem RiggedConfig.empty_shape : RiggedConfig.empty.shape = ⊥ := rfl
@[simp, grind =] theorem RiggedConfig.empty_riggings (k : ℕ) : RiggedConfig.empty.riggings k = [] :=
  rfl

/-- `RiggedConfig` is inhabited by `RiggedConfig.empty`. -/
instance instInhabitedRiggedConfig : Inhabited RiggedConfig := ⟨.empty⟩

/-- Non-vacuity instance: `RiggedConfig` has at least two distinct elements (`empty` and the
single-box rigged configuration with rigging `[-1]`). -/
instance instNontrivialRiggedConfig : Nontrivial RiggedConfig := by
  let rc1 : RiggedConfig :=
    { shape := (⊥ : YoungDiagram).incrementCol 0
      riggings := fun k ↦ if k = 1 then [-1] else []
      riggings_zero := rfl
      length_riggings := fun k _ ↦ by
        have hadd : (0 : ℕ) = 0 ∨ (⊥ : YoungDiagram).colLen 0 < (⊥ : YoungDiagram).colLen (0 - 1) :=
          .inl rfl
        rw [PaperLib.YoungDiagram.rowMult_incrementCol hadd k]
        split_ifs <;> simp
      pairwise_le := fun _ ↦ by
        split_ifs
        · exact List.pairwise_singleton _ _
        · exact List.Pairwise.nil
      lower_bound := fun k _ r hr ↦ by
        split_ifs at hr with hk1
        · subst hk1; simp at hr; omega
        · nomatch hr }
  refine ⟨.empty, rc1, fun h ↦ ?_⟩
  have hrig := congrArg (fun r ↦ r.riggings 1) h
  simp [rc1] at hrig

/-! ### 2. Vacancy, Singular Rows, Admissibility, and Discrete Concavity -/

/-- The **$k$-th vacancy** $p_k(x) = x - 2 E_k(\mu)$ of a Young diagram `μ` at lattice site `x`,
where $E_k(\mu) = \sum_{l=0}^{k-1} \mu'_l = \sum_{i \ge 0} \min(\mu_i, k)$ is `μ.colPrefixSum k`. -/
def vacancy (μ : YoungDiagram) (k x : ℕ) : ℤ :=
  (x : ℤ) - 2 * (μ.colPrefixSum k : ℤ)

theorem vacancy_def (μ : YoungDiagram) (k x : ℕ) :
    vacancy μ k x = (x : ℤ) - 2 * (μ.colPrefixSum k : ℤ) := rfl

@[simp, grind =]
theorem vacancy_zero_seat (μ : YoungDiagram) (x : ℕ) : vacancy μ 0 x = (x : ℤ) := by
  simp [vacancy_def]

@[simp, grind =]
theorem vacancy_bot (k x : ℕ) : vacancy ⊥ k x = (x : ℤ) := by simp [vacancy_def]

/-- Stepping site `x ↦ x + 1` at fixed shape `μ` increases every vacancy by `1`. -/
@[simp, grind =]
theorem vacancy_succ_pos (μ : YoungDiagram) (k x : ℕ) :
    vacancy μ k (x + 1) = vacancy μ k x + 1 := by
  rw [vacancy_def, vacancy_def]; push_cast; ring

private theorem colPrefixSum_incrementCol {μ : YoungDiagram} {k : ℕ}
    (hk : k = 0 ∨ μ.colLen k < μ.colLen (k - 1)) (l : ℕ) :
    (μ.incrementCol k).colPrefixSum l = μ.colPrefixSum l + if k < l then 1 else 0 := by
  induction l with
  | zero => simp
  | succ l ih =>
    dsimp only [YoungDiagram.colPrefixSum, YoungDiagram.incrementCol] at ih ⊢
    rw [PaperLib.YoungDiagram.colPrefixSum_succ, PaperLib.YoungDiagram.colPrefixSum_succ, ih,
      PaperLib.YoungDiagram.colLen_incrementCol hk l]
    split_ifs <;> omega

/-- Vacancy update when incrementing column `k` and stepping `x ↦ x + 1`: for `l ≤ k`, the
vacancy increases by `1`; for `l > k`, the vacancy decreases by `1`. -/
theorem vacancy_incrementCol {μ : YoungDiagram} {k : ℕ}
    (hk : k = 0 ∨ μ.colLen k < μ.colLen (k - 1)) (l x : ℕ) :
    vacancy (μ.incrementCol k) l (x + 1) =
      if l ≤ k then vacancy μ l x + 1 else vacancy μ l x - 1 := by
  rw [vacancy_def, vacancy_def, colPrefixSum_incrementCol hk l]
  split_ifs with hlk hkl
  · omega
  · push_cast; ring
  · push_cast; ring
  · omega

/-- A row length `k ≥ 1` of a rigged configuration `rc` is a **singular row** at site `x` if the
largest rigging entry in `rc.riggings k` equals `vacancy rc.shape k x` (repaired largest-entry
condition $J_{k, m_k}(x) = p_k(x)$). -/
def RiggedConfig.IsSingularRow (rc : RiggedConfig) (k x : ℕ) : Prop :=
  1 ≤ k ∧ (rc.riggings k).getLast? = some (vacancy rc.shape k x)

theorem RiggedConfig.isSingularRow_def (rc : RiggedConfig) (k x : ℕ) :
    rc.IsSingularRow k x = (1 ≤ k ∧ (rc.riggings k).getLast? = some (vacancy rc.shape k x)) := rfl

@[simp, grind =]
theorem RiggedConfig.isSingularRow_iff {rc : RiggedConfig} {k x : ℕ} :
    rc.IsSingularRow k x ↔ 1 ≤ k ∧ (rc.riggings k).getLast? = some (vacancy rc.shape k x) :=
  Iff.rfl

/-- Decidability of `RiggedConfig.IsSingularRow`. -/
instance RiggedConfig.instDecidableIsSingularRow (rc : RiggedConfig) (k x : ℕ) :
    Decidable (rc.IsSingularRow k x) :=
  inferInstanceAs (Decidable (1 ≤ k ∧ (rc.riggings k).getLast? = some (vacancy rc.shape k x)))

/-- Row length $0$ is never singular. -/
theorem RiggedConfig.not_isSingularRow_zero (rc : RiggedConfig) (x : ℕ) :
    ¬ rc.IsSingularRow 0 x := by simp

/-- No row of length strictly exceeding `rc.shape.rowLen 0` can be singular. -/
theorem RiggedConfig.not_isSingularRow_of_rowLen_zero_lt {rc : RiggedConfig} {k x : ℕ}
    (hk : rc.shape.rowLen 0 < k) : ¬ rc.IsSingularRow k x := by
  rw [isSingularRow_iff, rc.riggings_eq_nil_of_rowLen_zero_lt hk]; simp

/-- If `k` is singular at `x`, then `1 ≤ rc.shape.rowMult k` and `k ≤ rc.shape.rowLen 0`. -/
theorem RiggedConfig.IsSingularRow.pos_rowMult {rc : RiggedConfig} {k x : ℕ}
    (h : rc.IsSingularRow k x) : 1 ≤ rc.shape.rowMult k := by
  rw [← rc.length_riggings_all k]
  refine List.length_pos_iff.mpr fun hnil ↦ ?_
  have hlast := h.2; rw [hnil] at hlast; simp at hlast

/-- Any singular row length at `x` is bounded above by `rc.shape.rowLen 0`. -/
theorem RiggedConfig.IsSingularRow.le_rowLen_zero {rc : RiggedConfig} {k x : ℕ}
    (h : rc.IsSingularRow k x) : k ≤ rc.shape.rowLen 0 := by
  by_contra hgt; exact rc.not_isSingularRow_of_rowLen_zero_lt (Nat.lt_of_not_ge hgt) h

/-- First-entry singular-row predicate $p_k(x) = J_{k,1}(x)$ (`List.head?`), testing whether the
smallest rather than the largest rigging entry of row length `k` equals `vacancy rc.shape k x`. -/
def RiggedConfig.IsFirstEntrySingular (rc : RiggedConfig) (k x : ℕ) : Prop :=
  1 ≤ k ∧ (rc.riggings k).head? = some (vacancy rc.shape k x)

theorem RiggedConfig.isFirstEntrySingular_def (rc : RiggedConfig) (k x : ℕ) :
    rc.IsFirstEntrySingular k x =
      (1 ≤ k ∧ (rc.riggings k).head? = some (vacancy rc.shape k x)) := rfl

@[simp, grind =] theorem RiggedConfig.isFirstEntrySingular_iff {rc : RiggedConfig} {k x : ℕ} :
    rc.IsFirstEntrySingular k x ↔
      1 ≤ k ∧ (rc.riggings k).head? = some (vacancy rc.shape k x) := Iff.rfl

/-- Decidability of `RiggedConfig.IsFirstEntrySingular`. -/
instance RiggedConfig.instDecidableIsFirstEntrySingular (rc : RiggedConfig) (k x : ℕ) :
    Decidable (rc.IsFirstEntrySingular k x) :=
  inferInstanceAs (Decidable (1 ≤ k ∧ (rc.riggings k).head? = some (vacancy rc.shape k x)))

/-- Maximal singular row length $\max \{1 \le k \le \mu_0 \mid k \text{ is singular at } x\}$, or
`0` when `rc` has no singular row at `x`. -/
def RiggedConfig.maxSingularLen (rc : RiggedConfig) (x : ℕ) : ℕ :=
  ((Finset.Icc 1 (rc.shape.rowLen 0)).filter fun k ↦ rc.IsSingularRow k x).sup id

theorem RiggedConfig.maxSingularLen_def (rc : RiggedConfig) (x : ℕ) :
    rc.maxSingularLen x =
      ((Finset.Icc 1 (rc.shape.rowLen 0)).filter fun k ↦ rc.IsSingularRow k x).sup id := rfl

@[simp, grind =] theorem RiggedConfig.maxSingularLen_empty (x : ℕ) :
    RiggedConfig.empty.maxSingularLen x = 0 := by simp [maxSingularLen_def]

/-- Every singular row length at `x` is bounded above by `rc.maxSingularLen x`. -/
theorem RiggedConfig.le_maxSingularLen_of_isSingularRow {rc : RiggedConfig} {k x : ℕ}
    (h : rc.IsSingularRow k x) : k ≤ rc.maxSingularLen x := by
  rw [maxSingularLen_def]
  have hmem : k ∈ (Finset.Icc 1 (rc.shape.rowLen 0)).filter fun l ↦ rc.IsSingularRow l x :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h.1, h.le_rowLen_zero⟩, h⟩
  exact Finset.le_sup (f := id) hmem

/-- No row strictly longer than `rc.maxSingularLen x` is singular at `x`. -/
theorem RiggedConfig.not_isSingularRow_of_maxSingularLen_lt {rc : RiggedConfig} {k x : ℕ}
    (hk : rc.maxSingularLen x < k) : ¬ rc.IsSingularRow k x :=
  fun h ↦ (not_le_of_gt hk) (rc.le_maxSingularLen_of_isSingularRow h)

/-- Whenever `1 ≤ rc.maxSingularLen x`, `rc.maxSingularLen x` itself is singular at `x`. -/
theorem RiggedConfig.isSingularRow_maxSingularLen {rc : RiggedConfig} {x : ℕ}
    (hpos : 1 ≤ rc.maxSingularLen x) : rc.IsSingularRow (rc.maxSingularLen x) x := by
  set S := (Finset.Icc 1 (rc.shape.rowLen 0)).filter fun k ↦ rc.IsSingularRow k x
  have hne : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hsup : S.sup id = 0 := by rw [hemp]; rfl
    rw [maxSingularLen_def] at hpos
    change 1 ≤ S.sup id at hpos
    omega
  have hmax : S.max' hne = rc.maxSingularLen x := by
    rw [maxSingularLen_def]
    change S.max' hne = S.sup id
    refine le_antisymm (Finset.le_sup (f := id) (Finset.max'_mem S hne)) ?_
    exact Finset.sup_le fun b hb ↦ Finset.le_max' S b hb
  have hmem := Finset.max'_mem S hne
  rw [hmax] at hmem
  exact (Finset.mem_filter.mp hmem).2

theorem RiggedConfig.maxSingularLen_eq_zero_iff {rc : RiggedConfig} {x : ℕ} :
    rc.maxSingularLen x = 0 ↔ ∀ k, ¬ rc.IsSingularRow k x := by
  constructor
  · intro h0 k hk
    have hle := rc.le_maxSingularLen_of_isSingularRow hk; have hk1 := hk.1; omega
  · intro hall
    have hemp : ((Finset.Icc 1 (rc.shape.rowLen 0)).filter fun k ↦ rc.IsSingularRow k x) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun k _ ↦ hall k
    rw [maxSingularLen_def, hemp, Finset.sup_empty]; rfl

/-- Minimal singular row length $\min \{1 \le k \le \mu_0 \mid k \text{ is singular at } x\}$, or
`none` when `rc` has no singular row at `x`. -/
def RiggedConfig.minSingularLen (rc : RiggedConfig) (x : ℕ) : Option ℕ :=
  let S := (Finset.Icc 1 (rc.shape.rowLen 0)).filter fun k ↦ rc.IsSingularRow k x
  if h : S.Nonempty then some (S.min' h) else none

theorem RiggedConfig.minSingularLen_def (rc : RiggedConfig) (x : ℕ) :
    rc.minSingularLen x =
      let S := (Finset.Icc 1 (rc.shape.rowLen 0)).filter fun k ↦ rc.IsSingularRow k x
      if h : S.Nonempty then some (S.min' h) else none := rfl

@[simp, grind =]
theorem RiggedConfig.minSingularLen_empty (x : ℕ) :
    RiggedConfig.empty.minSingularLen x = none := by simp [minSingularLen_def]

theorem RiggedConfig.minSingularLen_eq_none_iff {rc : RiggedConfig} {x : ℕ} :
    rc.minSingularLen x = none ↔ ∀ k, ¬ rc.IsSingularRow k x := by
  rw [minSingularLen_def]
  set S := (Finset.Icc 1 (rc.shape.rowLen 0)).filter fun k ↦ rc.IsSingularRow k x
  change (if h : S.Nonempty then some (S.min' h) else none) = none ↔ _
  split_ifs with hne
  · simp only [false_iff, not_forall, not_not]
    exact ⟨_, (Finset.mem_filter.mp (Finset.min'_mem S hne)).2⟩
  · simp only [true_iff]
    exact fun k hk ↦
      hne ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk.1, hk.le_rowLen_zero⟩, hk⟩⟩

theorem RiggedConfig.minSingularLen_eq_some_iff {rc : RiggedConfig} {x m : ℕ} :
    rc.minSingularLen x = some m ↔
      rc.IsSingularRow m x ∧ ∀ l, l < m → ¬ rc.IsSingularRow l x := by
  rw [minSingularLen_def]
  set S := (Finset.Icc 1 (rc.shape.rowLen 0)).filter fun k ↦ rc.IsSingularRow k x
  change (if h : S.Nonempty then some (S.min' h) else none) = some m ↔ _
  split_ifs with hne
  · simp only [Option.some.injEq]
    constructor
    · rintro rfl
      refine ⟨(Finset.mem_filter.mp (Finset.min'_mem S hne)).2, fun l hl hsl ↦ ?_⟩
      exact (not_le_of_gt hl) (Finset.min'_le S l
        (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hsl.1, hsl.le_rowLen_zero⟩, hsl⟩))
    · rintro ⟨hsm, hlt⟩
      refine le_antisymm (Finset.min'_le S m
        (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hsm.1, hsm.le_rowLen_zero⟩, hsm⟩)) ?_
      by_contra hgt
      exact hlt _ (Nat.lt_of_not_ge hgt) (Finset.mem_filter.mp (Finset.min'_mem S hne)).2
  · simp only [false_iff, not_and]
    exact fun hsm _ ↦
      hne ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hsm.1, hsm.le_rowLen_zero⟩, hsm⟩⟩

/-- **Vacancy-admissibility** of a rigged configuration `rc` at site `x`: every rigging entry in
`rc.riggings k` (`k ≥ 1`) is bounded above by `vacancy rc.shape k x`. -/
def RiggedConfig.IsAdmissibleAt (rc : RiggedConfig) (x : ℕ) : Prop :=
  ∀ k, 1 ≤ k → ∀ r ∈ rc.riggings k, r ≤ vacancy rc.shape k x

theorem RiggedConfig.isAdmissibleAt_def (rc : RiggedConfig) (x : ℕ) :
    rc.IsAdmissibleAt x = (∀ k, 1 ≤ k → ∀ r ∈ rc.riggings k, r ≤ vacancy rc.shape k x) := rfl

@[simp, grind =]
theorem RiggedConfig.isAdmissibleAt_iff {rc : RiggedConfig} {x : ℕ} :
    rc.IsAdmissibleAt x ↔ ∀ k, 1 ≤ k → ∀ r ∈ rc.riggings k, r ≤ vacancy rc.shape k x := Iff.rfl

/-- Decidability of `RiggedConfig.IsAdmissibleAt`, verified over `1 ≤ k ≤ rc.shape.rowLen 0`. -/
instance RiggedConfig.instDecidableIsAdmissibleAt (rc : RiggedConfig) (x : ℕ) :
    Decidable (rc.IsAdmissibleAt x) :=
  decidable_of_iff
    ((List.range (rc.shape.rowLen 0 + 1)).all fun k ↦
      if 1 ≤ k then (rc.riggings k).all fun r ↦ decide (r ≤ vacancy rc.shape k x) else true) <| by
    rw [isAdmissibleAt_iff]
    simp only [List.all_eq_true, List.mem_range]
    refine ⟨fun h k hk1 r hr ↦ ?_, fun h k _ ↦ ?_⟩
    · by_cases hkle : k ≤ rc.shape.rowLen 0
      · have hk := h k (by omega); rw [ite_eq_left hk1, List.all_eq_true] at hk
        exact of_decide_eq_true (hk r hr)
      · rw [rc.riggings_eq_nil_of_rowLen_zero_lt (Nat.lt_of_not_ge hkle)] at hr; nomatch hr
    · split_ifs with hk1
      · rw [List.all_eq_true]; exact fun r hr ↦ decide_eq_true (h k hk1 r hr)
      · rfl

/-- The empty rigged configuration is admissible at every site `x`. -/
theorem RiggedConfig.isAdmissibleAt_empty (x : ℕ) : RiggedConfig.empty.IsAdmissibleAt x :=
  fun _ _ _ hr ↦ nomatch hr

/-- Monotonicity of `IsAdmissibleAt` with respect to the lattice site `x ≤ y`. -/
theorem RiggedConfig.IsAdmissibleAt.mono {rc : RiggedConfig} {x y : ℕ}
    (h : rc.IsAdmissibleAt x) (hxy : x ≤ y) : rc.IsAdmissibleAt y := by
  intro k hk1 r hr; have hrle := h k hk1 r hr; rw [vacancy_def] at hrle ⊢; omega

/-- For a sorted (`Pairwise (· ≤ ·)`) nonempty list, every entry is bounded above by the last
entry. -/
private theorem le_getLast_of_pairwise_le {l : List ℤ} (hpw : l.Pairwise (· ≤ ·))
    (hne : l ≠ []) {r : ℤ} (hr : r ∈ l) : r ≤ l.getLast hne := by
  have hdrop : l.dropLast ++ [l.getLast hne] = l := List.dropLast_append_getLast hne
  rw [← hdrop, List.pairwise_append] at hpw
  rw [← hdrop, List.mem_append, List.mem_singleton] at hr
  exact hr.elim (fun h ↦ hpw.2.2 r h _ (List.mem_singleton_self _)) le_of_eq

/-- Under `rc.IsAdmissibleAt x`, if `k ≥ 1`, `rc.riggings k` is nonempty, and `k` is not singular
at `x`, then every entry in `rc.riggings k` is strictly less than `vacancy rc.shape k x`. -/
theorem lt_vacancy_of_not_isSingularRow {rc : RiggedConfig} {k x : ℕ}
    (hadm : rc.IsAdmissibleAt x) (hk1 : 1 ≤ k) (hnot : ¬ rc.IsSingularRow k x)
    {r : ℤ} (hr : r ∈ rc.riggings k) : r < vacancy rc.shape k x := by
  have hne : rc.riggings k ≠ [] := List.ne_nil_of_mem hr
  have hlast_le := hadm k hk1 _ (List.getLast_mem hne)
  have hlast_ne : (rc.riggings k).getLast hne ≠ vacancy rc.shape k x := fun heq ↦
    hnot ⟨hk1, by rw [List.getLast?_eq_getLast_of_ne_nil hne, heq]⟩
  have hr_le := le_getLast_of_pairwise_le (rc.pairwise_le k) hne hr
  omega

/-- If `μ.rowLen 0 ≥ 1`, then the top row length `M = μ.rowLen 0` has positive multiplicity
`1 ≤ μ.rowMult M`. -/
private theorem pos_rowMult_rowLen_zero {μ : YoungDiagram} (hpos : 1 ≤ μ.rowLen 0) :
    1 ≤ μ.rowMult (μ.rowLen 0) := by
  have hcolM : μ.colLen (μ.rowLen 0) = 0 := by
    rw [← μ.rowLen_transpose]; exact YoungDiagram.rowLen_eq_zero_of_colLen_le (by simp)
  have hcolM1 : 0 < μ.colLen (μ.rowLen 0 - 1) :=
    YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr (by omega))
  exact PaperLib.YoungDiagram.pos_rowMult_of_lt_colLen_pred hpos (by omega)

/-- **Admissibility at site `0` forces the empty rigged configuration**: `rc.IsAdmissibleAt 0`
holds if and only if `rc = RiggedConfig.empty`. -/
@[grind =]
theorem RiggedConfig.isAdmissibleAt_zero_iff {rc : RiggedConfig} :
    rc.IsAdmissibleAt 0 ↔ rc = RiggedConfig.empty := by
  refine ⟨fun hadm ↦ ?_, fun h ↦ h ▸ isAdmissibleAt_empty 0⟩
  by_cases hM : rc.shape.rowLen 0 = 0
  · have hbot : rc.shape = ⊥ := YoungDiagram.rowLen_injective <| funext fun i ↦ by
      have hle := rc.shape.rowLen_anti 0 i i.zero_le; rw [YoungDiagram.rowLen_bot]; omega
    refine RiggedConfig.ext hbot fun k ↦ ?_
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · exact rc.riggings_zero
    · exact rc.riggings_eq_nil_of_rowLen_zero_lt (by omega)
  · exfalso
    set M := rc.shape.rowLen 0
    have hM1 : 1 ≤ M := Nat.pos_of_ne_zero hM
    have hmult : 1 ≤ rc.shape.rowMult M := pos_rowMult_rowLen_zero hM1
    have hne : rc.riggings M ≠ [] := List.length_pos_iff.mp (by rw [rc.length_riggings_all]; omega)
    have hlo := rc.lower_bound M hM1 _ (List.head_mem hne)
    have hhi := hadm M hM1 _ (List.head_mem hne)
    rw [vacancy_def] at hhi
    dsimp only [YoungDiagram.colPrefixSum] at hhi
    rw [PaperLib.YoungDiagram.colPrefixSum_eq_card_of_rowLen_zero_le le_rfl] at hhi
    have hcol0 : 1 ≤ rc.shape.colLen 0 :=
      YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr (by omega))
    have hsum := PaperLib.YoungDiagram.colPrefixSum_eq_sum_min_rowLen rc.shape M
    rw [PaperLib.YoungDiagram.colPrefixSum_eq_card_of_rowLen_zero_le le_rfl] at hsum
    have hterm : min (rc.shape.rowLen 0) M ≤
        ∑ i ∈ Finset.range (rc.shape.colLen 0), min (rc.shape.rowLen i) M :=
      Finset.single_le_sum (f := fun i ↦ min (rc.shape.rowLen i) M)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr hcol0)
    change min M M ≤ _ at hterm; rw [min_self] at hterm; omega

/-- If `rc.maxSingularLen x ≥ 1`, then `k* = rc.maxSingularLen x` satisfies
`rc.shape.colLen k* < rc.shape.colLen (k* - 1)`, so column `k*` is addable in `rc.shape`. -/
theorem RiggedConfig.addable_maxSingularLen (rc : RiggedConfig) (x : ℕ) :
    rc.maxSingularLen x = 0 ∨
      rc.shape.colLen (rc.maxSingularLen x) < rc.shape.colLen (rc.maxSingularLen x - 1) := by
  rcases Nat.eq_zero_or_pos (rc.maxSingularLen x) with h0 | hpos
  · exact .inl h0
  · right
    have hmult := (rc.isSingularRow_maxSingularLen hpos).pos_rowMult
    have hdiff := rc.shape.colLen_sub_colLen_add_eq_sum_rowMult (rc.maxSingularLen x - 1) 1
    rw [Nat.sub_add_cancel hpos, Finset.Icc_self, Finset.sum_singleton,
      Nat.sub_add_cancel hpos] at hdiff
    omega

/-- **Discrete concavity lower-bound closure for KKR**: if `rc` is admissible at site `x` and
`k* = rc.maxSingularLen x`, then the newly created rigging entry
`vacancy (rc.shape.incrementCol k*) (k* + 1) (x + 1)` at length `k* + 1` satisfies the lower bound
`-(k* + 1 : ℤ) ≤ vacancy (rc.shape.incrementCol k*) (k* + 1) (x + 1)`. -/
theorem RiggedConfig.lower_bound_vacancy_incrementCol_maxSingularLen {rc : RiggedConfig} {x : ℕ}
    (hadm : rc.IsAdmissibleAt x) :
    -((rc.maxSingularLen x + 1 : ℕ) : ℤ) ≤
      vacancy (rc.shape.incrementCol (rc.maxSingularLen x)) (rc.maxSingularLen x + 1) (x + 1) := by
  set k := rc.maxSingularLen x
  have hadd := rc.addable_maxSingularLen x
  rw [vacancy_incrementCol hadd (k + 1) x, ite_eq_right (by omega : ¬ k + 1 ≤ k), vacancy_def]
  suffices hgoal : 2 * (rc.shape.colPrefixSum (k + 1) : ℤ) - (k : ℤ) ≤ (x : ℤ) by
    push_cast at hgoal ⊢; omega
  let S := (Finset.Icc (k + 1) (rc.shape.rowLen 0)).filter fun m ↦ 1 ≤ rc.shape.rowMult m
  by_cases hS : S.Nonempty
  · set m := S.min' hS
    have hm_mem : m ∈ S := Finset.min'_mem S hS
    obtain ⟨hm_icc, hm_mult⟩ := Finset.mem_filter.mp hm_mem
    obtain ⟨hkm, _⟩ := Finset.mem_Icc.mp hm_icc
    have hm_ne : rc.riggings m ≠ [] := by rw [← List.length_pos_iff, rc.length_riggings_all]; omega
    have hr_lo := rc.lower_bound m (by omega) _ (List.head_mem hm_ne)
    have hr_lt := lt_vacancy_of_not_isSingularRow hadm (by omega)
      (rc.not_isSingularRow_of_maxSingularLen_lt (by omega)) (List.head_mem hm_ne)
    rw [vacancy_def] at hr_lt
    have hcol_pos : ∀ j, k + 1 ≤ j → j < m → 1 ≤ rc.shape.colLen j := fun j _ hjm ↦ by
      have hcol_anti := rc.shape.colLen_anti j (m - 1) (by omega)
      have hdiff := rc.shape.colLen_sub_colLen_add_eq_sum_rowMult (m - 1) 1
      rw [Nat.sub_add_cancel (by omega : 1 ≤ m), Finset.Icc_self, Finset.sum_singleton,
        Nat.sub_add_cancel (by omega : 1 ≤ m)] at hdiff
      omega
    have hstep : ∀ d : ℕ, k + 1 + d ≤ m →
        2 * (rc.shape.colPrefixSum (k + 1) : ℤ) - (k : ℤ) + (d : ℤ) ≤
          2 * (rc.shape.colPrefixSum (k + 1 + d) : ℤ) - ((k + d : ℕ) : ℤ) := by
      intro d; induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hle; have ih' := ih (by omega)
        have hc1 := hcol_pos (k + 1 + d) (by omega) (by omega)
        have hsucc : rc.shape.colPrefixSum (k + 1 + (d + 1)) =
            rc.shape.colPrefixSum (k + 1 + d) + rc.shape.colLen (k + 1 + d) := by
          dsimp only [YoungDiagram.colPrefixSum]
          rw [show k + 1 + (d + 1) = (k + 1 + d) + 1 by omega,
            PaperLib.YoungDiagram.colPrefixSum_succ]
        rw [hsucc]; push_cast at ih' ⊢; omega
    have hd := hstep (m - (k + 1)) (by omega)
    rw [show k + 1 + (m - (k + 1)) = m by omega, show k + (m - (k + 1)) = m - 1 by omega,
      Int.ofNat_sub (by omega : 1 ≤ m)] at hd
    omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    have hcol_k : rc.shape.colLen k = 0 := by
      by_cases hkM : rc.shape.rowLen 0 ≤ k
      · rw [← rc.shape.rowLen_transpose]
        exact YoungDiagram.rowLen_eq_zero_of_colLen_le (by simpa using hkM)
      · have hcolM : rc.shape.colLen (rc.shape.rowLen 0) = 0 := by
          rw [← rc.shape.rowLen_transpose]; exact YoungDiagram.rowLen_eq_zero_of_colLen_le (by simp)
        have hdiff := rc.shape.colLen_sub_colLen_add_eq_sum_rowMult k (rc.shape.rowLen 0 - k)
        rw [show k + (rc.shape.rowLen 0 - k) = rc.shape.rowLen 0 by omega, hcolM, Nat.sub_zero]
          at hdiff
        rw [hdiff]
        refine Finset.sum_eq_zero fun d hd ↦ ?_
        rw [Finset.mem_Icc] at hd; by_contra hne0
        have hm_in : k + d ∈ S := Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Nat.pos_of_ne_zero hne0⟩
        rw [hS] at hm_in; exact Finset.notMem_empty _ hm_in
    dsimp only [YoungDiagram.colPrefixSum]
    rw [PaperLib.YoungDiagram.colPrefixSum_succ, hcol_k, add_zero]
    rcases Nat.eq_zero_or_pos k with h0 | hkpos
    · rw [h0, PaperLib.YoungDiagram.colPrefixSum_zero]; omega
    · have hsing := rc.isSingularRow_maxSingularLen hkpos
      have hne : rc.riggings k ≠ [] := by
        rw [← List.length_pos_iff, rc.length_riggings_all]; exact hsing.pos_rowMult
      have hlast : (rc.riggings k).getLast hne = vacancy rc.shape k x := by
        have h := hsing.2; rw [List.getLast?_eq_getLast_of_ne_nil hne] at h; exact Option.some.inj h
      have hlo := rc.lower_bound k hkpos _ (List.getLast_mem hne)
      rw [hlast, vacancy_def] at hlo; dsimp only [YoungDiagram.colPrefixSum] at hlo; omega


end Papers.arxiv_2301_00132
