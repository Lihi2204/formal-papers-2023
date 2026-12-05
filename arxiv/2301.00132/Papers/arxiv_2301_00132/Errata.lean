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

public import Papers.arxiv_2301_00132.InterlacingKKR
public import Papers.arxiv_2301_00132.SlotEquivalence

/-!
# Formalized Counterexamples and Special Cases for Source Discrepancies

Provides verbatim formalizations, minimal counterexamples, and exact special-case coincidences
for Errata 1--3 (`README.md#formalization-notes`).
-/

@[expose] public section

namespace Papers.arxiv_2301_00132

/-! ### 2. Erratum 1: Verbatim First-Entry KKR Dynamics vs Repaired Largest-Entry KKR -/

/-- Maximal row length $1 \le k \le \mu_0$ of `rc` satisfying `rc.IsFirstEntrySingular k x`, or `0`
if none exists. -/
def verbatimFirstEntryMaxSingularLen (rc : RiggedConfig) (x : ℕ) : ℕ :=
  ((Finset.Icc 1 (rc.shape.rowLen 0)).filter fun k ↦ rc.IsFirstEntrySingular k x).sup id

theorem verbatimFirstEntryMaxSingularLen_def (rc : RiggedConfig) (x : ℕ) :
    verbatimFirstEntryMaxSingularLen rc x =
      ((Finset.Icc 1 (rc.shape.rowLen 0)).filter fun k ↦ rc.IsFirstEntrySingular k x).sup id := rfl

@[simp, grind =]
theorem verbatimFirstEntryMaxSingularLen_empty (x : ℕ) :
    verbatimFirstEntryMaxSingularLen .empty x = 0 := by simp [verbatimFirstEntryMaxSingularLen_def]

/-- Every `k` satisfying `rc.IsFirstEntrySingular k x` is at most
`verbatimFirstEntryMaxSingularLen rc x`. -/
theorem le_verbatimFirstEntryMaxSingularLen_of_isFirstEntrySingular {rc : RiggedConfig} {k x : ℕ}
    (h : rc.IsFirstEntrySingular k x) : k ≤ verbatimFirstEntryMaxSingularLen rc x := by
  have hkle : k ≤ rc.shape.rowLen 0 := by
    by_contra hgt
    have hnil := rc.riggings_eq_nil_of_rowLen_zero_lt (Nat.lt_of_not_ge hgt)
    have hh := h.2; rw [hnil] at hh; simp at hh
  rw [verbatimFirstEntryMaxSingularLen_def]
  exact Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h.1, hkle⟩, h⟩)

/-- `verbatimFirstEntryMaxSingularLen rc x = 0` iff `rc` has no first-entry singular row at `x`. -/
@[simp, grind =]
theorem verbatimFirstEntryMaxSingularLen_eq_zero_iff {rc : RiggedConfig} {x : ℕ} :
    verbatimFirstEntryMaxSingularLen rc x = 0 ↔ ∀ k, ¬ rc.IsFirstEntrySingular k x := by
  refine ⟨fun h0 k hk ↦ ?_, fun hall ↦ ?_⟩
  · have := le_verbatimFirstEntryMaxSingularLen_of_isFirstEntrySingular hk
    have := hk.1; omega
  · have hemp :
        ((Finset.Icc 1 (rc.shape.rowLen 0)).filter fun k ↦ rc.IsFirstEntrySingular k x) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun k _ ↦ hall k
    rw [verbatimFirstEntryMaxSingularLen_def, hemp, Finset.sup_empty]; rfl

private lemma verbatimFirstEntryMaxSingularLen_eq_zero_of_rowLen_zero {rc : RiggedConfig} {x M : ℕ}
    (hM : rc.shape.rowLen 0 = M) (hno : ∀ k ∈ Finset.Icc 1 M, ¬ rc.IsFirstEntrySingular k x) :
    verbatimFirstEntryMaxSingularLen rc x = 0 := by
  rw [verbatimFirstEntryMaxSingularLen_eq_zero_iff]; intro k hk
  by_cases hkle : k ≤ M
  · exact hno k (Finset.mem_Icc.mpr ⟨hk.1, hkle⟩) hk
  · have hnil := RiggedConfig.riggings_eq_nil_of_rowLen_zero_lt (rc := rc) (k := k)
      (by rw [hM]; omega)
    have hh := hk.2; rw [hnil] at hh; simp at hh

/-- One-step verbatim KKR update on `(shape, riggings)` under $J_{k,1}(x) = p_k(x)$: when
`b = true`, selects the maximal $1 \le k \le \mu_0$ with `(riggings k).head? = some
(vacancy shape k x)` (or `0` if none), increments column `k`, drops `(riggings k).head?` via
`List.tail` (for $1 \le k$), and inserts `vacancy μ' (k + 1) (x + 1)` via `List.orderedInsert`. -/
def verbatimKKRStep (st : YoungDiagram × (ℕ → List ℤ)) (x : ℕ) (b : Bool) :
    YoungDiagram × (ℕ → List ℤ) :=
  if b then
    let k := ((Finset.Icc 1 (st.1.rowLen 0)).filter fun l ↦
      (st.2 l).head? = some (vacancy st.1 l x)).sup id
    (st.1.incrementCol k, fun l ↦
      if l = k + 1 then
        List.orderedInsert (· ≤ ·) (vacancy (st.1.incrementCol k) (k + 1) (x + 1)) (st.2 (k + 1))
      else if 1 ≤ k ∧ l = k then (st.2 k).tail else st.2 l)
  else st

theorem verbatimKKRStep_def (st : YoungDiagram × (ℕ → List ℤ)) (x : ℕ) (b : Bool) :
    verbatimKKRStep st x b =
      if b then
        let k := ((Finset.Icc 1 (st.1.rowLen 0)).filter fun l ↦
          (st.2 l).head? = some (vacancy st.1 l x)).sup id
        (st.1.incrementCol k, fun l ↦
          if l = k + 1 then List.orderedInsert (· ≤ ·)
            (vacancy (st.1.incrementCol k) (k + 1) (x + 1)) (st.2 (k + 1))
          else if 1 ≤ k ∧ l = k then (st.2 k).tail else st.2 l)
      else st := rfl

@[simp, grind =]
theorem verbatimKKRStep_false (st : YoungDiagram × (ℕ → List ℤ)) (x : ℕ) :
    verbatimKKRStep st x false = st := rfl

/-- On any `rc : RiggedConfig`, `verbatimKKRStep (rc.shape, rc.riggings) x true` extends a row of
length `k = verbatimFirstEntryMaxSingularLen rc x`. -/
theorem verbatimKKRStep_riggedConfig_true (rc : RiggedConfig) (x : ℕ) :
    verbatimKKRStep (rc.shape, rc.riggings) x true =
      let k := verbatimFirstEntryMaxSingularLen rc x
      (rc.shape.incrementCol k, fun l ↦
        if l = k + 1 then List.orderedInsert (· ≤ ·)
          (vacancy (rc.shape.incrementCol k) (k + 1) (x + 1)) (rc.riggings (k + 1))
        else if 1 ≤ k ∧ l = k then (rc.riggings k).tail else rc.riggings l) := by
  rw [verbatimKKRStep_def, ite_eq_left rfl]
  have hk : (((Finset.Icc 1 (rc.shape.rowLen 0)).filter fun l ↦
      (rc.riggings l).head? = some (vacancy rc.shape l x)).sup id) =
      verbatimFirstEntryMaxSingularLen rc x := by
    rw [verbatimFirstEntryMaxSingularLen_def]; congr 1; ext l
    simp only [Finset.mem_filter, Finset.mem_Icc, RiggedConfig.isFirstEntrySingular_iff]; tauto
  dsimp only; rw [hk]

/-- Sequential `(shape, riggings)` trajectory generated by iterating `verbatimKKRStep`. -/
def verbatimKKRSeq (η : BBSConfig) : ℕ → YoungDiagram × (ℕ → List ℤ)
  | 0 => (⊥, fun _ ↦ [])
  | x + 1 => verbatimKKRStep (verbatimKKRSeq η x) x (η (x + 1))

theorem verbatimKKRSeq_def (η : BBSConfig) (x : ℕ) :
    verbatimKKRSeq η x = match x with
      | 0 => (⊥, fun _ ↦ [])
      | y + 1 => verbatimKKRStep (verbatimKKRSeq η y) y (η (y + 1)) := by cases x <;> rfl

@[simp, grind =] theorem verbatimKKRSeq_zero (η : BBSConfig) :
    verbatimKKRSeq η 0 = (⊥, fun _ ↦ []) := rfl

@[simp, grind =] theorem verbatimKKRSeq_succ (η : BBSConfig) (x : ℕ) :
    verbatimKKRSeq η (x + 1) = verbatimKKRStep (verbatimKKRSeq η x) x (η (x + 1)) := rfl

/-- Valid special case of the verbatim singular-row rule: whenever `rc.shape.rowMult k ≤ 1`,
`rc.IsFirstEntrySingular k x` coincides with `rc.IsSingularRow k x`. -/
theorem isFirstEntrySingular_iff_isSingularRow_of_rowMult_le_one {rc : RiggedConfig} {k x : ℕ}
    (hmult : rc.shape.rowMult k ≤ 1) :
    rc.IsFirstEntrySingular k x ↔ rc.IsSingularRow k x := by
  rw [RiggedConfig.isFirstEntrySingular_iff, RiggedConfig.isSingularRow_iff]
  have hlen : (rc.riggings k).length ≤ 1 := rc.length_riggings_all k ▸ hmult
  have hhg : (rc.riggings k).head? = (rc.riggings k).getLast? := by
    rcases hp : rc.riggings k with _ | ⟨_, _ | ⟨_, _⟩⟩ <;>
      [rfl; rfl; (rw [hp] at hlen; simp at hlen)]
  rw [hhg]

/-- Valid special case of `verbatimKKRStep`: when `rc.IsAdmissibleAt x` and all `rowMult ≤ 1`,
`verbatimKKRStep` agrees with the repaired `kkrStep`. -/
theorem verbatimKKRStep_eq_kkrStep_of_rowMult_le_one {rc : RiggedConfig} {x : ℕ}
    (hadm : rc.IsAdmissibleAt x) (hmult : ∀ k, 1 ≤ k → rc.shape.rowMult k ≤ 1) (b : Bool) :
    verbatimKKRStep (rc.shape, rc.riggings) x b =
      ((kkrStep rc x b).shape, (kkrStep rc x b).riggings) := by
  cases b
  · simp
  · rw [verbatimKKRStep_riggedConfig_true, kkrStep_true_shape hadm]
    have hk_eq : verbatimFirstEntryMaxSingularLen rc x = rc.maxSingularLen x := by
      rw [verbatimFirstEntryMaxSingularLen_def, RiggedConfig.maxSingularLen_def]
      congr 1; ext l; simp only [Finset.mem_filter, Finset.mem_Icc]
      exact and_congr_right fun hl ↦
        isFirstEntrySingular_iff_isSingularRow_of_rowMult_le_one (hmult l hl.1)
    dsimp only; rw [hk_eq]; refine Prod.ext rfl (funext fun l ↦ ?_)
    dsimp only; rw [kkrStep_true_riggings hadm l]; dsimp only
    set k := rc.maxSingularLen x
    split_ifs with h1 h2
    · subst h1
      have hlen1 : (rc.riggings (k + 1)).length ≤ 1 :=
        rc.length_riggings_all (k + 1) ▸ hmult (k + 1) (by omega)
      rcases hlist : rc.riggings (k + 1) with _ | ⟨a, _ | ⟨_, _⟩⟩
      · simp
      · have hpw : (kkrStep rc x true).riggings (k + 1) =
            [a, vacancy (rc.shape.incrementCol k) (k + 1) (x + 1)] := by
          rw [kkrStep_true_riggings hadm (k + 1)]; dsimp only; rw [ite_eq_left rfl, hlist]; rfl
        have hle : a ≤ vacancy (rc.shape.incrementCol k) (k + 1) (x + 1) := by
          have hp := (kkrStep rc x true).pairwise_le (k + 1)
          rw [hpw, List.pairwise_cons] at hp; exact hp.1 _ (List.mem_singleton_self _)
        simp only [List.orderedInsert_cons, List.orderedInsert_nil]
        split_ifs with hv
        · have heq : vacancy (rc.shape.incrementCol k) (k + 1) (x + 1) = a := by omega
          rw [heq]; rfl
        · rfl
      · rw [hlist] at hlen1; simp at hlen1
    · obtain ⟨hk1, hlk⟩ := h2; subst hlk
      have hlenk : (rc.riggings k).length ≤ 1 := rc.length_riggings_all k ▸ hmult k hk1
      rcases hlist : rc.riggings k with _ | ⟨_, _ | ⟨_, _⟩⟩ <;>
        [rfl; rfl; (rw [hlist] at hlenk; simp at hlenk)]
    · rfl

/-- Minimal 3-ball configuration $\eta = 10011000\dots$ separating `IsFirstEntrySingular` from
`IsSingularRow` at $x = 4$ and refuting `verbatimKKRSeq` at $x = 5$. -/
def erratum1Config : BBSConfig := fun x ↦ decide (x = 1 ∨ x = 4 ∨ x = 5)

theorem erratum1Config_def (x : ℕ) : erratum1Config x = decide (x = 1 ∨ x = 4 ∨ x = 5) := rfl

@[simp, grind =]
theorem erratum1Config_apply (x : ℕ) : erratum1Config x = decide (x = 1 ∨ x = 4 ∨ x = 5) := rfl

/-- `erratum1Config` belongs to $\Omega_{<\infty}$. -/
theorem hasFiniteBalls_erratum1Config : erratum1Config.HasFiniteBalls :=
  BBSConfig.HasFiniteBalls.exists_forall_gt_eq_false.mpr ⟨5, fun x hx ↦ by
    simp only [erratum1Config_apply, decide_eq_false_iff_not]; omega⟩

/-- **Erratum 1 minimal counterexample** on `erratum1Config` ($10011000\dots$): at $x = 4$,
$J_1(4) = [-1, 0]$ and $p_1(4) = 0$, so row length $1$ satisfies `IsSingularRow` while failing
`IsFirstEntrySingular`; at $x = 5$, repaired `kkrSeq` yields shape $(2, 1)$ matching `seatMult`
($m_1 = m_2 = 1$, $J_1 = J_2 = [-1]$), whereas `verbatimKKRSeq` yields $m_1 = 3 \ne 1, m_2 = 0$. -/
theorem erratum1_minimal_counterexample :
    (kkrSeq erratum1Config 4).riggings 1 = [-1, 0] ∧
      vacancy (kkrSeq erratum1Config 4).shape 1 4 = 0 ∧
      (kkrSeq erratum1Config 4).IsSingularRow 1 4 ∧
      ¬ (kkrSeq erratum1Config 4).IsFirstEntrySingular 1 4 ∧
      verbatimFirstEntryMaxSingularLen (kkrSeq erratum1Config 4) 4 = 0 ∧ erratum1Config 5 = true ∧
      (kkrSeq erratum1Config 5).shape.rowMult 1 = 1 ∧ seatMult 1 .up erratum1Config 5 = 1 ∧
      (kkrSeq erratum1Config 5).shape.rowMult 2 = 1 ∧ seatMult 2 .up erratum1Config 5 = 1 ∧
      (kkrSeq erratum1Config 5).riggings 1 = [-1] ∧ (kkrSeq erratum1Config 5).riggings 2 = [-1] ∧
      (verbatimKKRSeq erratum1Config 5).1.rowMult 1 = 3 ∧
      (verbatimKKRSeq erratum1Config 5).1.rowMult 1 ≠ seatMult 1 .up erratum1Config 5 ∧
      (verbatimKKRSeq erratum1Config 5).1.rowMult 2 = 0 ∧
      (verbatimKKRSeq erratum1Config 5).1.rowMult 2 ≠ seatMult 2 .up erratum1Config 5 := by
  have hrig4 : (kkrSeq erratum1Config 4).riggings 1 = [-1, 0] := by
    rw [riggings_kkrSeq_eq erratum1Config 4 le_rfl]; decide
  have hvac4 : vacancy (kkrSeq erratum1Config 4).shape 1 4 = 0 := by
    rw [vacancy_shape_kkrSeq]; decide
  have hsing4 : (kkrSeq erratum1Config 4).IsSingularRow 1 4 := by
    rw [RiggedConfig.isSingularRow_iff, hrig4, hvac4]; decide
  have hnfirst4 : ¬ (kkrSeq erratum1Config 4).IsFirstEntrySingular 1 4 := by
    rw [RiggedConfig.isFirstEntrySingular_iff, hrig4, hvac4]; decide
  have hrow0_4 : (kkrSeq erratum1Config 4).shape.rowLen 0 = 1 :=
    rowLen_eq_of_colLen
      (.inr (by rw [colLen_shape_kkrSeq erratum1Config 4 (k := 1) le_rfl]; decide))
      (by rw [show (1 : ℕ) = 2 - 1 from rfl, colLen_shape_kkrSeq erratum1Config 4 (by omega)]
          decide)
  have hvmax4 : verbatimFirstEntryMaxSingularLen (kkrSeq erratum1Config 4) 4 = 0 :=
    verbatimFirstEntryMaxSingularLen_eq_zero_of_rowLen_zero hrow0_4 fun k hk ↦ by
      rw [Finset.mem_Icc] at hk; obtain rfl : k = 1 := by omega
      exact hnfirst4
  have hmult_le_one : ∀ x ≤ 3, ∀ k, 1 ≤ k → (kkrSeq erratum1Config x).shape.rowMult k ≤ 1 := by
    intro x hx k hk1; rw [rowMult_shape_kkrSeq]
    by_cases hk4 : k ≤ 4
    · have : ∀ y ∈ Finset.range 4, ∀ l ∈ Finset.Icc 1 4, seatMult l .up erratum1Config y ≤ 1 := by
        decide
      exact this x (Finset.mem_range.mpr (by omega)) k (Finset.mem_Icc.mpr ⟨hk1, hk4⟩)
    · rw [seatMult_of_pos hk1, seatCount_eq_zero_of_gt .up erratum1Config (by omega)]; omega
  have hseq_eq : ∀ x ≤ 4, verbatimKKRSeq erratum1Config x =
      ((kkrSeq erratum1Config x).shape, (kkrSeq erratum1Config x).riggings) := by
    intro x; induction x with
    | zero => intro _; rfl
    | succ y ih =>
      intro hy; rw [verbatimKKRSeq_succ, kkrSeq_succ, ih (by omega)]
      exact verbatimKKRStep_eq_kkrStep_of_rowMult_le_one (kkrSeq_isAdmissibleAt erratum1Config y)
        (hmult_le_one y (by omega)) (erratum1Config (y + 1))
  have hv5_shape :
      (verbatimKKRSeq erratum1Config 5).1 = (kkrSeq erratum1Config 4).shape.incrementCol 0 := by
    rw [verbatimKKRSeq_succ, hseq_eq 4 le_rfl, show erratum1Config 5 = true by decide,
      verbatimKKRStep_riggedConfig_true, hvmax4]
  have hv5_rm1 : (verbatimKKRSeq erratum1Config 5).1.rowMult 1 = 3 := by
    rw [hv5_shape]; dsimp only [YoungDiagram.incrementCol]
    rw [PaperLib.YoungDiagram.rowMult_incrementCol (.inl rfl) 1, ite_eq_left rfl,
      rowMult_shape_kkrSeq]; decide
  have hv5_rm2 : (verbatimKKRSeq erratum1Config 5).1.rowMult 2 = 0 := by
    rw [hv5_shape]; dsimp only [YoungDiagram.incrementCol]
    rw [PaperLib.YoungDiagram.rowMult_incrementCol (.inl rfl) 2, ite_eq_right (by omega),
      ite_eq_right (by omega), rowMult_shape_kkrSeq]; decide
  have hsm5_1 : seatMult 1 .up erratum1Config 5 = 1 := by decide
  have hsm5_2 : seatMult 2 .up erratum1Config 5 = 1 := by decide
  refine ⟨hrig4, hvac4, hsing4, hnfirst4, hvmax4, by decide, ?_, hsm5_1, ?_, hsm5_2, ?_, ?_,
    hv5_rm1, by omega, hv5_rm2, by omega⟩
  · rw [rowMult_shape_kkrSeq]; exact hsm5_1
  · rw [rowMult_shape_kkrSeq]; exact hsm5_2
  · rw [riggings_kkrSeq_eq erratum1Config 5 le_rfl]; decide
  · rw [riggings_kkrSeq_eq erratum1Config 5 (by omega)]; decide

/-- **Erratum 1 on `paperExampleConfig`**: at $x = 14$ (`paperExampleConfig 15 = true`),
`(kkrSeq paperExampleConfig 14).riggings 1 = [3, 6]` and
`vacancy (kkrSeq paperExampleConfig 14).shape 1 14 = 6`, separating `IsSingularRow` from
`IsFirstEntrySingular` and causing `verbatimKKRStep` to produce `rowMult 1 = 3 ≠ 1`. -/
theorem erratum1_paperExampleConfig :
    paperExampleConfig 15 = true ∧ (kkrSeq paperExampleConfig 14).riggings 1 = [3, 6] ∧
      vacancy (kkrSeq paperExampleConfig 14).shape 1 14 = 6 ∧
      (kkrSeq paperExampleConfig 14).IsSingularRow 1 14 ∧
      ¬ (kkrSeq paperExampleConfig 14).IsFirstEntrySingular 1 14 ∧
      verbatimFirstEntryMaxSingularLen (kkrSeq paperExampleConfig 14) 14 = 0 ∧
      (kkrSeq paperExampleConfig 15).riggings 1 = [3] ∧
      (kkrSeq paperExampleConfig 15).riggings 2 = [-2, 1] ∧
      (verbatimKKRStep ((kkrSeq paperExampleConfig 14).shape,
          (kkrSeq paperExampleConfig 14).riggings) 14 true).1.rowMult 1 = 3 ∧
      (verbatimKKRStep ((kkrSeq paperExampleConfig 14).shape,
          (kkrSeq paperExampleConfig 14).riggings) 14 true).1.rowMult 1 ≠
        seatMult 1 .up paperExampleConfig 15 := by
  have hrig1 : (kkrSeq paperExampleConfig 14).riggings 1 = [3, 6] := by
    rw [riggings_kkrSeq_eq paperExampleConfig 14 le_rfl]; decide
  have hvac1 : vacancy (kkrSeq paperExampleConfig 14).shape 1 14 = 6 := by
    rw [vacancy_shape_kkrSeq]; decide
  have hrow0 : (kkrSeq paperExampleConfig 14).shape.rowLen 0 = 4 :=
    rowLen_eq_of_colLen
      (.inr (by rw [colLen_shape_kkrSeq paperExampleConfig 14 (k := 4) (by omega)]; decide))
      (by rw [show (4 : ℕ) = 5 - 1 from rfl, colLen_shape_kkrSeq paperExampleConfig 14 (by omega)]
          decide)
  have hvmax : verbatimFirstEntryMaxSingularLen (kkrSeq paperExampleConfig 14) 14 = 0 :=
    verbatimFirstEntryMaxSingularLen_eq_zero_of_rowLen_zero hrow0 fun k hk ↦ by
      rw [RiggedConfig.isFirstEntrySingular_iff]; rintro ⟨hk1, hhead⟩
      rw [riggings_kkrSeq_eq paperExampleConfig 14 hk1, vacancy_shape_kkrSeq] at hhead
      revert k hk hhead; decide
  have hvstep_rm1 : (verbatimKKRStep ((kkrSeq paperExampleConfig 14).shape,
      (kkrSeq paperExampleConfig 14).riggings) 14 true).1.rowMult 1 = 3 := by
    rw [verbatimKKRStep_riggedConfig_true, hvmax]; dsimp only [YoungDiagram.incrementCol]
    rw [PaperLib.YoungDiagram.rowMult_incrementCol (.inl rfl) 1, ite_eq_left rfl,
      rowMult_shape_kkrSeq]
    decide
  have hsm15 : seatMult 1 .up paperExampleConfig 15 = 1 := by decide
  refine ⟨by decide, hrig1, hvac1,
    by rw [RiggedConfig.isSingularRow_iff, hrig1, hvac1]; decide,
    by rw [RiggedConfig.isFirstEntrySingular_iff, hrig1, hvac1]; decide,
    hvmax, ?_, ?_, hvstep_rm1, by omega⟩
  · rw [riggings_kkrSeq_eq paperExampleConfig 15 le_rfl]; decide
  · rw [riggings_kkrSeq_eq paperExampleConfig 15 (by omega)]; decide

/-! ### 3. Erratum 2: Missing Leading-Zero Run Guard in Takahashi-Satsuma Algorithm 1 -/

/-- `leadingZeroTwoSolitonConfig` ($0011000\dots$) belongs to $\Omega_{<\infty}$. -/
theorem hasFiniteBalls_leadingZeroTwoSolitonConfig :
    leadingZeroTwoSolitonConfig.HasFiniteBalls :=
  BBSConfig.HasFiniteBalls.exists_forall_gt_eq_false.mpr ⟨4, fun x hx ↦ by
    simp only [leadingZeroTwoSolitonConfig_apply, decide_eq_false_iff_not]; omega⟩

/-- Valid general case of `IsVerbatimTSRun`: whenever `η 1 = true`, `IsVerbatimTSRun η a k` and
`IsConnectedSolitonRun η a k` coincide for all `a, k : ℕ`. -/
theorem isVerbatimTSRun_iff_isConnectedSolitonRun_of_eta_one_eq_true {η : BBSConfig}
    (h1 : η 1 = true) (a k : ℕ) :
    IsVerbatimTSRun η a k ↔ IsConnectedSolitonRun η a k := by
  rw [isConnectedSolitonRun_iff_isVerbatimTSRun]
  exact ⟨fun hv ↦ ⟨hv, fun ⟨_, hf⟩ ↦ Bool.false_ne_true (hf.symm.trans h1)⟩, And.left⟩

/-- **Erratum 2 counterexample** on `leadingZeroTwoSolitonConfig` ($0011000\dots$):
`IsVerbatimTSRun leadingZeroTwoSolitonConfig 1 2` holds with minimal start `a = 1` (crossing out
$\{1, 2, 3, 4\}$ as a $2$-soliton), yet sites `1` and `2` are positive records having no
$(k, \sigma)$-seats; repaired `tsSolitons` extracts `[Soliton.ofIcc 3 2 ...]` (sites
$\{3, 4, 5, 6\}$) and assigns slot values $[\top, \top, 0, 1, 0, 1]$ on sites $1 \dots 6$. -/
theorem erratum2_leadingZero_counterexample :
    let h := hasFiniteBalls_leadingZeroTwoSolitonConfig
    IsVerbatimTSRun leadingZeroTwoSolitonConfig 1 2 ∧
      (∀ a k, IsVerbatimTSRun leadingZeroTwoSolitonConfig a k → 1 ≤ a) ∧
      (∀ k, IsVerbatimTSRun leadingZeroTwoSolitonConfig 1 k ↔ k = 2) ∧
      ¬ IsConnectedSolitonRun leadingZeroTwoSolitonConfig 1 2 ∧
      isRecord leadingZeroTwoSolitonConfig 1 = true ∧
      isRecord leadingZeroTwoSolitonConfig 2 = true ∧
      (∀ k σ, isSeat k σ leadingZeroTwoSolitonConfig 1 = false ∧
        isSeat k σ leadingZeroTwoSolitonConfig 2 = false) ∧
      tsSolitons leadingZeroTwoSolitonConfig h = [Soliton.ofIcc 3 2 (by omega) (by omega)] ∧
      slotVal leadingZeroTwoSolitonConfig h 1 = ⊤ ∧ slotVal leadingZeroTwoSolitonConfig h 2 = ⊤ ∧
      slotVal leadingZeroTwoSolitonConfig h 3 = 0 ∧ slotVal leadingZeroTwoSolitonConfig h 4 = 1 ∧
      slotVal leadingZeroTwoSolitonConfig h 5 = 0 ∧
      slotVal leadingZeroTwoSolitonConfig h 6 = 1 := by
  dsimp only; let h := hasFiniteBalls_leadingZeroTwoSolitonConfig
  have hv12 := connectedSolitonRun_witnesses.2.2.1
  have hnc12 := connectedSolitonRun_witnesses.2.2.2.1
  have hc32 := connectedSolitonRun_witnesses.2.2.2.2
  have hv_uniq : ∀ k, IsVerbatimTSRun leadingZeroTwoSolitonConfig 1 k ↔ k = 2 := by
    intro k; refine ⟨fun hk ↦ ?_, fun hkeq ↦ hkeq ▸ hv12⟩
    rw [isVerbatimTSRun_iff] at hk; obtain ⟨_, hk1, _, hrun1, hrun2⟩ := hk
    by_cases hklt : k < 2
    · obtain rfl : k = 1 := by omega
      have h2 := hrun2 2 (Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩); simp at h2
    · by_cases hkgt : 2 < k
      · have h3 := hrun1 3 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩); simp at h3
      · omega
  have hrec1 : isRecord leadingZeroTwoSolitonConfig 1 = true := by decide
  have hrec2 : isRecord leadingZeroTwoSolitonConfig 2 = true := by decide
  have hnoseat : ∀ k σ, isSeat k σ leadingZeroTwoSolitonConfig 1 = false ∧
      isSeat k σ leadingZeroTwoSolitonConfig 2 = false := fun k σ ↦
    ⟨by cases hs : isSeat k σ leadingZeroTwoSolitonConfig 1 <;>
          [rfl; exact absurd ((not_isRecord_of_isSeat hs).symm.trans hrec1) Bool.false_ne_true],
     by cases hs : isSeat k σ leadingZeroTwoSolitonConfig 2 <;>
          [rfl; exact absurd ((not_isRecord_of_isSeat hs).symm.trans hrec2) Bool.false_ne_true]⟩
  have htot : leadingZeroTwoSolitonConfig.totalBalls h = 2 := by
    rw [BBSConfig.totalBalls_eq_sum_Icc h (X := 4) (fun x hx ↦ by simp; omega)]; decide
  obtain ⟨ha, hk⟩ := firstSoliton_eq_of_run h htot hc32
    (not_isConnectedSolitonRun_of_decide (by decide))
  have hpos : 0 < leadingZeroTwoSolitonConfig.totalBalls h := by omega
  have hts : tsSolitons leadingZeroTwoSolitonConfig h =
      [Soliton.ofIcc 3 2 (by omega) (by omega)] := by
    rw [tsSolitons_step_eq h (by omega) (by omega) hpos ha hk rfl]
    have hrem := totalBalls_spliceOut_firstSoliton h hpos; rw [ha, hk] at hrem
    rw [tsSolitons_of_totalBalls_eq_zero _ (by omega), List.map_nil]
  have hsl_l1 := slotVal_inside_firstSoliton h hpos (l := 1) le_rfl (by rw [hk]; omega)
  have hsl_l2 := slotVal_inside_firstSoliton h hpos (l := 2) (by omega) (by rw [hk])
  rw [ha, hk] at hsl_l1 hsl_l2
  refine ⟨hv12, fun _ _ hv ↦ hv.1, hv_uniq, hnc12, hrec1, hrec2, hnoseat, hts,
    (isRecord_iff_slotVal_eq_top h le_rfl).mp hrec1,
    (isRecord_iff_slotVal_eq_top h (by omega)).mp hrec2,
    by simpa using hsl_l1.1, by simpa using hsl_l2.1,
    by simpa using hsl_l1.2, by simpa using hsl_l2.2⟩

/-! ### 4. Erratum 3: Missing Parentheses in the Slot-Decomposition Formula -/

/-- Valid special case of the unparenthesized rational expression in the slot-decomposition
difference formula: whenever $\nu(\tilde{s}_k(i+1)) \ne k$, the indicator vanishes and the
unparenthesized and parenthesized expressions coincide. -/
theorem lem_repoftilde_unparenthesized_eq_parenthesized_of_slotVal_ne {η : BBSConfig}
    (h : η.HasFiniteBalls) {k i : ℕ}
    (hne : slotVal η h (slotPos k (i + 1) η h) ≠ (k : ℕ∞)) :
    (1 / 2 : ℚ) * (∑ y ∈ Finset.Icc (slotPos k i η h + 1) (slotPos k (i + 1) η h - 1),
        if slotVal η h y = ((k - 1 : ℕ) : ℕ∞) then (1 : ℚ) else 0) -
      (if slotVal η h (slotPos k (i + 1) η h) = (k : ℕ∞) then (1 : ℚ) else 0) =
    (1 / 2 : ℚ) * ((∑ y ∈ Finset.Icc (slotPos k i η h + 1) (slotPos k (i + 1) η h - 1),
        if slotVal η h y = ((k - 1 : ℕ) : ℕ∞) then (1 : ℚ) else 0) -
      (if slotVal η h (slotPos k (i + 1) η h) = (k : ℕ∞) then (1 : ℚ) else 0)) := by
  simp [hne]

/-- **Erratum 3 counterexample** on `singleSolitonConfig 2` ($11000\dots$) at $k = 1, i = 0$:
$\tilde{s}_1(0) = 0$, $\tilde{s}_1(1) = 2$, and $\tilde{\zeta}_1(0) = 0$; the unparenthesized
expression evaluates to $-1/2 \ne \tilde{\zeta}_1(0)$, whereas the parenthesized expression
evaluates to $0 = \tilde{\zeta}_1(0)$. -/
theorem erratum3_lem_repoftilde_counterexample :
    let h := hasFiniteBalls_singleSolitonConfig 2
    let s := ∑ y ∈ Finset.Icc (slotPos 1 0 (singleSolitonConfig 2) h + 1)
        (slotPos 1 1 (singleSolitonConfig 2) h - 1),
      if slotVal (singleSolitonConfig 2) h y = 0 then (1 : ℚ) else 0
    let ind : ℚ := if slotVal (singleSolitonConfig 2) h
      (slotPos 1 1 (singleSolitonConfig 2) h) = 1 then 1 else 0
    slotPos 1 0 (singleSolitonConfig 2) h = 0 ∧ slotPos 1 1 (singleSolitonConfig 2) h = 2 ∧
      slotDecomp 1 (singleSolitonConfig 2) h 0 = 0 ∧ (1 / 2 : ℚ) * s - ind = -1 / 2 ∧
      (1 / 2 : ℚ) * s - ind ≠ (slotDecomp 1 (singleSolitonConfig 2) h 0 : ℚ) ∧
      (1 / 2 : ℚ) * (s - ind) = 0 ∧
      (1 / 2 : ℚ) * (s - ind) = (slotDecomp 1 (singleSolitonConfig 2) h 0 : ℚ) := by
  dsimp only; let h := hasFiniteBalls_singleSolitonConfig 2
  have htot : (singleSolitonConfig 2).totalBalls h = 2 := by
    rw [BBSConfig.totalBalls_eq_sum_Icc h (X := 2) (fun x hx ↦ by simp; omega)]; decide
  obtain ⟨ha, hk⟩ := firstSoliton_eq_of_run h htot connectedSolitonRun_witnesses.1
    fun b hb ↦ by simp at hb
  have hpos : 0 < (singleSolitonConfig 2).totalBalls h := by omega
  have hts : tsSolitons (singleSolitonConfig 2) h = [Soliton.ofIcc 1 2 le_rfl (by omega)] := by
    rw [tsSolitons_step_eq h le_rfl (by omega) hpos ha hk rfl]
    have hrem := totalBalls_spliceOut_firstSoliton h hpos; rw [ha, hk] at hrem
    rw [tsSolitons_of_totalBalls_eq_zero _ (by omega), List.map_nil]
  have hsl1 : slotVal (singleSolitonConfig 2) h 1 = 0 := by
    have hs := (slotVal_inside_firstSoliton h hpos (l := 1) le_rfl (by rw [hk]; omega)).1
    rw [ha] at hs; simpa using hs
  have hsl2 : slotVal (singleSolitonConfig 2) h 2 = 1 := by
    have hs := (slotVal_inside_firstSoliton h hpos (l := 2) (by omega) (by rw [hk])).1
    rw [ha] at hs; simpa using hs
  have hsc1 : slotCount 1 (singleSolitonConfig 2) h 1 = 0 := by
    rw [slotCount_succ, slotCount_zero, hsl1]; simp
  have hsc2 : slotCount 1 (singleSolitonConfig 2) h 2 = 1 := by
    rw [slotCount_succ, hsc1, hsl2]; simp
  have hp0 : slotPos 1 0 (singleSolitonConfig 2) h = 0 := slotPos_zero 1 _ h
  have hp1 : slotPos 1 1 (singleSolitonConfig 2) h = 2 :=
    slotPos_eq_of_slotCount h (by omega) (by rw [hsc1]; omega) hsc2
  have hsd : slotDecomp 1 (singleSolitonConfig 2) h 0 = 0 := by rw [slotDecomp_def, hts]; simp
  have hs_eq : (∑ y ∈ Finset.Icc (slotPos 1 0 (singleSolitonConfig 2) h + 1)
      (slotPos 1 1 (singleSolitonConfig 2) h - 1),
      if slotVal (singleSolitonConfig 2) h y = 0 then (1 : ℚ) else 0) = 1 := by
    rw [hp0, hp1, show Finset.Icc (0 + 1) (2 - 1) = {1} from rfl, Finset.sum_singleton, hsl1]; simp
  have hind_eq : (if slotVal (singleSolitonConfig 2) h
      (slotPos 1 1 (singleSolitonConfig 2) h) = 1 then (1 : ℚ) else 0) = 1 := by
    rw [hp1, hsl2]; simp
  rw [hs_eq, hind_eq]
  refine ⟨hp0, hp1, hsd, by norm_num, ?_, by norm_num, ?_⟩ <;> (rw [hsd]; norm_num)


end Papers.arxiv_2301_00132
