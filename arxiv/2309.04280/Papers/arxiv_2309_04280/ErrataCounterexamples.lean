module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dávid Gégény, Sándor Radeleczki, "On the
   lattice of fuzzy rough sets", arXiv:2309.04280 (v1), https://arxiv.org/abs/2309.04280.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_04280.Defs

/-!
# Formalization Notes Counterexamples for Condition `(ID)` (`arXiv:2309.04280v1`)

This module formalizes genuine-carrier counterexamples documenting the two omitted hypotheses in
the literal wording of Condition `(ID)` in Gégény and Radeleczki (`arXiv:2309.04280v1`,
`rough.tex:338–346, 544–548`):

1. **Omitted left-continuity in the $S$-implicator branch (`rough.tex:338–344, 544–548`)**:
   `TNorm.drastic` paired with `anImplication SNorm.drastic FuzzyNegation.standard` satisfies
   `IsLiteralConditionID` while failing `IsConditionID`. Over finite-range fuzzy similarity
   relations:
   - Upper and lower approximation idempotence both fail on `Bool ⊕ ℕ`
     (`exists_literalConditionID_not_idem`, refuting `rough.tex:342–346`).
   - All four conclusions of `rough.tex:397–400` (`\label{prop:prop1}`(iii)) fail simultaneously
     on `Fin 3 ⊕ ℕ` (`exists_literalConditionID_prop1_iii_counterexample`).
   - On the finite universe `Bool` with $L = [0, 1]$, fixed points of $\overline{\theta}$ fail
     closure under countable suprema and fixed points of $\underline{\theta}$ fail closure under
     countable infima (`exists_literalConditionID_completesubl_counterexample`, refuting
     `rough.tex:1480–1488`).
2. **Omitted reflexivity in `rough.tex:341`**: under `IsConditionID` for `TNorm.product` and
   `TNorm.product.resid`, a symmetric `TNorm.product`-transitive relation on `Unit` that is not
   reflexive fails both upper and lower idempotence (`exists_conditionID_nonreflexive_not_idem`).

## Main declarations

- `Papers.arxiv_2309_04280.isLiteralConditionID_drastic`,
  `Papers.arxiv_2309_04280.not_isConditionID_drastic`.
- `Papers.arxiv_2309_04280.exists_literalConditionID_not_idem`.
- `Papers.arxiv_2309_04280.exists_literalConditionID_prop1_iii_counterexample`.
- `Papers.arxiv_2309_04280.exists_literalConditionID_completesubl_counterexample`.
- `Papers.arxiv_2309_04280.exists_conditionID_nonreflexive_not_idem`.

## Source correspondence

- `rough.tex` (`arXiv:2309.04280v1`):
  - Lines 338–346, 544–548: Condition `(ID)` and approximation idempotence.
  - Lines 397–400 (`\label{prop:prop1}`(iii)): quasiorder and pointwise bounds on $F$ and $G$.
  - Lines 1480–1488: complete sublattice claim on fixed points.

## Formalization Notes

- `IsConditionID` in `Papers.arxiv_2309_04280.Defs` repairs Condition `(ID)` by requiring
  `T.IsLeftContinuous` in both branches and reflexivity (`IsTQuasiorder`) alongside
  $T$-transitivity. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2309_04280

open FuzzyRoughSet
open scoped unitInterval

noncomputable section DrasticDualityAndBlocks

private def seqApproachingOne (n : ℕ) : I :=
  ⟨1 - 1 / ((n : ℝ) + 2), by
    have hden : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    exact ⟨by linarith [div_le_one_of_le₀ hden (by positivity)], by linarith⟩⟩

private lemma seqApproachingOne_lt_one (n : ℕ) : seqApproachingOne n < 1 := by
  rw [← Subtype.coe_lt_coe]
  change 1 - 1 / ((n : ℝ) + 2) < 1
  have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
  linarith

private lemma iSup_seqApproachingOne : (⨆ n : ℕ, seqApproachingOne n) = 1 := by
  refine le_antisymm (unitInterval.le_one _) ?_
  rw [← Subtype.coe_le_coe]
  by_contra hlt
  push Not at hlt
  set s : ℝ := ((⨆ n : ℕ, seqApproachingOne n : I) : ℝ)
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / (1 - s))
  have hpos : 0 < 1 - s := sub_pos.mpr hlt
  have h1 : 1 / ((n : ℝ) + 2) < 1 - s := by
    have hn2 : 1 / (1 - s) < (n : ℝ) + 2 := by linarith
    exact (div_lt_iff₀ (by positivity)).mpr ((div_lt_iff₀ hpos).mp hn2 |>.trans_le (by linarith))
  have hle : (seqApproachingOne n : ℝ) ≤ s :=
    Subtype.coe_le_coe.mpr (le_iSup seqApproachingOne n)
  change 1 - 1 / ((n : ℝ) + 2) ≤ s at hle
  linarith

private lemma drastic_eq_zero_of_lt_one {x y : I} (hx : x < 1) (hy : y < 1) :
    TNorm.drastic x y = 0 :=
  TNorm.drastic_eq_zero_of_max_ne_one (max_lt hx hy).ne

private def blockSimilarity {U β : Type*} [DecidableEq β] (p : U → β) (u v : U) : I :=
  if p u = p v then 1 else halfUnitInterval

private lemma isSimilarity_blockSimilarity {U β : Type*} [DecidableEq β] (p : U → β) :
    IsSimilarity (blockSimilarity p) := by
  rw [isSimilarity_iff, isTSimilarity_iff, isFuzzyReflexive_iff, isFuzzySymmetric_iff,
    isTTransitive_iff]
  refine ⟨fun x ↦ by simp only [blockSimilarity, ↓reduceIte], fun x y ↦ ?_, fun x y z ↦ ?_⟩
  · simp only [blockSimilarity, eq_comm]
  · rw [TNorm.godel_apply]
    dsimp only [blockSimilarity]
    split_ifs with hxy hyz hxz
    · exact unitInterval.le_one _
    · exact absurd (hxy.trans hyz) hxz
    · exact unitInterval.le_one _
    · exact min_le_right _ _
    · exact unitInterval.le_one _
    · exact min_le_left _ _
    · exact unitInterval.le_one _
    · exact min_le_left _ _

private lemma range_blockSimilarity {U β : Type*} [DecidableEq β] {p : U → β} {u₀ v₀ : U}
    (huv : p u₀ ≠ p v₀) :
    Set.range (Function.uncurry (blockSimilarity p)) = {halfUnitInterval, 1} := by
  ext y
  simp only [Set.mem_range, Prod.exists, Function.uncurry_apply_pair, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  refine ⟨fun ⟨u, v, hy⟩ ↦ ?_, ?_⟩
  · rw [← hy]; dsimp only [blockSimilarity]
    split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
  · rintro (rfl | rfl)
    · exact ⟨u₀, v₀, by simp only [blockSimilarity, huv, ↓reduceIte]⟩
    · exact ⟨u₀, u₀, by simp only [blockSimilarity, ↓reduceIte]⟩

private lemma finite_range_blockSimilarity {U β : Type*} [DecidableEq β] (p : U → β) :
    (Set.range (Function.uncurry (blockSimilarity p))).Finite := by
  refine ((Set.finite_singleton (1 : I)).insert halfUnitInterval).subset ?_
  rintro _ ⟨⟨u, v⟩, rfl⟩
  simp only [Function.uncurry_apply_pair, blockSimilarity, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]

private abbrev drasticImp : I → I → I :=
  anImplication SNorm.drastic FuzzyNegation.standard

private lemma coe_standard_eq_symm : (⇑FuzzyNegation.standard : I → I) = σ :=
  funext FuzzyNegation.standard_apply

private lemma involutive_standard : Function.Involutive FuzzyNegation.standard := by
  rw [coe_standard_eq_symm]; exact unitInterval.symm_involutive

private lemma isNegationDual_drastic_standard :
    IsNegationDual FuzzyNegation.standard TNorm.drastic SNorm.drastic := by
  rw [coe_standard_eq_symm, isNegationDual_symm_iff]; exact isDualTSNorm_drastic

private lemma fuzzyLowerApprox_drasticImp_symm {U : Type*} (θ : U → U → I) (f : U → I) :
    fuzzyLowerApprox drasticImp θ (fun u ↦ σ (f u)) =
      fun x ↦ σ (fuzzyUpperApprox TNorm.drastic θ f x) := by
  have key := (neg_fuzzyUpperApprox_anImplication FuzzyNegation.standard.isFuzzyNegation
    involutive_standard isNegationDual_drastic_standard θ f).symm
  have hsf : (fun y ↦ FuzzyNegation.standard (f y)) = fun u ↦ σ (f u) :=
    funext fun u ↦ FuzzyNegation.standard_apply (f u)
  have hsF : (fun x ↦ FuzzyNegation.standard (fuzzyUpperApprox TNorm.drastic θ f x)) =
      fun x ↦ σ (fuzzyUpperApprox TNorm.drastic θ f x) :=
    funext fun x ↦ FuzzyNegation.standard_apply _
  rwa [hsf, hsF] at key

private lemma drasticImp_symm_right (x y : I) :
    drasticImp x (σ y) = σ (TNorm.drastic x y) := by
  dsimp only [drasticImp]
  rw [anImplication_apply, FuzzyNegation.standard_apply,
    isDualTSNorm_iff.mp isDualTSNorm_drastic, unitInterval.symm_symm, unitInterval.symm_symm]

/-- The drastic t-norm `TNorm.drastic` together with the $S$-implicator of `SNorm.drastic` and
`FuzzyNegation.standard` satisfies the literal un-repaired Condition `(ID)`. -/
theorem isLiteralConditionID_drastic :
    IsLiteralConditionID TNorm.drastic
      (anImplication SNorm.drastic FuzzyNegation.standard) := by
  rw [isLiteralConditionID_iff]
  exact Or.inr ⟨SNorm.drastic, FuzzyNegation.standard, involutive_standard,
    isNegationDual_drastic_standard, rfl⟩

/-- The drastic pair `(TNorm.drastic, anImplication SNorm.drastic FuzzyNegation.standard)` does not
satisfy the repaired Condition `(ID)` because `TNorm.drastic` is not left-continuous. -/
theorem not_isConditionID_drastic :
    ¬ IsConditionID TNorm.drastic
      (anImplication SNorm.drastic FuzzyNegation.standard) := by
  rw [isConditionID_iff]
  exact fun h ↦ TNorm.not_isLeftContinuous_drastic h.1

end DrasticDualityAndBlocks

noncomputable section IdempotenceCounterexample

private def idemBlock : Bool ⊕ ℕ → Bool
  | Sum.inl b => b
  | Sum.inr _ => true

private def idemRel : (Bool ⊕ ℕ) → (Bool ⊕ ℕ) → I := blockSimilarity idemBlock

private def idemSet : Bool ⊕ ℕ → I
  | Sum.inl _ => 0
  | Sum.inr n => seqApproachingOne n

private lemma fuzzyUpperApprox_idemSet_not_idem :
    fuzzyUpperApprox TNorm.drastic idemRel (fuzzyUpperApprox TNorm.drastic idemRel idemSet) ≠
      fuzzyUpperApprox TNorm.drastic idemRel idemSet := by
  intro heq
  have hF_false : fuzzyUpperApprox TNorm.drastic idemRel idemSet (Sum.inl false) = 0 := by
    rw [fuzzyUpperApprox_apply]
    refine le_antisymm (iSup_le ?_) (unitInterval.nonneg _)
    rintro (b | n)
    · dsimp only [idemSet]; rw [TNorm.zero_right]
    · dsimp only [idemSet]
      have hθ : idemRel (Sum.inl false) (Sum.inr n) < 1 := halfUnitInterval_lt_one
      rw [drastic_eq_zero_of_lt_one hθ (seqApproachingOne_lt_one n)]
  have hF_true : fuzzyUpperApprox TNorm.drastic idemRel idemSet (Sum.inl true) = 1 := by
    refine le_antisymm (unitInterval.le_one _) ?_
    rw [← iSup_seqApproachingOne]
    refine iSup_le fun n ↦ ?_
    have h1 : seqApproachingOne n =
        TNorm.drastic (idemRel (Sum.inl true) (Sum.inr n)) (idemSet (Sum.inr n)) := by
      change _ = TNorm.drastic 1 (seqApproachingOne n); rw [TNorm.one_left]
    exact h1.trans_le (apply_le_fuzzyUpperApprox TNorm.drastic idemRel idemSet
      (Sum.inl true) (Sum.inr n))
  have hFF_false : halfUnitInterval ≤ fuzzyUpperApprox TNorm.drastic idemRel
      (fuzzyUpperApprox TNorm.drastic idemRel idemSet) (Sum.inl false) := by
    have h1 : halfUnitInterval = TNorm.drastic (idemRel (Sum.inl false) (Sum.inl true))
        (fuzzyUpperApprox TNorm.drastic idemRel idemSet (Sum.inl true)) := by
      rw [hF_true]; change _ = TNorm.drastic halfUnitInterval 1; rw [TNorm.one_right]
    exact h1.trans_le (apply_le_fuzzyUpperApprox TNorm.drastic idemRel
      (fuzzyUpperApprox TNorm.drastic idemRel idemSet) (Sum.inl false) (Sum.inl true))
  rw [heq, hF_false] at hFF_false
  exact zero_lt_halfUnitInterval.not_ge hFF_false

/-- Under the literal un-repaired Condition `(ID)`, there exist a pair $(T, J)$, a fuzzy similarity
relation $\theta$ on `Bool ⊕ ℕ` with two-element range $\{1/2, 1\}$, and fuzzy sets $f, g$ for
which both $\overline{\theta}_T(\overline{\theta}_T(f)) = \overline{\theta}_T(f)$ and
$\underline{\theta}_J(\underline{\theta}_J(g)) = \underline{\theta}_J(g)$ fail. -/
theorem exists_literalConditionID_not_idem :
    ∃ (T : TNorm) (J : I → I → I) (θ : (Bool ⊕ ℕ) → (Bool ⊕ ℕ) → I)
      (f g : (Bool ⊕ ℕ) → I),
      IsLiteralConditionID T J ∧
        IsSimilarity θ ∧
        Set.range (Function.uncurry θ) = {halfUnitInterval, 1} ∧
        (Set.range (Function.uncurry θ)).Finite ∧
        fuzzyUpperApprox T θ (fuzzyUpperApprox T θ f) ≠ fuzzyUpperApprox T θ f ∧
        fuzzyLowerApprox J θ (fuzzyLowerApprox J θ g) ≠ fuzzyLowerApprox J θ g := by
  refine ⟨TNorm.drastic, drasticImp, idemRel, idemSet, fun u ↦ σ (idemSet u),
    isLiteralConditionID_drastic, isSimilarity_blockSimilarity idemBlock,
    range_blockSimilarity (u₀ := Sum.inl false) (v₀ := Sum.inl true) Bool.false_ne_true,
    finite_range_blockSimilarity idemBlock, fuzzyUpperApprox_idemSet_not_idem, ?_⟩
  intro hlow
  apply fuzzyUpperApprox_idemSet_not_idem
  rw [fuzzyLowerApprox_drasticImp_symm, fuzzyLowerApprox_drasticImp_symm] at hlow
  funext u
  exact unitInterval.symm_involutive.injective (congr_fun hlow u)

end IdempotenceCounterexample

noncomputable section QuasiorderCounterexample

private def prop1Block : Fin 3 ⊕ ℕ → Fin 3
  | Sum.inl i => i
  | Sum.inr _ => 2

private def prop1Rel : (Fin 3 ⊕ ℕ) → (Fin 3 ⊕ ℕ) → I := blockSimilarity prop1Block

private def prop1Set : Fin 3 ⊕ ℕ → I
  | Sum.inl i => if i = 1 then halfUnitInterval else 0
  | Sum.inr n => seqApproachingOne n

private abbrev prop1Upper : Fin 3 ⊕ ℕ → I :=
  fuzzyUpperApprox TNorm.drastic prop1Rel prop1Set

private lemma prop1Upper_inl_zero : prop1Upper (Sum.inl 0) = 0 := by
  dsimp only [prop1Upper]
  rw [fuzzyUpperApprox_apply]
  refine le_antisymm (iSup_le ?_) (unitInterval.nonneg _)
  rintro (i | n)
  · by_cases hi : i = 1
    · subst hi
      have hθ : prop1Rel (Sum.inl 0) (Sum.inl 1) < 1 := halfUnitInterval_lt_one
      have hf : prop1Set (Sum.inl 1) < 1 := halfUnitInterval_lt_one
      rw [drastic_eq_zero_of_lt_one hθ hf]
    · simp only [prop1Set, hi, ↓reduceIte, TNorm.zero_right, le_rfl]
  · dsimp only [prop1Set]
    have hθ : prop1Rel (Sum.inl 0) (Sum.inr n) < 1 := halfUnitInterval_lt_one
    rw [drastic_eq_zero_of_lt_one hθ (seqApproachingOne_lt_one n)]

private lemma prop1Upper_inl_one : prop1Upper (Sum.inl 1) = halfUnitInterval := by
  refine le_antisymm ?_ ?_
  · dsimp only [prop1Upper]
    rw [fuzzyUpperApprox_apply]
    refine iSup_le ?_
    rintro (i | n)
    · by_cases hi : i = 1
      · subst hi; change TNorm.drastic 1 halfUnitInterval ≤ halfUnitInterval; rw [TNorm.one_left]
      · simp only [prop1Set, hi, ↓reduceIte, TNorm.zero_right]
        exact unitInterval.nonneg _
    · dsimp only [prop1Set]
      have hθ : prop1Rel (Sum.inl 1) (Sum.inr n) < 1 := halfUnitInterval_lt_one
      rw [drastic_eq_zero_of_lt_one hθ (seqApproachingOne_lt_one n)]
      exact unitInterval.nonneg _
  · have h1 : halfUnitInterval =
        TNorm.drastic (prop1Rel (Sum.inl 1) (Sum.inl 1)) (prop1Set (Sum.inl 1)) := by
      change _ = TNorm.drastic 1 halfUnitInterval; rw [TNorm.one_left]
    exact h1.trans_le (apply_le_fuzzyUpperApprox TNorm.drastic prop1Rel prop1Set
      (Sum.inl 1) (Sum.inl 1))

private lemma prop1Upper_inl_two : prop1Upper (Sum.inl 2) = 1 := by
  refine le_antisymm (unitInterval.le_one _) ?_
  rw [← iSup_seqApproachingOne]
  refine iSup_le fun n ↦ ?_
  have h1 : seqApproachingOne n =
      TNorm.drastic (prop1Rel (Sum.inl 2) (Sum.inr n)) (prop1Set (Sum.inr n)) := by
    change _ = TNorm.drastic 1 (seqApproachingOne n); rw [TNorm.one_left]
  exact h1.trans_le (apply_le_fuzzyUpperApprox TNorm.drastic prop1Rel prop1Set
    (Sum.inl 2) (Sum.inr n))

private lemma not_isPreorder_prop1Upper :
    ¬ IsPreorder (Fin 3 ⊕ ℕ) (upperQuasiorder TNorm.drastic prop1Rel prop1Upper) := by
  have h01 : upperQuasiorder TNorm.drastic prop1Rel prop1Upper (Sum.inl 0) (Sum.inl 1) := by
    rw [upperQuasiorder_iff, prop1Upper_inl_zero, prop1Upper_inl_one]
    have hθ : prop1Rel (Sum.inl 0) (Sum.inl 1) < 1 := halfUnitInterval_lt_one
    exact (drastic_eq_zero_of_lt_one hθ halfUnitInterval_lt_one).symm
  have h12 : upperQuasiorder TNorm.drastic prop1Rel prop1Upper (Sum.inl 1) (Sum.inl 2) := by
    rw [upperQuasiorder_iff, prop1Upper_inl_one, prop1Upper_inl_two]
    change halfUnitInterval = TNorm.drastic halfUnitInterval 1; rw [TNorm.one_right]
  have hnot02 : ¬ upperQuasiorder TNorm.drastic prop1Rel prop1Upper (Sum.inl 0) (Sum.inl 2) := by
    rw [upperQuasiorder_iff, prop1Upper_inl_zero, prop1Upper_inl_two]
    change ¬ (0 : I) = TNorm.drastic halfUnitInterval 1
    rw [TNorm.one_right]; exact halfUnitInterval_ne_zero.symm
  exact fun hp ↦ hnot02 (hp.trans _ _ _ h01 h12)

/-- Under the literal un-repaired Condition `(ID)`, there exist a pair $(T, J)$, a finite-range
fuzzy similarity relation $\theta$ on `Fin 3 ⊕ ℕ`, and fuzzy sets $f, g$ such that for
$F = \overline{\theta}_T(f)$ and $G = \underline{\theta}_J(g)$, both the pointwise bounds
$F(a) \ge T(\theta(a, y), F(y))$ and $G(a) \le J(\theta(a, y), G(y))$ and the crisp quasiorder
properties of $R(F)$ and $\varrho(G)$ fail simultaneously. -/
theorem exists_literalConditionID_prop1_iii_counterexample :
    ∃ (T : TNorm) (J : I → I → I) (θ : (Fin 3 ⊕ ℕ) → (Fin 3 ⊕ ℕ) → I)
      (f g : (Fin 3 ⊕ ℕ) → I),
      IsLiteralConditionID T J ∧
        IsSimilarity θ ∧
        (Set.range (Function.uncurry θ)).Finite ∧
        (∃ a y, fuzzyUpperApprox T θ f a < T (θ a y) (fuzzyUpperApprox T θ f y)) ∧
        ¬ IsPreorder (Fin 3 ⊕ ℕ) (upperQuasiorder T θ (fuzzyUpperApprox T θ f)) ∧
        (∃ a y, J (θ a y) (fuzzyLowerApprox J θ g y) < fuzzyLowerApprox J θ g a) ∧
        ¬ IsPreorder (Fin 3 ⊕ ℕ) (lowerQuasiorder J θ (fuzzyLowerApprox J θ g)) := by
  have hG : fuzzyLowerApprox drasticImp prop1Rel (fun u ↦ σ (prop1Set u)) =
      fun u ↦ σ (prop1Upper u) := fuzzyLowerApprox_drasticImp_symm prop1Rel prop1Set
  have hup_lt : prop1Upper (Sum.inl 0) <
      TNorm.drastic (prop1Rel (Sum.inl 0) (Sum.inl 2)) (prop1Upper (Sum.inl 2)) := by
    rw [prop1Upper_inl_zero, prop1Upper_inl_two]
    change (0 : I) < TNorm.drastic halfUnitInterval 1
    rw [TNorm.one_right]; exact zero_lt_halfUnitInterval
  have hqo_eq : lowerQuasiorder drasticImp prop1Rel
      (fuzzyLowerApprox drasticImp prop1Rel (fun u ↦ σ (prop1Set u))) =
      upperQuasiorder TNorm.drastic prop1Rel prop1Upper := by
    rw [hG]
    funext a b
    simp only [lowerQuasiorder_iff, upperQuasiorder_iff, drasticImp_symm_right]
    exact propext unitInterval.symm_involutive.injective.eq_iff
  refine ⟨TNorm.drastic, drasticImp, prop1Rel, prop1Set, fun u ↦ σ (prop1Set u),
    isLiteralConditionID_drastic, isSimilarity_blockSimilarity prop1Block,
    finite_range_blockSimilarity prop1Block, ⟨Sum.inl 0, Sum.inl 2, hup_lt⟩,
    not_isPreorder_prop1Upper, ⟨Sum.inl 0, Sum.inl 2, ?_⟩, ?_⟩
  · rw [hG]; dsimp only; rw [drasticImp_symm_right]
    exact unitInterval.isStrictFuzzyNegation_symm.strictAnti hup_lt
  · rw [hqo_eq]; exact not_isPreorder_prop1Upper

end QuasiorderCounterexample

noncomputable section CompleteSublatticeCounterexample

private def boolSimRel : Bool → Bool → I := blockSimilarity id

private def boolFixSeq (n : ℕ) : Bool → I
  | false => 0
  | true => seqApproachingOne n

private lemma fuzzyUpperApprox_boolFixSeq (n : ℕ) :
    fuzzyUpperApprox TNorm.drastic boolSimRel (boolFixSeq n) = boolFixSeq n := by
  funext b; cases b
  · rw [fuzzyUpperApprox_apply]
    refine le_antisymm (iSup_le ?_) (unitInterval.nonneg _)
    rintro (_ | _)
    · dsimp only [boolFixSeq]; rw [TNorm.zero_right]
    · dsimp only [boolFixSeq]
      have hθ : boolSimRel false true < 1 := halfUnitInterval_lt_one
      rw [drastic_eq_zero_of_lt_one hθ (seqApproachingOne_lt_one n)]
  · refine le_antisymm ?_ ?_
    · rw [fuzzyUpperApprox_apply]
      refine iSup_le ?_
      rintro (_ | _)
      · dsimp only [boolFixSeq]; rw [TNorm.zero_right]; exact unitInterval.nonneg _
      · change TNorm.drastic 1 (seqApproachingOne n) ≤ seqApproachingOne n; rw [TNorm.one_left]
    · have h1 : seqApproachingOne n =
          TNorm.drastic (boolSimRel true true) (boolFixSeq n true) := by
        change _ = TNorm.drastic 1 (seqApproachingOne n); rw [TNorm.one_left]
      exact h1.trans_le (apply_le_fuzzyUpperApprox TNorm.drastic boolSimRel
        (boolFixSeq n) true true)

private lemma fuzzyUpperApprox_iSup_boolFixSeq_ne :
    fuzzyUpperApprox TNorm.drastic boolSimRel (⨆ n, boolFixSeq n) ≠ ⨆ n, boolFixSeq n := by
  intro heq
  have hsup_false : (⨆ n, boolFixSeq n) false = 0 := by
    rw [iSup_apply]
    exact le_antisymm (iSup_le fun _ ↦ le_rfl) (unitInterval.nonneg _)
  have hsup_true : (⨆ n, boolFixSeq n) true = 1 := by rw [iSup_apply]; exact iSup_seqApproachingOne
  have hle : halfUnitInterval ≤
      fuzzyUpperApprox TNorm.drastic boolSimRel (⨆ n, boolFixSeq n) false := by
    have h1 : halfUnitInterval =
        TNorm.drastic (boolSimRel false true) ((⨆ n, boolFixSeq n) true) := by
      rw [hsup_true]; change _ = TNorm.drastic halfUnitInterval 1; rw [TNorm.one_right]
    exact h1.trans_le (apply_le_fuzzyUpperApprox TNorm.drastic boolSimRel
      (⨆ n, boolFixSeq n) false true)
  rw [heq, hsup_false] at hle
  exact zero_lt_halfUnitInterval.not_ge hle

/-- Under the literal un-repaired Condition `(ID)` on the finite two-element universe `Bool` and
$L = [0, 1]$, there exist a pair $(T, J)$, a finite-range fuzzy similarity relation $\theta$, a
sequence of upper fixed points $(f_n)$ whose supremum is not a fixed point of
$\overline{\theta}_T$, and a sequence of lower fixed points $(g_n)$ whose infimum is not a fixed
point of $\underline{\theta}_J$. -/
theorem exists_literalConditionID_completesubl_counterexample :
    ∃ (T : TNorm) (J : I → I → I) (θ : Bool → Bool → I) (f g : ℕ → Bool → I),
      IsLiteralConditionID T J ∧
        IsSimilarity θ ∧
        (Set.range (Function.uncurry θ)).Finite ∧
        (∀ n, fuzzyUpperApprox T θ (f n) = f n) ∧
        fuzzyUpperApprox T θ (⨆ n, f n) ≠ ⨆ n, f n ∧
        (∀ n, fuzzyLowerApprox J θ (g n) = g n) ∧
        fuzzyLowerApprox J θ (⨅ n, g n) ≠ ⨅ n, g n := by
  let g : ℕ → Bool → I := fun n b ↦ σ (boolFixSeq n b)
  refine ⟨TNorm.drastic, drasticImp, boolSimRel, boolFixSeq, g, isLiteralConditionID_drastic,
    isSimilarity_blockSimilarity id, finite_range_blockSimilarity id,
    fuzzyUpperApprox_boolFixSeq, fuzzyUpperApprox_iSup_boolFixSeq_ne, ?_, ?_⟩
  · intro n
    change fuzzyLowerApprox drasticImp boolSimRel (fun b ↦ σ (boolFixSeq n b)) = g n
    rw [fuzzyLowerApprox_drasticImp_symm, fuzzyUpperApprox_boolFixSeq]
  · intro hinf
    apply fuzzyUpperApprox_iSup_boolFixSeq_ne
    have hgi : (⨅ n, g n) = fun b ↦ σ ((⨆ n, boolFixSeq n) b) := by
      funext b
      simp only [iInf_apply, iSup_apply, g]
      exact (map_iSup_of_involutive unitInterval.isFuzzyNegation_symm
        unitInterval.symm_involutive (fun n ↦ boolFixSeq n b)).symm
    rw [hgi, fuzzyLowerApprox_drasticImp_symm] at hinf
    funext b
    exact unitInterval.symm_involutive.injective (congr_fun hinf b)

end CompleteSublatticeCounterexample

noncomputable section NonreflexiveCounterexample

private lemma product_resid_half_quarter :
    TNorm.product.resid halfUnitInterval quarterUnitInterval = halfUnitInterval := by
  refine le_antisymm ?_ ?_
  · have hm := TNorm.isResiduated_product.mul_resid_le halfUnitInterval quarterUnitInterval
    rw [← Subtype.coe_le_coe, TNorm.coe_product, coe_halfUnitInterval,
      coe_quarterUnitInterval] at hm
    rw [← Subtype.coe_le_coe, coe_halfUnitInterval]
    linarith
  · refine TNorm.product.le_resid_of_mul_le ?_
    rw [← Subtype.coe_le_coe, TNorm.coe_product, coe_halfUnitInterval, coe_quarterUnitInterval]
    norm_num

/-- Even under the repaired Condition `(ID)`, dropping reflexivity from $\theta$ while retaining
symmetry and $T$-transitivity causes both $\overline{\theta}_T$ and $\underline{\theta}_J$ to fail
idempotence on `Unit` for `T = TNorm.product` and `J = TNorm.product.resid`. -/
theorem exists_conditionID_nonreflexive_not_idem :
    ∃ (T : TNorm) (J : I → I → I) (θ : Unit → Unit → I) (f g : Unit → I),
      IsConditionID T J ∧
        IsFuzzySymmetric θ ∧
        IsTTransitive T θ ∧
        ¬ IsFuzzyReflexive θ ∧
        fuzzyUpperApprox T θ (fuzzyUpperApprox T θ f) ≠ fuzzyUpperApprox T θ f ∧
        fuzzyLowerApprox J θ (fuzzyLowerApprox J θ g) ≠ fuzzyLowerApprox J θ g := by
  let θ : Unit → Unit → I := fun _ _ ↦ halfUnitInterval
  let f : Unit → I := fun _ ↦ 1
  let g : Unit → I := fun _ ↦ quarterUnitInterval
  refine ⟨TNorm.product, TNorm.product.resid, θ, f, g, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isConditionID_iff]; exact ⟨TNorm.isLeftContinuous_product, Or.inl rfl⟩
  · rw [isFuzzySymmetric_iff]; exact fun _ _ ↦ rfl
  · rw [isTTransitive_iff]
    intro _ _ _
    rw [← Subtype.coe_le_coe, TNorm.coe_product, coe_halfUnitInterval]
    norm_num
  · rw [isFuzzyReflexive_iff]; exact fun h ↦ halfUnitInterval_ne_one (h ())
  · intro heq
    have h := congr_arg Subtype.val (congr_fun heq ())
    simp only [fuzzyUpperApprox_apply, ciSup_unique, TNorm.coe_product, coe_halfUnitInterval,
      Set.Icc.coe_one, f, θ] at h
    norm_num at h
  · intro heq
    have h := congr_fun heq ()
    simp only [fuzzyLowerApprox_apply, ciInf_unique, g, θ, product_resid_half_quarter,
      TNorm.isResiduated_product.resid_self] at h
    exact halfUnitInterval_ne_one.symm h

end NonreflexiveCounterexample

end Papers.arxiv_2309_04280
