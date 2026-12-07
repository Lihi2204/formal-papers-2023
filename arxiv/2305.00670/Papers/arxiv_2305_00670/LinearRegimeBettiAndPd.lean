module


/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiawen Shan, Dancheng Lu, "Regularity of
   powers of path ideals of line graphs", arXiv:2305.00670, https://arxiv.org/abs/2305.00670,
   DOI: https://doi.org/10.1080/00927872.2024.2367170. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import Papers.arxiv_2305_00670.Defs
public import Papers.arxiv_2305_00670.LinePathIdeal
public import Papers.arxiv_2305_00670.BaseCaseAndPowerColon
public import Papers.arxiv_2305_00670.LinearQuotientsAndResolution

/-!
# Linear-Regime Regularity, Betti Numbers, and Projective Dimension (`t ≤ n ≤ 2 * t`)

Formalizes the linear-regime (`1 ≤ t ≤ n ≤ 2 * t`) homological invariants and witnesses for
powers `((SimpleGraph.pathGraph n).pathIdeal K t) ^ s` over a field `K` from Section 2 of
Jiawen Shan and Dancheng Lu, *Regularity of powers of path ideals of line graphs*
(`arXiv:2305.00670v3`, `main.tex`; published version DOI
`10.1080/00927872.2024.2367170`), under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

* `polyReg_ofIdealObj_pathIdeal_pathGraph_pow_of_le_two_mul` and
  `polyReg_quotient_pathIdeal_pathGraph_pow_of_le_two_mul` (Corollary `\label{3.2}`,
  `main.tex:220-222`): Castelnuovo–Mumford regularity `s * t` of `I_t(L_n)^s` and `t * s - 1` of
  `R / I_t(L_n)^s` for `1 ≤ t ≤ n ≤ 2 * t`.
* `card_pathPowColonVars_fiber` and `totalBetti_and_polyBetti_pathIdeal_pathGraph_pow`
  (Corollary 2.4 part 1, `main.tex:227-228`): fiber counts `(n - t).choose k * s.choose k` and
  explicit total/graded Betti numbers
  `∑ k ∈ Finset.Icc i (n - t), (n - t).choose k * s.choose k * k.choose i`.
* `polyPd_ofIdealObj_pathIdeal_pathGraph_pow` and `polyPd_quotient_pathIdeal_pathGraph_pow`
  (Corollary 2.4 part 2, `main.tex:230`): projective dimension `min (n - t) s` of `I_t(L_n)^s`
  and `min (n - t + 1) (s + 1)` of `R / I_t(L_n)^s`.
* `witness_pathIdeal_pathGraph_four_three_sq_rat` and
  `witness_not_quasiLinear_pathIdeal_pathGraph_five_two_sq_rat`: positive and sharpness witnesses
  over `ℚ`.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2305_00670

attribute [local instance] TauCeti.mvPolynomialGradedAlgebra

/-! ### 1. Regularity, Betti Numbers, and Projective Dimension (`t ≤ n ≤ 2 * t`) -/

section HomologicalInvariants

/-- Over a field `K`, when `1 ≤ t ≤ n` and `n ≤ 2 * t`, the graded ideal module of
`((SimpleGraph.pathGraph n).pathIdeal K t) ^ s` has Castelnuovo–Mumford regularity `s * t`. -/
theorem polyReg_ofIdealObj_pathIdeal_pathGraph_pow_of_le_two_mul (K : Type) [Field K]
    {n t : ℕ} (ht1 : 1 ≤ t) (ht : t ≤ n) (hn : n ≤ 2 * t) (s : ℕ) :
    TauCeti.polyReg
      (TauCeti.ofIdealObj (Fin n) K (((SimpleGraph.pathGraph n).pathIdeal K t) ^ s)
        (isHomogeneous_mvPolynomialGrade_pathIdeal_pow K (SimpleGraph.pathGraph n) t s)) =
      (((s * t : ℕ) : ℤ) : WithBot ℤ) := by
  let I := ((SimpleGraph.pathGraph n).pathIdeal K t) ^ s
  let hI := isHomogeneous_mvPolynomialGrade_pathIdeal_pow K (SimpleGraph.pathGraph n) t s
  have hIbot : I ≠ ⊥ := pathIdeal_pathGraph_pow_ne_bot K ht1 ht s
  have : Nontrivial (TauCeti.ofIdealObj (Fin n) K I hI) := nontrivial_iff.mpr <| by
    obtain ⟨f, hfI, hf0⟩ : ∃ f ∈ I, f ≠ 0 := by_contra fun h ↦ by
      push Not at h
      exact hIbot ((Submodule.eq_bot_iff _).mpr h)
    exact ⟨⟨f, hfI⟩, 0, fun heq ↦ hf0 (congrArg Subtype.val heq)⟩
  exact TauCeti.polyReg_eq_of_isLinearResolution
    (isLinearResolution_pathIdeal_pathGraph_pow K ht1 ht hn s)

/-- Over a field `K`, when `1 ≤ t ≤ n`, `n ≤ 2 * t`, and `1 ≤ s`, the graded quotient
`MvPolynomial (Fin n) K ⧸ ((SimpleGraph.pathGraph n).pathIdeal K t) ^ s` has
Castelnuovo–Mumford regularity `t * s - 1`. -/
theorem polyReg_quotient_pathIdeal_pathGraph_pow_of_le_two_mul (K : Type) [Field K]
    {n t s : ℕ} (ht1 : 1 ≤ t) (ht : t ≤ n) (hn : n ≤ 2 * t) (hs : 1 ≤ s) :
    TauCeti.polyReg
      (TauCeti.quotientIdealObj (Fin n) K (((SimpleGraph.pathGraph n).pathIdeal K t) ^ s)
        (isHomogeneous_mvPolynomialGrade_pathIdeal_pow K (SimpleGraph.pathGraph n) t s)) =
      (((t : ℤ) * (s : ℤ) - 1 : ℤ) : WithBot ℤ) := by
  let hI := isHomogeneous_mvPolynomialGrade_pathIdeal_pow K (SimpleGraph.pathGraph n) t s
  have hadd := TauCeti.polyReg_quotientIdealObj_add_one hI
    (pathIdeal_pathGraph_pow_ne_bot K ht1 ht s)
    (pathIdeal_pow_ne_top K (SimpleGraph.pathGraph n) t hs)
  rw [polyReg_ofIdealObj_pathIdeal_pathGraph_pow_of_le_two_mul K ht1 ht hn s] at hadd
  cases hq : TauCeti.polyReg (TauCeti.quotientIdealObj (Fin n) K
      (((SimpleGraph.pathGraph n).pathIdeal K t) ^ s) hI) with
  | bot =>
    rw [hq, WithBot.bot_add] at hadd
    exact absurd hadd WithBot.bot_ne_coe
  | coe c =>
    rw [hq, ← WithBot.coe_one, ← WithBot.coe_add, WithBot.coe_eq_coe] at hadd
    exact WithBot.coe_eq_coe.mpr (by push_cast at hadd; linarith)

private lemma sum_range_choose_eq (s k : ℕ) :
    (∑ r ∈ Finset.range s, r.choose k) = s.choose (k + 1) := by
  induction s with
  | zero => simp
  | succ s ih => rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ, add_comm]

private def posTailCount (m : ℕ) (a : Fin (m + 1) → ℕ) : ℕ :=
  (Finset.univ.filter fun j : Fin m ↦ 0 < a j.succ).card

private lemma posTailCount_snoc (m : ℕ) (b : Fin (m + 1) → ℕ) (c : ℕ) :
    posTailCount (m + 1) (Fin.snoc b c) = posTailCount m b + if 0 < c then 1 else 0 := by
  dsimp only [posTailCount]
  have huniv : (Finset.univ : Finset (Fin (m + 1))) =
      insert (Fin.last m) (Finset.univ.map Fin.castSuccEmb) := by
    ext j
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_map, Fin.castSuccEmb_apply,
      true_and, true_iff]
    rcases Fin.eq_castSucc_or_eq_last j with ⟨r, rfl⟩ | rfl
    · exact Or.inr ⟨r, rfl⟩
    · exact Or.inl rfl
  have hnotMem : Fin.last m ∉ (Finset.univ : Finset (Fin m)).map Fin.castSuccEmb := by
    simp only [Finset.mem_map, Finset.mem_univ, Fin.castSuccEmb_apply, true_and, not_exists]
    intro r hr
    exact (Fin.castSucc_lt_last r).ne hr
  rw [huniv, Finset.filter_insert]
  have hlast : (@Fin.snoc (m + 1) (fun _ ↦ ℕ) b c) (Fin.last m).succ = c := by
    rw [Fin.succ_last]
    exact @Fin.snoc_last (m + 1) (fun _ ↦ ℕ) c b
  have hmap : ((Finset.univ.map Fin.castSuccEmb).filter
      fun j : Fin (m + 1) ↦ 0 < (@Fin.snoc (m + 1) (fun _ ↦ ℕ) b c) j.succ).card =
      (Finset.univ.filter fun r : Fin m ↦ 0 < b r.succ).card := by
    rw [Finset.filter_map, Finset.card_map]
    congr 1
    ext r
    simp only [Function.comp_apply, Fin.castSuccEmb_apply, ← Fin.castSucc_succ,
      @Fin.snoc_castSucc (m + 1) (fun _ ↦ ℕ)]
  rw [hlast]
  split_ifs with hc
  · rw [Finset.card_insert_of_notMem (fun h ↦ hnotMem (Finset.filter_subset _ _ h)), hmap]
  · rw [hmap, add_zero]

private lemma card_weakCompositions_filter_posTailCount_last_zero (m s k : ℕ) :
    (((Finset.CountingToolbox.weakCompositions (m + 2) s).filter
        fun a ↦ posTailCount (m + 1) a = k).filter
      fun a ↦ a (Fin.last (m + 1)) = 0).card =
      ((Finset.CountingToolbox.weakCompositions (m + 1) s).filter
        fun b ↦ posTailCount m b = k).card := by
  refine Finset.card_bij (fun a _ ↦ Fin.init a) ?_ ?_ ?_
  · intro a ha
    rw [Finset.mem_filter, Finset.mem_filter, Finset.CountingToolbox.mem_weakCompositions] at ha
    obtain ⟨⟨hasum, hacnt⟩, ha0⟩ := ha
    rw [Fin.sum_univ_castSucc, ha0, add_zero] at hasum
    have hcnt := posTailCount_snoc m (Fin.init a) (a (Fin.last (m + 1)))
    rw [Fin.snoc_init_self, ha0, ite_eq_right_iff.mpr (fun h ↦ by omega), add_zero] at hcnt
    exact Finset.mem_filter.mpr
      ⟨Finset.CountingToolbox.mem_weakCompositions.mpr hasum, hcnt.symm.trans hacnt⟩
  · intro a₁ ha₁ a₂ ha₂ hinit
    rw [← Fin.snoc_init_self a₁, ← Fin.snoc_init_self a₂, hinit,
      (Finset.mem_filter.mp ha₁).2, (Finset.mem_filter.mp ha₂).2]
  · intro b hb
    rw [Finset.mem_filter, Finset.CountingToolbox.mem_weakCompositions] at hb
    refine ⟨@Fin.snoc (m + 1) (fun _ ↦ ℕ) b 0,
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, ?_⟩, by simp⟩,
      @Fin.init_snoc (m + 1) (fun _ ↦ ℕ) 0 b⟩
    · rw [Finset.CountingToolbox.mem_weakCompositions, Fin.sum_univ_castSucc]
      simp [Fin.snoc_castSucc, hb.1]
    · rw [posTailCount_snoc, hb.2]; simp

private lemma card_weakCompositions_filter_posTailCount (m s k : ℕ) :
    ((Finset.CountingToolbox.weakCompositions (m + 1) s).filter
      fun a ↦ posTailCount m a = k).card = m.choose k * s.choose k := by
  induction m generalizing s k with
  | zero =>
    rw [weakCompositions_one_left]
    have h0 : posTailCount 0 (fun _ : Fin 1 ↦ s) = 0 := by simp [posTailCount]
    cases k with
    | zero =>
      rw [Finset.filter_singleton, ite_eq_left_iff.mpr (fun h ↦ False.elim (h h0)),
        Finset.card_singleton]
      simp
    | succ k' =>
      rw [Finset.filter_singleton, ite_eq_right_iff.mpr (fun h ↦ by omega), Finset.card_empty]
      simp
  | succ m ih =>
    let F := (Finset.CountingToolbox.weakCompositions (m + 2) s).filter
      fun a ↦ posTailCount (m + 1) a = k
    change F.card = (m + 1).choose k * s.choose k
    cases k with
    | zero =>
      have heq : F = F.filter (fun a ↦ a (Fin.last (m + 1)) = 0) := by
        symm; refine Finset.filter_true_of_mem fun a ha ↦ ?_
        have hcnt := posTailCount_snoc m (Fin.init a) (a (Fin.last (m + 1)))
        rw [Fin.snoc_init_self, (Finset.mem_filter.mp ha).2] at hcnt
        by_contra hc
        rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h (Nat.pos_of_ne_zero hc)))] at hcnt
        omega
      rw [heq, card_weakCompositions_filter_posTailCount_last_zero m s 0, ih s 0]; simp
    | succ k' =>
      let F₀ := F.filter fun a ↦ a (Fin.last (m + 1)) = 0
      let F₁ := F.filter fun a ↦ ¬ a (Fin.last (m + 1)) = 0
      have hsplit : F.card = F₀.card + F₁.card :=
        (Finset.card_filter_add_card_filter_not _).symm
      have hF₀ : F₀.card = m.choose (k' + 1) * s.choose (k' + 1) := by
        rw [card_weakCompositions_filter_posTailCount_last_zero m s (k' + 1), ih s (k' + 1)]
      let S_pos := (Finset.range s).sigma fun r ↦
        (Finset.CountingToolbox.weakCompositions (m + 1) r).filter fun b ↦ posTailCount m b = k'
      have hF₁ : F₁.card = S_pos.card := by
        refine Finset.card_bij (fun a _ ↦ ⟨s - a (Fin.last (m + 1)), Fin.init a⟩) ?_ ?_ ?_
        · intro a ha
          rw [Finset.mem_filter, Finset.mem_filter,
            Finset.CountingToolbox.mem_weakCompositions] at ha
          obtain ⟨⟨hasum, hacnt⟩, hane0⟩ := ha
          rw [Fin.sum_univ_castSucc] at hasum
          have hcnt := posTailCount_snoc m (Fin.init a) (a (Fin.last (m + 1)))
          rw [Fin.snoc_init_self,
            ite_eq_left_iff.mpr (fun h ↦ False.elim (h (Nat.pos_of_ne_zero hane0)))] at hcnt
          rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter,
            Finset.CountingToolbox.mem_weakCompositions]
          dsimp only
          exact ⟨by omega, ⟨by change (∑ i : Fin (m + 1), a i.castSucc) = _; omega, by omega⟩⟩
        · intro a₁ ha₁ a₂ ha₂ heq
          rw [Finset.mem_filter, Finset.mem_filter,
            Finset.CountingToolbox.mem_weakCompositions] at ha₁ ha₂
          have hfst : s - a₁ (Fin.last (m + 1)) = s - a₂ (Fin.last (m + 1)) :=
            congrArg Sigma.fst heq
          have hsnd : Fin.init a₁ = Fin.init a₂ := eq_of_heq (Sigma.ext_iff.mp heq).2
          have hle1 : a₁ (Fin.last (m + 1)) ≤ s :=
            (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _)).trans_eq ha₁.1.1
          have hle2 : a₂ (Fin.last (m + 1)) ≤ s :=
            (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _)).trans_eq ha₂.1.1
          have hlast : a₁ (Fin.last (m + 1)) = a₂ (Fin.last (m + 1)) := by omega
          rw [← Fin.snoc_init_self a₁, ← Fin.snoc_init_self a₂, hsnd, hlast]
        · rintro ⟨r, b⟩ hrb
          rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter,
            Finset.CountingToolbox.mem_weakCompositions] at hrb
          dsimp only at hrb; obtain ⟨hr, hbsum, hbcnt⟩ := hrb
          refine ⟨@Fin.snoc (m + 1) (fun _ ↦ ℕ) b (s - r),
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩
          · rw [Finset.CountingToolbox.mem_weakCompositions, Fin.sum_univ_castSucc]
            simp only [@Fin.snoc_castSucc (m + 1) (fun _ ↦ ℕ),
              @Fin.snoc_last (m + 1) (fun _ ↦ ℕ)]
            omega
          · rw [posTailCount_snoc, hbcnt, ite_eq_left_iff.mpr (fun h ↦ by omega)]
          · rw [@Fin.snoc_last (m + 1) (fun _ ↦ ℕ)]; omega
          · refine Sigma.ext ?_ (heq_of_eq (@Fin.init_snoc (m + 1) (fun _ ↦ ℕ) (s - r) b))
            dsimp only; rw [@Fin.snoc_last (m + 1) (fun _ ↦ ℕ)]; omega
      have hS_pos : S_pos.card = m.choose k' * s.choose (k' + 1) := by
        rw [Finset.card_sigma, Finset.sum_congr rfl (fun r _ ↦ ih r k'),
          ← Finset.mul_sum, sum_range_choose_eq]
      rw [hsplit, hF₀, hF₁, hS_pos, ← Nat.add_mul, Nat.add_comm (m.choose (k' + 1)),
        ← Nat.choose_succ_succ]

/-- For `t ≤ n` and any `s, k : ℕ`, the number of weak compositions
`a ∈ Finset.CountingToolbox.weakCompositions (n - t + 1) s` whose colon-variable set
`pathPowColonVars ht a` has cardinality `k` equals `(n - t).choose k * s.choose k`. -/
theorem card_pathPowColonVars_fiber {n t : ℕ} (ht : t ≤ n) (s k : ℕ) :
    ((Finset.CountingToolbox.weakCompositions (n - t + 1) s).filter
      fun a ↦ (pathPowColonVars ht a).card = k).card =
      (n - t).choose k * s.choose k := by
  simp_rw [card_pathPowColonVars ht]
  exact card_weakCompositions_filter_posTailCount (n - t) s k

/-- Over a field `K`, when `1 ≤ t ≤ n` and `n ≤ 2 * t`, for every `s : ℕ` and every homological
degree `i : ℕ`, the total and graded Betti numbers of
`((SimpleGraph.pathGraph n).pathIdeal K t) ^ s` satisfy
`totalBetti (I ^ s) i = polyBetti (I ^ s) i (i + s * t)` and equal
`∑ k ∈ Finset.Icc i (n - t), (n - t).choose k * s.choose k * k.choose i`. -/
theorem totalBetti_and_polyBetti_pathIdeal_pathGraph_pow (K : Type) [Field K] {n t : ℕ}
    (ht1 : 1 ≤ t) (ht : t ≤ n) (hn : n ≤ 2 * t) (s i : ℕ) :
    TauCeti.totalBetti
        (TauCeti.ofIdealObj (Fin n) K (((SimpleGraph.pathGraph n).pathIdeal K t) ^ s)
          (isHomogeneous_mvPolynomialGrade_pathIdeal_pow K (SimpleGraph.pathGraph n) t s)) i =
      TauCeti.polyBetti
        (TauCeti.ofIdealObj (Fin n) K (((SimpleGraph.pathGraph n).pathIdeal K t) ^ s)
          (isHomogeneous_mvPolynomialGrade_pathIdeal_pow K (SimpleGraph.pathGraph n) t s))
        i ((i + s * t : ℕ) : ℤ) ∧
      TauCeti.polyBetti
        (TauCeti.ofIdealObj (Fin n) K (((SimpleGraph.pathGraph n).pathIdeal K t) ^ s)
          (isHomogeneous_mvPolynomialGrade_pathIdeal_pow K (SimpleGraph.pathGraph n) t s))
        i ((i + s * t : ℕ) : ℤ) =
        ∑ k ∈ Finset.Icc i (n - t), (n - t).choose k * s.choose k * k.choose i := by
  let hI := isHomogeneous_mvPolynomialGrade_pathIdeal_pow K (SimpleGraph.pathGraph n) t s
  have hdeg : ∀ j : Fin (Finset.CountingToolbox.weakCompositions (n - t + 1) s).card,
      (pathSegmentPowExp ht (pathPowOrderEnum n t s j)).degree = s * t := fun j ↦ by
    rw [pathSegmentPowExp_degree, sum_pathPowOrderEnum]
  obtain ⟨hlin, hpoly, htot⟩ := TauCeti.herzog_hibi_linearQuotients
    (hasLinearQuotientsSeq_pathIdeal_pathGraph_pow K ht1 ht hn s) hdeg hI
  have hshift : ((i + s * t : ℕ) : ℤ) = ((s * t : ℕ) : ℤ) + (i : ℤ) := by
    push_cast
    ring
  rw [hshift, htot i, hpoly i]
  refine ⟨rfl, ?_⟩
  have himg : (∑ j : Fin (Finset.CountingToolbox.weakCompositions (n - t + 1) s).card,
        (pathPowColonVars ht (pathPowOrderEnum n t s j)).card.choose i) =
      ∑ a ∈ Finset.CountingToolbox.weakCompositions (n - t + 1) s,
        (pathPowColonVars ht a).card.choose i := by
    refine Finset.sum_bij (fun j _ ↦ pathPowOrderEnum n t s j)
      (fun j _ ↦ mem_weakCompositions_pathPowOrderEnum n t s j)
      (fun _ _ _ _ h ↦ pathPowOrderEnum_injective n t s h)
      (fun a ha ↦ ?_) (fun _ _ ↦ rfl)
    have ha' : a ∈ Set.range (pathPowOrderEnum n t s) := by
      rw [range_pathPowOrderEnum]
      exact ha
    obtain ⟨j, rfl⟩ := ha'
    exact ⟨j, Finset.mem_univ j, rfl⟩
  rw [himg]
  have hmaps : ∀ a ∈ Finset.CountingToolbox.weakCompositions (n - t + 1) s,
      (pathPowColonVars ht a).card ∈ Finset.range (n - t + 1) := fun a _ ↦ by
    rw [Finset.mem_range, card_pathPowColonVars]
    have hle : (Finset.univ.filter fun j : Fin (n - t) ↦ 0 < a j.succ).card ≤
        (Finset.univ : Finset (Fin (n - t))).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    rw [Finset.card_fin] at hle
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfib : (∑ k ∈ Finset.range (n - t + 1),
        ∑ a ∈ (Finset.CountingToolbox.weakCompositions (n - t + 1) s).filter
            (fun a ↦ (pathPowColonVars ht a).card = k),
          (pathPowColonVars ht a).card.choose i) =
      ∑ k ∈ Finset.range (n - t + 1), (n - t).choose k * s.choose k * k.choose i := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hc : (∑ a ∈ (Finset.CountingToolbox.weakCompositions (n - t + 1) s).filter
          (fun a ↦ (pathPowColonVars ht a).card = k),
        (pathPowColonVars ht a).card.choose i) =
        ((Finset.CountingToolbox.weakCompositions (n - t + 1) s).filter
          (fun a ↦ (pathPowColonVars ht a).card = k)).card * k.choose i := by
      trans ∑ x ∈ (Finset.CountingToolbox.weakCompositions (n - t + 1) s).filter
          (fun a ↦ (pathPowColonVars ht a).card = k), k.choose i
      · refine Finset.sum_congr rfl fun a ha ↦ ?_
        rw [(Finset.mem_filter.mp ha).2]
      · simp
    rw [hc, card_pathPowColonVars_fiber ht s k]
  rw [hfib]
  by_cases hi_le : i ≤ n - t
  · symm
    refine Finset.sum_subset ?_ fun k hk hnot ↦ ?_
    · intro k hk
      rw [Finset.mem_Icc] at hk
      rw [Finset.mem_range]
      omega
    · rw [Finset.mem_range] at hk
      rw [Finset.mem_Icc] at hnot
      have hlt : k < i := by omega
      rw [Nat.choose_eq_zero_of_lt hlt, mul_zero]
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    rw [Nat.choose_eq_zero_of_lt (by omega : k < i), mul_zero]

/-- Over a field `K`, when `1 ≤ t ≤ n` and `n ≤ 2 * t`, the projective dimension of the graded
ideal module of `((SimpleGraph.pathGraph n).pathIdeal K t) ^ s` equals `min (n - t) s`. -/
theorem polyPd_ofIdealObj_pathIdeal_pathGraph_pow (K : Type) [Field K] {n t : ℕ}
    (ht1 : 1 ≤ t) (ht : t ≤ n) (hn : n ≤ 2 * t) (s : ℕ) :
    TauCeti.polyPd
      (TauCeti.ofIdealObj (Fin n) K (((SimpleGraph.pathGraph n).pathIdeal K t) ^ s)
        (isHomogeneous_mvPolynomialGrade_pathIdeal_pow K (SimpleGraph.pathGraph n) t s)) =
      ((min (n - t) s : ℕ) : WithBot ℕ) := by
  let hI := isHomogeneous_mvPolynomialGrade_pathIdeal_pow K (SimpleGraph.pathGraph n) t s
  let M := TauCeti.ofIdealObj (Fin n) K (((SimpleGraph.pathGraph n).pathIdeal K t) ^ s) hI
  let p := min (n - t) s
  rw [TauCeti.polyPd_eq_iff_totalBetti M p]
  refine ⟨?_, fun i hi ↦ ?_⟩
  · obtain ⟨h1, h2⟩ := totalBetti_and_polyBetti_pathIdeal_pathGraph_pow K ht1 ht hn s p
    rw [h1, h2]
    have hp_mem : p ∈ Finset.Icc p (n - t) := Finset.mem_Icc.mpr ⟨le_rfl, min_le_left _ _⟩
    have hpos : 0 < (n - t).choose p * s.choose p * p.choose p := by
      rw [Nat.choose_self, mul_one]
      exact Nat.mul_pos (Nat.choose_pos (min_le_left _ _)) (Nat.choose_pos (min_le_right _ _))
    have hle := Finset.single_le_sum
      (f := fun k ↦ (n - t).choose k * s.choose k * k.choose p)
      (fun _ _ ↦ Nat.zero_le _) hp_mem
    omega
  · obtain ⟨h1, h2⟩ := totalBetti_and_polyBetti_pathIdeal_pathGraph_pow K ht1 ht hn s i
    rw [h1, h2]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    have hsk : s < k := by dsimp [p] at hi; omega
    rw [Nat.choose_eq_zero_of_lt hsk, mul_zero, zero_mul]

/-- Over a field `K`, when `1 ≤ t ≤ n`, `n ≤ 2 * t`, and `1 ≤ s`, the projective dimension of the
graded quotient `MvPolynomial (Fin n) K ⧸ ((SimpleGraph.pathGraph n).pathIdeal K t) ^ s` equals
`min (n - t + 1) (s + 1)`. -/
theorem polyPd_quotient_pathIdeal_pathGraph_pow (K : Type) [Field K] {n t s : ℕ}
    (ht1 : 1 ≤ t) (ht : t ≤ n) (hn : n ≤ 2 * t) (hs : 1 ≤ s) :
    TauCeti.polyPd
      (TauCeti.quotientIdealObj (Fin n) K (((SimpleGraph.pathGraph n).pathIdeal K t) ^ s)
        (isHomogeneous_mvPolynomialGrade_pathIdeal_pow K (SimpleGraph.pathGraph n) t s)) =
      ((min (n - t + 1) (s + 1) : ℕ) : WithBot ℕ) := by
  rw [← TauCeti.polyPd_ofIdealObj_add_one _
      (pathIdeal_pathGraph_pow_ne_bot K ht1 ht s)
      (pathIdeal_pow_ne_top K (SimpleGraph.pathGraph n) t hs),
    polyPd_ofIdealObj_pathIdeal_pathGraph_pow K ht1 ht hn s]
  have hmin : min (n - t) s + 1 = min (n - t + 1) (s + 1) := by
    simp only [min_def]
    split_ifs <;> omega
  exact (WithBot.coe_add (min (n - t) s) 1).symm.trans (WithBot.coe_eq_coe.mpr hmin)

end HomologicalInvariants

/-! ### 2. Domain-Authentic Witnesses over `ℚ` -/

section Witnesses

/-- Positive intended-domain check on `((SimpleGraph.pathGraph 4).pathIdeal ℚ 3) ^ 2`
(`n = 4, t = 3, s = 2`, satisfying `2 ≤ t ≤ n ≤ 2 * t`): verifies `HasLinearQuotients`,
`6`-linear resolution, `IsQuasiLinear`, `polyReg (R / I ^ 2) = 5`, `totalBetti (I ^ 2) 0 = 3`,
`totalBetti (I ^ 2) 1 = 2`, `totalBetti (I ^ 2) 2 = 0`, and `polyPd (R / I ^ 2) = 2`. -/
theorem witness_pathIdeal_pathGraph_four_three_sq_rat :
    let I2 := ((SimpleGraph.pathGraph 4).pathIdeal ℚ 3) ^ 2
    let hI2 :=
      isHomogeneous_mvPolynomialGrade_pathIdeal_pow ℚ (SimpleGraph.pathGraph 4) 3 2
    MvPolynomial.HasLinearQuotients I2 ∧
      TauCeti.IsLinearResolution (TauCeti.ofIdealObj (Fin 4) ℚ I2 hI2) 6 ∧
      MvPolynomial.IsQuasiLinear I2 ∧
      TauCeti.polyReg (TauCeti.quotientIdealObj (Fin 4) ℚ I2 hI2) = 5 ∧
      TauCeti.totalBetti (TauCeti.ofIdealObj (Fin 4) ℚ I2 hI2) 0 = 3 ∧
      TauCeti.totalBetti (TauCeti.ofIdealObj (Fin 4) ℚ I2 hI2) 1 = 2 ∧
      TauCeti.totalBetti (TauCeti.ofIdealObj (Fin 4) ℚ I2 hI2) 2 = 0 ∧
      TauCeti.polyPd (TauCeti.quotientIdealObj (Fin 4) ℚ I2 hI2) = 2 := by
  intro I2 hI2
  have hlq : MvPolynomial.HasLinearQuotients I2 :=
    hasLinearQuotients_pathIdeal_pathGraph_pow ℚ (by decide) (by decide) (by decide) 2
  have hlin : TauCeti.IsLinearResolution (TauCeti.ofIdealObj (Fin 4) ℚ I2 hI2) 6 :=
    isLinearResolution_pathIdeal_pathGraph_pow ℚ (by decide) (by decide) (by decide) 2
  have hql : MvPolynomial.IsQuasiLinear I2 :=
    TauCeti.isQuasiLinear_of_isLinearResolution
      (isGeneratedInSingleDegree_pathIdeal_pathGraph_pow ℚ (by decide) (by decide) 2) hlin
  have hreg : TauCeti.polyReg (TauCeti.quotientIdealObj (Fin 4) ℚ I2 hI2) = 5 := by
    simpa using polyReg_quotient_pathIdeal_pathGraph_pow_of_le_two_mul ℚ
      (n := 4) (t := 3) (s := 2) (by decide) (by decide) (by decide) (by decide)
  have hb0 : TauCeti.totalBetti (TauCeti.ofIdealObj (Fin 4) ℚ I2 hI2) 0 = 3 := by
    obtain ⟨h1, h2⟩ := totalBetti_and_polyBetti_pathIdeal_pathGraph_pow ℚ
      (n := 4) (t := 3) (by decide) (by decide) (by decide) 2 0
    rw [h1, h2]
    decide
  have hb1 : TauCeti.totalBetti (TauCeti.ofIdealObj (Fin 4) ℚ I2 hI2) 1 = 2 := by
    obtain ⟨h1, h2⟩ := totalBetti_and_polyBetti_pathIdeal_pathGraph_pow ℚ
      (n := 4) (t := 3) (by decide) (by decide) (by decide) 2 1
    rw [h1, h2]
    decide
  have hb2 : TauCeti.totalBetti (TauCeti.ofIdealObj (Fin 4) ℚ I2 hI2) 2 = 0 := by
    obtain ⟨h1, h2⟩ := totalBetti_and_polyBetti_pathIdeal_pathGraph_pow ℚ
      (n := 4) (t := 3) (by decide) (by decide) (by decide) 2 2
    rw [h1, h2]
    decide
  have hpd : TauCeti.polyPd (TauCeti.quotientIdealObj (Fin 4) ℚ I2 hI2) = 2 := by
    simpa using polyPd_quotient_pathIdeal_pathGraph_pow ℚ
      (n := 4) (t := 3) (s := 2) (by decide) (by decide) (by decide) (by decide)
  exact ⟨hlq, hlin, hql, hreg, hb0, hb1, hb2, hpd⟩

/-- Sharpness witness on `((SimpleGraph.pathGraph 5).pathIdeal ℚ 2) ^ 2`
(`n = 5, t = 2, s = 2`, where `2 * t < n`): verifies failure of quasi-linearity, `4`-linear
resolution, and linear quotients. -/
theorem witness_not_quasiLinear_pathIdeal_pathGraph_five_two_sq_rat :
    let J2 := ((SimpleGraph.pathGraph 5).pathIdeal ℚ 2) ^ 2
    let hJ2 :=
      isHomogeneous_mvPolynomialGrade_pathIdeal_pow ℚ (SimpleGraph.pathGraph 5) 2 2
    ¬ MvPolynomial.IsQuasiLinear J2 ∧
      ¬ TauCeti.IsLinearResolution (TauCeti.ofIdealObj (Fin 5) ℚ J2 hJ2) 4 ∧
      ¬ MvPolynomial.HasLinearQuotients J2 := by
  intro J2 hJ2
  have hnql : ¬ MvPolynomial.IsQuasiLinear J2 :=
    not_isQuasiLinear_pathIdeal_pathGraph_pow_of_lt ℚ (by decide) (by decide) (by decide)
  have hdeg : MvPolynomial.IsGeneratedInSingleDegree J2 4 :=
    isGeneratedInSingleDegree_pathIdeal_pathGraph_pow ℚ (by decide) (by decide) 2
  exact ⟨hnql, fun hlin ↦ hnql (TauCeti.isQuasiLinear_of_isLinearResolution hdeg hlin),
    fun hlq ↦ hnql (TauCeti.isQuasiLinear_of_hasLinearQuotients hdeg hlq)⟩

end Witnesses

end Papers.arxiv_2305_00670

end
