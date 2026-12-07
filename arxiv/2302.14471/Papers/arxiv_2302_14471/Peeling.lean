module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Théo Guyard, Gilles Monnoyer, Clément Elvira, Cédric Herzet,
"Safe Peeling for L0-Regularized Least-Squares with supplementary material",
arXiv:2302.14471 (v4), https://arxiv.org/abs/2302.14471. Original paper copyright
(c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2302_14471.Relaxation

/-!
# Safe Peeling Theorems and Tree Propagation

Main theoretical results of Guyard, Monnoyer, Elvira, and Herzet (`arXiv:2302.14471v4`):
pruning invariance of peeled intervals, the ideal peeling test, the dual lower bound on the
perturbed node subproblem, coordinate-wise safe peeling rules, parallel intersection of peeled
intervals, and propagation of peeled intervals down the branch-and-bound tree.

## Main declarations
- `nodeBoxPrimalVal_mono_of_subset`, `peeled_interval_non_strict_pruning_iff`,
  `peeled_interval_pruning_iff_of_attained`, `peeled_interval_pruning_iff_of_zero_oneSet`:
  pruning invariance under safe peeling (Lemma 1).
- `counterexample_peeled_interval_strict_pruning_unattained`: counterexample illustrating the
  attainment assumption in Lemma 1 when $\nu_1 \neq \emptyset$ and $\bar{p} > p^\star$.
- `ideal_peeling_test_safe`: ideal peeling criterion (Lemma 2).
- `lower_bound_on_peeling_metric`, `alpha_peeling_condition_implies_ideal`: dual lower bound on
  $p^\nu_\alpha(\mathbf{l}, \mathbf{u})$.
- `entrywise_peeling_nonneg_safe`, `entrywise_peeling_neg_safe`: tractable entrywise peeling
  rules (Proposition 1).
- `parallel_peeling_safe`: intersection stability of safe peeled intervals (Lemma 3).
- `heritage_peeling_safe`, `heritage_entrywise_peeling_nonneg_safe`,
  `heritage_entrywise_peeling_neg_safe`: tree propagation of peeled intervals (Lemma 4).
- `exists_nontrivial_safe_peeling_instance`: concrete intended-domain instantiation demonstrating
  strict upper-bound reduction.

## Source correspondence
- `sections/peeling.tex`,
  `sections/app_proof.tex`.

## Formalization Notes
Lemma 1 is stated in the source without
an explicit attainment hypothesis on $p^\nu(\mathbf{l}, \mathbf{u})$, although its proof invokes
minimizers of $\mathrm{P}^\nu(\cdot; \mathbf{l}, \mathbf{u})$. When $\nu_1 = \emptyset$ and
$\lambda \ge 0$ (e.g., at the root node), compactness guarantees attainment unconditionally; when
$\nu_1 \neq \emptyset$ and $\bar{p} > p^\star$,
`counterexample_peeled_interval_strict_pruning_unattained` shows strict pruning can fail if
$p^\nu(\mathbf{l}, \mathbf{u}) = \bar{p}$ is unattained.
-/

public section

namespace Papers.arxiv_2302_14471

section LemmaOnePruningInvariance

variable {m n : ℕ}

/-- Shrinking the box $[\mathbf{l}', \mathbf{u}'] \subseteq [\mathbf{l}, \mathbf{u}]$ can only
increase the box-constrained node subproblem value
$p^\nu(\mathbf{l}, \mathbf{u}) \le p^\nu(\mathbf{l}', \mathbf{u}')$ (`sections/app_proof.tex`). -/
theorem nodeBoxPrimalVal_mono_of_subset {nu : BnbNode n} {A : Matrix (Fin m) (Fin n) ℝ}
    {y : EuclideanSpace ℝ (Fin m)} {lam : ℝ} {l u l' u' : EuclideanSpace ℝ (Fin n)}
    (hsub : Set.Icc l' u' ⊆ Set.Icc l u) :
    nodeBoxPrimalVal nu A y lam l u ≤ nodeBoxPrimalVal nu A y lam l' u' := by
  apply le_sInf
  rintro _ ⟨x, rfl⟩
  dsimp only
  calc
    nodeBoxPrimalVal nu A y lam l u ≤ nodeBoxPrimalFun nu A y lam l u x := sInf_le ⟨x, rfl⟩
    _ ≤ nodeBoxPrimalFun nu A y lam l' u' x := by
        rw [nodeBoxPrimalFun_def, nodeBoxPrimalFun_def]
        exact add_le_add_right (indicator_mono fun hx ↦ hsub hx) _

/-- Non-strict pruning invariance holds unconditionally for any safe peeled interval
(`sections/peeling.tex`). -/
theorem peeled_interval_non_strict_pruning_iff {nu : BnbNode n} {A : Matrix (Fin m) (Fin n) ℝ}
    {y : EuclideanSpace ℝ (Fin m)} {lam pBar : ℝ} {l u l' u' : EuclideanSpace ℝ (Fin n)}
    (hsafe : IsSafePeeledInterval nu A y lam pBar l u l' u') :
    (pBar : EReal) ≤ nodeBoxPrimalVal nu A y lam l' u' ↔
      (pBar : EReal) ≤ nodeBoxPrimalVal nu A y lam l u := by
  constructor
  · intro hge'
    apply le_sInf
    rintro _ ⟨x, rfl⟩
    dsimp only
    by_cases hxbox : x ∈ Set.Icc l u
    · by_cases hxbox' : x ∈ Set.Icc l' u'
      · have heq : nodeBoxPrimalFun nu A y lam l u x = nodeBoxPrimalFun nu A y lam l' u' x := by
          simp [nodeBoxPrimalFun_def, hxbox, hxbox']
        rw [heq]
        exact le_trans hge' (sInf_le ⟨x, rfl⟩)
      · exact le_of_lt (hsafe.1 x ⟨hxbox, hxbox'⟩)
    · have htop : nodeBoxPrimalFun nu A y lam l u x = ⊤ := by
        rw [nodeBoxPrimalFun_def, indicator_of_false hxbox]
        exact EReal.add_top_of_ne_bot (by
          by_cases hxnu : x ∈ nu.feasibleSet <;> simp [nodePrimalFun_def, hxnu])
      rw [htop]
      exact le_top
  · intro hge
    exact le_trans hge (nodeBoxPrimalVal_mono_of_subset hsafe.2)

/-- Strict pruning equivalence $p^\nu(\mathbf{l}', \mathbf{u}') > \bar{p} \iff
p^\nu(\mathbf{l}, \mathbf{u}) > \bar{p}$ under attainment of $p^\nu(\mathbf{l}, \mathbf{u})$
(`sections/peeling.tex`). -/
theorem peeled_interval_pruning_iff_of_attained {nu : BnbNode n} {A : Matrix (Fin m) (Fin n) ℝ}
    {y : EuclideanSpace ℝ (Fin m)} {lam pBar : ℝ} {l u l' u' : EuclideanSpace ℝ (Fin n)}
    (hsafe : IsSafePeeledInterval nu A y lam pBar l u l' u')
    (hatt : ∃ x : EuclideanSpace ℝ (Fin n),
      nodeBoxPrimalFun nu A y lam l u x = nodeBoxPrimalVal nu A y lam l u) :
    (pBar : EReal) < nodeBoxPrimalVal nu A y lam l' u' ↔
      (pBar : EReal) < nodeBoxPrimalVal nu A y lam l u := by
  constructor
  · intro hgt'
    by_contra hle
    push Not at hle
    rcases hatt with ⟨xStar, hxStar⟩
    have hxStar_le : nodeBoxPrimalFun nu A y lam l u xStar ≤ (pBar : EReal) :=
      hxStar ▸ hle
    have hxStar_lt_top : nodeBoxPrimalFun nu A y lam l u xStar < ⊤ :=
      lt_of_le_of_lt hxStar_le (EReal.coe_lt_top pBar)
    have hxStar_box : xStar ∈ Set.Icc l u := by
      by_contra hnot
      have hne_bot : nodePrimalFun nu A y lam xStar ≠ ⊥ := by
        by_cases hxnu : xStar ∈ nu.feasibleSet <;> simp [nodePrimalFun_def, hxnu]
      rw [nodeBoxPrimalFun_def, indicator_of_false hnot,
        EReal.add_top_of_ne_bot hne_bot] at hxStar_lt_top
      exact lt_irrefl _ hxStar_lt_top
    have hxStar_box' : xStar ∈ Set.Icc l' u' := by
      by_contra hnot'
      exact not_lt_of_ge hxStar_le (hsafe.1 xStar ⟨hxStar_box, hnot'⟩)
    have heq :
        nodeBoxPrimalFun nu A y lam l u xStar = nodeBoxPrimalFun nu A y lam l' u' xStar := by
      simp [nodeBoxPrimalFun_def, hxStar_box, hxStar_box']
    have hle' : nodeBoxPrimalVal nu A y lam l' u' ≤ (pBar : EReal) := by
      calc
        nodeBoxPrimalVal nu A y lam l' u' ≤ nodeBoxPrimalFun nu A y lam l' u' xStar :=
          sInf_le ⟨xStar, rfl⟩
        _ = nodeBoxPrimalFun nu A y lam l u xStar := heq.symm
        _ ≤ (pBar : EReal) := hxStar_le
    exact not_lt_of_ge hle' hgt'
  · intro hgt
    exact lt_of_lt_of_le hgt (nodeBoxPrimalVal_mono_of_subset hsafe.2)

/-- When $\nu_1 = \emptyset$ and $\lambda \ge 0$, compactness of
$\mathcal{X}^\nu \cap [\mathbf{l}, \mathbf{u}]$ and lower semicontinuity of $\mathrm{P}$ ensure
attainment, so strict pruning equivalence holds without extra assumptions
(`sections/peeling.tex`). -/
theorem peeled_interval_pruning_iff_of_zero_oneSet {nu : BnbNode n}
    (hone : nu.oneSet = ∅) {A : Matrix (Fin m) (Fin n) ℝ}
    {y : EuclideanSpace ℝ (Fin m)} {lam pBar : ℝ} (hlam : 0 ≤ lam)
    {l u l' u' : EuclideanSpace ℝ (Fin n)}
    (hsafe : IsSafePeeledInterval nu A y lam pBar l u l' u') :
    (pBar : EReal) < nodeBoxPrimalVal nu A y lam l' u' ↔
      (pBar : EReal) < nodeBoxPrimalVal nu A y lam l u := by
  by_cases htop : nodeBoxPrimalVal nu A y lam l u = ⊤
  · rw [htop]
    have htop' : nodeBoxPrimalVal nu A y lam l' u' = ⊤ :=
      top_unique (htop ▸ nodeBoxPrimalVal_mono_of_subset hsafe.2)
    rw [htop']
  · apply peeled_interval_pruning_iff_of_attained hsafe
    let S : Set (EuclideanSpace ℝ (Fin n)) := nu.feasibleSet ∩ Set.Icc l u
    let en := EuclideanSpace.equiv (Fin n) ℝ
    let em := EuclideanSpace.equiv (Fin m) ℝ
    have hcoord_cont : ∀ i : Fin n, Continuous fun x : EuclideanSpace ℝ (Fin n) ↦ x i :=
      fun i ↦ (continuous_apply i).comp en.continuous
    have hS_eq : S = {x | ∀ i ∈ nu.zeroSet, x i = 0} ∩ Set.Icc l u := by
      ext x
      simp [S, BnbNode.mem_feasibleSet_iff, hone]
    have hS_closed : IsClosed S := by
      rw [hS_eq]
      refine IsClosed.inter ?_ isClosed_Icc
      have heq :
          {x : EuclideanSpace ℝ (Fin n) | ∀ i ∈ nu.zeroSet, x i = 0} =
            ⋂ i ∈ nu.zeroSet, {x : EuclideanSpace ℝ (Fin n) | x i = 0} := by
        ext x
        simp
      rw [heq]
      exact isClosed_biInter fun i _ ↦ isClosed_eq (hcoord_cont i) continuous_const
    have hIcc_compact : IsCompact (Set.Icc l u) := by
      have himg : (en.toHomeomorph : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) '' Set.Icc l u =
          Set.Icc (en l) (en u) := by
        ext f
        simp only [ContinuousLinearEquiv.coe_toHomeomorph, Set.mem_image, Set.mem_Icc]
        constructor
        · rintro ⟨x, ⟨hlx, hxu⟩, rfl⟩
          exact ⟨hlx, hxu⟩
        · rintro ⟨hlf, hfu⟩
          exact ⟨en.symm f, ⟨hlf, hfu⟩, by simp⟩
      rw [← en.toHomeomorph.isCompact_image, himg]
      exact isCompact_Icc
    have hS_compact : IsCompact S :=
      hIcc_compact.of_isClosed_subset hS_closed Set.inter_subset_right
    have hS_nonempty : S.Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      apply htop
      apply top_unique
      apply le_sInf
      rintro _ ⟨x, rfl⟩
      dsimp only
      have hx_not : x ∉ S := by simp [hempty]
      simp only [S, Set.mem_inter_iff, not_and] at hx_not
      by_cases hxnu : x ∈ nu.feasibleSet
      · rw [nodeBoxPrimalFun_def, nodePrimalFun_def, indicator_of_true hxnu, add_zero,
          indicator_of_false (hx_not hxnu), EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
      · rw [nodeBoxPrimalFun_def, nodePrimalFun_def, indicator_of_false hxnu,
          EReal.add_top_of_ne_bot (EReal.coe_ne_bot _), EReal.top_add_of_ne_bot (by
            by_cases hxbox : x ∈ Set.Icc l u <;> simp [hxbox])]
    have hlsc : LowerSemicontinuous (primalObj A y lam) := by
      have hprimal_eq :
          primalObj A y lam = fun x ↦
            (1 / 2 : ℝ) * ‖y - mulVecEuclid A x‖ ^ 2 + lam * (EuclideanSpace.l0Norm x : ℝ) :=
        funext fun x ↦ primalObj_def A y lam x
      rw [hprimal_eq]
      refine Continuous.lowerSemicontinuous ?_ |>.add ?_
      · have hmul_cont :
            Continuous fun x : EuclideanSpace ℝ (Fin n) ↦ mulVecEuclid A x :=
          em.symm.continuous.comp
            ((Matrix.mulVecLin A).toContinuousLinearMap.continuous.comp en.continuous)
        exact continuous_const.mul ((continuous_const.sub hmul_cont).norm.pow 2)
      · rw [lowerSemicontinuous_iff_isOpen_preimage]
        intro r
        change IsOpen {x : EuclideanSpace ℝ (Fin n) | r < lam * (EuclideanSpace.l0Norm x : ℝ)}
        rcases eq_or_lt_of_le hlam with rfl | hlam_pos
        · by_cases hr : r < 0
          · have huniv :
                {x : EuclideanSpace ℝ (Fin n) | r < 0 * (EuclideanSpace.l0Norm x : ℝ)} =
                  Set.univ := by
              ext x
              simp [hr]
            rw [huniv]
            exact isOpen_univ
          · have hempty :
                {x : EuclideanSpace ℝ (Fin n) | r < 0 * (EuclideanSpace.l0Norm x : ℝ)} = ∅ := by
              ext x
              simp [hr]
            rw [hempty]
            exact isOpen_empty
        · have hset_eq :
              {x : EuclideanSpace ℝ (Fin n) | r < lam * (EuclideanSpace.l0Norm x : ℝ)} =
                ⋃ (k : ℕ) (_ : r < lam * (k : ℝ)),
                  {x : EuclideanSpace ℝ (Fin n) | k ≤ EuclideanSpace.l0Norm x} := by
            ext x
            simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
            constructor
            · intro hr
              exact ⟨EuclideanSpace.l0Norm x, hr, le_rfl⟩
            · rintro ⟨k, hr, hk⟩
              have hk' : (k : ℝ) ≤ (EuclideanSpace.l0Norm x : ℝ) := Nat.cast_le.mpr hk
              exact lt_of_lt_of_le hr (mul_le_mul_of_nonneg_left hk' hlam)
          rw [hset_eq]
          refine isOpen_iUnion fun k ↦ isOpen_iUnion fun _ ↦ ?_
          have hlevel :
              {x : EuclideanSpace ℝ (Fin n) | k ≤ EuclideanSpace.l0Norm x} =
                ⋃ (I : Finset (Fin n)) (_ : I.card = k),
                  ⋂ i ∈ I, {x : EuclideanSpace ℝ (Fin n) | x i ≠ 0} := by
            classical
            ext x
            simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter]
            constructor
            · intro hk
              obtain ⟨I, hI_sub, hI_card⟩ :=
                Finset.exists_subset_card_eq (s := Finset.univ.filter (fun i : Fin n ↦ x i ≠ 0))
                  (by simpa [EuclideanSpace.l0Norm_def] using hk)
              refine ⟨I, hI_card, fun i hi ↦ ?_⟩
              exact (Finset.mem_filter.mp (hI_sub hi)).2
            · rintro ⟨I, hI_card, hI⟩
              rw [EuclideanSpace.l0Norm_def, ← hI_card]
              refine Finset.card_le_card fun i hi ↦ ?_
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hI i hi⟩
          rw [hlevel]
          refine isOpen_iUnion fun I ↦ isOpen_iUnion fun _ ↦ ?_
          exact I.finite_toSet.isOpen_biInter fun i _ ↦ isOpen_ne.preimage (hcoord_cont i)
    obtain ⟨xStar, hxStar_mem, hxStar_min⟩ :=
      LowerSemicontinuousOn.exists_isMinOn (f := primalObj A y lam)
        hS_nonempty hS_compact (hlsc.lowerSemicontinuousOn S)
    refine ⟨xStar, le_antisymm ?_ (sInf_le ⟨xStar, rfl⟩)⟩
    apply le_sInf
    rintro _ ⟨x, rfl⟩
    dsimp only
    by_cases hxS : x ∈ S
    · have hxnu : x ∈ nu.feasibleSet := hxS.1
      have hxbox : x ∈ Set.Icc l u := hxS.2
      have hxStar_nu : xStar ∈ nu.feasibleSet := hxStar_mem.1
      have hxStar_box : xStar ∈ Set.Icc l u := hxStar_mem.2
      simp only [nodeBoxPrimalFun_def, nodePrimalFun_def, indicator_of_true hxnu,
        indicator_of_true hxbox, indicator_of_true hxStar_nu, indicator_of_true hxStar_box,
        add_zero, EReal.coe_le_coe_iff]
      exact hxStar_min hxS
    · simp only [S, Set.mem_inter_iff, not_and] at hxS
      by_cases hxnu : x ∈ nu.feasibleSet
      · have htop1 : nodeBoxPrimalFun nu A y lam l u x = ⊤ := by
          rw [nodeBoxPrimalFun_def, nodePrimalFun_def, indicator_of_true hxnu, add_zero,
            indicator_of_false (hxS hxnu), EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
        rw [htop1]
        exact le_top
      · have htop1 : nodeBoxPrimalFun nu A y lam l u x = ⊤ := by
          rw [nodeBoxPrimalFun_def, nodePrimalFun_def, indicator_of_false hxnu,
            EReal.add_top_of_ne_bot (EReal.coe_ne_bot _), EReal.top_add_of_ne_bot (by
              by_cases hxbox : x ∈ Set.Icc l u <;> simp [hxbox])]
        rw [htop1]
        exact le_top

/-- One-dimensional counterexample showing that when $\nu_1 \neq \emptyset$ and $\bar{p} > p^\star$,
safe peeling can shrink $[-1, 1]$ to $[0, 0]$ so $p^\nu(0, 0) = +\infty > \bar{p}$ while
$p^\nu(-1, 1) = \bar{p}$ is unattained (`README.md#formalization-notes`). -/
theorem counterexample_peeled_interval_strict_pruning_unattained :
    let nu : BnbNode 1 := ⟨∅, {0}, Finset.disjoint_empty_left _⟩
    let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
    let y : EuclideanSpace ℝ (Fin 1) := 0
    let l : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ -1
    let u : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ 1
    let l' : EuclideanSpace ℝ (Fin 1) := 0
    let u' : EuclideanSpace ℝ (Fin 1) := 0
    IsSafePeeledInterval nu A y 1 1 l u l' u' ∧
      ((1 : ℝ) : EReal) < nodeBoxPrimalVal nu A y 1 l' u' ∧
      ¬(((1 : ℝ) : EReal) < nodeBoxPrimalVal nu A y 1 l u) := by
  intro nu A y l u l' u'
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro x hx
    rcases hx with ⟨hxbox, hxnot'⟩
    have hx0 : x 0 ≠ 0 := by
      intro h0
      apply hxnot'
      refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;> fin_cases i <;> simp [l', u', h0]
    have hxnu : x ∈ nu.feasibleSet := by
      refine ⟨by simp [nu], fun i hi ↦ ?_⟩
      fin_cases hi
      exact hx0
    have hl0 : EuclideanSpace.l0Norm x = 1 := by
      classical
      rw [EuclideanSpace.l0Norm_def]
      have hfilt : (Finset.univ.filter fun i : Fin 1 ↦ x i ≠ 0) = {0} := by
        ext i
        fin_cases i
        simp [hx0]
      simp [hfilt]
    have hnorm_pos : 0 < ‖y - mulVecEuclid A x‖ ^ 2 := by
      have hvec : y - mulVecEuclid A x ≠ 0 := by
        intro hzero
        have hcomp := congr_arg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hzero
        simp [y, A, mulVecEuclid_apply, hx0] at hcomp
      exact sq_pos_of_pos (norm_pos_iff.mpr hvec)
    have hval : nodeBoxPrimalFun nu A y 1 l u x = (primalObj A y 1 x : EReal) := by
      simp [nodeBoxPrimalFun_def, nodePrimalFun_def, hxnu, hxbox]
    rw [hval, gt_iff_lt, EReal.coe_lt_coe_iff, primalObj_def, hl0]
    norm_num
    linarith
  · intro x hx'
    have hx0 : x 0 = 0 := by
      have h1 : (0 : ℝ) ≤ x 0 := by simpa [l'] using hx'.1 0
      have h2 : x 0 ≤ 0 := by simpa [u'] using hx'.2 0
      linarith
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i
      simp [l, hx0]
    · fin_cases i
      simp [u, hx0]
  · have htop : nodeBoxPrimalVal nu A y 1 l' u' = ⊤ := by
      apply top_unique
      apply le_sInf
      rintro _ ⟨x, rfl⟩
      dsimp only
      by_cases hx0 : x 0 = 0
      · have hxnotnu : x ∉ nu.feasibleSet := by
          intro hnu
          exact hnu.2 0 (Finset.mem_singleton_self 0) hx0
        rw [nodeBoxPrimalFun_def, nodePrimalFun_def, indicator_of_false hxnotnu,
          EReal.add_top_of_ne_bot (EReal.coe_ne_bot _),
          EReal.top_add_of_ne_bot (by by_cases h : x ∈ Set.Icc l' u' <;> simp [h])]
      · have hxnotbox : x ∉ Set.Icc l' u' := by
          intro hbox
          have h1 : (0 : ℝ) ≤ x 0 := by simpa [l'] using hbox.1 0
          have h2 : x 0 ≤ 0 := by simpa [u'] using hbox.2 0
          exact hx0 (by linarith)
        rw [nodeBoxPrimalFun_def, indicator_of_false hxnotbox,
          EReal.add_top_of_ne_bot (by
            by_cases h : x ∈ nu.feasibleSet <;> simp [nodePrimalFun_def, h])]
    rw [htop]
    exact EReal.coe_lt_top 1
  · intro hlt
    obtain ⟨r, hr1, hrz⟩ := EReal.lt_iff_exists_real_btwn.mp hlt
    rw [EReal.coe_lt_coe_iff] at hr1
    let eps : ℝ := min 1 (r - 1)
    have heps_pos : 0 < eps := lt_min zero_lt_one (sub_pos.mpr hr1)
    have heps_le_one : eps ≤ 1 := min_le_left _ _
    have heps_le_r : eps ≤ r - 1 := min_le_right _ _
    let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ eps
    have hx0 : x 0 = eps := rfl
    have hxnu : x ∈ nu.feasibleSet := by
      refine ⟨by simp [nu], fun i hi ↦ ?_⟩
      fin_cases hi
      rw [hx0]
      exact ne_of_gt heps_pos
    have hxbox : x ∈ Set.Icc l u := by
      refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;> fin_cases i <;> simp [l, u, hx0] <;> linarith
    have hl0 : EuclideanSpace.l0Norm x = 1 := by
      classical
      rw [EuclideanSpace.l0Norm_def]
      have hfilt : (Finset.univ.filter fun i : Fin 1 ↦ x i ≠ 0) = {0} := by
        ext i
        fin_cases i
        simp [hx0, ne_of_gt heps_pos]
      simp [hfilt]
    have hnorm : ‖y - mulVecEuclid A x‖ ^ 2 = eps ^ 2 := by
      simp [PiLp.norm_sq_eq_of_L2, y, A, mulVecEuclid_apply, hx0]
    have hval : nodeBoxPrimalFun nu A y 1 l u x = (primalObj A y 1 x : EReal) := by
      simp [nodeBoxPrimalFun_def, nodePrimalFun_def, hxnu, hxbox]
    have hle_r : primalObj A y 1 x ≤ r := by
      rw [primalObj_def, hnorm, hl0]
      have heps_sq : eps ^ 2 ≤ eps := by nlinarith
      norm_num
      linarith
    have hcontr : (r : EReal) < (r : EReal) := by
      calc
        (r : EReal) < nodeBoxPrimalVal nu A y 1 l u := hrz
        _ ≤ nodeBoxPrimalFun nu A y 1 l u x := sInf_le ⟨x, rfl⟩
        _ = (primalObj A y 1 x : EReal) := hval
        _ ≤ (r : EReal) := EReal.coe_le_coe_iff.mpr hle_r
    exact lt_irrefl _ hcontr

end LemmaOnePruningInvariance

section MainPeelingResults

variable {m n : ℕ}

/-- Ideal peeling test: if $\alpha \in [0, u_j)$ and
$p^\nu_\alpha(\mathbf{l}, \mathbf{u}) > \bar{p}$, then replacing $u_j$ by $\alpha$ produces a
safe peeled interval (`sections/peeling.tex`). -/
theorem ideal_peeling_test_safe {nu : BnbNode n} {A : Matrix (Fin m) (Fin n) ℝ}
    {y : EuclideanSpace ℝ (Fin m)} {lam pBar : ℝ}
    {l u : EuclideanSpace ℝ (Fin n)} {j : Fin n} {α : ℝ}
    (hα : α ∈ Set.Ico 0 (u j))
    (htest : (pBar : EReal) < perturbedNodeBoxPrimalVal nu A y lam l u j α) :
    IsSafePeeledInterval nu A y lam pBar l u l (peelUpperCoord u j α) := by
  refine ⟨?_, ?_⟩
  · intro x hx
    rcases hx with ⟨hxbox, hxnot'⟩
    have hxj : α < x j := by
      by_contra hle
      push Not at hle
      apply hxnot'
      refine ⟨hxbox.1, fun i ↦ ?_⟩
      by_cases hij : i = j
      · subst hij
        simpa using hle
      · have hxi_u : x i ≤ u i := hxbox.2 i
        simpa [hij] using hxi_u
    calc
      (pBar : EReal) < perturbedNodeBoxPrimalVal nu A y lam l u j α := htest
      _ ≤ nodeBoxPrimalFun nu A y lam l u x + indicator (x j > α) := sInf_le ⟨x, rfl⟩
      _ = nodeBoxPrimalFun nu A y lam l u x := by simp [hxj]
  · intro x hx'
    refine ⟨hx'.1, fun i ↦ ?_⟩
    by_cases hij : i = j
    · subst hij
      have hxi : x i ≤ α := by simpa using hx'.2 i
      exact le_trans hxi (le_of_lt hα.2)
    · simpa [hij] using hx'.2 i

/-- Fenchel-duality lower bound on the perturbed node value
$p^\nu_\alpha(\mathbf{l}, \mathbf{u}) \ge \mathrm{D}^\nu(\mathbf{w}; \mathbf{l}, \mathbf{u}) +
\psi_j(\mathbf{w}; \mathbf{l}, \mathbf{u}) + \alpha [-\mathbf{a}_j^{\mathrm{T}} \mathbf{w}]_+$
(`sections/peeling.tex`). -/
theorem lower_bound_on_peeling_metric {nu : BnbNode n} {A : Matrix (Fin m) (Fin n) ℝ}
    {y : EuclideanSpace ℝ (Fin m)} {lam : ℝ} (hlam : 0 ≤ lam)
    {l u : EuclideanSpace ℝ (Fin n)} (hl : l ≤ 0) (hu : 0 ≤ u)
    {j : Fin n} (hj : j ∈ nu.freeSet) {α : ℝ} (hα0 : 0 ≤ α)
    (w : EuclideanSpace ℝ (Fin m)) :
    ((dualPeelObj nu A y lam l u w + peelOffset A l u lam j w +
        α * posPart (-inner ℝ (colVec A j) w) : ℝ) : EReal) ≤
      perturbedNodeBoxPrimalVal nu A y lam l u j α := by
  apply le_sInf
  rintro _ ⟨x, rfl⟩
  dsimp only
  by_cases hxnu : x ∈ nu.feasibleSet
  · by_cases hxbox : x ∈ Set.Icc l u
    · by_cases hxj : x j > α
      · have hx_val :
            nodeBoxPrimalFun nu A y lam l u x + indicator (x j > α) =
              (primalObj A y lam x : EReal) := by
          simp [nodeBoxPrimalFun_def, nodePrimalFun_def, hxnu, hxbox, hxj]
        rw [hx_val, EReal.coe_le_coe_iff]
        have hxj_pos : 0 < x j := lt_of_le_of_lt hα0 hxj
        have hxj_ne : x j ≠ 0 := ne_of_gt hxj_pos
        have hl0_split :
            (nu.oneSet.card : ℝ) + 1 +
                ∑ i ∈ nu.freeSet.erase j, (posPart (x i) / u i - posPart (-x i) / l i) ≤
              (EuclideanSpace.l0Norm x : ℝ) := by
          classical
          have hl0_eq :
              (EuclideanSpace.l0Norm x : ℝ) =
                ∑ i : Fin n, if x i ≠ 0 then (1 : ℝ) else 0 := by
            rw [EuclideanSpace.l0Norm_def, Finset.card_filter, Nat.cast_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            split_ifs <;> simp
          rw [hl0_eq, ← nu.union_sets_eq_univ]
          rw [Finset.sum_union (Finset.disjoint_union_left.mpr
            ⟨nu.disjoint_zeroSet_freeSet, nu.disjoint_oneSet_freeSet⟩)]
          rw [Finset.sum_union nu.disjoint]
          have hzero_sum : (∑ i ∈ nu.zeroSet, if x i ≠ 0 then (1 : ℝ) else 0) = 0 :=
            Finset.sum_eq_zero fun i hi ↦ by simp [hxnu.1 i hi]
          have hone_sum :
              (∑ i ∈ nu.oneSet, if x i ≠ 0 then (1 : ℝ) else 0) = (nu.oneSet.card : ℝ) := by
            have h1 : ∀ i ∈ nu.oneSet, (if x i ≠ 0 then (1 : ℝ) else 0) = 1 := fun i hi ↦ by
              simp [hxnu.2 i hi]
            rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
          have hxj_ind : (if x j ≠ 0 then (1 : ℝ) else 0) = 1 := by simp [hxj_ne]
          rw [hzero_sum, hone_sum, zero_add, ← Finset.add_sum_erase _ _ hj, hxj_ind]
          have hfree_le :
              ∑ i ∈ nu.freeSet.erase j, (posPart (x i) / u i - posPart (-x i) / l i) ≤
                ∑ i ∈ nu.freeSet.erase j, if x i ≠ 0 then (1 : ℝ) else 0 :=
            Finset.sum_le_sum fun i _ ↦ coord_l0_relaxation_le (hxbox.1 i) (hxbox.2 i)
          linarith
        have hquad := quadratic_fenchel_young y (mulVecEuclid A x) w
        have hinner := inner_mulVecEuclid_eq_sum A x w
        let v : Fin n → ℝ := fun i ↦ inner ℝ (colVec A i) w
        have hinner_split :
            inner ℝ w (mulVecEuclid A x) =
              (∑ i ∈ nu.zeroSet, v i * x i) +
              (∑ i ∈ nu.oneSet, v i * x i) +
              (∑ i ∈ nu.freeSet.erase j, v i * x i) +
              v j * x j := by
          rw [hinner, ← nu.union_sets_eq_univ]
          rw [Finset.sum_union (Finset.disjoint_union_left.mpr
            ⟨nu.disjoint_zeroSet_freeSet, nu.disjoint_oneSet_freeSet⟩)]
          rw [Finset.sum_union nu.disjoint, ← Finset.add_sum_erase _ _ hj]
          ring
        have hsum_zero : (∑ i ∈ nu.zeroSet, v i * x i) = 0 :=
          Finset.sum_eq_zero fun i hi ↦ by simp [hxnu.1 i hi]
        have hsum_one :
            ∑ i ∈ nu.oneSet, v i * x i ≤
              ∑ i ∈ nu.oneSet, peelSlopeTerm l u i 0 (v i) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          let li : ℝ := l i
          let ui : ℝ := u i
          have hlu : li ≤ ui := le_trans (hl i) (hu i)
          have hconj :=
            scalarConj_indicator_Icc_add_const (b := 0) (l := li) (u := ui) hlu (v i)
          have hmem : x i ∈ Set.Icc li ui := ⟨hxbox.1 i, hxbox.2 i⟩
          have hle_sup :
              ((v i * x i : ℝ) : EReal) ≤
                ((ui * posPart (v i) - li * posPart (-v i) - 0 : ℝ) : EReal) := by
            rw [← hconj]
            calc
              ((v i * x i : ℝ) : EReal) =
                  ((v i * x i : ℝ) : EReal) -
                    ((0 : EReal) + indicator (x i ∈ Set.Icc li ui)) := by
                simp [hmem]
              _ ≤ scalarConj
                    (fun t : ℝ ↦ (0 : EReal) + indicator (t ∈ Set.Icc li ui)) (v i) :=
                  le_sSup ⟨x i, rfl⟩
          rw [EReal.coe_le_coe_iff] at hle_sup
          have hslope :
              ui * posPart (v i) - li * posPart (-v i) = peelSlopeTerm l u i 0 (v i) := by
            have hu_nonneg : 0 ≤ u.ofLp i := hu i
            have hl_nonpos : l.ofLp i ≤ 0 := hl i
            dsimp only [ui, li]
            rw [peelSlopeTerm_def, mul_posPart_of_nonneg hu_nonneg, sub_eq_add_neg,
              neg_mul_posPart_neg_of_nonpos hl_nonpos, sub_zero, sub_zero]
          linarith
        have hsum_free_erase :
            ∑ i ∈ nu.freeSet.erase j, v i * x i ≤
              (∑ i ∈ nu.freeSet.erase j, peelSlopeTerm l u i lam (v i)) +
                lam * ∑ i ∈ nu.freeSet.erase j, (posPart (x i) / u i - posPart (-x i) / l i) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun i _ ↦ ?_
          let li : ℝ := l i
          let ui : ℝ := u i
          have hconj :=
            scalarConj_indicator_Icc_piecewiseLinear (l := li) (u := ui) hlam (hl i) (hu i) (v i)
          have hmem : x i ∈ Set.Icc li ui := ⟨hxbox.1 i, hxbox.2 i⟩
          have hle_sup :
              ((v i * x i - ((lam / ui) * posPart (x i) - (lam / li) * posPart (-x i)) : ℝ) :
                  EReal) ≤
                ((posPart (ui * v i - lam) + posPart (li * v i - lam) : ℝ) : EReal) := by
            rw [← hconj]
            calc
              ((v i * x i - ((lam / ui) * posPart (x i) - (lam / li) * posPart (-x i)) : ℝ) :
                  EReal) =
                ((v i * x i : ℝ) : EReal) -
                  (indicator (x i ∈ Set.Icc li ui) +
                    (((lam / ui) * posPart (x i) - (lam / li) * posPart (-x i) : ℝ) : EReal)) := by
                simp only [hmem, indicator_of_true, zero_add]
                exact EReal.coe_sub _ _
              _ ≤ scalarConj
                    (fun t : ℝ ↦ indicator (t ∈ Set.Icc li ui) +
                      (((lam / ui) * posPart t - (lam / li) * posPart (-t) : ℝ) : EReal))
                    (v i) :=
                  le_sSup ⟨x i, rfl⟩
          rw [EReal.coe_le_coe_iff] at hle_sup
          change v i * x i ≤
            peelSlopeTerm l u i lam (v i) + lam * (posPart (x i) / ui - posPart (-x i) / li)
          rw [peelSlopeTerm_def]
          have hring :
              lam * (posPart (x i) / ui - posPart (-x i) / li) =
                (lam / ui) * posPart (x i) - (lam / li) * posPart (-x i) := by ring
          linarith
        have hj_bound :
            v j * x j ≤ u j * posPart (v j) - α * posPart (-v j) := by
          let uj : ℝ := u j
          have hconj :=
            scalarConj_indicator_Icc_add_const (b := 0) (l := α) (u := uj)
              (le_trans (le_of_lt hxj) (hxbox.2 j)) (v j)
          have hmem : x j ∈ Set.Icc α uj := ⟨le_of_lt hxj, hxbox.2 j⟩
          have hle_sup :
              ((v j * x j : ℝ) : EReal) ≤
                ((uj * posPart (v j) - α * posPart (-v j) - 0 : ℝ) : EReal) := by
            rw [← hconj]
            calc
              ((v j * x j : ℝ) : EReal) =
                  ((v j * x j : ℝ) : EReal) -
                    ((0 : EReal) + indicator (x j ∈ Set.Icc α uj)) := by
                simp [hmem]
              _ ≤ scalarConj
                    (fun t : ℝ ↦ (0 : EReal) + indicator (t ∈ Set.Icc α uj)) (v j) :=
                  le_sSup ⟨x j, rfl⟩
          rw [EReal.coe_le_coe_iff] at hle_sup
          change v j * x j ≤ uj * posPart (v j) - α * posPart (-v j)
          linarith
        have hfree_sum_eq :
            ∑ i ∈ nu.freeSet, peelSlopeTerm l u i lam (v i) =
              peelSlopeTerm l u j lam (v j) +
                ∑ i ∈ nu.freeSet.erase j, peelSlopeTerm l u i lam (v i) :=
          (Finset.add_sum_erase _ _ hj).symm
        rw [dualPeelObj_def, peelOffset_def, primalObj_def]
        have hlam_mul :
            lam * ((nu.oneSet.card : ℝ) + 1 +
                ∑ i ∈ nu.freeSet.erase j, (posPart (x i) / u i - posPart (-x i) / l i)) ≤
              lam * (EuclideanSpace.l0Norm x : ℝ) :=
          mul_le_mul_of_nonneg_left hl0_split hlam
        change (1 / 2 : ℝ) * ‖y‖ ^ 2 - (1 / 2 : ℝ) * ‖y - w‖ ^ 2 + lam * (nu.oneSet.card : ℝ) -
            ∑ i ∈ nu.oneSet, peelSlopeTerm l u i 0 (v i) -
            ∑ i ∈ nu.freeSet, peelSlopeTerm l u i lam (v i) +
            (peelSlopeTerm l u j lam (v j) - u j * posPart (v j) + lam) +
            α * posPart (-v j) ≤
          (1 / 2 : ℝ) * ‖y - mulVecEuclid A x‖ ^ 2 + lam * (EuclideanSpace.l0Norm x : ℝ)
        linarith
      · rw [indicator_of_false hxj, EReal.add_top_of_ne_bot (by
          simp [nodeBoxPrimalFun_def, nodePrimalFun_def, hxnu, hxbox])]
        exact le_top
    · rw [nodeBoxPrimalFun_def, indicator_of_false hxbox,
        EReal.add_top_of_ne_bot (by simp [nodePrimalFun_def, hxnu]),
        EReal.top_add_of_ne_bot (by by_cases h : x j > α <;> simp [h])]
      exact le_top
  · rw [nodeBoxPrimalFun_def, nodePrimalFun_def, indicator_of_false hxnu,
      EReal.add_top_of_ne_bot (EReal.coe_ne_bot _),
      EReal.top_add_of_ne_bot (by by_cases h : x ∈ Set.Icc l u <;> simp [h]),
      EReal.top_add_of_ne_bot (by by_cases h : x j > α <;> simp [h])]
    exact le_top

/-- Dual peeling condition implies the ideal peeling condition
(`sections/peeling.tex`). -/
theorem alpha_peeling_condition_implies_ideal {nu : BnbNode n} {A : Matrix (Fin m) (Fin n) ℝ}
    {y : EuclideanSpace ℝ (Fin m)} {lam pBar : ℝ} (hlam : 0 ≤ lam)
    {l u : EuclideanSpace ℝ (Fin n)} (hl : l ≤ 0) (hu : 0 ≤ u)
    {j : Fin n} (hj : j ∈ nu.freeSet) {α : ℝ} (hα : α ∈ Set.Ico 0 (u j))
    {w : EuclideanSpace ℝ (Fin m)}
    (hcond : pBar < dualPeelObj nu A y lam l u w + peelOffset A l u lam j w +
      α * posPart (-inner ℝ (colVec A j) w)) :
    (pBar : EReal) < perturbedNodeBoxPrimalVal nu A y lam l u j α :=
  lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr hcond)
    (lower_bound_on_peeling_metric hlam hl hu hj hα.1 w)

/-- Tractable entrywise peeling rule (nonnegative inner product case): if
$\mathbf{a}_j^{\mathrm{T}} \mathbf{w} \ge 0$ and
$\mathrm{D}^\nu(\mathbf{w}; \mathbf{l}, \mathbf{u}) +
\psi_j(\mathbf{w}; \mathbf{l}, \mathbf{u}) > \bar{p}$,
then setting $u'_j = 0$ is safe (`sections/peeling.tex`). -/
theorem entrywise_peeling_nonneg_safe {nu : BnbNode n} {A : Matrix (Fin m) (Fin n) ℝ}
    {y : EuclideanSpace ℝ (Fin m)} {lam pBar : ℝ} (hlam : 0 ≤ lam)
    {l u : EuclideanSpace ℝ (Fin n)} (hl : l ≤ 0) (hu : 0 ≤ u)
    {j : Fin n} (hj : j ∈ nu.freeSet)
    {w : EuclideanSpace ℝ (Fin m)} (hw : 0 ≤ inner ℝ (colVec A j) w)
    (hcond : pBar < dualPeelObj nu A y lam l u w + peelOffset A l u lam j w) :
    IsSafePeeledInterval nu A y lam pBar l u l (peelUpperCoord u j 0) := by
  rcases eq_or_lt_of_le (hu j) with huj0 | huj
  · have heq : peelUpperCoord u j 0 = u := by
      ext i
      by_cases hij : i = j
      · subst hij
        simpa using huj0
      · simp [hij]
    rw [heq]
    exact ⟨fun _ hx ↦ False.elim (hx.2 hx.1), Set.Subset.rfl⟩
  · have hcond0 :
        pBar < dualPeelObj nu A y lam l u w + peelOffset A l u lam j w +
          0 * posPart (-inner ℝ (colVec A j) w) := by
      simpa [posPart_neg_of_nonneg hw] using hcond
    exact ideal_peeling_test_safe ⟨le_rfl, huj⟩
      (alpha_peeling_condition_implies_ideal hlam hl hu hj ⟨le_rfl, huj⟩ hcond0)

/-- Tractable entrywise peeling rule (negative inner product case): if
$\mathbf{a}_j^{\mathrm{T}} \mathbf{w} < 0$, then setting $u'_j = \alpha$ for any
$\alpha \in [0, u_j)$ with $\alpha > \bar{\alpha}$ is safe
(`sections/peeling.tex`). -/
theorem entrywise_peeling_neg_safe {nu : BnbNode n} {A : Matrix (Fin m) (Fin n) ℝ}
    {y : EuclideanSpace ℝ (Fin m)} {lam pBar : ℝ} (hlam : 0 ≤ lam)
    {l u : EuclideanSpace ℝ (Fin n)} (hl : l ≤ 0) (hu : 0 ≤ u)
    {j : Fin n} (hj : j ∈ nu.freeSet)
    {w : EuclideanSpace ℝ (Fin m)} (hw : inner ℝ (colVec A j) w < 0)
    {α : ℝ} (hα : α ∈ Set.Ico 0 (u j))
    (hα_gt : peelThreshold nu A y lam pBar l u j w < α) :
    IsSafePeeledInterval nu A y lam pBar l u l (peelUpperCoord u j α) := by
  have hdenom_pos : 0 < posPart (-inner ℝ (colVec A j) w) := by
    rw [posPart_neg_of_nonpos (le_of_lt hw)]
    exact neg_pos.mpr hw
  rw [peelThreshold_def, div_lt_iff₀ hdenom_pos] at hα_gt
  have hcond :
      pBar < dualPeelObj nu A y lam l u w + peelOffset A l u lam j w +
        α * posPart (-inner ℝ (colVec A j) w) := by
    linarith
  exact ideal_peeling_test_safe hα
    (alpha_peeling_condition_implies_ideal hlam hl hu hj hα hcond)

/-- Parallel peeling: the intersection
$[\mathbf{l}', \mathbf{u}'] \cap [\mathbf{l}'', \mathbf{u}''] =
[\max(\mathbf{l}', \mathbf{l}''), \min(\mathbf{u}', \mathbf{u}'')]$
of two safe peeled intervals is again a safe peeled interval
(`sections/peeling.tex`). -/
theorem parallel_peeling_safe {nu : BnbNode n} {A : Matrix (Fin m) (Fin n) ℝ}
    {y : EuclideanSpace ℝ (Fin m)} {lam pBar : ℝ}
    {l u l' u' l'' u'' : EuclideanSpace ℝ (Fin n)}
    (hsafe1 : IsSafePeeledInterval nu A y lam pBar l u l' u')
    (hsafe2 : IsSafePeeledInterval nu A y lam pBar l u l'' u'') :
    IsSafePeeledInterval nu A y lam pBar l u (l' ⊔ l'') (u' ⊓ u'') := by
  have hinter : Set.Icc (l' ⊔ l'') (u' ⊓ u'') = Set.Icc l' u' ∩ Set.Icc l'' u'' :=
    Set.Icc_inter_Icc.symm
  refine ⟨?_, ?_⟩
  · intro x hx
    rw [hinter] at hx
    rcases hx with ⟨hxbox, hxnot_inter⟩
    by_cases hx1 : x ∈ Set.Icc l' u'
    · have hx2 : x ∉ Set.Icc l'' u'' := fun h2 ↦ hxnot_inter ⟨hx1, h2⟩
      exact hsafe2.1 x ⟨hxbox, hx2⟩
    · exact hsafe1.1 x ⟨hxbox, hx1⟩
  · rw [hinter]
    exact Set.Subset.trans Set.inter_subset_left hsafe1.2

/-- Propagating peeled intervals down the branch-and-bound tree: any interval
$[\mathbf{l}'', \mathbf{u}'']$ safely peeled at a child/descendant node $\nu'$ starting from a
parent-safe interval $[\mathbf{l}', \mathbf{u}']$ is safe relative to the root interval
$[\mathbf{l}, \mathbf{u}]$ (`sections/peeling.tex`). -/
theorem heritage_peeling_safe {nu nu' : BnbNode n}
    (hdesc : nu'.IsDescendantOf nu)
    {A : Matrix (Fin m) (Fin n) ℝ} {y : EuclideanSpace ℝ (Fin m)} {lam pBar : ℝ}
    {l u l' u' l'' u'' : EuclideanSpace ℝ (Fin n)}
    (hsafe_parent : IsSafePeeledInterval nu A y lam pBar l u l' u')
    (hsafe_child : IsSafePeeledInterval nu' A y lam pBar l' u' l'' u'') :
    IsSafePeeledInterval nu' A y lam pBar l u l'' u'' := by
  refine ⟨?_, Set.Subset.trans hsafe_child.2 hsafe_parent.2⟩
  intro x hx
  rcases hx with ⟨hxbox, hxnot''⟩
  by_cases hxbox' : x ∈ Set.Icc l' u'
  · have hstep : nodeBoxPrimalFun nu' A y lam l' u' x > (pBar : EReal) :=
      hsafe_child.1 x ⟨hxbox', hxnot''⟩
    have heq : nodeBoxPrimalFun nu' A y lam l u x = nodeBoxPrimalFun nu' A y lam l' u' x := by
      simp [nodeBoxPrimalFun_def, hxbox, hxbox']
    rw [heq]
    exact hstep
  · have hparent : nodeBoxPrimalFun nu A y lam l u x > (pBar : EReal) :=
      hsafe_parent.1 x ⟨hxbox, hxbox'⟩
    have hmono : nodeBoxPrimalFun nu A y lam l u x ≤ nodeBoxPrimalFun nu' A y lam l u x := by
      rw [nodeBoxPrimalFun_def, nodeBoxPrimalFun_def, nodePrimalFun_def, nodePrimalFun_def]
      exact add_le_add_left
        (add_le_add_right (indicator_mono fun hxnu' ↦ hdesc.feasibleSet_subset hxnu') _) _
    exact lt_of_lt_of_le hparent hmono

/-- Tree propagation specialized to child nodes and the nonnegative entrywise peeling rule
(`sections/peeling.tex`). -/
theorem heritage_entrywise_peeling_nonneg_safe {nu nu' : BnbNode n}
    (hchild : nu'.IsChildOf nu)
    {A : Matrix (Fin m) (Fin n) ℝ} {y : EuclideanSpace ℝ (Fin m)} {lam pBar : ℝ} (hlam : 0 ≤ lam)
    {l u l' u' : EuclideanSpace ℝ (Fin n)} (hl' : l' ≤ 0) (hu' : 0 ≤ u')
    (hsafe_parent : IsSafePeeledInterval nu A y lam pBar l u l' u')
    {j : Fin n} (hj : j ∈ nu'.freeSet)
    {w : EuclideanSpace ℝ (Fin m)} (hw : 0 ≤ inner ℝ (colVec A j) w)
    (hcond : pBar < dualPeelObj nu' A y lam l' u' w + peelOffset A l' u' lam j w) :
    IsSafePeeledInterval nu' A y lam pBar l u l' (peelUpperCoord u' j 0) :=
  heritage_peeling_safe hchild.isDescendantOf hsafe_parent
    (entrywise_peeling_nonneg_safe hlam hl' hu' hj hw hcond)

/-- Tree propagation specialized to child nodes and the negative entrywise peeling rule
(`sections/peeling.tex`). -/
theorem heritage_entrywise_peeling_neg_safe {nu nu' : BnbNode n}
    (hchild : nu'.IsChildOf nu)
    {A : Matrix (Fin m) (Fin n) ℝ} {y : EuclideanSpace ℝ (Fin m)} {lam pBar : ℝ} (hlam : 0 ≤ lam)
    {l u l' u' : EuclideanSpace ℝ (Fin n)} (hl' : l' ≤ 0) (hu' : 0 ≤ u')
    (hsafe_parent : IsSafePeeledInterval nu A y lam pBar l u l' u')
    {j : Fin n} (hj : j ∈ nu'.freeSet)
    {w : EuclideanSpace ℝ (Fin m)} (hw : inner ℝ (colVec A j) w < 0)
    {α : ℝ} (hα : α ∈ Set.Ico 0 (u' j))
    (hα_gt : peelThreshold nu' A y lam pBar l' u' j w < α) :
    IsSafePeeledInterval nu' A y lam pBar l u l' (peelUpperCoord u' j α) :=
  heritage_peeling_safe hchild.isDescendantOf hsafe_parent
    (entrywise_peeling_neg_safe hlam hl' hu' hj hw hα hα_gt)

/-- Intended-domain joint satisfiability witness on $(m, n) = (2, 3)$ with
$\nu = (\{0\}, \{1\})$, $\nu_\bullet = \{2\}$, demonstrating strict upper-bound tightening
$0 < u'_2 < u_2$ via `entrywise_peeling_neg_safe`. -/
theorem exists_nontrivial_safe_peeling_instance :
    let nu : BnbNode 3 := ⟨{0}, {1}, by decide⟩
    let A : Matrix (Fin 2) (Fin 3) ℝ :=
      Matrix.of fun r c ↦ if (r = 0 ∧ (c = 0 ∨ c = 2)) ∨ (r = 1 ∧ c = 1) then 1 else 0
    let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 2]
    let l : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![-2, -2, -2]
    let u : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![2, 2, 2]
    let u' : EuclideanSpace ℝ (Fin 3) := peelUpperCoord u 2 1
    IsSafePeeledInterval nu A y 1 2 l u l u' ∧ u' 2 < u 2 ∧ 0 < u' 2 := by
  intro nu A y l u u'
  let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 0]
  have hfree : (2 : Fin 3) ∈ nu.freeSet := by decide
  have hl : l ≤ 0 := by
    intro i
    fin_cases i <;> simp [l]
  have hu : 0 ≤ u := by
    intro i
    fin_cases i <;> simp [u]
  have hinner : inner ℝ (colVec A 2) w = -1 := by
    simp [PiLp.inner_apply, colVec_apply, A, w]
  have hw_neg : inner ℝ (colVec A 2) w < 0 := by linarith
  have hα : (1 : ℝ) ∈ Set.Ico 0 (u 2) := by
    refine ⟨zero_le_one, ?_⟩
    simp [u]
  have hdual : dualPeelObj nu A y 1 l u w = -(1 / 2) := by
    have hnuf : nu.freeSet = ({2} : Finset (Fin 3)) := by
      ext i
      fin_cases i
      all_goals simp [nu]
    simp only [dualPeelObj_def, PiLp.norm_sq_eq_of_L2, hnuf]
    simp [nu, y, w, A, l, u, peelSlopeTerm_def, posPart_def, colVec_apply, PiLp.inner_apply]
    norm_num [max_def]
  have hoff : peelOffset A l u 1 2 w = 2 := by
    simp [peelOffset_def, peelSlopeTerm_def, posPart_def, A, l, u, w, colVec_apply,
      PiLp.inner_apply]
    norm_num [max_def]
  have hthres : peelThreshold nu A y 1 2 l u 2 w < 1 := by
    rw [peelThreshold_def, hdual, hoff, hinner]
    simp
    norm_num
  refine ⟨entrywise_peeling_neg_safe zero_le_one hl hu hfree hw_neg hα hthres, ?_, ?_⟩
  · simp [u', u]
  · simp [u']

end MainPeelingResults

end Papers.arxiv_2302_14471
