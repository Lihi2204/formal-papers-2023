module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher DuPre, "Yet Another
   Quantitative Harris Theorem", arXiv:2303.04239v1, https://arxiv.org/abs/2303.04239v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_04239.SplitChain
public import PaperLib.Probability.MarkovChain.RegenerativeKac

/-!
# Split-Chain Regenerative Decomposition and Kac Measure (`arXiv:2303.04239`)

Formalization of the regenerative taboo decomposition and Kac invariant measure construction in
Appendix C (L245–276 and L317–318) of Christopher DuPre, *Yet Another Quantitative Harris Theorem*
(`arXiv:2303.04239`):

* Atom verification `isAtom_splitAtom`, inductive taboo step `tabooMeasure_succ`, and general
  first-entrance/last-exit regenerative decompositions `kernel_pow_eq_taboo_add_regenerative`,
  `kernel_pow_inter_eq_sum_taboo`, and `kernel_pow_eq_taboo_add_atom_regenerative`.
* Kac excursion invariant probability measure `splitInvariantMeasure` on `S × Bool`, its
  `S`-marginal `marginalInvariantMeasure`, Kac's formula
  `integral_splitInvariantMeasure_eq_tsum_taboo`, `V`-integrability bounds, and the
  `n`-step intertwining identity `splitKernel_pow_comp_splitMeasure`.
-/

noncomputable section

namespace Papers.arxiv_2303_04239

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal BigOperators Topology

public section

private lemma markovChainLaw_congr_kernel {α : Type*} [MeasurableSpace α]
    (ξ : Measure α) {κ₁ κ₂ : Kernel α α} (h : κ₁ = κ₂)
    [IsMarkovKernel κ₁] [IsMarkovKernel κ₂] :
    markovChainLaw ξ κ₁ = markovChainLaw ξ κ₂ := by subst h; congr 1

private lemma tabooMeasure_congr_kernel {α : Type*} [MeasurableSpace α]
    (B : Set α) (n : ℕ) (x : α) {κ₁ κ₂ : Kernel α α} (h : κ₁ = κ₂)
    [IsMarkovKernel κ₁] [IsMarkovKernel κ₂] :
    tabooMeasure κ₁ B n x = tabooMeasure κ₂ B n x := by subst h; congr 1

private lemma isMarkov_split {S : Type*} [MeasurableSpace S] (κ : Kernel S S) [IsMarkovKernel κ]
    {U : Set S} {δ : ℝ} {μ : Measure S} (hsm : IsQuantSmallSet κ U δ μ) :
    IsMarkovKernel (splitKernel κ hsm.measurableSet δ μ hsm.smallSetDoeblin) :=
  isMarkovKernel_splitKernel κ hsm.measurableSet hsm.smallSetDoeblin
    (by linarith [hsm.delta_le_one])

private lemma isProb_splitMeasure {S : Type*} [MeasurableSpace S] {κ : Kernel S S}
    [IsMarkovKernel κ] {U : Set S} {δ : ℝ} {μ : Measure S} (hsm : IsQuantSmallSet κ U δ μ) :
    IsProbabilityMeasure (splitMeasure hsm.measurableSet δ μ) := by
  have := hsm.isProbabilityMeasure; rw [splitMeasure_def]
  exact isProbabilityMeasure_nummelinLiftMeasure μ hsm.measurableSet
    (by linarith [hsm.delta_pos]) (by linarith [hsm.delta_le_one])

/-! ### 1. Atom, Taboo Measure, and Regenerative Decomposition -/

section RegenerativeDecomposition

variable {S : Type*} [MeasurableSpace S]

/-- `splitAtom U = U ×ˢ {true}` is an atom of `splitKernel` with atom law `splitMeasure hU δ μ`
(Appendix C, Definition L226–229 & L245). -/
theorem isAtom_splitAtom (κ : Kernel S S) [IsMarkovKernel κ]
    {U : Set S} {δ : ℝ} {μ : Measure S} (hsm : IsQuantSmallSet κ U δ μ) :
    IsAtom (splitKernel κ hsm.measurableSet δ μ hsm.smallSetDoeblin) (splitAtom U) := by
  have hU := hsm.measurableSet; have := isProb_splitMeasure hsm
  refine isAtom_iff.mpr ⟨measurableSet_splitAtom hU, splitMeasure hU δ μ, inferInstance,
    fun p hp ↦ ?_⟩
  rw [mem_splitAtom_iff] at hp
  rw [splitKernel_def, show p = (p.1, true) from Prod.ext rfl hp.2,
    nummelinSplitKernel_apply_true, splitMeasure_def]

omit [MeasurableSpace S] in
private lemma coe_le_firstReturnTime_iff {B : Set S} {m : ℕ} {ω : ℕ → S} :
    (m : WithTop ℕ) ≤ firstReturnTime B ω ↔ ∀ j ∈ Finset.Ico 1 m, ω j ∉ B := by
  rw [← not_lt, firstReturnTime_lt_iff]
  simp only [Set.mem_Ico, Finset.mem_Ico, not_exists, not_and]

omit [MeasurableSpace S] in
/-- **First-return equivalence at time `k ≥ 1`**:
`firstReturnTime B ω = k` iff `(∀ j ∈ Ico 1 k, ω j ∉ B) ∧ ω k ∈ B`. -/
theorem firstReturnTime_eq_coe_iff {B : Set S} {k : ℕ} (hk : 1 ≤ k) {ω : ℕ → S} :
    firstReturnTime B ω = (k : WithTop ℕ) ↔ (∀ j ∈ Finset.Ico 1 k, ω j ∉ B) ∧ ω k ∈ B := by
  refine ⟨fun heq ↦ ⟨coe_le_firstReturnTime_iff.mp heq.ge, ?_⟩, fun ⟨havoid, hkB⟩ ↦ ?_⟩
  · have hne : hittingAfter (fun n (w : ℕ → S) ↦ w n) B 1 ω ≠ ⊤ := by
      rw [← firstReturnTime_def, heq, Nat.cast_withTop]; exact WithTop.coe_ne_top
    have hh := hittingAfter_mem_set_of_ne_top hne
    rwa [show (hittingAfter (fun n (w : ℕ → S) ↦ w n) B 1 ω).untopA = k by
      rw [← firstReturnTime_def, heq, Nat.cast_withTop]; rfl] at hh
  · exact le_antisymm (firstReturnTime_le_iff.mpr ⟨k, ⟨hk, le_rfl⟩, hkB⟩)
      (coe_le_firstReturnTime_iff.mpr havoid)

/-- Diagonal taboo mass `tabooMeasure κ B n x B` equals `ℙ_x(τ_B = n)` for `n ≥ 1` (L279). -/
theorem tabooMeasure_self_eq_prob_firstReturnTime_eq (κ : Kernel S S) [IsMarkovKernel κ]
    {B : Set S} (hB : MeasurableSet B) {n : ℕ} (hn : 1 ≤ n) (x : S) :
    tabooMeasure κ B n x B =
      markovChainLaw (Measure.dirac x) κ {ω | firstReturnTime B ω = (n : WithTop ℕ)} := by
  rw [tabooMeasure_apply κ B n x hB]; congr 1; ext ω
  simp only [Set.mem_ofPred_eq, coe_le_firstReturnTime_iff,
    firstReturnTime_eq_coe_iff hn, and_comm]

private lemma measurableSet_le_firstReturnTime_piLE {B : Set S} (hB : MeasurableSet B) (n : ℕ) :
    MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ S) n]
      {ω : ℕ → S | (n : WithTop ℕ) ≤ firstReturnTime B ω} := by
  cases n with
  | zero =>
    rw [show {ω : ℕ → S | ((0 : ℕ) : WithTop ℕ) ≤ firstReturnTime B ω} = Set.univ from
      Set.eq_univ_of_forall fun ω ↦ by simp only [Set.mem_ofPred_eq]; exact zero_le]
    exact MeasurableSet.univ
  | succ k =>
    have hcompl : {ω : ℕ → S | ((k + 1 : ℕ) : WithTop ℕ) ≤ firstReturnTime B ω} =
        ({ω : ℕ → S | firstReturnTime B ω ≤ (k : WithTop ℕ)})ᶜ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_le]
      cases firstReturnTime B ω using WithTop.recTopCoe with
      | top => simp
      | coe m => simp only [Nat.cast_withTop, WithTop.coe_le_coe, WithTop.coe_lt_coe]; omega
    rw [hcompl]; exact MeasurableSet.compl (Filtration.mono _ (Nat.le_succ k) _
      ((isStoppingTime_firstReturnTime hB).measurableSet_le k))

/-- **Inductive taboo relation** (Appendix C, L261–263): for `n ≥ 1` and measurable `B, A`,
`tabooMeasure κ B (n + 1) x A = ∫⁻ y in Bᶜ, κ y A ∂(tabooMeasure κ B n x)`. -/
theorem tabooMeasure_succ (κ : Kernel S S) [IsMarkovKernel κ]
    {B : Set S} (hB : MeasurableSet B) {n : ℕ} (hn : 1 ≤ n) (x : S)
    {A : Set S} (hA : MeasurableSet A) :
    tabooMeasure κ B (n + 1) x A = ∫⁻ y in Bᶜ, κ y A ∂(tabooMeasure κ B n x) := by
  set En : Set (ℕ → S) := {ω | (n : WithTop ℕ) ≤ firstReturnTime B ω}
  have hEn1 : {ω : ℕ → S | ((n + 1 : ℕ) : WithTop ℕ) ≤ firstReturnTime B ω} =
      En ∩ (fun ω ↦ ω n) ⁻¹' Bᶜ := by
    ext ω; simp only [En, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_compl_iff, coe_le_firstReturnTime_iff, Finset.mem_Ico]
    exact ⟨fun h ↦ ⟨fun j hj ↦ h j ⟨hj.1, Nat.lt_succ_of_lt hj.2⟩, h n ⟨hn, lt_add_one n⟩⟩,
      fun ⟨h1, h2⟩ j ⟨hj1, hj2⟩ ↦ (Nat.lt_succ_iff.mp hj2).eq_or_lt.elim
        (fun h ↦ h ▸ h2) (fun h ↦ h1 j ⟨hj1, h⟩)⟩
  have hinter : {ω : ℕ → S | ω (n + 1) ∈ A ∧ ((n + 1 : ℕ) : WithTop ℕ) ≤ firstReturnTime B ω} =
      (En ∩ (fun ω ↦ ω n) ⁻¹' Bᶜ) ∩ (fun ω ↦ ω (n + 1)) ⁻¹' A := by
    rw [show {ω : ℕ → S | ω (n + 1) ∈ A ∧ ((n + 1 : ℕ) : WithTop ℕ) ≤ firstReturnTime B ω} =
        {ω | ((n + 1 : ℕ) : WithTop ℕ) ≤ firstReturnTime B ω} ∩ (fun ω ↦ ω (n + 1)) ⁻¹' A from
      Set.ext fun _ ↦ and_comm, hEn1]
  have hEnBc_pi := (measurableSet_le_firstReturnTime_piLE hB n).inter
    (Filtration.adapted_piLE (X := fun _ : ℕ ↦ S) n hB.compl)
  rw [tabooMeasure_apply κ B (n + 1) x hA, hinter,
    Measure.markovChainLaw_inter_preimage_eval_succ (Measure.dirac x) κ n hEnBc_pi hA,
    tabooMeasure_def, setLIntegral_map hB.compl (κ.measurable_coe hA) (measurable_pi_apply n),
    Set.inter_comm En _, ← Measure.restrict_restrict (hB.compl.preimage (measurable_pi_apply n))]

/-- **First regenerative decomposition** (Appendix C, L267): for all `n : ℕ` (and in particular
`n ≥ 1`) and measurable `B, A`,
`(κ ^ n) x A = tabooMeasure κ B n x A +`
`∑ j ∈ Ico 1 n, ∫⁻ w in B, tabooMeasure κ B (n - j) w A ∂((κ ^ j) x)`. -/
theorem kernel_pow_eq_taboo_add_regenerative (κ : Kernel S S) [IsMarkovKernel κ]
    {B : Set S} (hB : MeasurableSet B) (n : ℕ) (x : S) {A : Set S} (hA : MeasurableSet A) :
    (κ ^ n) x A = tabooMeasure κ B n x A +
      ∑ j ∈ Finset.Ico 1 n, ∫⁻ w in B, tabooMeasure κ B (n - j) w A ∂((κ ^ j) x) := by
  classical
  set P := markovChainLaw (Measure.dirac x) κ
  have hLHS : (κ ^ n) x A = P {ω : ℕ → S | ω n ∈ A} := by
    rw [show {ω : ℕ → S | ω n ∈ A} = (fun ω : ℕ → S ↦ ω n) ⁻¹' A from rfl,
      ← Measure.map_apply (measurable_pi_apply n) hA, Measure.markovChainLaw_map_eval,
      Measure.dirac_bind (κ ^ n).measurable]
  let E0 : Set (ℕ → S) := {ω : ℕ → S | ω n ∈ A ∧ (n : WithTop ℕ) ≤ firstReturnTime B ω}
  let L : ℕ → Set (ℕ → S) := fun j ↦
    {ω : ℕ → S | ω j ∈ B ∧ (∀ i ∈ Finset.Ico (j + 1) n, ω i ∉ B) ∧ ω n ∈ A}
  have hL_m (j : ℕ) : MeasurableSet (L j) :=
    (show L j = ((fun ω : ℕ → S ↦ ω j) ⁻¹' B) ∩ ((⋂ i, ⋂ (_ : i ∈ Finset.Ico (j + 1) n),
        (fun ω : ℕ → S ↦ ω i) ⁻¹' Bᶜ) ∩ ((fun ω : ℕ → S ↦ ω n) ⁻¹' A)) by ext; simp [L]) ▸
      (hB.preimage (measurable_pi_apply j)).inter ((MeasurableSet.iInter fun i ↦
        MeasurableSet.iInter fun _ ↦ hB.compl.preimage (measurable_pi_apply i)).inter
        (hA.preimage (measurable_pi_apply n)))
  have hpart : {ω : ℕ → S | ω n ∈ A} = E0 ∪ ⋃ j ∈ Finset.Ico 1 n, L j := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion, Finset.mem_Ico, E0, L]
    refine ⟨fun hωA ↦ ?_, fun h ↦ h.elim (fun h1 ↦ h1.1) fun ⟨_, _, _, _, hωA⟩ ↦ hωA⟩
    by_cases hret : (n : WithTop ℕ) ≤ firstReturnTime B ω
    · exact Or.inl ⟨hωA, hret⟩
    · obtain ⟨k, ⟨hk1, hkn⟩, hkB⟩ := firstReturnTime_lt_iff.mp (lt_of_not_ge hret)
      let s := (Finset.Ico 1 n).filter fun i ↦ ω i ∈ B
      have hs_ne : s.Nonempty := ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hk1, hkn⟩, hkB⟩⟩
      have hm := Finset.mem_filter.mp (s.max'_mem hs_ne)
      exact Or.inr ⟨s.max' hs_ne, Finset.mem_Ico.mp hm.1, hm.2, fun i ⟨_, hin⟩ hiB ↦
        absurd (s.le_max' i (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, hin⟩, hiB⟩))
          (by omega), hωA⟩
  have hdisj_0 : Disjoint E0 (⋃ j ∈ Finset.Ico 1 n, L j) :=
    Set.disjoint_iUnion₂_right.mpr fun j hj ↦ Set.disjoint_left.mpr fun ω ⟨_, hret⟩ ⟨hjB, _⟩ ↦
      absurd hjB (coe_le_firstReturnTime_iff.mp hret j hj)
  have hdisj_L : (Finset.Ico 1 n : Set ℕ).PairwiseDisjoint L := fun j₁ hj₁ j₂ hj₂ hne ↦ by
    rw [Function.onFun, Set.disjoint_left]; intro ω h1 h2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact h1.2.1 j₂ (Finset.mem_Ico.mpr ⟨by omega, (Finset.mem_Ico.mp hj₂).2⟩) h2.1
    · exact h2.2.1 j₁ (Finset.mem_Ico.mpr ⟨by omega, (Finset.mem_Ico.mp hj₁).2⟩) h1.1
  have hL_eval : ∀ j ∈ Finset.Ico 1 n,
      P (L j) = ∫⁻ w in B, tabooMeasure κ B (n - j) w A ∂((κ ^ j) x) := fun j hj ↦ by
    have hj_ico := Finset.mem_Ico.mp hj
    let H : Set (ℕ → S) := (fun ω : ℕ → S ↦ ω j) ⁻¹' B
    let Pref : Set (Fin (j + 1) → S) := {w : Fin (j + 1) → S | w (Fin.last j) ∈ B}
    have hPref_m : MeasurableSet Pref := hB.preimage (measurable_pi_apply (Fin.last j))
    let Tail : Set (ℕ → S) :=
      {u : ℕ → S | u (n - j) ∈ A ∧ ((n - j : ℕ) : WithTop ℕ) ≤ firstReturnTime B u}
    have hTail_m : MeasurableSet Tail := (hA.preimage (measurable_pi_apply (n - j))).inter
      (measurableSet_Ici.preimage (measurable_firstReturnTime hB))
    have hLj_eq : L j = H ∩ (shift S)^[j] ⁻¹' Tail := by
      ext ω; simp only [L, H, Tail, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq,
        coe_le_firstReturnTime_iff, Finset.mem_Ico, shift_iterate_apply]
      have hnj : j + (n - j) = n := Nat.add_sub_cancel' hj_ico.2.le
      refine ⟨fun ⟨hjB, hav, hωA⟩ ↦ ⟨hjB, by rwa [add_comm (n - j) j, hnj], fun m hm ↦ by
          rw [add_comm m j]; exact hav (j + m) ⟨by omega, by omega⟩⟩,
        fun ⟨hjB, hωA, hav⟩ ↦ ⟨hjB, fun i hi ↦ by
          have := hav (i - j) ⟨by omega, by omega⟩
          rwa [add_comm (i - j) j, Nat.add_sub_cancel' (by omega : j ≤ i)] at this,
          by rwa [add_comm (n - j) j, hnj] at hωA⟩⟩
    have hmap_sh :=
      Measure.markovChainLaw_restrict_map_shift_iterate (Measure.dirac x) κ j hPref_m
    rw [show (fun ω (i : Fin (j + 1)) ↦ ω i.1) ⁻¹' Pref = H by ext ω; simp [Pref, H],
      show (P.restrict H).map (fun ω : ℕ → S ↦ ω j) = ((κ ^ j) x).restrict B by
        rw [show H = (fun ω : ℕ → S ↦ ω j) ⁻¹' B from rfl,
          ← Measure.restrict_map (measurable_pi_apply j) hB, Measure.markovChainLaw_map_eval,
          Measure.dirac_bind (κ ^ j).measurable]] at hmap_sh
    rw [show P (L j) = (P.restrict H) ((shift S)^[j] ⁻¹' Tail) by
        rw [hLj_eq, Measure.restrict_apply (measurable_shift_iterate j hTail_m), Set.inter_comm],
      ← Measure.map_apply (measurable_shift_iterate j) hTail_m, hmap_sh,
      Measure.markovChainLaw_eq_comp, Measure.bind_apply hTail_m κ.markovChainKernel.aemeasurable]
    exact setLIntegral_congr_fun hB fun w _ ↦ by
      rw [Kernel.markovChainKernel_apply, tabooMeasure_apply κ B (n - j) w hA]
  rw [hLHS, hpart, measure_union hdisj_0 (Finset.measurableSet_biUnion _ fun j _ ↦ hL_m j),
    measure_biUnion_finset hdisj_L fun j _ ↦ hL_m j, ← tabooMeasure_apply κ B n x hA]
  exact congrArg (tabooMeasure κ B n x A + ·) (Finset.sum_congr rfl hL_eval)

/-- **Second regenerative decomposition** (first-visit factorization into `B ∩ S'` for `j ≥ 1`,
Appendix C, L267 & L272):
`(κ ^ j) x (B ∩ S') =`
`∑ k ∈ Ico 1 (j + 1), ∫⁻ v in B, (κ ^ (j - k)) v (B ∩ S') ∂(tabooMeasure κ B k x)`. -/
theorem kernel_pow_inter_eq_sum_taboo (κ : Kernel S S) [IsMarkovKernel κ]
    {B S' : Set S} (hB : MeasurableSet B) (hS' : MeasurableSet S') {j : ℕ} (hj : 1 ≤ j) (x : S) :
    (κ ^ j) x (B ∩ S') = ∑ k ∈ Finset.Ico 1 (j + 1),
      ∫⁻ v in B, (κ ^ (j - k)) v (B ∩ S') ∂(tabooMeasure κ B k x) := by
  set P := markovChainLaw (Measure.dirac x) κ
  have hLHS : (κ ^ j) x (B ∩ S') = P {ω : ℕ → S | ω j ∈ B ∩ S'} := by
    rw [show {ω : ℕ → S | ω j ∈ B ∩ S'} = (fun ω : ℕ → S ↦ ω j) ⁻¹' (B ∩ S') from rfl,
      ← Measure.map_apply (measurable_pi_apply j) (hB.inter hS'),
      Measure.markovChainLaw_map_eval, Measure.dirac_bind (κ ^ j).measurable]
  let F : ℕ → Set (ℕ → S) := fun k ↦
    {ω : ℕ → S | firstReturnTime B ω = (k : WithTop ℕ) ∧ ω j ∈ B ∩ S'}
  have hF_m (k : ℕ) : MeasurableSet (F k) :=
    ((measurableSet_singleton (k : WithTop ℕ)).preimage (measurable_firstReturnTime hB)).inter
      ((hB.inter hS').preimage (measurable_pi_apply j))
  have hpart : {ω : ℕ → S | ω j ∈ B ∩ S'} = ⋃ k ∈ Finset.Ico 1 (j + 1), F k := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_Ico, F]
    refine ⟨fun hω ↦ ?_, fun ⟨_, _, _, hω⟩ ↦ hω⟩
    have hle := firstReturnTime_le_iff.mpr ⟨j, ⟨hj, le_rfl⟩, hω.1⟩
    obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top WithTop.coe_ne_top hle)
    have h1 := one_le_firstReturnTime B ω
    rw [← hk, show (1 : WithTop ℕ) = WithTop.some 1 from rfl, WithTop.coe_le_coe] at h1
    rw [← hk, Nat.cast_withTop, WithTop.coe_le_coe] at hle
    exact ⟨k, ⟨h1, Nat.lt_succ_of_le hle⟩, by rw [← hk, Nat.cast_withTop], hω⟩
  have hdisj : (Finset.Ico 1 (j + 1) : Set ℕ).PairwiseDisjoint F := fun k₁ _ k₂ _ hne ↦ by
    rw [Function.onFun, Set.disjoint_left]; intro ω h1 h2
    exact hne (WithTop.coe_inj.mp (by rw [← Nat.cast_withTop, ← Nat.cast_withTop, ← h1.1, h2.1]))
  have hF_eval : ∀ k ∈ Finset.Ico 1 (j + 1),
      P (F k) = ∫⁻ v in B, (κ ^ (j - k)) v (B ∩ S') ∂(tabooMeasure κ B k x) := fun k hk ↦ by
    have hk_ico := Finset.mem_Ico.mp hk
    have hk1 : 1 ≤ k := hk_ico.1; have hkj : k ≤ j := Nat.lt_succ_iff.mp hk_ico.2
    let H : Set (ℕ → S) := {ω : ℕ → S | firstReturnTime B ω = (k : WithTop ℕ)}
    have hH_split : H = {ω : ℕ → S | (k : WithTop ℕ) ≤ firstReturnTime B ω} ∩
        (fun ω : ℕ → S ↦ ω k) ⁻¹' B := by
      ext ω; simp only [H, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage,
        firstReturnTime_eq_coe_iff hk1, coe_le_firstReturnTime_iff]
    have hH_pi : MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ S) k] H := by
      rw [hH_split]; exact (measurableSet_le_firstReturnTime_piLE hB k).inter
        (Filtration.adapted_piLE (X := fun _ : ℕ ↦ S) k hB)
    rw [Filtration.piLE_eq_comap_prefix] at hH_pi; obtain ⟨Pref, hPref_m, hPref_eq⟩ := hH_pi
    let Tail : Set (ℕ → S) := {u : ℕ → S | u (j - k) ∈ B ∩ S'}
    have hTail_m : MeasurableSet Tail := (hB.inter hS').preimage (measurable_pi_apply (j - k))
    have hFk_eq : F k = H ∩ (shift S)^[k] ⁻¹' Tail := by
      ext ω; simp only [F, H, Tail, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage,
        shift_iterate_apply]; rw [add_comm (j - k) k, Nat.add_sub_cancel' hkj]
    have hmap_sh :=
      Measure.markovChainLaw_restrict_map_shift_iterate (Measure.dirac x) κ k hPref_m
    have hmap_k : (P.restrict H).map (fun ω : ℕ → S ↦ ω k) =
        (tabooMeasure κ B k x).restrict B := by
      rw [hH_split, Set.inter_comm,
        ← Measure.restrict_restrict (hB.preimage (measurable_pi_apply k)),
        ← Measure.restrict_map (measurable_pi_apply k) hB, ← tabooMeasure_def]
    rw [hPref_eq, hmap_k] at hmap_sh
    rw [show P (F k) = (P.restrict H) ((shift S)^[k] ⁻¹' Tail) by
        rw [hFk_eq, Measure.restrict_apply (measurable_shift_iterate k hTail_m), Set.inter_comm],
      ← Measure.map_apply (measurable_shift_iterate k) hTail_m, hmap_sh,
      show Tail = (fun u : ℕ → S ↦ u (j - k)) ⁻¹' (B ∩ S') from rfl,
      ← Measure.map_apply (measurable_pi_apply (j - k)) (hB.inter hS'),
      Measure.markovChainLaw_map_eval,
      Measure.bind_apply (hB.inter hS') (κ ^ (j - k)).aemeasurable]
  rw [hLHS, hpart, measure_biUnion_finset hdisj fun k _ ↦ hF_m k]
  exact Finset.sum_congr rfl hF_eval

/-- Integral form of `kernel_pow_inter_eq_sum_taboo` over `B` for measurable `f : S → ℝ≥0∞`. -/
theorem setLIntegral_kernel_pow_eq_sum_taboo (κ : Kernel S S) [IsMarkovKernel κ]
    {B : Set S} (hB : MeasurableSet B) {j : ℕ} (hj : 1 ≤ j) (x : S)
    {f : S → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ w in B, f w ∂((κ ^ j) x) = ∑ k ∈ Finset.Ico 1 (j + 1),
      ∫⁻ v in B, (∫⁻ w in B, f w ∂((κ ^ (j - k)) v)) ∂(tabooMeasure κ B k x) := by
  let μL : Measure S := ((κ ^ j) x).restrict B
  let νk : ℕ → Measure S := fun k ↦
    ((tabooMeasure κ B k x).restrict B).bind fun v ↦ ((κ ^ (j - k)) v).restrict B
  have hsum_eq : μL = Measure.sum (fun k : ↥(Finset.Ico 1 (j + 1)) ↦ νk k.1) := by
    refine Measure.ext fun S' hS' ↦ ?_; rw [Measure.sum_apply _ hS']
    simp only [μL, νk, Measure.restrict_apply hS', Set.inter_comm S' B]
    rw [kernel_pow_inter_eq_sum_taboo κ hB hS' hj x, tsum_fintype, Finset.univ_eq_attach,
      ← Finset.sum_attach (Finset.Ico 1 (j + 1)) fun k ↦
        ∫⁻ v in B, (κ ^ (j - k)) v (B ∩ S') ∂(tabooMeasure κ B k x)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change _ = (Kernel.restrict (κ ^ (j - k.1)) hB ∘ₘ (tabooMeasure κ B k.1 x).restrict B) S'
    rw [Measure.bind_apply hS' ((Kernel.restrict (κ ^ (j - k.1)) hB).measurable).aemeasurable]
    exact setLIntegral_congr_fun hB fun v _ ↦ by
      rw [Kernel.restrict_apply, Measure.restrict_apply hS', Set.inter_comm S' B]
  change ∫⁻ w, f w ∂μL = _
  rw [hsum_eq, lintegral_sum_measure, tsum_fintype, Finset.univ_eq_attach,
    ← Finset.sum_attach (Finset.Ico 1 (j + 1)) fun k ↦
      ∫⁻ v in B, (∫⁻ w in B, f w ∂((κ ^ (j - k)) v)) ∂(tabooMeasure κ B k x)]
  exact Finset.sum_congr rfl fun k _ ↦
    Measure.lintegral_bind ((Kernel.restrict (κ ^ (j - k.1)) hB).measurable).aemeasurable
      hf.aemeasurable

/-- For an atom `α` of `κ`, `tabooMeasure κ α m y` (`m ≥ 1`) is constant over `y ∈ α`. -/
theorem tabooMeasure_atom_eq_of_mem {κ : Kernel S S} [IsMarkovKernel κ]
    {α : Set S} (hat : IsAtom κ α) {y₀ y : S} (hy₀ : y₀ ∈ α) (hy : y ∈ α) :
    ∀ {m : ℕ}, 1 ≤ m → tabooMeasure κ α m y = tabooMeasure κ α m y₀ := by
  rw [isAtom_iff] at hat; rcases hat with ⟨hα, ν, _, hν⟩; intro m hm
  induction m, hm using Nat.le_induction with
  | base => simp [tabooMeasure_one, hν y hy, hν y₀ hy₀]
  | succ m hm ih =>
    refine Measure.ext fun A hA ↦ ?_
    rw [tabooMeasure_succ κ hα hm y hA, tabooMeasure_succ κ hα hm y₀ hA, ih]

/-- For an atom `α` of `κ`, `(κ ^ m) y α = (κ ^ m) y₀ α` for all `m : ℕ` and `y, y₀ ∈ α`. -/
theorem kernel_pow_atom_apply_atom_eq {κ : Kernel S S}
    {α : Set S} (hat : IsAtom κ α) {y₀ y : S} (hy₀ : y₀ ∈ α) (hy : y ∈ α) (m : ℕ) :
    (κ ^ m) y α = (κ ^ m) y₀ α := by
  rw [isAtom_iff] at hat; rcases hat with ⟨_, ν, _, hν⟩; cases m with
  | zero =>
    rw [pow_zero, Kernel.one_def, Kernel.id_apply, Kernel.id_apply,
      Measure.dirac_apply_of_mem hy, Measure.dirac_apply_of_mem hy₀]
  | succ m =>
    rw [Kernel.pow_add κ m 1, pow_one, Kernel.comp_apply, Kernel.comp_apply, hν y hy, hν y₀ hy₀]

/-- **Atom-specialized regenerative decomposition** (Appendix C, L272): when `IsAtom κ α`
and `y₀ ∈ α`, for all `n : ℕ` (and in particular `n ≥ 1`) and measurable `A`:
`(κ ^ n) x A = tabooMeasure κ α n x A +`
`∑ j ∈ Ico 1 n, ∑ k ∈ Ico 1 (j + 1), taboo κ α k x α * κ^{j - k} y₀ α * taboo κ α (n - j) y₀ A`.
-/
theorem kernel_pow_eq_taboo_add_atom_regenerative (κ : Kernel S S) [IsMarkovKernel κ]
    {α : Set S} (hat : IsAtom κ α) {y₀ : S} (hy₀ : y₀ ∈ α) (n : ℕ) (x : S)
    {A : Set S} (hA : MeasurableSet A) :
    (κ ^ n) x A = tabooMeasure κ α n x A +
      ∑ j ∈ Finset.Ico 1 n, ∑ k ∈ Finset.Ico 1 (j + 1),
        tabooMeasure κ α k x α * (κ ^ (j - k)) y₀ α * tabooMeasure κ α (n - j) y₀ A := by
  have hα := (isAtom_iff.mp hat).1
  rw [kernel_pow_eq_taboo_add_regenerative κ hα n x hA]; congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_ico := Finset.mem_Ico.mp hj; have hnj : 1 ≤ n - j := by omega
  have hm_t : Measurable fun w : S ↦ tabooMeasure κ α (n - j) w A := by
    rw [show (fun w : S ↦ tabooMeasure κ α (n - j) w A) = fun w ↦ κ.markovChainKernel w
        {ω : ℕ → S | ω (n - j) ∈ A ∧ ((n - j : ℕ) : WithTop ℕ) ≤ firstReturnTime α ω} from
      funext fun w ↦ by rw [Kernel.markovChainKernel_apply, tabooMeasure_apply κ α (n - j) w hA]]
    exact κ.markovChainKernel.measurable_coe ((hA.preimage (measurable_pi_apply (n - j))).inter
      (measurableSet_Ici.preimage (measurable_firstReturnTime hα)))
  rw [setLIntegral_kernel_pow_eq_sum_taboo κ hα hj_ico.1 x hm_t]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hin1 : ∀ v ∈ α, ∫⁻ w in α, tabooMeasure κ α (n - j) w A ∂((κ ^ (j - k)) v) =
      (κ ^ (j - k)) y₀ α * tabooMeasure κ α (n - j) y₀ A := fun v hv ↦ by
    rw [setLIntegral_congr_fun hα fun w hw ↦ by rw [tabooMeasure_atom_eq_of_mem hat hy₀ hw hnj],
      setLIntegral_const, kernel_pow_atom_apply_atom_eq hat hy₀ hv (j - k), mul_comm]
  rw [setLIntegral_congr_fun hα hin1, setLIntegral_const]; ring

end RegenerativeDecomposition

/-! ### 2. Kac Invariant Measure `π̂` on `S × Bool` and Marginal `π` on `S` -/

section KacInvariantMeasure

variable {S : Type*} [MeasurableSpace S]

/-- **Split-chain excursion measure** `γ` accumulating occupation before `splitRegenTime`
starting from `splitMeasure hU δ μ` (built on `nummelinExcursionMeasure`). -/
def splitExcursionMeasure (κ : Kernel S S) [IsMarkovKernel κ] {U : Set S} {δ : ℝ}
    {μ : Measure S} (hsm : IsQuantSmallSet κ U δ μ) : Measure (S × Bool) :=
  have : IsMarkovKernel (nummelinSplitKernel κ hsm.measurableSet (δ / 2) μ
      (isSmallSetDoeblinMinorized_half hsm.smallSetDoeblin)) :=
    isMarkovKernel_nummelinSplitKernel κ hsm.measurableSet
      (isSmallSetDoeblinMinorized_half hsm.smallSetDoeblin) (by linarith [hsm.delta_le_one])
  nummelinExcursionMeasure κ hsm.measurableSet (δ / 2) μ
    (isSmallSetDoeblinMinorized_half hsm.smallSetDoeblin)

/-- Definitional unfolding of `splitExcursionMeasure`. -/
theorem splitExcursionMeasure_def (κ : Kernel S S) [IsMarkovKernel κ] {U : Set S} {δ : ℝ}
    {μ : Measure S} (hsm : IsQuantSmallSet κ U δ μ) :
    splitExcursionMeasure κ hsm =
      @nummelinExcursionMeasure S _ κ U hsm.measurableSet (δ / 2) μ
        (isSmallSetDoeblinMinorized_half hsm.smallSetDoeblin)
        (isMarkovKernel_nummelinSplitKernel κ hsm.measurableSet
          (isSmallSetDoeblinMinorized_half hsm.smallSetDoeblin)
          (by linarith [hsm.delta_le_one])) := by rfl

/-- Evaluation of `splitExcursionMeasure` on a measurable set `A`. -/
@[simp]
theorem splitExcursionMeasure_apply (κ : Kernel S S) [IsMarkovKernel κ] {U : Set S} {δ : ℝ}
    {μ : Measure S} (hsm : IsQuantSmallSet κ U δ μ) {A : Set (S × Bool)} (hA : MeasurableSet A) :
    splitExcursionMeasure κ hsm A =
      let K := splitKernel κ hsm.measurableSet δ μ hsm.smallSetDoeblin
      have : IsMarkovKernel K :=
        isMarkovKernel_splitKernel κ hsm.measurableSet hsm.smallSetDoeblin
          (by linarith [hsm.delta_le_one])
      ∑' n : ℕ, markovChainLaw (splitMeasure hsm.measurableSet δ μ) K
        {ω | (n : WithTop ℕ) < splitRegenTime ω ∧ ω n ∈ A} := by
  have := isMarkovKernel_nummelinSplitKernel κ hsm.measurableSet
    (isSmallSetDoeblinMinorized_half hsm.smallSetDoeblin) (by linarith [hsm.delta_le_one])
  have := isMarkov_split κ hsm
  rw [splitExcursionMeasure_def,
    nummelinExcursionMeasure_apply κ hsm.measurableSet (δ / 2) μ _ hA]
  exact tsum_congr fun n ↦ by
    rw [← splitMeasure_def hsm.measurableSet δ μ,
      markovChainLaw_congr_kernel _ (splitKernel_def κ hsm.measurableSet δ μ hsm.smallSetDoeblin)]

/-- **Kac split-chain invariant probability measure** `π̂ = (γ univ)⁻¹ • γ` on `S × Bool`
(Appendix C, L274). -/
def splitInvariantMeasure (κ : Kernel S S) [IsMarkovKernel κ] {U : Set S} {δ : ℝ}
    {μ : Measure S} (hsm : IsQuantSmallSet κ U δ μ) : Measure (S × Bool) :=
  (splitExcursionMeasure κ hsm Set.univ)⁻¹ • splitExcursionMeasure κ hsm

/-- Definitional unfolding of `splitInvariantMeasure`. -/
theorem splitInvariantMeasure_def (κ : Kernel S S) [IsMarkovKernel κ] {U : Set S} {δ : ℝ}
    {μ : Measure S} (hsm : IsQuantSmallSet κ U δ μ) :
    splitInvariantMeasure κ hsm =
      (splitExcursionMeasure κ hsm Set.univ)⁻¹ • splitExcursionMeasure κ hsm := by rfl

/-- Evaluation of `splitInvariantMeasure` on any set `A`. -/
@[simp]
theorem splitInvariantMeasure_apply (κ : Kernel S S) [IsMarkovKernel κ] {U : Set S} {δ : ℝ}
    {μ : Measure S} (hsm : IsQuantSmallSet κ U δ μ) (A : Set (S × Bool)) :
    splitInvariantMeasure κ hsm A =
      (splitExcursionMeasure κ hsm Set.univ)⁻¹ * splitExcursionMeasure κ hsm A := by
  rw [splitInvariantMeasure_def, _root_.smul_apply, smul_eq_mul]

/-- **Invariant probability measure `π` on `S`** obtained as the `Prod.fst`-marginal of
`splitInvariantMeasure` (Appendix C, L317). -/
def marginalInvariantMeasure (κ : Kernel S S) [IsMarkovKernel κ] {U : Set S} {δ : ℝ}
    {μ : Measure S} (hsm : IsQuantSmallSet κ U δ μ) : Measure S :=
  (splitInvariantMeasure κ hsm).map Prod.fst

/-- Definitional unfolding of `marginalInvariantMeasure`. -/
theorem marginalInvariantMeasure_def (κ : Kernel S S) [IsMarkovKernel κ] {U : Set S} {δ : ℝ}
    {μ : Measure S} (hsm : IsQuantSmallSet κ U δ μ) :
    marginalInvariantMeasure κ hsm = (splitInvariantMeasure κ hsm).map Prod.fst := by rfl

/-- Evaluation of `marginalInvariantMeasure` on a measurable set `A`. -/
@[simp]
theorem marginalInvariantMeasure_apply (κ : Kernel S S) [IsMarkovKernel κ] {U : Set S} {δ : ℝ}
    {μ : Measure S} (hsm : IsQuantSmallSet κ U δ μ) {A : Set S} (hA : MeasurableSet A) :
    marginalInvariantMeasure κ hsm A = splitInvariantMeasure κ hsm (Prod.fst ⁻¹' A) := by
  rw [marginalInvariantMeasure_def, Measure.map_apply measurable_fst hA]

private lemma splitMeasure_compl_prod_true_eq_zero {U : Set S} (hU : MeasurableSet U)
    (δ : ℝ) (ξ : Measure S) : splitMeasure hU δ ξ (Uᶜ ×ˢ ({true} : Set Bool)) = 0 := by
  have hA := hU.compl.prod (measurableSet_singleton true)
  rw [splitMeasure_def, nummelinLiftMeasure_def,
    Measure.bind_apply hA (nummelinCoinKernel hU (δ / 2)).aemeasurable]
  refine (lintegral_eq_zero_iff ((nummelinCoinKernel hU (δ / 2)).measurable_coe hA)).mpr
    (Eventually.of_forall fun y ↦ by by_cases hy : y ∈ U <;> simp [hy, Measure.dirac_apply' _ hA])

private lemma splitKernel_compl_prod_true_eq_zero (κ : Kernel S S) {U : Set S}
    (hU : MeasurableSet U) (δ : ℝ) (μ : Measure S)
    (hmin : IsSmallSetDoeblinMinorized κ U δ μ) (p : S × Bool) :
    splitKernel κ hU δ μ hmin p (Uᶜ ×ˢ ({true} : Set Bool)) = 0 := by
  rw [splitKernel_def]; rcases p with ⟨x, b⟩; cases b with
  | true =>
    rw [nummelinSplitKernel_apply_true, ← splitMeasure_def]
    exact splitMeasure_compl_prod_true_eq_zero hU δ μ
  | false =>
    rw [nummelinSplitKernel_apply_false, ← splitMeasure_def]
    exact splitMeasure_compl_prod_true_eq_zero hU δ _

/-- Under `ℙ_{ν_α}^K`, `(ω n).2 = true ↔ ω n ∈ splitAtom U` holds a.s. for all `n : ℕ`. -/
theorem ae_snd_eq_true_iff_mem_splitAtom_of_splitMeasure (κ : Kernel S S) [IsMarkovKernel κ]
    {U : Set S} {δ : ℝ} {μ : Measure S} (hsm : IsQuantSmallSet κ U δ μ) :
    let K := splitKernel κ hsm.measurableSet δ μ hsm.smallSetDoeblin
    have : IsMarkovKernel K :=
      isMarkovKernel_splitKernel κ hsm.measurableSet hsm.smallSetDoeblin
        (by linarith [hsm.delta_le_one])
    ∀ᵐ ω ∂markovChainLaw (splitMeasure hsm.measurableSet δ μ) K,
      ∀ n : ℕ, (ω n).2 = true ↔ ω n ∈ splitAtom U := by
  intro K hKm; have hU := hsm.measurableSet; have := isProb_splitMeasure hsm
  have hA := hU.compl.prod (measurableSet_singleton true)
  have hall : ∀ n : ℕ, ∀ᵐ ω ∂markovChainLaw (splitMeasure hU δ μ) K,
      ω n ∉ Uᶜ ×ˢ ({true} : Set Bool) := fun n ↦ by
    rw [ae_iff, show {ω : ℕ → S × Bool | ¬ω n ∉ Uᶜ ×ˢ ({true} : Set Bool)} =
        (fun ω : ℕ → S × Bool ↦ ω n) ⁻¹' (Uᶜ ×ˢ ({true} : Set Bool)) by ext; simp,
      ← Measure.map_apply (measurable_pi_apply n) hA, Measure.markovChainLaw_map_eval]
    cases n with
    | zero =>
      rw [pow_zero, Kernel.one_def, Measure.id_comp]
      exact splitMeasure_compl_prod_true_eq_zero hU δ μ
    | succ n =>
      rw [show n + 1 = 1 + n by omega, Kernel.pow_add K 1 n, pow_one, ← Measure.comp_assoc,
        Measure.bind_apply hA K.aemeasurable]
      exact (lintegral_eq_zero_iff (K.measurable_coe hA)).mpr (Eventually.of_forall fun p ↦
        splitKernel_compl_prod_true_eq_zero κ hU δ μ hsm.smallSetDoeblin p)
  filter_upwards [ae_all_iff.mpr hall] with ω hω n; simp only [mem_splitAtom_iff]
  exact ⟨fun ht ↦ ⟨by by_contra hnot; exact hω n ⟨hnot, ht⟩, ht⟩, fun h ↦ h.2⟩

/-- Under `ℙ_{ν_α}^K`, `splitRegenTime ω = firstEntryTime (splitAtom U) ω + 1` a.s. -/
theorem ae_splitRegenTime_eq_firstEntryTime_add_one (κ : Kernel S S) [IsMarkovKernel κ]
    {U : Set S} {δ : ℝ} {μ : Measure S} (hsm : IsQuantSmallSet κ U δ μ) :
    let K := splitKernel κ hsm.measurableSet δ μ hsm.smallSetDoeblin
    have : IsMarkovKernel K :=
      isMarkovKernel_splitKernel κ hsm.measurableSet hsm.smallSetDoeblin
        (by linarith [hsm.delta_le_one])
    ∀ᵐ ω ∂markovChainLaw (splitMeasure hsm.measurableSet δ μ) K,
      splitRegenTime ω = firstEntryTime (splitAtom U) ω + 1 := by
  intro K hKm
  filter_upwards [ae_snd_eq_true_iff_mem_splitAtom_of_splitMeasure κ hsm] with ω hω
  rw [splitRegenTime_def]; congr 1; apply WithTop.eq_of_forall_le_coe_iff; intro m
  rw [← Nat.cast_withTop, firstEntryTime_le_iff, Nat.cast_withTop, hittingAfter_le_iff]
  exact ⟨fun ⟨k, ⟨_, hkm⟩, hk⟩ ↦ ⟨k, hkm, (hω k).mp hk⟩,
    fun ⟨k, hkm, hk⟩ ↦ ⟨k, ⟨Nat.zero_le k, hkm⟩, (hω k).mpr hk⟩⟩

omit [MeasurableSpace S] in
private lemma toENNReal_add_one (t : WithTop ℕ) :
    ENat.toENNReal (t + (1 : WithTop ℕ)) = ENat.toENNReal t + 1 := by
  cases t using WithTop.recTopCoe with
  | top => change ENat.toENNReal ((⊤ : ℕ∞) + 1) = ENat.toENNReal ⊤ + 1; rw [top_add]; simp
  | coe m => change ENat.toENNReal ((m + 1 : ℕ) : ℕ∞) = ENat.toENNReal (m : ℕ∞) + 1; simp

/-- Exact identification of `splitExcursionMeasure` as a taboo measure series, its total mass
`1 ≤ γ univ < ∞`, and a.s. finiteness of `splitRegenTime` under `ℙ_{ν_α}^K`. -/
theorem splitExcursionMeasure_properties (κ : Kernel S S) [IsMarkovKernel κ]
    {U : Set S} {δ : ℝ} {μ : Measure S} (hsm : IsQuantSmallSet κ U δ μ)
    {V : S → ℝ} {lam b : ℝ} {C : Set S} (hdr : IsFosterDrift κ V lam b C)
    {N₀ : ℕ} {c M_U M_C : ℝ} (hpet : IsQuantPetite κ C U N₀ c)
    (hMU : ∀ x ∈ U, V x ≤ M_U) (hMC : ∀ x ∈ C, V x ≤ M_C) {x₀ : S} (hx₀ : x₀ ∈ U) :
    let K := splitKernel κ hsm.measurableSet δ μ hsm.smallSetDoeblin
    have : IsMarkovKernel K :=
      isMarkovKernel_splitKernel κ hsm.measurableSet hsm.smallSetDoeblin
        (by linarith [hsm.delta_le_one])
    let Pα := markovChainLaw (splitMeasure hsm.measurableSet δ μ) K
    let Px := markovChainLaw (Measure.dirac (x₀, true)) K
    let γ := splitExcursionMeasure κ hsm
    Pα {ω | splitRegenTime ω ≠ ⊤} = 1 ∧ 1 ≤ γ Set.univ ∧
      γ Set.univ ≤ ENNReal.ofReal (harrisSplitConst δ lam b c M_U M_C N₀ * M_U) ∧
      γ Set.univ = ENNReal.ofReal
        (∫ ω, ((WithTop.untopD 0 (firstReturnTime (splitAtom U) ω) : ℕ) : ℝ) ∂Px) ∧
      γ (splitAtom U) = 1 ∧
      γ = Measure.sum fun k : ℕ ↦ tabooMeasure K (splitAtom U) (k + 1) (x₀, true) := by
  intro K hKm Pα Px γ
  have hU := hsm.measurableSet; have hα := measurableSet_splitAtom hU
  have hmin' := isSmallSetDoeblinMinorized_half hsm.smallSetDoeblin
  have := isProb_splitMeasure hsm
  have := isMarkovKernel_nummelinSplitKernel κ hU hmin' (by linarith [hsm.delta_le_one])
  have hK_def : K = nummelinSplitKernel κ hU (δ / 2) μ hmin' :=
    splitKernel_def κ hU δ μ hsm.smallSetDoeblin
  have hKx₀ : K (x₀, true) = splitMeasure hU δ μ := by
    rw [hK_def, nummelinSplitKernel_apply_true, splitMeasure_def]
  have hmap_sh : Px.map (shift (S × Bool)) = Pα := by
    have h := Measure.markovChainLaw_map_shift_iterate (Measure.dirac (x₀, true)) K 1
    rwa [Function.iterate_one, pow_one, Measure.dirac_bind K.measurable, hKx₀] at h
  have hae_reg := ae_splitRegenTime_eq_firstEntryTime_add_one κ hsm
  have hγ_sum : γ = Measure.sum fun k : ℕ ↦ tabooMeasure K (splitAtom U) (k + 1) (x₀, true) := by
    refine Measure.ext fun A hA ↦ ?_
    rw [Measure.sum_apply _ hA]; dsimp only [γ]; rw [splitExcursionMeasure_apply κ hsm hA]
    refine tsum_congr fun k ↦ ?_
    have hcongr1 : Pα {ω : ℕ → S × Bool | (k : WithTop ℕ) < splitRegenTime ω ∧ ω k ∈ A} =
        Pα ({ω : ℕ → S × Bool | (k : WithTop ℕ) ≤ firstEntryTime (splitAtom U) ω} ∩
          (fun ω ↦ ω k) ⁻¹' A) := by
      refine measure_congr (hae_reg.mono fun ω hω ↦ ?_)
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]; rw [hω]
      cases firstEntryTime (splitAtom U) ω using WithTop.recTopCoe with
      | top => simp
      | coe m =>
        change ((k : ℕ) : WithTop ℕ) < ((m + 1 : ℕ) : WithTop ℕ) ∧ _ ↔ _
        simp only [Nat.cast_withTop, WithTop.coe_lt_coe, WithTop.coe_le_coe, Nat.lt_succ_iff]
    have hs_m : MeasurableSet ({ω : ℕ → S × Bool |
          (k : WithTop ℕ) ≤ firstEntryTime (splitAtom U) ω} ∩ (fun ω ↦ ω k) ⁻¹' A) :=
      (measurableSet_Ici.preimage (measurable_firstEntryTime hα)).inter
        (hA.preimage (measurable_pi_apply k))
    rw [hcongr1, ← hmap_sh, Measure.map_apply measurable_shift hs_m,
      tabooMeasure_apply K (splitAtom U) (k + 1) (x₀, true) hA]
    congr 1; ext ω; simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq,
      shift_apply, firstReturnTime_eq_one_add_firstEntryTime_shift (splitAtom U) ω]
    have hiff : ((k + 1 : ℕ) : WithTop ℕ) ≤
          1 + firstEntryTime (splitAtom U) (shift (S × Bool) ω) ↔
        (k : WithTop ℕ) ≤ firstEntryTime (splitAtom U) (shift (S × Bool) ω) := by
      cases firstEntryTime (splitAtom U) (shift (S × Bool) ω) using WithTop.recTopCoe with
      | top => simp
      | coe m =>
        change ((k + 1 : ℕ) : WithTop ℕ) ≤ ((1 + m : ℕ) : WithTop ℕ) ↔ _
        simp only [Nat.cast_withTop, WithTop.coe_le_coe]; omega
    exact and_comm.trans (and_congr_right fun _ ↦ hiff.symm)
  obtain ⟨hfin, _, _, _, _, _, _, _⟩ :=
    splitReturnAtom_moment_bound κ hsm hdr hpet hMU hMC (x₀, true)
  obtain ⟨hint_untop, huntop_le⟩ :=
    splitReturnAtom_untop_integrable_le κ hsm hdr hpet hMU hMC (x₀, true)
  have : IsProbabilityMeasure Pα := by dsimp only [Pα]; infer_instance
  have hrec : Pα {ω : ℕ → S × Bool | splitRegenTime ω ≠ ⊤} = 1 := by
    have hm_ent : MeasurableSet {ω' : ℕ → S × Bool | firstEntryTime (splitAtom U) ω' ≠ ⊤} :=
      ((measurableSet_singleton ⊤).preimage (measurable_firstEntryTime hα)).compl
    have hfin_ent : ∀ᵐ ω' ∂Pα, firstEntryTime (splitAtom U) ω' ≠ ⊤ := by
      rw [ae_iff, ← hmap_sh, show {a : ℕ → S × Bool | ¬firstEntryTime (splitAtom U) a ≠ ⊤} =
          {ω' | firstEntryTime (splitAtom U) ω' ≠ ⊤}ᶜ from rfl,
        Measure.map_apply measurable_shift hm_ent.compl]
      exact ae_iff.mp (hfin.mono fun ω hω htop ↦
        hω (by rw [firstReturnTime_eq_one_add_firstEntryTime_shift, htop, add_top]))
    refine (prob_compl_eq_zero_iff
      ((measurableSet_singleton ⊤).preimage measurable_splitRegenTime).compl).mp (ae_iff.mp ?_)
    filter_upwards [hae_reg, hfin_ent] with ω hω1 hω2 htop
    have htop' : splitRegenTime ω = ⊤ := by simpa using htop
    rw [hω1] at htop'; exact hω2 (by
      cases hE : firstEntryTime (splitAtom U) ω using WithTop.recTopCoe with
      | top => rfl
      | coe m => rw [hE] at htop'; exact absurd htop' WithTop.coe_ne_top)
  have hγ_univ_eq : γ Set.univ = ENNReal.ofReal
      (∫ ω, ((WithTop.untopD 0 (firstReturnTime (splitAtom U) ω) : ℕ) : ℝ) ∂Px) := by
    have hm_ent1 : Measurable fun ω' : ℕ → S × Bool ↦
        ENat.toENNReal (firstEntryTime (splitAtom U) ω') + 1 :=
      ((measurable_of_countable (f := fun t : WithTop ℕ ↦ ENat.toENNReal t)).comp
        (measurable_firstEntryTime hα)).add measurable_const
    have h4 : (fun ω ↦ ENat.toENNReal (firstReturnTime (splitAtom U) ω)) =ᵐ[Px] fun ω ↦
        ENNReal.ofReal ((WithTop.untopD 0 (firstReturnTime (splitAtom U) ω) : ℕ) : ℝ) := by
      filter_upwards [hfin] with ω hω; obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hω
      have he : ENat.toENNReal (firstReturnTime (splitAtom U) ω) = ENNReal.ofReal (m : ℝ) := by
        rw [← hm]; change ENat.toENNReal (m : ℕ∞) = ENNReal.ofReal (m : ℝ)
        rw [ENat.toENNReal_coe, ENNReal.ofReal_natCast]
      rw [he, show (firstReturnTime (splitAtom U) ω).untopD 0 = m by rw [← hm]; rfl]
    calc γ Set.univ = ∫⁻ ω', ENat.toENNReal (splitRegenTime ω') ∂Pα := by
          dsimp only [γ, Pα]; rw [splitExcursionMeasure_def,
            nummelinExcursionMeasure_univ κ hU (δ / 2) μ hmin', ← splitMeasure_def hU δ μ,
            markovChainLaw_congr_kernel _ hK_def]
      _ = ∫⁻ ω', (ENat.toENNReal (firstEntryTime (splitAtom U) ω') + 1) ∂Pα :=
          lintegral_congr_ae (hae_reg.mono fun ω hω ↦ by
            dsimp only; rw [hω]; exact toENNReal_add_one _)
      _ = ∫⁻ ω, ENat.toENNReal (firstReturnTime (splitAtom U) ω) ∂Px := by
          rw [← hmap_sh, MeasureTheory.lintegral_map hm_ent1 measurable_shift]
          exact lintegral_congr fun ω ↦ by
            rw [firstReturnTime_eq_one_add_firstEntryTime_shift (splitAtom U) ω,
              add_comm 1 (firstEntryTime (splitAtom U) (shift (S × Bool) ω)), toENNReal_add_one]
      _ = ENNReal.ofReal
            (∫ ω, ((WithTop.untopD 0 (firstReturnTime (splitAtom U) ω) : ℕ) : ℝ) ∂Px) := by
          rw [lintegral_congr_ae h4, ← ofReal_integral_eq_lintegral_ofReal hint_untop
            (ae_of_all Px fun _ ↦ Nat.cast_nonneg _)]
  have h1_le_γ : 1 ≤ γ Set.univ := by
    dsimp only [γ]; rw [splitExcursionMeasure_def,
      nummelinExcursionMeasure_univ κ hU (δ / 2) μ hmin', ← splitMeasure_def hU δ μ,
      ← markovChainLaw_congr_kernel _ hK_def]
    calc (1 : ℝ≥0∞) = ∫⁻ _, (1 : ℝ≥0∞) ∂Pα := by simp
      _ ≤ _ := lintegral_mono fun ω' ↦ by
          have h1 : (1 : ℕ) ≤ splitRegenTime ω' := by
            rw [splitRegenTime_def]
            cases hittingAfter (fun n (w : ℕ → S × Bool) ↦ (w n).2) {true} 0 ω'
                using WithTop.recTopCoe with
            | top => exact le_top
            | coe m => exact WithTop.coe_le_coe.mpr (Nat.succ_pos m)
          exact_mod_cast ENat.natCast_le_toENNReal.mpr h1
  have hγ_le : γ Set.univ ≤ ENNReal.ofReal (harrisSplitConst δ lam b c M_U M_C N₀ * M_U) := by
    rw [hγ_univ_eq]; refine ENNReal.ofReal_le_ofReal (huntop_le.trans ?_); rw [splitV_apply]
    exact mul_le_mul_of_nonneg_left (hMU x₀ hx₀) (harrisSplitConst_nonneg (M_U := M_U)
      (M_C := M_C) hsm.delta_pos hsm.delta_le_one hdr.lam_pos hdr.lam_lt_one hdr.b_nonneg
      hpet.c_pos hpet.one_le)
  have hγ_atom : γ (splitAtom U) = 1 := by
    have hsub (k : ℕ) : {ω : ℕ → S × Bool | (k : WithTop ℕ) < splitRegenTime ω ∧
          ω k ∈ Uᶜ ×ˢ ({true} : Set Bool)} ⊆
        {ω : ℕ → S × Bool | ¬∀ n : ℕ, (ω n).2 = true ↔ ω n ∈ splitAtom U} :=
      fun ω hω hall ↦ hω.2.1 (mem_splitAtom_iff.mp ((hall k).mp hω.2.2)).1
    have hcompl_zero : γ (Uᶜ ×ˢ ({true} : Set Bool)) = 0 := by
      dsimp only [γ]; rw [splitExcursionMeasure_apply κ hsm
        (hU.compl.prod (measurableSet_singleton true)), tsum_eq_zero_iff]
      exact fun k ↦ measure_mono_null (hsub k)
        (ae_iff.mp (ae_snd_eq_true_iff_mem_splitAtom_of_splitMeasure κ hsm))
    have htot : γ (Set.univ ×ˢ ({true} : Set Bool)) = 1 := by
      dsimp only [γ]; rw [splitExcursionMeasure_def,
        nummelinExcursionMeasure_atom κ hU (δ / 2) μ hmin', ← splitMeasure_def hU δ μ,
        ← markovChainLaw_congr_kernel _ hK_def]; exact hrec
    have hunion : (Set.univ : Set S) ×ˢ ({true} : Set Bool) =
        splitAtom U ∪ (Uᶜ ×ˢ ({true} : Set Bool)) := by
      ext ⟨x, b⟩; simp [mem_splitAtom_iff]; tauto
    have hdisj : Disjoint (splitAtom U) (Uᶜ ×ˢ ({true} : Set Bool)) :=
      Set.disjoint_left.mpr fun ⟨x, _⟩ h1 h2 ↦ h2.1 (mem_splitAtom_iff.mp h1).1
    rw [hunion, measure_union hdisj (hU.compl.prod (measurableSet_singleton true)), hcompl_zero,
      add_zero] at htot; exact htot
  exact ⟨hrec, h1_le_γ, hγ_le, hγ_univ_eq, hγ_atom, hγ_sum⟩

/-- `splitInvariantMeasure` is a `K`-invariant probability measure, and
`marginalInvariantMeasure` is a `κ`-invariant probability measure with
`splitInvariantMeasure = splitMeasure hU δ π` (Appendix C, L274 & L317). -/
theorem invariant_measures_properties (κ : Kernel S S) [IsMarkovKernel κ]
    {U : Set S} {δ : ℝ} {μ : Measure S} (hsm : IsQuantSmallSet κ U δ μ)
    {V : S → ℝ} {lam b : ℝ} {C : Set S} (hdr : IsFosterDrift κ V lam b C)
    {N₀ : ℕ} {c M_U M_C : ℝ} (hpet : IsQuantPetite κ C U N₀ c)
    (hMU : ∀ x ∈ U, V x ≤ M_U) (hMC : ∀ x ∈ C, V x ≤ M_C) :
    let K := splitKernel κ hsm.measurableSet δ μ hsm.smallSetDoeblin
    let πhat := splitInvariantMeasure κ hsm
    let π := marginalInvariantMeasure κ hsm
    IsProbabilityMeasure πhat ∧ K.Invariant πhat ∧
      πhat = splitMeasure hsm.measurableSet δ π ∧ IsProbabilityMeasure π ∧ κ.Invariant π ∧
      0 < πhat (splitAtom U) ∧ πhat (splitAtom U) = (splitExcursionMeasure κ hsm Set.univ)⁻¹ := by
  intro K πhat π; obtain ⟨x₀, hx₀⟩ := hsm.nonempty
  obtain ⟨_, h1_le, hle_top, _, hγ_atom, _⟩ :=
    splitExcursionMeasure_properties κ hsm hdr hpet hMU hMC hx₀
  have hU := hsm.measurableSet; have hmin' := isSmallSetDoeblinMinorized_half hsm.smallSetDoeblin
  have := hsm.isProbabilityMeasure; have := isMarkov_split κ hsm
  have hδ0 : 0 ≤ δ / 2 := by linarith [hsm.delta_pos]
  have hδ1 : δ / 2 ≤ 1 := by linarith [hsm.delta_le_one]
  have := isMarkovKernel_nummelinSplitKernel κ hU hmin' hδ1
  have := isMarkovKernel_nummelinStepKernel κ hU hmin'
  have hγ_pos : 0 < splitExcursionMeasure κ hsm Set.univ := zero_lt_one.trans_le h1_le
  have hγ_ne_top : splitExcursionMeasure κ hsm Set.univ ≠ ∞ :=
    (hle_top.trans_lt ENNReal.ofReal_lt_top).ne
  have hπhat_prob : IsProbabilityMeasure πhat :=
    ⟨by rw [splitInvariantMeasure_apply, ENNReal.inv_mul_cancel hγ_pos.ne' hγ_ne_top]⟩
  have hγ_inv : K.Invariant (splitExcursionMeasure κ hsm) := by
    dsimp only [K]; rw [splitKernel_def, splitExcursionMeasure_def]
    refine invariant_nummelinExcursionMeasure κ hU (δ / 2) μ hmin' hδ1 ?_
    rwa [← splitMeasure_def hU δ μ,
      ← markovChainLaw_congr_kernel _ (splitKernel_def κ hU δ μ hsm.smallSetDoeblin)]
  have hπhat_inv : K.Invariant πhat := by
    dsimp only [πhat]
    rw [Kernel.Invariant, splitInvariantMeasure_def, Measure.comp_smul, hγ_inv.def]
  set π' : Measure S := nummelinStepKernel κ hU (δ / 2) μ hmin' ∘ₘ πhat
  have hπhat_lift : πhat = nummelinLiftMeasure π' hU (δ / 2) :=
    hπhat_inv.def.symm.trans (by
      dsimp only [K]
      rw [splitKernel_def, nummelinSplitKernel_def, ← Measure.comp_assoc]; rfl)
  have hπ_eq_π' : π = π' := by
    dsimp only [π]; rw [marginalInvariantMeasure_def,
      show splitInvariantMeasure κ hsm = πhat from rfl, hπhat_lift,
      nummelinLiftMeasure_map_fst π' hU hδ0 hδ1]
  have hπhat_split : πhat = splitMeasure hU δ π := by rw [splitMeasure_def, hπ_eq_π', hπhat_lift]
  have hatom_eq : πhat (splitAtom U) = (splitExcursionMeasure κ hsm Set.univ)⁻¹ := by
    dsimp only [πhat]; rw [splitInvariantMeasure_apply, hγ_atom, mul_one]
  refine ⟨hπhat_prob, hπhat_inv, hπhat_split, ⟨by dsimp only [π]; rw [marginalInvariantMeasure_def,
      Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩,
    ?_, by rw [hatom_eq]; exact ENNReal.inv_pos.mpr hγ_ne_top, hatom_eq⟩
  rw [Kernel.Invariant, ← nummelinStepKernel_comp_coinKernel κ hU hmin',
    ← Measure.comp_assoc, ← nummelinLiftMeasure_def, ← splitMeasure_def, ← hπhat_split]
  exact hπ_eq_π'.symm

/-- Exact real atom stationary mass `π̂.real α = (𝔼_{(x₀, true)}[τ_α])⁻¹ > 0`
(Appendix C, L274). -/
theorem splitInvariantMeasure_real_splitAtom_eq (κ : Kernel S S) [IsMarkovKernel κ]
    {U : Set S} {δ : ℝ} {μ : Measure S} (hsm : IsQuantSmallSet κ U δ μ)
    {V : S → ℝ} {lam b : ℝ} {C : Set S} (hdr : IsFosterDrift κ V lam b C)
    {N₀ : ℕ} {c M_U M_C : ℝ} (hpet : IsQuantPetite κ C U N₀ c)
    (hMU : ∀ x ∈ U, V x ≤ M_U) (hMC : ∀ x ∈ C, V x ≤ M_C) {x₀ : S} (hx₀ : x₀ ∈ U) :
    let K := splitKernel κ hsm.measurableSet δ μ hsm.smallSetDoeblin
    have : IsMarkovKernel K :=
      isMarkovKernel_splitKernel κ hsm.measurableSet hsm.smallSetDoeblin
        (by linarith [hsm.delta_le_one])
    let Px := markovChainLaw (Measure.dirac (x₀, true)) K
    0 < (splitInvariantMeasure κ hsm).real (splitAtom U) ∧
      (splitInvariantMeasure κ hsm).real (splitAtom U) =
        (∫ ω, ((WithTop.untopD 0 (firstReturnTime (splitAtom U) ω) : ℕ) : ℝ) ∂Px)⁻¹ := by
  intro K hKm Px
  obtain ⟨_, h1_le, _, hγ_eq, _, _⟩ := splitExcursionMeasure_properties κ hsm hdr hpet hMU hMC hx₀
  obtain ⟨_, _, _, _, _, hatom_pos, hatom_eq⟩ :=
    invariant_measures_properties κ hsm hdr hpet hMU hMC
  refine ⟨?_, ?_⟩
  · rw [Measure.real]; refine ENNReal.toReal_pos hatom_pos.ne' ?_
    rw [hatom_eq]; exact ENNReal.inv_ne_top.mpr (zero_lt_one.trans_le h1_le).ne'
  · rw [Measure.real, hatom_eq, ENNReal.toReal_inv, hγ_eq,
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ Nat.cast_nonneg _)]

/-- Effective `ℝ≥0∞` upper bound on `∫⁻ p, ENNReal.ofReal (splitV V p) ∂splitExcursionMeasure`. -/
theorem lintegral_splitV_splitExcursionMeasure_le (κ : Kernel S S) [IsMarkovKernel κ]
    {U : Set S} {δ : ℝ} {μ : Measure S} (hsm : IsQuantSmallSet κ U δ μ)
    {V : S → ℝ} {lam b : ℝ} {C : Set S} (hdr : IsFosterDrift κ V lam b C)
    {N₀ : ℕ} {c M_U M_C : ℝ} (hpet : IsQuantPetite κ C U N₀ c)
    (hMU : ∀ x ∈ U, V x ≤ M_U) (hMC : ∀ x ∈ C, V x ≤ M_C) :
    ∫⁻ p, ENNReal.ofReal (splitV V p) ∂splitExcursionMeasure κ hsm ≤
      ENNReal.ofReal (splitAtomReturnStepBound δ lam b c M_U M_C N₀ * M_U) := by
  obtain ⟨x₀, hx₀⟩ := hsm.nonempty
  set K := splitKernel κ hsm.measurableSet δ μ hsm.smallSetDoeblin; have := isMarkov_split κ hsm
  obtain ⟨_, _, _, _, _, hγ_sum⟩ := splitExcursionMeasure_properties κ hsm hdr hpet hMU hMC hx₀
  obtain ⟨hfin, _, _, hint_step, _, _, _, hstep_le⟩ :=
    splitReturnAtom_moment_bound κ hsm hdr hpet hMU hMC (x₀, true)
  set rα := harrisSplitRate δ lam b c M_U M_C N₀
  have hrα1 := one_lt_harrisSplitRate (b := b) (M_U := M_U) (M_C := M_C) hsm.delta_pos
    hsm.delta_le_one hdr.lam_pos hdr.lam_lt_one hpet.c_pos hpet.one_le
  have hVm_split := measurable_splitV hdr.measurable
  have hV0_split : ∀ p : S × Bool, 0 ≤ splitV V p := fun p ↦ by
    rw [splitV_apply]; exact zero_le_one.trans (hdr.one_le p.1)
  have hγ_sum' : splitExcursionMeasure κ hsm =
      Measure.sum fun k : ℕ ↦ tabooMeasure K (splitAtom U) (k + 1) (x₀, true) :=
    hγ_sum.trans (congrArg Measure.sum (funext fun k ↦
      tabooMeasure_congr_kernel _ _ _ (rfl : splitKernel _ _ _ _ _ = K)))
  let Ek : ℕ → Set (ℕ → S × Bool) := fun k ↦
    {ω : ℕ → S × Bool | ((k + 1 : ℕ) : WithTop ℕ) ≤ firstReturnTime (splitAtom U) ω}
  let indV : ℕ → (ℕ → S × Bool) → ℝ≥0∞ := fun k ω ↦
    (Ek k).indicator (fun ω ↦ ENNReal.ofReal (splitV V (ω (k + 1)))) ω
  have hEk_m (k : ℕ) : MeasurableSet (Ek k) :=
    measurableSet_Ici.preimage
      (measurable_firstReturnTime (measurableSet_splitAtom hsm.measurableSet))
  have hterm_eq (k : ℕ) :
      ∫⁻ p, ENNReal.ofReal (splitV V p) ∂(tabooMeasure K (splitAtom U) (k + 1) (x₀, true)) =
        ∫⁻ ω, indV k ω ∂markovChainLaw (Measure.dirac (x₀, true)) K := by
    rw [tabooMeasure_def, MeasureTheory.lintegral_map hVm_split.ennreal_ofReal
        (measurable_pi_apply (k + 1)), lintegral_indicator (hEk_m k)]
  have hae_sum : (fun ω : ℕ → S × Bool ↦ ∑' k : ℕ, indV k ω) ≤ᵐ[
        markovChainLaw (Measure.dirac (x₀, true)) K] fun ω ↦ ENNReal.ofReal
        (∑ n ∈ Finset.Ico 1 ((firstReturnTime (splitAtom U) ω).untopD 0 + 1),
          splitV V (ω n) * rα ^ n) := by
    filter_upwards [hfin] with ω hω; obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hω
    have hsupp : ∀ k ∉ Finset.range m, indV k ω = 0 := fun k hk ↦
      Set.indicator_of_notMem (fun hmem ↦ by
        change ((k + 1 : ℕ) : WithTop ℕ) ≤ firstReturnTime (splitAtom U) ω at hmem
        rw [← hm, Nat.cast_withTop, WithTop.coe_le_coe] at hmem
        exact (Finset.mem_range.not.mp hk) (by omega)) _
    have hshift : (∑ k ∈ Finset.range m, indV k ω) =
        ∑ n ∈ Finset.Ico 1 (m + 1), ENNReal.ofReal (splitV V (ω n)) := by
      rw [← Nat.Ico_zero_eq_range, ← Finset.sum_Ico_add' _ 0 m 1]
      refine Finset.sum_congr rfl fun n hn ↦ Set.indicator_of_mem (by
        have := Finset.mem_Ico.mp hn
        change ((n + 1 : ℕ) : WithTop ℕ) ≤ firstReturnTime (splitAtom U) ω
        rw [← hm, Nat.cast_withTop, WithTop.coe_le_coe]; omega) _
    rw [tsum_eq_sum hsupp, show (firstReturnTime (splitAtom U) ω).untopD 0 = m by rw [← hm]; rfl,
      hshift, ← ENNReal.ofReal_sum_of_nonneg fun n _ ↦ hV0_split (ω n)]
    exact ENNReal.ofReal_le_ofReal (Finset.sum_le_sum fun n _ ↦
      le_mul_of_one_le_right (hV0_split _) (one_le_pow₀ hrα1.le))
  calc ∫⁻ p, ENNReal.ofReal (splitV V p) ∂splitExcursionMeasure κ hsm
      = ∫⁻ ω, ∑' k : ℕ, indV k ω ∂markovChainLaw (Measure.dirac (x₀, true)) K := by
          rw [hγ_sum', lintegral_sum_measure]; simp_rw [hterm_eq]
          exact (lintegral_tsum fun k ↦ ((hVm_split.ennreal_ofReal.comp
            (measurable_pi_apply (k + 1))).indicator (hEk_m k)).aemeasurable).symm
    _ ≤ ENNReal.ofReal (∫ ω,
          ∑ n ∈ Finset.Ico 1 ((firstReturnTime (splitAtom U) ω).untopD 0 + 1),
            splitV V (ω n) * rα ^ n ∂markovChainLaw (Measure.dirac (x₀, true)) K) := by
          rw [ofReal_integral_eq_lintegral_ofReal hint_step (ae_of_all _ fun ω ↦ Finset.sum_nonneg
            fun n _ ↦ mul_nonneg (hV0_split _) (pow_nonneg (zero_le_one.trans hrα1.le) n))]
          exact lintegral_mono_ae hae_sum
    _ ≤ ENNReal.ofReal (splitAtomReturnStepBound δ lam b c M_U M_C N₀ * M_U) := by
          refine ENNReal.ofReal_le_ofReal (hstep_le.trans ?_); rw [splitV_apply]
          exact mul_le_mul_of_nonneg_left (hMU x₀ hx₀) (splitAtomReturnStepBound_nonneg
            (M_U := M_U) (M_C := M_C) hsm.delta_pos hsm.delta_le_one hdr.lam_pos hdr.lam_lt_one
            hdr.b_nonneg hpet.c_pos hpet.one_le)

private lemma integrable_of_lintegral_splitV_lt_top {V : S → ℝ} (hVm : Measurable V)
    (hV1 : ∀ x, 1 ≤ V x) {ν : Measure (S × Bool)}
    (hV_lt : ∫⁻ p, ENNReal.ofReal (splitV V p) ∂ν < ⊤)
    {g : S × Bool → ℝ} (hg : Measurable g) (hg_bdd : IsWeightedBounded (splitV V) g) :
    Integrable g ν := by
  have hV1_s : ∀ p : S × Bool, 1 ≤ splitV V p := fun p ↦ by rw [splitV_apply]; exact hV1 p.1
  refine ⟨hg.aestronglyMeasurable, ?_⟩; rw [HasFiniteIntegral]
  calc ∫⁻ p, ‖g p‖ₑ ∂ν
      ≤ ∫⁻ p, ENNReal.ofReal (weightedNorm (splitV V) g) * ENNReal.ofReal (splitV V p) ∂ν :=
        lintegral_mono fun p ↦ by
          rw [← eNorm_norm, Real.eNorm_eq_ofReal (norm_nonneg _), Real.norm_eq_abs,
            ← ENNReal.ofReal_mul (weightedNorm_nonneg hV1_s)]
          exact ENNReal.ofReal_le_ofReal
            (abs_le_weightedNorm_mul (fun q ↦ zero_lt_one.trans_le (hV1_s q)) hg_bdd p)
    _ = ENNReal.ofReal (weightedNorm (splitV V) g) * ∫⁻ p, ENNReal.ofReal (splitV V p) ∂ν :=
        lintegral_const_mul _ (measurable_splitV hVm).ennreal_ofReal
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hV_lt

private lemma lintegral_splitV_splitInvariantMeasure_le (κ : Kernel S S) [IsMarkovKernel κ]
    {U : Set S} {δ : ℝ} {μ : Measure S} (hsm : IsQuantSmallSet κ U δ μ)
    {V : S → ℝ} {lam b : ℝ} {C : Set S} (hdr : IsFosterDrift κ V lam b C)
    {N₀ : ℕ} {c M_U M_C : ℝ} (hpet : IsQuantPetite κ C U N₀ c)
    (hMU : ∀ x ∈ U, V x ≤ M_U) (hMC : ∀ x ∈ C, V x ≤ M_C) :
    ∫⁻ p, ENNReal.ofReal (splitV V p) ∂splitInvariantMeasure κ hsm ≤
      ENNReal.ofReal (splitAtomReturnStepBound δ lam b c M_U M_C N₀ * M_U) := by
  obtain ⟨x₀, hx₀⟩ := hsm.nonempty
  obtain ⟨_, h1_le, _, _, _, _⟩ := splitExcursionMeasure_properties κ hsm hdr hpet hMU hMC hx₀
  rw [splitInvariantMeasure_def, lintegral_smul_measure, smul_eq_mul]
  calc (splitExcursionMeasure κ hsm Set.univ)⁻¹ *
        ∫⁻ p, ENNReal.ofReal (splitV V p) ∂splitExcursionMeasure κ hsm
      ≤ 1 * ∫⁻ p, ENNReal.ofReal (splitV V p) ∂splitExcursionMeasure κ hsm := by
        have := ENNReal.inv_le_one.mpr h1_le; gcongr
    _ ≤ ENNReal.ofReal (splitAtomReturnStepBound δ lam b c M_U M_C N₀ * M_U) := by
        rw [one_mul]; exact lintegral_splitV_splitExcursionMeasure_le κ hsm hdr hpet hMU hMC

/-- Effective upper bound on `∫⁻ p, ENNReal.ofReal (splitV V p) ∂splitInvariantMeasure` and
`splitInvariantMeasure` `V`-weighted integrability. -/
theorem splitInvariantMeasure_integrable_of_weightedBounded (κ : Kernel S S) [IsMarkovKernel κ]
    {U : Set S} {δ : ℝ} {μ : Measure S} (hsm : IsQuantSmallSet κ U δ μ)
    {V : S → ℝ} {lam b : ℝ} {C : Set S} (hdr : IsFosterDrift κ V lam b C)
    {N₀ : ℕ} {c M_U M_C : ℝ} (hpet : IsQuantPetite κ C U N₀ c)
    (hMU : ∀ x ∈ U, V x ≤ M_U) (hMC : ∀ x ∈ C, V x ≤ M_C)
    {g : S × Bool → ℝ} (hg : Measurable g) (hg_bdd : IsWeightedBounded (splitV V) g) :
    Integrable g (splitInvariantMeasure κ hsm) :=
  integrable_of_lintegral_splitV_lt_top hdr.measurable hdr.one_le
    ((lintegral_splitV_splitInvariantMeasure_le κ hsm hdr hpet hMU hMC).trans_lt
      ENNReal.ofReal_lt_top) hg hg_bdd

/-- `V`-integrability and effective integral bound for `marginalInvariantMeasure`. -/
theorem marginalInvariantMeasure_integrable_V (κ : Kernel S S) [IsMarkovKernel κ]
    {U : Set S} {δ : ℝ} {μ : Measure S} (hsm : IsQuantSmallSet κ U δ μ)
    {V : S → ℝ} {lam b : ℝ} {C : Set S} (hdr : IsFosterDrift κ V lam b C)
    {N₀ : ℕ} {c M_U M_C : ℝ} (hpet : IsQuantPetite κ C U N₀ c)
    (hMU : ∀ x ∈ U, V x ≤ M_U) (hMC : ∀ x ∈ C, V x ≤ M_C) :
    Integrable V (marginalInvariantMeasure κ hsm) ∧
      ∫ x, V x ∂marginalInvariantMeasure κ hsm ≤
        splitAtomReturnStepBound δ lam b c M_U M_C N₀ * M_U := by
  have hbV : IsWeightedBounded (splitV V) (splitV V) :=
    (isWeightedBounded_iff_exists fun p : S × Bool ↦ by
      rw [splitV_apply]; exact zero_lt_one.trans_le (hdr.one_le p.1)).mpr
      ⟨1, fun p : S × Bool ↦ by
        rw [splitV_apply, abs_of_nonneg (zero_le_one.trans (hdr.one_le p.1)), one_mul]⟩
  have hint_hat : Integrable (fun p : S × Bool ↦ V p.1) (splitInvariantMeasure κ hsm) := by
    rw [show (fun p : S × Bool ↦ V p.1) = splitV V from (funext (splitV_apply V)).symm]
    exact splitInvariantMeasure_integrable_of_weightedBounded κ hsm hdr hpet hMU hMC
      (measurable_splitV hdr.measurable) hbV
  have hint_marg : Integrable V (marginalInvariantMeasure κ hsm) := by
    rw [marginalInvariantMeasure_def]
    exact (integrable_map_measure hdr.measurable.aestronglyMeasurable
      measurable_fst.aemeasurable).mpr hint_hat
  have hle_enn : ∫⁻ x, ENNReal.ofReal (V x) ∂marginalInvariantMeasure κ hsm ≤
      ENNReal.ofReal (splitAtomReturnStepBound δ lam b c M_U M_C N₀ * M_U) := by
    rw [marginalInvariantMeasure_def,
      MeasureTheory.lintegral_map hdr.measurable.ennreal_ofReal measurable_fst]
    simp_rw [← splitV_apply V]
    exact lintegral_splitV_splitInvariantMeasure_le κ hsm hdr hpet hMU hMC
  have hB0 : 0 ≤ splitAtomReturnStepBound δ lam b c M_U M_C N₀ * M_U :=
    mul_nonneg (splitAtomReturnStepBound_nonneg (M_U := M_U) (M_C := M_C) hsm.delta_pos
      hsm.delta_le_one hdr.lam_pos hdr.lam_lt_one hdr.b_nonneg hpet.c_pos hpet.one_le)
      (zero_le_one.trans (one_le_of_forall_le_on_nonempty hsm.nonempty hdr.one_le hMU))
  rw [← ofReal_integral_eq_lintegral_ofReal hint_marg
    (ae_of_all _ fun x ↦ zero_le_one.trans (hdr.one_le x))] at hle_enn
  exact ⟨hint_marg, (ENNReal.ofReal_le_ofReal_iff hB0).mp hle_enn⟩

/-- **Kac's formula** (Appendix C, L276 & L286): for measurable `g : S × Bool → ℝ` with
`IsWeightedBounded (splitV V) g` and `x₀ ∈ U`,
`∫ p, g p ∂splitInvariantMeasure = splitInvariantMeasure.real (splitAtom U) *`
`∑' k, ∫ y, g y ∂(tabooMeasure K (splitAtom U) (k + 1) (x₀, true))`. -/
theorem integral_splitInvariantMeasure_eq_tsum_taboo (κ : Kernel S S) [IsMarkovKernel κ]
    {U : Set S} {δ : ℝ} {μ : Measure S} (hsm : IsQuantSmallSet κ U δ μ)
    {V : S → ℝ} {lam b : ℝ} {C : Set S} (hdr : IsFosterDrift κ V lam b C)
    {N₀ : ℕ} {c M_U M_C : ℝ} (hpet : IsQuantPetite κ C U N₀ c)
    (hMU : ∀ x ∈ U, V x ≤ M_U) (hMC : ∀ x ∈ C, V x ≤ M_C)
    {x₀ : S} (hx₀ : x₀ ∈ U) {g : S × Bool → ℝ} (hg : Measurable g)
    (hg_bdd : IsWeightedBounded (splitV V) g) :
    let K := splitKernel κ hsm.measurableSet δ μ hsm.smallSetDoeblin
    have : IsMarkovKernel K :=
      isMarkovKernel_splitKernel κ hsm.measurableSet hsm.smallSetDoeblin
        (by linarith [hsm.delta_le_one])
    (∀ k : ℕ, Integrable g (tabooMeasure K (splitAtom U) (k + 1) (x₀, true))) ∧
      Summable (fun k : ℕ ↦ ∫ y, g y ∂(tabooMeasure K (splitAtom U) (k + 1) (x₀, true))) ∧
      ∫ p, g p ∂splitInvariantMeasure κ hsm =
        (splitInvariantMeasure κ hsm).real (splitAtom U) *
          ∑' k : ℕ, ∫ y, g y ∂(tabooMeasure K (splitAtom U) (k + 1) (x₀, true)) := by
  intro K hKm
  obtain ⟨_, _, _, _, _, hγ_sum⟩ := splitExcursionMeasure_properties κ hsm hdr hpet hMU hMC hx₀
  obtain ⟨_, _, _, _, _, _, hatom_eq⟩ := invariant_measures_properties κ hsm hdr hpet hMU hMC
  have hγ_sum' : splitExcursionMeasure κ hsm =
      Measure.sum fun k : ℕ ↦ tabooMeasure K (splitAtom U) (k + 1) (x₀, true) :=
    hγ_sum.trans (congrArg Measure.sum (funext fun k ↦
      tabooMeasure_congr_kernel _ _ _ (rfl : splitKernel _ _ _ _ _ = K)))
  have hint_γ : Integrable g
      (Measure.sum fun k : ℕ ↦ tabooMeasure K (splitAtom U) (k + 1) (x₀, true)) :=
    hγ_sum' ▸ integrable_of_lintegral_splitV_lt_top hdr.measurable hdr.one_le
      ((lintegral_splitV_splitExcursionMeasure_le κ hsm hdr hpet hMU hMC).trans_lt
        ENNReal.ofReal_lt_top) hg hg_bdd
  have hint_k : ∀ k : ℕ, Integrable g (tabooMeasure K (splitAtom U) (k + 1) (x₀, true)) :=
    fun k ↦ hint_γ.mono_measure
      (Measure.le_sum (fun m ↦ tabooMeasure K (splitAtom U) (m + 1) (x₀, true)) k)
  have hsum_norm : Summable fun k : ℕ ↦
      ∫ y, ‖g y‖ ∂(tabooMeasure K (splitAtom U) (k + 1) (x₀, true)) := by
    have hfin := hint_γ.hasFiniteIntegral; rw [HasFiniteIntegral, lintegral_sum_measure] at hfin
    refine (ENNReal.summable_toReal hfin.ne).congr fun k ↦ ?_
    simp_rw [← eNorm_norm (g _), Real.eNorm_eq_ofReal (norm_nonneg _)]
    rw [← ofReal_integral_eq_lintegral_ofReal (hint_k k).norm
        (ae_of_all _ fun _ ↦ norm_nonneg _),
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
  refine ⟨hint_k, hsum_norm.of_norm_bounded fun k ↦ by
      rw [Real.norm_eq_abs]; exact abs_integral_le_integral_abs, ?_⟩
  rw [Measure.real, hatom_eq, splitInvariantMeasure_def, integral_smul_measure, smul_eq_mul,
    hγ_sum', integral_sum_measure hint_γ]

/-- **Nummelin `n`-step intertwining identity**:
`(splitKernel ^ n) ∘ₘ splitMeasure hU δ (Measure.dirac x) = splitMeasure hU δ ((κ ^ n) x)`. -/
theorem splitKernel_pow_comp_splitMeasure (κ : Kernel S S) [IsMarkovKernel κ]
    {U : Set S} {δ : ℝ} {μ : Measure S} (hsm : IsQuantSmallSet κ U δ μ) (n : ℕ) (x : S) :
    ((splitKernel κ hsm.measurableSet δ μ hsm.smallSetDoeblin ^ n) ∘ₘ
        splitMeasure hsm.measurableSet δ (Measure.dirac x)) =
      splitMeasure hsm.measurableSet δ ((κ ^ n) x) := by
  have hU := hsm.measurableSet; induction n with
  | zero => simp [Kernel.one_def, Kernel.id_apply]
  | succ n ih =>
    rw [show n + 1 = 1 + n by omega, Kernel.pow_add, pow_one, ← Measure.comp_assoc, ih,
      splitKernel_def, splitMeasure_def, nummelinSplitKernel_comp_liftMeasure,
      Kernel.pow_add, pow_one, Kernel.comp_apply, ← splitMeasure_def]

end KacInvariantMeasure

end

end Papers.arxiv_2303_04239
