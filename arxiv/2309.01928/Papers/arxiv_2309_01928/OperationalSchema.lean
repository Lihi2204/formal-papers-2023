module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laszlo E. Szabo, Marton Gomori, Zalan
   Gyenis, "Questionable and Unquestionable in Quantum Mechanics", arXiv:2309.01928 (v3),
   https://arxiv.org/abs/2309.01928v3. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_01928.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# The General Operational Schema and State Determination (`arXiv:2309.01928v3`)

This module formalizes the core structural results of Sections 2 and 3 of László E. Szabó,
Márton Gömöri, and Zalán Gyenis, *Questionable and Unquestionable in Quantum Mechanics*
(`arXiv:2309.01928v3`):

1. **Cardinality of $S_{\max}^M$**: $1 + M + |S_{\max}^M| = 2^M$
   (`one_add_totalOutcomes_add_card_maxConjSet`).
2. **Canonical measurement truth assignment $\vec{\eta}(\vec{\varepsilon})$**: equation (18),
showing that under `(E1)` and `(E2)` an atom
   $\Delta_{\vec{\varepsilon}, \vec{\eta}}$ has nonzero probability only when
   $\eta = \vec{\eta}(\vec{\varepsilon})$ (`canonicalMeasAssignment`,
   `atomProb_ne_zero_iff_meas_iff`, `atomProb_eq_zero_of_ne_canonicalMeasAssignment`).
3. **Theorem 1**: The state vector $\vec{Z}$ together with the single
   and joint measurement relative frequencies uniquely determine $p$ on the whole event algebra
   $\mathcal{A}$ (`relFreqFunc_unique_of_state_and_measFreq`, `prob_unique_of_state_and_measFreq`).
4. **Lemma 2**: Sub-conjunction monotonicity $Z_s \le Z_{s'}$ and membership
   $\vec{Z} \in \varphi(M, S)$ (`IsPossibleState`, `mem_phiPolytope_of_isPossibleState`).
5. **Lemma 3**: Convexity of the set of theoretically possible states
   under convex combinations (`simplexMix`, `isPossibleState_convexCombo`,
   `convex_isPossibleState`) and membership of binary vertices
   (`binaryVertexOfChoice_mem_isPossibleState`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2309_01928

namespace OperationalSetup

/-! ### 1. Cardinality of $S_{\max}^M$ -/

/-- The total number of equations in the linear system (19)–(22) determining the atomic relative
frequencies from the state vector $\vec{Z}$ and the measurement frequencies satisfies
$1 + M + |S_{\max}^M| = 2^M$. -/
theorem one_add_totalOutcomes_add_card_maxConjSet (S : OperationalSetup) :
    1 + S.totalOutcomes + S.maxConjSet.card = 2 ^ S.totalOutcomes := by
  let U : Finset S.OutcomeIdx := Finset.univ
  have hU_card : U.card = S.totalOutcomes := by rw [Finset.card_univ, S.card_outcomeIdx]
  have hP0 : (Finset.powersetCard 0 U).card = 1 := by
    rw [Finset.card_powersetCard, hU_card, Nat.choose_zero_right]
  have hP1 : (Finset.powersetCard 1 U).card = S.totalOutcomes := by
    rw [Finset.card_powersetCard, hU_card, Nat.choose_one_right]
  have hdisj01 : Disjoint (Finset.powersetCard 0 U) (Finset.powersetCard 1 U) := by
    rw [Finset.disjoint_left]
    intro s hs0 hs1
    have h0 := (Finset.mem_powersetCard.1 hs0).2
    have h1 := (Finset.mem_powersetCard.1 hs1).2
    omega
  have hlt2 :
      Finset.univ.filter (fun s : Finset S.OutcomeIdx ↦ s.card < 2) =
        Finset.powersetCard 0 U ∪ Finset.powersetCard 1 U := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_powersetCard, U, Finset.subset_univ]
    omega
  have hdisj_max :
      Disjoint (Finset.univ.filter (fun s : Finset S.OutcomeIdx ↦ s.card < 2)) S.maxConjSet := by
    rw [Finset.disjoint_left]
    intro s hs1 hs2
    have h1 : s.card < 2 := (Finset.mem_filter.1 hs1).2
    have h2 : 2 ≤ s.card := mem_maxConjSet.1 hs2
    omega
  have hunion_max :
      Finset.univ.filter (fun s : Finset S.OutcomeIdx ↦ s.card < 2) ∪ S.maxConjSet =
        (Finset.univ : Finset (Finset S.OutcomeIdx)) := by
    ext s
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, mem_maxConjSet,
      iff_true]
    exact lt_or_ge s.card 2
  have hpart :
      (Finset.univ.filter (fun s : Finset S.OutcomeIdx ↦ s.card < 2)).card + S.maxConjSet.card =
        (Finset.univ : Finset (Finset S.OutcomeIdx)).card := by
    rw [← Finset.card_union_of_disjoint hdisj_max, hunion_max]
  rw [hlt2, Finset.card_union_of_disjoint hdisj01, hP0, hP1] at hpart
  have huniv : (Finset.univ : Finset (Finset S.OutcomeIdx)).card = 2 ^ S.totalOutcomes := by
    rw [Finset.card_univ, Fintype.card_finset, S.card_outcomeIdx]
  rw [huniv] at hpart
  exact hpart

/-! ### 2. Canonical Measurement Truth Assignment $\vec{\eta}(\vec{\varepsilon})$ -/

/-- The canonical measurement truth assignment $\vec{\eta}(\vec{\varepsilon}) \in \{0, 1\}^N$
associated with an outcome truth assignment $\vec{\varepsilon} \in \{0, 1\}^M$ by equation (18):
measurement $r$ is assigned `true` if and only if at least one of its
outcomes $(r, i)$ is assigned `true` by $\vec{\varepsilon}$. -/
def canonicalMeasAssignment (S : OperationalSetup) (ε : S.OutcomeIdx → Bool) :
    Fin S.numMeas → Bool :=
  fun r ↦ decide (∃ i : Fin (S.numOutcomes r), ε ⟨r, i⟩ = true)

@[simp, grind =]
lemma canonicalMeasAssignment_apply (S : OperationalSetup) (ε : S.OutcomeIdx → Bool)
    (r : Fin S.numMeas) :
    S.canonicalMeasAssignment ε r =
      decide (∃ i : Fin (S.numOutcomes r), ε ⟨r, i⟩ = true) := rfl

lemma canonicalMeasAssignment_eq_true_iff {S : OperationalSetup} (ε : S.OutcomeIdx → Bool)
    (r : Fin S.numMeas) :
    S.canonicalMeasAssignment ε r = true ↔ ∃ i : Fin (S.numOutcomes r), ε ⟨r, i⟩ = true := by
  simp [canonicalMeasAssignment]

lemma canonicalMeasAssignment_eq_false_iff {S : OperationalSetup} (ε : S.OutcomeIdx → Bool)
    (r : Fin S.numMeas) :
    S.canonicalMeasAssignment ε r = false ↔ ∀ i : Fin (S.numOutcomes r), ε ⟨r, i⟩ = false := by
  simp [canonicalMeasAssignment]

/-- Under `(E2)`, any atom $(\varepsilon, \eta)$ for which an outcome $(r, i)$ occurs while
measurement $r$ does not occur has zero probability. -/
lemma atomProb_eq_zero_of_meas_false_of_outcome_true {S : OperationalSetup}
    {p : S.RelFreqFunc} (hE2 : S.SatisfiesE2 p) (ε : S.OutcomeIdx → Bool)
    (η : Fin S.numMeas → Bool) (r : Fin S.numMeas) (i : Fin (S.numOutcomes r))
    (hη : η r = false) (hε : ε ⟨r, i⟩ = true) :
    p.weights (ε, η) = 0 := by
  let x : S.OutcomeIdx := ⟨r, i⟩
  have hpart : (S.measEvent r ∩ S.outcomeEvent x) ∪ (S.outcomeEvent x \ S.measEvent r) =
      S.outcomeEvent x := by
    ext a; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have hdisj : Disjoint (S.measEvent r ∩ S.outcomeEvent x) (S.outcomeEvent x \ S.measEvent r) := by
    rw [Finset.disjoint_left]
    intro a ha1 ha2
    exact (Finset.mem_sdiff.1 ha2).2 (Finset.mem_inter.1 ha1).1
  have hsum : eventProb p (S.measEvent r ∩ S.outcomeEvent x) +
      eventProb p (S.outcomeEvent x \ S.measEvent r) = eventProb p (S.outcomeEvent x) := by
    rw [← eventProb_union_of_disjoint p hdisj, hpart]
  have heq : eventProb p (S.measEvent r ∩ S.outcomeEvent x) = eventProb p (S.outcomeEvent x) :=
    hE2.1 x
  have hsdiff_zero : eventProb p (S.outcomeEvent x \ S.measEvent r) = 0 := by linarith
  have hmem : (ε, η) ∈ S.outcomeEvent x \ S.measEvent r := by
    rw [Finset.mem_sdiff, mem_outcomeEvent, mem_measEvent]
    exact ⟨hε, by simp [hη]⟩
  have hle : p.weights (ε, η) ≤ eventProb p (S.outcomeEvent x \ S.measEvent r) := by
    rw [← eventProb_singleton p (ε, η)]
    exact eventProb_mono p (Finset.singleton_subset_iff.2 hmem)
  linarith [p.weights_nonneg (ε, η)]

/-- Under `(E1)` and `(E2)`, any atom $(\varepsilon, \eta)$ for which measurement $r$ occurs while
none of its outcomes occur has zero probability. -/
lemma atomProb_eq_zero_of_meas_true_of_forall_outcome_false {S : OperationalSetup}
    {p : S.RelFreqFunc} (hE1 : S.SatisfiesE1 p) (hE2 : S.SatisfiesE2 p)
    (ε : S.OutcomeIdx → Bool) (η : Fin S.numMeas → Bool) (r : Fin S.numMeas)
    (hη : η r = true) (hε : ∀ i : Fin (S.numOutcomes r), ε ⟨r, i⟩ = false) :
    p.weights (ε, η) = 0 := by
  let L : S.Atom → ℝ := fun a ↦
    ∑ i : Fin (S.numOutcomes r), if a ∈ S.outcomeEvent ⟨r, i⟩ then p.weights a else 0
  have hL_le : ∀ a : S.Atom, L a ≤ p.weights a := by
    intro a
    by_cases hex : ∃ i₀ : Fin (S.numOutcomes r), a ∈ S.outcomeEvent ⟨r, i₀⟩
    · rcases hex with ⟨i₀, hi₀⟩
      have hsingle : L a = if a ∈ S.outcomeEvent ⟨r, i₀⟩ then p.weights a else 0 := by
        refine Finset.sum_eq_single i₀ ?_ (fun hnot ↦ False.elim (hnot (Finset.mem_univ i₀)))
        intro i _ hii₀
        split_ifs with hi
        · have hmem : a ∈ S.outcomeEvent ⟨r, i⟩ ∩ S.outcomeEvent ⟨r, i₀⟩ :=
            Finset.mem_inter.2 ⟨hi, hi₀⟩
          have hle :
              p.weights a ≤ eventProb p (S.outcomeEvent ⟨r, i⟩ ∩ S.outcomeEvent ⟨r, i₀⟩) := by
            rw [← eventProb_singleton p a]
            exact eventProb_mono p (Finset.singleton_subset_iff.2 hmem)
          have hzero := hE2.prob_outcomeEvent_mk_inter_eq_zero r hii₀
          linarith [p.weights_nonneg a]
        · rfl
      rw [hsingle, ite_eq_left hi₀]
    · simp only [not_exists] at hex
      have hzero : L a = 0 := Finset.sum_eq_zero fun i _ ↦ ite_eq_right (hex i)
      rw [hzero]
      exact p.weights_nonneg a
  have hsum_L : ∑ a ∈ S.measEvent r, L a = eventProb p (S.measEvent r) := by
    dsimp [L]
    rw [Finset.sum_comm]
    have hterm : ∀ i : Fin (S.numOutcomes r),
        (∑ a ∈ S.measEvent r, if a ∈ S.outcomeEvent ⟨r, i⟩ then p.weights a else 0) =
          eventProb p (S.outcomeEvent ⟨r, i⟩ ∩ S.measEvent r) := by
      intro i
      rw [eventProb_def, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext a; simp only [Finset.mem_filter, Finset.mem_inter, and_comm]
    simp_rw [hterm]
    have hcond := congrArg (· * eventProb p (S.measEvent r)) (hE2.2.2.1 r)
    rw [Finset.sum_mul, one_mul] at hcond
    have hpos : eventProb p (S.measEvent r) ≠ 0 := ne_of_gt (hE1.2.2 r)
    have hcancel : ∀ i : Fin (S.numOutcomes r),
        condEventProb p (S.outcomeEvent ⟨r, i⟩) (S.measEvent r) * eventProb p (S.measEvent r) =
          eventProb p (S.outcomeEvent ⟨r, i⟩ ∩ S.measEvent r) := fun i ↦ by
      rw [condEventProb_def, div_mul_cancel₀ _ hpos]
    simp_rw [hcancel] at hcond
    exact hcond
  have hL_eq : ∀ a ∈ S.measEvent r, L a = p.weights a :=
    (Finset.sum_eq_sum_iff_of_le fun a _ ↦ hL_le a).1 (by rw [hsum_L, eventProb_def])
  have hmem_r : (ε, η) ∈ S.measEvent r := by rw [mem_measEvent]; exact hη
  have hL_zero : L (ε, η) = 0 := by
    dsimp [L]
    refine Finset.sum_eq_zero fun i _ ↦ ite_eq_right (by simp [hε i])
  linarith [hL_eq (ε, η) hmem_r]

/-- Equation (18): under `(E1)` and `(E2)`, if an atom
$\Delta_{\vec{\varepsilon}, \vec{\eta}}$ has nonzero relative frequency, then for every measurement
$r$, $\eta_r = 0$ if and only if $\varepsilon_i^r = 0$ for all $i$. -/
theorem atomProb_ne_zero_iff_meas_iff {S : OperationalSetup} {p : S.RelFreqFunc}
    (hE1 : S.SatisfiesE1 p) (hE2 : S.SatisfiesE2 p)
    (ε : S.OutcomeIdx → Bool) (η : Fin S.numMeas → Bool)
    (hp : p.weights (ε, η) ≠ 0) (r : Fin S.numMeas) :
    η r = false ↔ ∀ i : Fin (S.numOutcomes r), ε ⟨r, i⟩ = false := by
  constructor
  · intro hη i
    by_contra hε
    have hε_true : ε ⟨r, i⟩ = true := by
      cases h : ε ⟨r, i⟩
      · exact False.elim (hε h)
      · rfl
    exact hp (atomProb_eq_zero_of_meas_false_of_outcome_true hE2 ε η r i hη hε_true)
  · intro hε
    by_contra hη
    have hη_true : η r = true := by
      cases h : η r
      · exact False.elim (hη h)
      · rfl
    exact hp (atomProb_eq_zero_of_meas_true_of_forall_outcome_false hE1 hE2 ε η r hη_true hε)

/-- Under `(E1)` and `(E2)`, any atom $\Delta_{\vec{\varepsilon}, \vec{\eta}}$ whose measurement
assignment $\vec{\eta}$ differs from $\vec{\eta}(\vec{\varepsilon})$ has zero relative
frequency. -/
theorem atomProb_eq_zero_of_ne_canonicalMeasAssignment {S : OperationalSetup}
    {p : S.RelFreqFunc} (hE1 : S.SatisfiesE1 p) (hE2 : S.SatisfiesE2 p)
    (ε : S.OutcomeIdx → Bool) (η : Fin S.numMeas → Bool)
    (hη : η ≠ S.canonicalMeasAssignment ε) :
    p.weights (ε, η) = 0 := by
  by_contra hp
  apply hη
  funext r
  have hiff := atomProb_ne_zero_iff_meas_iff hE1 hE2 ε η hp r
  rw [← canonicalMeasAssignment_eq_false_iff] at hiff
  cases h1 : η r <;> cases h2 : S.canonicalMeasAssignment ε r
  · rfl
  · exact False.elim (Bool.false_ne_true (by have := hiff.1 h1; rw [h2] at this; exact this.symm))
  · exact False.elim (Bool.false_ne_true (by have := hiff.2 h2; rw [h1] at this; exact this.symm))
  · rfl

/-! ### 3. Theorem 1: Unique Determination of the Frequency Function -/

/-- Under `(E2)`, any conflicting outcome conjunction $s \in S_0$ has zero probability. -/
lemma prob_conjOutcomeEvent_eq_zero_of_mem_conflictConj {S : OperationalSetup}
    {p : S.RelFreqFunc} (hE2 : S.SatisfiesE2 p) {s : Finset S.OutcomeIdx}
    (hs : s ∈ S.conflictConj) :
    eventProb p (S.conjOutcomeEvent s) = 0 := by
  rw [mem_conflictConj] at hs
  rcases hs with ⟨_, x, hx, y, hy, hxy, hr⟩
  have hsub : S.conjOutcomeEvent s ⊆ S.outcomeEvent x ∩ S.outcomeEvent y := by
    intro a ha
    rw [mem_conjOutcomeEvent] at ha
    rw [Finset.mem_inter, mem_outcomeEvent, mem_outcomeEvent]
    exact ⟨ha x hx, ha y hy⟩
  have hle := eventProb_mono p hsub
  rw [hE2.2.1 x y hr hxy] at hle
  linarith [eventProb_nonneg p (S.conjOutcomeEvent s)]

/-- For any non-conflicting possible outcome conjunction $s \in S \setminus S_0$, its underlying
measurement set $\mathrm{meas}(s)$ belongs to $\mathfrak{P}$ (`possibleMeas`). -/
lemma conjMeasOf_mem_possibleMeas_of_not_mem_conflictConj {S : OperationalSetup}
    {s : Finset S.OutcomeIdx} (hs : s ∈ S.possibleOutcomeConj) (hnc : s ∉ S.conflictConj) :
    S.conjMeasOf s ∈ S.possibleMeas := by
  rw [mem_possibleOutcomeConj] at hs
  rw [mem_conflictConj, not_and] at hnc
  have hinj : Set.InjOn Sigma.fst (s : Set S.OutcomeIdx) := fun x hx y hy hxy ↦
    by_contra fun hne ↦ hnc (mem_possibleOutcomeConj.2 hs) ⟨x, hx, y, hy, hne, hxy⟩
  have hcard : (S.conjMeasOf s).card = s.card := by
    rw [conjMeasOf_def]
    exact Finset.card_image_of_injOn hinj
  rw [mem_possibleMeas, hcard]
  exact hs

/-- If two relative frequency functions $p_1, p_2$ satisfy `(E2)` and `(E3)` with the same state
vector $\vec{Z}$ and agree on all single and possible joint measurement frequencies, then they
assign the same probability to every outcome conjunction event. -/
lemma prob_conjOutcomeEvent_eq_of_state_and_measFreq {S : OperationalSetup}
    {p₁ p₂ : S.RelFreqFunc} {Z : S.StateVec}
    (hE2₁ : S.SatisfiesE2 p₁) (hE3₁ : S.SatisfiesE3With p₁ Z)
    (hE2₂ : S.SatisfiesE2 p₂) (hE3₂ : S.SatisfiesE3With p₂ Z)
    (hmeas : ∀ r : Fin S.numMeas, eventProb p₁ (S.measEvent r) = eventProb p₂ (S.measEvent r))
    (hconj : ∀ P ∈ S.possibleMeas,
      eventProb p₁ (S.conjMeasEvent P) = eventProb p₂ (S.conjMeasEvent P))
    (s : Finset S.OutcomeIdx) :
    eventProb p₁ (S.conjOutcomeEvent s) = eventProb p₂ (S.conjOutcomeEvent s) := by
  rcases Nat.lt_trichotomy s.card 1 with h0 | h1 | h2
  · have hemp : s = ∅ := Finset.card_eq_zero.1 (by omega)
    subst hemp
    have huniv : S.conjOutcomeEvent ∅ = Finset.univ := by ext a; simp
    rw [huniv, eventProb_univ, eventProb_univ]
  · obtain ⟨x, rfl⟩ := Finset.card_eq_one.1 h1
    rw [conjOutcomeEvent_singleton, hE3₁.1 x, hE3₂.1 x, hmeas x.1]
  · have hmax : s ∈ S.maxConjSet := mem_maxConjSet.2 h2
    rw [← S.possibleOutcomeConj_union_impossibleOutcomeConj, Finset.mem_union] at hmax
    rcases hmax with hpos | himp
    · by_cases hconf : s ∈ S.conflictConj
      · rw [prob_conjOutcomeEvent_eq_zero_of_mem_conflictConj hE2₁ hconf,
          prob_conjOutcomeEvent_eq_zero_of_mem_conflictConj hE2₂ hconf]
      · have hP := conjMeasOf_mem_possibleMeas_of_not_mem_conflictConj hpos hconf
        rw [hE3₁.2.1 ⟨s, hpos⟩, hE3₂.2.1 ⟨s, hpos⟩, hconj (S.conjMeasOf s) hP]
    · rw [hE3₁.2.2 s himp, hE3₂.2.2 s himp]

/-- The set of outcomes assigned `true` by an outcome truth assignment $\vec{\varepsilon}$. -/
def trueOutcomeSet (S : OperationalSetup) (ε : S.OutcomeIdx → Bool) :
    Finset S.OutcomeIdx :=
  Finset.univ.filter (fun x ↦ ε x = true)

@[simp, grind =]
lemma mem_trueOutcomeSet {S : OperationalSetup} {ε : S.OutcomeIdx → Bool}
    {x : S.OutcomeIdx} :
    x ∈ S.trueOutcomeSet ε ↔ ε x = true := by
  simp [trueOutcomeSet]

/-- Two outcome truth assignments with the same set of `true` outcomes are equal. -/
lemma trueOutcomeSet_injective {S : OperationalSetup}
    {ε₁ ε₂ : S.OutcomeIdx → Bool} (h : S.trueOutcomeSet ε₁ = S.trueOutcomeSet ε₂) :
    ε₁ = ε₂ := by
  funext x
  have hx : x ∈ S.trueOutcomeSet ε₁ ↔ x ∈ S.trueOutcomeSet ε₂ := by rw [h]
  rw [mem_trueOutcomeSet, mem_trueOutcomeSet] at hx
  cases h1 : ε₁ x <;> cases h2 : ε₂ x
  · rfl
  · exact False.elim (Bool.false_ne_true (h1.symm.trans (hx.2 h2)))
  · exact False.elim (Bool.false_ne_true (h2.symm.trans (hx.1 h1)))
  · rfl

/-- Under `(E1)` and `(E2)`, the probability of an outcome conjunction event decomposes as the sum
of $\delta_{\vec{\varepsilon}} = p(\Delta_{\vec{\varepsilon}, \vec{\eta}(\vec{\varepsilon})})$
over all $\vec{\varepsilon}$ whose `true` outcome set contains $s$ (equations (19)–(22),
`\label{eq:rendszer-1}`–`\label{eq:rendszer-3}`). -/
lemma prob_conjOutcomeEvent_eq_sum_canonical {S : OperationalSetup}
    {p : S.RelFreqFunc} (hE1 : S.SatisfiesE1 p) (hE2 : S.SatisfiesE2 p)
    (s : Finset S.OutcomeIdx) :
    eventProb p (S.conjOutcomeEvent s) =
      ∑ ε : S.OutcomeIdx → Bool with s ⊆ S.trueOutcomeSet ε,
        p.weights (ε, S.canonicalMeasAssignment ε) := by
  rw [eventProb_def, conjOutcomeEvent_def, Finset.sum_filter, Fintype.sum_prod_type,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun ε _ ↦ ?_
  have hsub_iff : (∀ x ∈ s, ε x = true) ↔ s ⊆ S.trueOutcomeSet ε := by
    simp [Finset.subset_iff, mem_trueOutcomeSet]
  by_cases hsub : ∀ x ∈ s, ε x = true
  · have hsub' : s ⊆ S.trueOutcomeSet ε := hsub_iff.1 hsub
    rw [ite_eq_left hsub']
    have hinner :
        (∑ x : Fin S.numMeas → Bool, if ∀ x_1 ∈ s, ε x_1 = true then p.weights (ε, x) else 0) =
          ∑ x : Fin S.numMeas → Bool, p.weights (ε, x) :=
      Finset.sum_congr rfl fun η _ ↦ ite_eq_left hsub
    rw [hinner]
    refine Finset.sum_eq_single (S.canonicalMeasAssignment ε) ?_
      (fun hnot ↦ False.elim (hnot (Finset.mem_univ _)))
    intro η _ hη
    exact atomProb_eq_zero_of_ne_canonicalMeasAssignment hE1 hE2 ε η hη
  · have hsub' : ¬ s ⊆ S.trueOutcomeSet ε := fun h ↦ hsub (hsub_iff.2 h)
    rw [ite_eq_right hsub']
    refine Finset.sum_eq_zero fun η _ ↦ ite_eq_right hsub

/-- **Theorem 1** (`\label{State--together}`, Section 3): The state vector $\vec{Z}$ together with
the single-measurement relative frequencies $\{p(a_r)\}_{1 \le r \le N}$ and joint-measurement
relative frequencies $\{p(\bigwedge_{r \in P} a_r)\}_{P \in \mathfrak{P}}$ uniquely determine the
relative frequency function $p$ on the whole event algebra $\mathcal{A}$. -/
theorem relFreqFunc_unique_of_state_and_measFreq {S : OperationalSetup}
    {p₁ p₂ : S.RelFreqFunc} {Z : S.StateVec}
    (hE1₁ : S.SatisfiesE1 p₁) (hE2₁ : S.SatisfiesE2 p₁) (hE3₁ : S.SatisfiesE3With p₁ Z)
    (hE1₂ : S.SatisfiesE1 p₂) (hE2₂ : S.SatisfiesE2 p₂) (hE3₂ : S.SatisfiesE3With p₂ Z)
    (hmeas : ∀ r : Fin S.numMeas, eventProb p₁ (S.measEvent r) = eventProb p₂ (S.measEvent r))
    (hconj : ∀ P ∈ S.possibleMeas,
      eventProb p₁ (S.conjMeasEvent P) = eventProb p₂ (S.conjMeasEvent P)) :
    p₁ = p₂ := by
  have hconjOutcome :=
    prob_conjOutcomeEvent_eq_of_state_and_measFreq hE2₁ hE3₁ hE2₂ hE3₂ hmeas hconj
  have hδ : ∀ (k : ℕ) (ε : S.OutcomeIdx → Bool),
      S.totalOutcomes - (S.trueOutcomeSet ε).card = k →
        p₁.weights (ε, S.canonicalMeasAssignment ε) =
          p₂.weights (ε, S.canonicalMeasAssignment ε) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro ε₀ hk
      let F : Finset (S.OutcomeIdx → Bool) :=
        Finset.univ.filter (fun ε ↦ S.trueOutcomeSet ε₀ ⊆ S.trueOutcomeSet ε)
      have hmem₀ : ε₀ ∈ F := by simp [F]
      have hsum₁ := prob_conjOutcomeEvent_eq_sum_canonical hE1₁ hE2₁ (S.trueOutcomeSet ε₀)
      have hsum₂ := prob_conjOutcomeEvent_eq_sum_canonical hE1₂ hE2₂ (S.trueOutcomeSet ε₀)
      change eventProb p₁ (S.conjOutcomeEvent (S.trueOutcomeSet ε₀)) =
        ∑ ε ∈ F, p₁.weights (ε, S.canonicalMeasAssignment ε) at hsum₁
      change eventProb p₂ (S.conjOutcomeEvent (S.trueOutcomeSet ε₀)) =
        ∑ ε ∈ F, p₂.weights (ε, S.canonicalMeasAssignment ε) at hsum₂
      rw [← Finset.add_sum_erase F _ hmem₀] at hsum₁ hsum₂
      have herase_eq :
          ∑ ε ∈ F.erase ε₀, p₁.weights (ε, S.canonicalMeasAssignment ε) =
            ∑ ε ∈ F.erase ε₀, p₂.weights (ε, S.canonicalMeasAssignment ε) := by
        refine Finset.sum_congr rfl fun ε hε ↦ ?_
        have hne : ε ≠ ε₀ := (Finset.mem_erase.1 hε).1
        have hsub : S.trueOutcomeSet ε₀ ⊆ S.trueOutcomeSet ε := by
          simpa [F] using (Finset.mem_erase.1 hε).2
        have hssub : S.trueOutcomeSet ε₀ ⊂ S.trueOutcomeSet ε :=
          lt_of_le_of_ne hsub fun heq ↦ hne (trueOutcomeSet_injective heq.symm)
        have hcard_lt : (S.trueOutcomeSet ε₀).card < (S.trueOutcomeSet ε).card :=
          Finset.card_lt_card hssub
        have hcard_le : (S.trueOutcomeSet ε).card ≤ S.totalOutcomes := by
          rw [← S.card_outcomeIdx]
          exact Finset.card_le_univ (S.trueOutcomeSet ε)
        exact ih (S.totalOutcomes - (S.trueOutcomeSet ε).card) (by omega) ε rfl
      have heq_prob := hconjOutcome (S.trueOutcomeSet ε₀)
      linarith
  ext ⟨ε, η⟩
  by_cases hη : η = S.canonicalMeasAssignment ε
  · subst hη
    exact hδ (S.totalOutcomes - (S.trueOutcomeSet ε).card) ε rfl
  · rw [atomProb_eq_zero_of_ne_canonicalMeasAssignment hE1₁ hE2₁ ε η hη,
      atomProb_eq_zero_of_ne_canonicalMeasAssignment hE1₂ hE2₂ ε η hη]

/-- Corollary of **Theorem 1**: Any two relative frequency functions
satisfying `(E1)`–`(E3)` with the same state vector $\vec{Z}$ and measurement frequencies assign the
same probability to every event $E \in \mathcal{A}$. -/
theorem prob_unique_of_state_and_measFreq {S : OperationalSetup}
    {p₁ p₂ : S.RelFreqFunc} {Z : S.StateVec}
    (hE1₁ : S.SatisfiesE1 p₁) (hE2₁ : S.SatisfiesE2 p₁) (hE3₁ : S.SatisfiesE3With p₁ Z)
    (hE1₂ : S.SatisfiesE1 p₂) (hE2₂ : S.SatisfiesE2 p₂) (hE3₂ : S.SatisfiesE3With p₂ Z)
    (hmeas : ∀ r : Fin S.numMeas, eventProb p₁ (S.measEvent r) = eventProb p₂ (S.measEvent r))
    (hconj : ∀ P ∈ S.possibleMeas,
      eventProb p₁ (S.conjMeasEvent P) = eventProb p₂ (S.conjMeasEvent P))
    (E : S.Event) :
    eventProb p₁ E = eventProb p₂ E := by
  rw [relFreqFunc_unique_of_state_and_measFreq hE1₁ hE2₁ hE3₁ hE1₂ hE2₂ hE3₂ hmeas hconj]

/-! ### 4. Lemma 2: Sub-Conjunction Inequalities and $\varphi(M, S)$ -/

/-- Under `(E3)`, for any possible outcome conjunction $s \in S$ and any constituent outcome
$x \in s$, $Z_s\, p(\bigwedge_{r \in \mathrm{meas}(s)} a_r) \le Z_x\, p(a_{x.1})$. -/
theorem state_inr_mul_meas_le_inl_mul_meas {S : OperationalSetup} {p : S.RelFreqFunc}
    {Z : S.StateVec} (hE3 : S.SatisfiesE3With p Z) (s : S.possibleOutcomeConj)
    {x : S.OutcomeIdx} (hx : x ∈ s.1) :
    Z (Sum.inr s) * eventProb p (S.conjMeasEvent (S.conjMeasOf s.1)) ≤
      Z (Sum.inl x) * eventProb p (S.measEvent x.1) := by
  rw [← hE3.2.1 s, ← hE3.1 x, ← conjOutcomeEvent_singleton]
  exact eventProb_mono p (S.conjOutcomeEvent_anti (Finset.singleton_subset_iff.2 hx))

/-- Under `(E3)`, for any inclusion $s' \subseteq s$ of possible outcome conjunctions in $S$,
$Z_s\, p(\bigwedge_{r \in \mathrm{meas}(s)} a_r) \le
  Z_{s'}\, p(\bigwedge_{r \in \mathrm{meas}(s')} a_r)$ (equations (24)–(28)). -/
theorem state_inr_mul_meas_le_inr_mul_meas {S : OperationalSetup} {p : S.RelFreqFunc}
    {Z : S.StateVec} (hE3 : S.SatisfiesE3With p Z) {s s' : S.possibleOutcomeConj}
    (hsub : s'.1 ⊆ s.1) :
    Z (Sum.inr s) * eventProb p (S.conjMeasEvent (S.conjMeasOf s.1)) ≤
      Z (Sum.inr s') * eventProb p (S.conjMeasEvent (S.conjMeasOf s'.1)) := by
  rw [← hE3.2.1 s, ← hE3.2.1 s']
  exact eventProb_mono p (S.conjOutcomeEvent_anti hsub)

/-- Under `(E1)`, the underlying measurement conjunction event of every possible outcome
conjunction $s \in S$ has strictly positive probability. -/
lemma prob_conjMeasEvent_conjMeasOf_pos {S : OperationalSetup} {p : S.RelFreqFunc}
    (hE1 : S.SatisfiesE1 p) (s : S.possibleOutcomeConj) :
    0 < eventProb p (S.conjMeasEvent (S.conjMeasOf s.1)) := by
  have hs := mem_possibleOutcomeConj.1 s.2
  have hne : (S.conjMeasOf s.1).Nonempty := by
    have hs_ne : s.1.Nonempty := Finset.card_pos.1 (by omega)
    rw [conjMeasOf_def]; exact hs_ne.image Sigma.fst
  have hcard_pos : 0 < (S.conjMeasOf s.1).card := Finset.card_pos.2 hne
  rcases lt_or_ge (S.conjMeasOf s.1).card 2 with h1 | h2
  · have hcard1 : (S.conjMeasOf s.1).card = 1 := by omega
    obtain ⟨r, hr⟩ := Finset.card_eq_one.1 hcard1
    rw [hr, conjMeasEvent_singleton]
    exact hE1.2.2 r
  · exact hE1.2.1 (S.conjMeasOf s.1) (mem_possibleMeas.2 ⟨h2, hs.2⟩)

/-- Under `(E2)`, every outcome conjunction event $\bigwedge_{x \in s} X_x$ has the same
probability as its intersection with the corresponding measurement conjunction event. -/
lemma prob_conjOutcomeEvent_inter_conjMeasEvent_eq {S : OperationalSetup}
    {p : S.RelFreqFunc} (hE2 : S.SatisfiesE2 p) (s : Finset S.OutcomeIdx) :
    eventProb p (S.conjOutcomeEvent s ∩ S.conjMeasEvent (S.conjMeasOf s)) =
      eventProb p (S.conjOutcomeEvent s) := by
  have hpart : (S.conjOutcomeEvent s ∩ S.conjMeasEvent (S.conjMeasOf s)) ∪
      (S.conjOutcomeEvent s \ S.conjMeasEvent (S.conjMeasOf s)) = S.conjOutcomeEvent s := by
    ext a; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have hdisj : Disjoint (S.conjOutcomeEvent s ∩ S.conjMeasEvent (S.conjMeasOf s))
      (S.conjOutcomeEvent s \ S.conjMeasEvent (S.conjMeasOf s)) := by
    rw [Finset.disjoint_left]
    intro a ha1 ha2
    exact (Finset.mem_sdiff.1 ha2).2 (Finset.mem_inter.1 ha1).2
  have hsum : eventProb p (S.conjOutcomeEvent s ∩ S.conjMeasEvent (S.conjMeasOf s)) +
      eventProb p (S.conjOutcomeEvent s \ S.conjMeasEvent (S.conjMeasOf s)) =
      eventProb p (S.conjOutcomeEvent s) := by
    rw [← eventProb_union_of_disjoint p hdisj, hpart]
  have hsdiff : eventProb p (S.conjOutcomeEvent s \ S.conjMeasEvent (S.conjMeasOf s)) = 0 := by
    rw [eventProb_def]
    refine Finset.sum_eq_zero fun ⟨ε, η⟩ ha ↦ ?_
    rw [Finset.mem_sdiff, mem_conjOutcomeEvent, mem_conjMeasEvent] at ha
    rcases ha with ⟨hε, hnot⟩
    simp only [not_forall] at hnot
    rcases hnot with ⟨r, hr, hη⟩
    rw [mem_conjMeasOf] at hr
    rcases hr with ⟨⟨r', i⟩, hx, rfl⟩
    have hη_false : η r' = false := by
      cases h : η r'
      · rfl
      · exact False.elim (hη h)
    exact atomProb_eq_zero_of_meas_false_of_outcome_true hE2 ε η r' i hη_false (hε ⟨r', i⟩ hx)
  linarith

/-- If a relative frequency function $p$ satisfies `(E1)`, `(E2)`, and `(E3)` with state vector
$\vec{Z}$, then $\vec{Z}$ coincides with `S.stateOfFreq p`. -/
theorem stateOfFreq_eq_of_satisfiesE3With {S : OperationalSetup} {p : S.RelFreqFunc}
    {Z : S.StateVec} (hE1 : S.SatisfiesE1 p) (hE2 : S.SatisfiesE2 p)
    (hE3 : S.SatisfiesE3With p Z) :
    S.stateOfFreq p = Z := by
  funext idx
  rcases idx with x | s
  · rw [stateOfFreq_inl, condEventProb_def, Finset.inter_comm, hE2.1 x, hE3.1 x]
    exact mul_div_cancel_right₀ (Z (Sum.inl x)) (ne_of_gt (hE1.2.2 x.1))
  · rw [stateOfFreq_inr, condEventProb_def,
      prob_conjOutcomeEvent_inter_conjMeasEvent_eq hE2 s.1, hE3.2.1 s]
    exact mul_div_cancel_right₀ (Z (Sum.inr s))
      (ne_of_gt (prob_conjMeasEvent_conjMeasOf_pos hE1 s))

/-- A vector $\vec{Z} \in \mathbb{R}^{M + |S|}$ is a theoretically possible state of the operational
setup $S$ (Section 3, **(E3)** and lines 725–728) if for every relative frequency function $p_0$
satisfying **(E1)**, there exists a relative frequency function $p$ satisfying **(E1)**–**(E3)**
with state vector $\vec{Z}$ and matching $p_0$ on all single and possible joint measurement
frequencies. -/
def IsPossibleState (S : OperationalSetup) (Z : S.StateVec) : Prop :=
  ∀ p₀ : S.RelFreqFunc, S.SatisfiesE1 p₀ →
    ∃ p : S.RelFreqFunc, S.SatisfiesE1 p ∧ S.SatisfiesE2 p ∧ S.SatisfiesE3With p Z ∧
      (∀ r : Fin S.numMeas, eventProb p (S.measEvent r) = eventProb p₀ (S.measEvent r)) ∧
      (∀ P ∈ S.possibleMeas,
        eventProb p (S.conjMeasEvent P) = eventProb p₀ (S.conjMeasEvent P))

lemma IsPossibleState_def (S : OperationalSetup) (Z : S.StateVec) :
    S.IsPossibleState Z ↔
      ∀ p₀ : S.RelFreqFunc, S.SatisfiesE1 p₀ →
        ∃ p : S.RelFreqFunc, S.SatisfiesE1 p ∧ S.SatisfiesE2 p ∧ S.SatisfiesE3With p Z ∧
          (∀ r : Fin S.numMeas, eventProb p (S.measEvent r) = eventProb p₀ (S.measEvent r)) ∧
          (∀ P ∈ S.possibleMeas,
            eventProb p (S.conjMeasEvent P) = eventProb p₀ (S.conjMeasEvent P)) :=
  Iff.rfl

private lemma eventProb_eq_sum_univ_ite (S : OperationalSetup) (p : S.RelFreqFunc)
    (E : S.Event) :
    eventProb p E = ∑ a : S.Atom, if a ∈ E then p.weights a else 0 := by
  classical
  rw [eventProb_def, ← Finset.sum_filter (s := Finset.univ) (p := (· ∈ E))]
  simp

private noncomputable def measMarginalRelFreq (S : OperationalSetup)
    (q : (Fin S.numMeas → Bool) → ℝ) (hq₀ : ∀ η, 0 ≤ q η)
    (hq₁ : ∑ η : Fin S.numMeas → Bool, q η = 1) : S.RelFreqFunc :=
  let ε₀ : S.OutcomeIdx → Bool := fun _ ↦ false
  simplexOfFun (fun a ↦ if a.1 = ε₀ then q a.2 else 0)
    (fun ⟨_, η⟩ ↦ by
      dsimp only
      split_ifs
      · exact hq₀ η
      · exact le_rfl)
    (by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      have hinner : ∀ η : Fin S.numMeas → Bool,
          (∑ ε : S.OutcomeIdx → Bool, if ε = ε₀ then q η else 0) = q η := fun η ↦ by
        rw [Finset.sum_ite_eq' Finset.univ ε₀ (fun _ ↦ q η)]
        simp
      simp_rw [hinner]
      exact hq₁)

private lemma eventProb_measMarginalRelFreq_conjMeasEvent (S : OperationalSetup)
    (q : (Fin S.numMeas → Bool) → ℝ) (hq₀ : ∀ η, 0 ≤ q η)
    (hq₁ : ∑ η : Fin S.numMeas → Bool, q η = 1) (P : Finset (Fin S.numMeas)) :
    eventProb (S.measMarginalRelFreq q hq₀ hq₁) (S.conjMeasEvent P) =
      ∑ η : Fin S.numMeas → Bool with ∀ r ∈ P, η r = true, q η := by
  classical
  rw [S.eventProb_eq_sum_univ_ite, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [mem_conjMeasEvent, measMarginalRelFreq, simplexOfFun_weights]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun η _ ↦ ?_
  split_ifs with hP
  · rw [Finset.sum_ite_eq']; simp
  · simp

private lemma eventProb_measMarginalRelFreq_measEvent (S : OperationalSetup)
    (q : (Fin S.numMeas → Bool) → ℝ) (hq₀ : ∀ η, 0 ≤ q η)
    (hq₁ : ∑ η : Fin S.numMeas → Bool, q η = 1) (r : Fin S.numMeas) :
    eventProb (S.measMarginalRelFreq q hq₀ hq₁) (S.measEvent r) =
      ∑ η : Fin S.numMeas → Bool with η r = true, q η := by
  rw [← S.conjMeasEvent_singleton r,
    S.eventProb_measMarginalRelFreq_conjMeasEvent q hq₀ hq₁ {r}]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext η; simp

private abbrev SafeMeasTag (S : OperationalSetup) : Type :=
  Option (Fin S.numMeas ⊕ { P : Finset (Fin S.numMeas) // P ∈ S.possibleMeas })

private def safeMeasBase (S : OperationalSetup) (i : S.SafeMeasTag) : Fin S.numMeas → Bool :=
  match i with
  | none => fun _ ↦ false
  | some (Sum.inl r) => fun r' ↦ decide (r' = r)
  | some (Sum.inr P) => fun r' ↦ decide (r' ∈ P.1)

private lemma safeMeasBase_not_conjMeas (S : OperationalSetup) (i : S.SafeMeasTag)
    {I : Finset (Fin S.numMeas)} (hI : I ∈ S.impossibleMeas) :
    ¬ ∀ r ∈ I, S.safeMeasBase i r = true := by
  intro hall
  rcases i with _ | (r₀ | ⟨P, hP⟩)
  · have hcard := S.impossibleMeas_card I hI
    obtain ⟨r, hr⟩ := Finset.card_pos.1 (by omega : 0 < I.card)
    have hfalse := hall r hr
    simp [safeMeasBase] at hfalse
  · have hsub : I ⊆ {r₀} := fun r hr ↦ by
      have h := hall r hr
      simp only [safeMeasBase, decide_eq_true_eq] at h
      exact Finset.mem_singleton.2 h
    have hle := Finset.card_le_card hsub
    have hcard := S.impossibleMeas_card I hI
    simp at hle
    omega
  · have hsub : I ⊆ P := fun r hr ↦ by
      have h := hall r hr
      simpa [safeMeasBase] using h
    exact (mem_possibleMeas.1 hP).2 (S.impossibleMeas_upward I hI P hsub)

private noncomputable def concentratedWeight (S : OperationalSetup)
    (P₀ : Finset (Fin S.numMeas)) (δ : ℝ) (η : Fin S.numMeas → Bool) : ℝ :=
  (if η = (fun r ↦ decide (r ∈ P₀)) then 1 - δ else 0) +
    ∑ i : S.SafeMeasTag, if η = S.safeMeasBase i then δ / (Fintype.card S.SafeMeasTag : ℝ) else 0

private lemma concentratedWeight_nonneg (S : OperationalSetup)
    (P₀ : Finset (Fin S.numMeas)) (δ : ℝ) (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (η : Fin S.numMeas → Bool) :
    0 ≤ S.concentratedWeight P₀ δ η := by
  have hk_pos : (0 : ℝ) < (Fintype.card S.SafeMeasTag : ℝ) :=
    Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨none⟩)
  unfold concentratedWeight
  refine add_nonneg (by split_ifs <;> linarith) (Finset.sum_nonneg fun i _ ↦ ?_)
  split_ifs
  · exact div_nonneg (le_of_lt hδ₀) (le_of_lt hk_pos)
  · exact le_rfl

private lemma concentratedWeight_sum (S : OperationalSetup)
    (P₀ : Finset (Fin S.numMeas)) (δ : ℝ) :
    ∑ η : Fin S.numMeas → Bool, S.concentratedWeight P₀ δ η = 1 := by
  have hk_pos : (0 : ℝ) < (Fintype.card S.SafeMeasTag : ℝ) :=
    Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨none⟩)
  unfold concentratedWeight
  rw [Finset.sum_add_distrib,
    Finset.sum_ite_eq' Finset.univ (fun r ↦ decide (r ∈ P₀)) (fun _ ↦ 1 - δ)]
  simp only [Finset.mem_univ, ↓reduceIte]
  rw [Finset.sum_comm]
  have hinner : ∀ i : S.SafeMeasTag,
      (∑ η : Fin S.numMeas → Bool,
        if η = S.safeMeasBase i then δ / (Fintype.card S.SafeMeasTag : ℝ) else 0) =
        δ / (Fintype.card S.SafeMeasTag : ℝ) := fun i ↦ by
    rw [Finset.sum_ite_eq' Finset.univ (S.safeMeasBase i)]
    simp only [Finset.mem_univ, ↓reduceIte]
  simp_rw [hinner]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel₀ _ (ne_of_gt hk_pos)]
  ring

private noncomputable def concentratedRelFreq (S : OperationalSetup)
    (P₀ : Finset (Fin S.numMeas)) (δ : ℝ) (hδ₀ : 0 < δ) (hδ₁ : δ < 1) : S.RelFreqFunc :=
  S.measMarginalRelFreq (S.concentratedWeight P₀ δ)
    (S.concentratedWeight_nonneg P₀ δ hδ₀ hδ₁) (S.concentratedWeight_sum P₀ δ)

private lemma concentratedRelFreq_satisfiesE1 (S : OperationalSetup)
    (P₀ : Finset (Fin S.numMeas)) (hP₀ : P₀ ∉ S.impossibleMeas)
    (δ : ℝ) (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    S.SatisfiesE1 (S.concentratedRelFreq P₀ δ hδ₀ hδ₁) := by
  let k : ℝ := (Fintype.card S.SafeMeasTag : ℝ)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨none⟩)
  have hq₀ := S.concentratedWeight_nonneg P₀ δ hδ₀ hδ₁
  rw [SatisfiesE1_def]
  refine ⟨fun I hI ↦ ?_, fun Q hQ ↦ ?_, fun r ↦ ?_⟩
  · rw [concentratedRelFreq, S.eventProb_measMarginalRelFreq_conjMeasEvent]
    refine Finset.sum_eq_zero fun η hη ↦ ?_
    have hη_all : ∀ r ∈ I, η r = true := (Finset.mem_filter.1 hη).2
    have hnot_target : η ≠ fun r ↦ decide (r ∈ P₀) := by
      rintro rfl
      exact hP₀ (S.impossibleMeas_upward I hI P₀ fun r hr ↦ by simpa using hη_all r hr)
    have hnot_base : ∀ i : S.SafeMeasTag, η ≠ S.safeMeasBase i := by
      rintro i rfl
      exact S.safeMeasBase_not_conjMeas i hI hη_all
    unfold concentratedWeight
    rw [ite_eq_right (fun h ↦ False.elim (hnot_target h)), zero_add]
    exact Finset.sum_eq_zero fun i _ ↦ ite_eq_right (fun h ↦ False.elim (hnot_base i h))
  · rw [concentratedRelFreq, S.eventProb_measMarginalRelFreq_conjMeasEvent]
    let i₀ : S.SafeMeasTag := some (Sum.inr ⟨Q, hQ⟩)
    have hmem : S.safeMeasBase i₀ ∈ Finset.univ.filter (fun η : Fin S.numMeas → Bool ↦
        ∀ r ∈ Q, η r = true) := by
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, fun r hr ↦ by simpa [i₀, safeMeasBase] using hr⟩
    have hle := Finset.single_le_sum (f := S.concentratedWeight P₀ δ) (fun η _ ↦ hq₀ η) hmem
    have hterm : δ / k ≤ S.concentratedWeight P₀ δ (S.safeMeasBase i₀) := by
      unfold concentratedWeight
      have h1 : (0 : ℝ) ≤ if S.safeMeasBase i₀ = (fun r ↦ decide (r ∈ P₀)) then 1 - δ else 0 := by
        split_ifs <;> linarith
      have h2 : δ / k ≤
          ∑ i : S.SafeMeasTag, if S.safeMeasBase i₀ = S.safeMeasBase i then δ / k else 0 := by
        have hle2 := Finset.single_le_sum
          (f := fun i : S.SafeMeasTag ↦
            if S.safeMeasBase i₀ = S.safeMeasBase i then δ / k else 0)
          (fun i _ ↦ by
            split_ifs
            · exact div_nonneg (le_of_lt hδ₀) (le_of_lt hk_pos)
            · exact le_rfl)
          (Finset.mem_univ i₀)
        simpa using hle2
      linarith
    exact lt_of_lt_of_le (div_pos hδ₀ hk_pos) (le_trans hterm hle)
  · rw [concentratedRelFreq, S.eventProb_measMarginalRelFreq_measEvent]
    let i₀ : S.SafeMeasTag := some (Sum.inl r)
    have hmem : S.safeMeasBase i₀ ∈ Finset.univ.filter (fun η : Fin S.numMeas → Bool ↦
        η r = true) := by
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by simp [i₀, safeMeasBase]⟩
    have hle := Finset.single_le_sum (f := S.concentratedWeight P₀ δ) (fun η _ ↦ hq₀ η) hmem
    have hterm : δ / k ≤ S.concentratedWeight P₀ δ (S.safeMeasBase i₀) := by
      unfold concentratedWeight
      have h1 : (0 : ℝ) ≤ if S.safeMeasBase i₀ = (fun r ↦ decide (r ∈ P₀)) then 1 - δ else 0 := by
        split_ifs <;> linarith
      have h2 : δ / k ≤
          ∑ i : S.SafeMeasTag, if S.safeMeasBase i₀ = S.safeMeasBase i then δ / k else 0 := by
        have hle2 := Finset.single_le_sum
          (f := fun i : S.SafeMeasTag ↦
            if S.safeMeasBase i₀ = S.safeMeasBase i then δ / k else 0)
          (fun i _ ↦ by
            split_ifs
            · exact div_nonneg (le_of_lt hδ₀) (le_of_lt hk_pos)
            · exact le_rfl)
          (Finset.mem_univ i₀)
        simpa using hle2
      linarith
    exact lt_of_lt_of_le (div_pos hδ₀ hk_pos) (le_trans hterm hle)

private lemma concentratedRelFreq_target_ge (S : OperationalSetup)
    (P₀ : Finset (Fin S.numMeas)) (δ : ℝ) (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    1 - δ ≤ eventProb (S.concentratedRelFreq P₀ δ hδ₀ hδ₁) (S.conjMeasEvent P₀) := by
  let k : ℝ := (Fintype.card S.SafeMeasTag : ℝ)
  let ηTarget : Fin S.numMeas → Bool := fun r ↦ decide (r ∈ P₀)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨none⟩)
  have hq₀ := S.concentratedWeight_nonneg P₀ δ hδ₀ hδ₁
  rw [concentratedRelFreq, S.eventProb_measMarginalRelFreq_conjMeasEvent]
  have hmem : ηTarget ∈ Finset.univ.filter (fun η : Fin S.numMeas → Bool ↦
      ∀ r ∈ P₀, η r = true) := by
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, fun r hr ↦ by simpa [ηTarget] using hr⟩
  have hle := Finset.single_le_sum (f := S.concentratedWeight P₀ δ) (fun η _ ↦ hq₀ η) hmem
  have hterm : 1 - δ ≤ S.concentratedWeight P₀ δ ηTarget := by
    unfold concentratedWeight
    have hsum : 0 ≤ ∑ i : S.SafeMeasTag, if ηTarget = S.safeMeasBase i then δ / k else 0 :=
      Finset.sum_nonneg fun i _ ↦ by
        split_ifs
        · exact div_nonneg (le_of_lt hδ₀) (le_of_lt hk_pos)
        · exact le_rfl
    have hself : (if ηTarget = (fun r ↦ decide (r ∈ P₀)) then 1 - δ else 0) = 1 - δ :=
      ite_eq_left rfl
    linarith
  exact le_trans hterm hle

private lemma empty_not_mem_impossibleMeas (S : OperationalSetup) :
    (∅ : Finset (Fin S.numMeas)) ∉ S.impossibleMeas := by
  intro h
  have hcard := S.impossibleMeas_card ∅ h
  simp at hcard

/-- Every operational setup admits at least one relative frequency function satisfying **(E1)**. -/
theorem exists_satisfiesE1 (S : OperationalSetup) :
    ∃ p₀ : S.RelFreqFunc, S.SatisfiesE1 p₀ :=
  ⟨S.concentratedRelFreq ∅ (1 / 2) (by norm_num) (by norm_num),
    S.concentratedRelFreq_satisfiesE1 ∅ (S.empty_not_mem_impossibleMeas) (1 / 2)
      (by norm_num) (by norm_num)⟩

private lemma isPossibleState_coords_nonneg {S : OperationalSetup} {Z : S.StateVec}
    (hZ : S.IsPossibleState Z) :
    (∀ x : S.OutcomeIdx, 0 ≤ Z (Sum.inl x)) ∧
    (∀ s : S.possibleOutcomeConj, 0 ≤ Z (Sum.inr s)) := by
  obtain ⟨p₀, hp₀⟩ := S.exists_satisfiesE1
  obtain ⟨p, hE1, hE2, hE3, _, _⟩ := hZ p₀ hp₀
  have hZ_eq : S.stateOfFreq p = Z := stateOfFreq_eq_of_satisfiesE3With hE1 hE2 hE3
  constructor
  · intro x
    rw [← hZ_eq, stateOfFreq_inl, condEventProb_def]
    exact div_nonneg (eventProb_nonneg p _) (le_of_lt (hE1.2.2 x.1))
  · intro s
    rw [← hZ_eq, stateOfFreq_inr, condEventProb_def]
    exact div_nonneg (eventProb_nonneg p _) (le_of_lt (prob_conjMeasEvent_conjMeasOf_pos hE1 s))

/-- **Lemma 2** (`\label{Lemma:ineq}`, sub-conjunction form): For any possible state $\vec{Z}$ and
any inclusion $s' \subseteq s$ of possible outcome conjunctions in $S$, $Z_s \le Z_{s'}$. -/
theorem state_conj_le_subconj_of_isPossibleState {S : OperationalSetup} {Z : S.StateVec}
    (hZ : S.IsPossibleState Z) {s s' : S.possibleOutcomeConj} (hsub : s'.1 ⊆ s.1) :
    Z (Sum.inr s) ≤ Z (Sum.inr s') := by
  have hnonneg := isPossibleState_coords_nonneg hZ
  by_cases hconf : s.1 ∈ S.conflictConj
  · obtain ⟨p₀, hp₀⟩ := S.exists_satisfiesE1
    obtain ⟨p, hE1, hE2, hE3, _, _⟩ := hZ p₀ hp₀
    have hprob0 := prob_conjOutcomeEvent_eq_zero_of_mem_conflictConj hE2 hconf
    rw [hE3.2.1 s] at hprob0
    have hZs0 : Z (Sum.inr s) = 0 := (mul_eq_zero.1 hprob0).resolve_right
      (ne_of_gt (prob_conjMeasEvent_conjMeasOf_pos hE1 s))
    rw [hZs0]
    exact hnonneg.2 s'
  · have hP₀ : S.conjMeasOf s.1 ∈ S.possibleMeas :=
      conjMeasOf_mem_possibleMeas_of_not_mem_conflictConj s.2 hconf
    have hP₀_not_imp : S.conjMeasOf s.1 ∉ S.impossibleMeas := (mem_possibleMeas.1 hP₀).2
    by_contra! hlt
    have hZs_pos : 0 < Z (Sum.inr s) := lt_of_le_of_lt (hnonneg.2 s') hlt
    let ε : ℝ := Z (Sum.inr s) - Z (Sum.inr s')
    have hε_pos : 0 < ε := sub_pos.2 hlt
    let δ : ℝ := min (1 / 2) (ε / (2 * Z (Sum.inr s)))
    have hδ₀ : 0 < δ := lt_min (by norm_num) (div_pos hε_pos (by linarith))
    have hδ₁ : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    let p₀ := S.concentratedRelFreq (S.conjMeasOf s.1) δ hδ₀ hδ₁
    have hp₀_E1 := S.concentratedRelFreq_satisfiesE1 (S.conjMeasOf s.1) hP₀_not_imp δ hδ₀ hδ₁
    obtain ⟨p, hE1, _, hE3, hmeas, hconj⟩ := hZ p₀ hp₀_E1
    have hprob_s_ge : 1 - δ ≤ eventProb p (S.conjMeasEvent (S.conjMeasOf s.1)) := by
      rw [hconj (S.conjMeasOf s.1) hP₀]
      exact S.concentratedRelFreq_target_ge (S.conjMeasOf s.1) δ hδ₀ hδ₁
    have hprob_s'_le : eventProb p (S.conjMeasEvent (S.conjMeasOf s'.1)) ≤ 1 :=
      eventProb_le_one p _
    have hineq := state_inr_mul_meas_le_inr_mul_meas hE3 hsub
    have h1 : Z (Sum.inr s) * (1 - δ) ≤
        Z (Sum.inr s) * eventProb p (S.conjMeasEvent (S.conjMeasOf s.1)) :=
      mul_le_mul_of_nonneg_left hprob_s_ge (le_of_lt hZs_pos)
    have h2 : Z (Sum.inr s') * eventProb p (S.conjMeasEvent (S.conjMeasOf s'.1)) ≤
        Z (Sum.inr s') * 1 :=
      mul_le_mul_of_nonneg_left hprob_s'_le (hnonneg.2 s')
    have hδ_le : δ ≤ ε / (2 * Z (Sum.inr s)) := min_le_right _ _
    have hprod_le : Z (Sum.inr s) * δ ≤ ε / 2 := by
      calc
        Z (Sum.inr s) * δ ≤ Z (Sum.inr s) * (ε / (2 * Z (Sum.inr s))) :=
          mul_le_mul_of_nonneg_left hδ_le (le_of_lt hZs_pos)
        _ = ε / 2 := by field_simp [ne_of_gt hZs_pos]
    dsimp only [ε] at hprod_le
    linarith

/-- **Lemma 2** (`\label{Lemma:ineq}`, single-outcome form): For any possible state $\vec{Z}$, any
possible outcome conjunction $s \in S$, and any constituent outcome $x \in s$, $Z_s \le Z_x$. -/
theorem state_conj_le_single_of_isPossibleState {S : OperationalSetup} {Z : S.StateVec}
    (hZ : S.IsPossibleState Z) (s : S.possibleOutcomeConj) {x : S.OutcomeIdx} (hx : x ∈ s.1) :
    Z (Sum.inr s) ≤ Z (Sum.inl x) := by
  have hnonneg := isPossibleState_coords_nonneg hZ
  by_cases hconf : s.1 ∈ S.conflictConj
  · obtain ⟨p₀, hp₀⟩ := S.exists_satisfiesE1
    obtain ⟨p, hE1, hE2, hE3, _, _⟩ := hZ p₀ hp₀
    have hprob0 := prob_conjOutcomeEvent_eq_zero_of_mem_conflictConj hE2 hconf
    rw [hE3.2.1 s] at hprob0
    have hZs0 : Z (Sum.inr s) = 0 := (mul_eq_zero.1 hprob0).resolve_right
      (ne_of_gt (prob_conjMeasEvent_conjMeasOf_pos hE1 s))
    rw [hZs0]
    exact hnonneg.1 x
  · have hP₀ : S.conjMeasOf s.1 ∈ S.possibleMeas :=
      conjMeasOf_mem_possibleMeas_of_not_mem_conflictConj s.2 hconf
    have hP₀_not_imp : S.conjMeasOf s.1 ∉ S.impossibleMeas := (mem_possibleMeas.1 hP₀).2
    by_contra! hlt
    have hZs_pos : 0 < Z (Sum.inr s) := lt_of_le_of_lt (hnonneg.1 x) hlt
    let ε : ℝ := Z (Sum.inr s) - Z (Sum.inl x)
    have hε_pos : 0 < ε := sub_pos.2 hlt
    let δ : ℝ := min (1 / 2) (ε / (2 * Z (Sum.inr s)))
    have hδ₀ : 0 < δ := lt_min (by norm_num) (div_pos hε_pos (by linarith))
    have hδ₁ : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    let p₀ := S.concentratedRelFreq (S.conjMeasOf s.1) δ hδ₀ hδ₁
    have hp₀_E1 := S.concentratedRelFreq_satisfiesE1 (S.conjMeasOf s.1) hP₀_not_imp δ hδ₀ hδ₁
    obtain ⟨p, hE1, _, hE3, hmeas, hconj⟩ := hZ p₀ hp₀_E1
    have hprob_s_ge : 1 - δ ≤ eventProb p (S.conjMeasEvent (S.conjMeasOf s.1)) := by
      rw [hconj (S.conjMeasOf s.1) hP₀]
      exact S.concentratedRelFreq_target_ge (S.conjMeasOf s.1) δ hδ₀ hδ₁
    have hprob_x_le : eventProb p (S.measEvent x.1) ≤ 1 := eventProb_le_one p _
    have hineq := state_inr_mul_meas_le_inl_mul_meas hE3 s hx
    have h1 : Z (Sum.inr s) * (1 - δ) ≤
        Z (Sum.inr s) * eventProb p (S.conjMeasEvent (S.conjMeasOf s.1)) :=
      mul_le_mul_of_nonneg_left hprob_s_ge (le_of_lt hZs_pos)
    have h2 : Z (Sum.inl x) * eventProb p (S.measEvent x.1) ≤ Z (Sum.inl x) * 1 :=
      mul_le_mul_of_nonneg_left hprob_x_le (hnonneg.1 x)
    have hδ_le : δ ≤ ε / (2 * Z (Sum.inr s)) := min_le_right _ _
    have hprod_le : Z (Sum.inr s) * δ ≤ ε / 2 := by
      calc
        Z (Sum.inr s) * δ ≤ Z (Sum.inr s) * (ε / (2 * Z (Sum.inr s))) :=
          mul_le_mul_of_nonneg_left hδ_le (le_of_lt hZs_pos)
        _ = ε / 2 := by field_simp [ne_of_gt hZs_pos]
    dsimp only [ε] at hprod_le
    linarith

/-- **Lemma 2**: Every possible state $\vec{Z}$ satisfies sub-conjunction
monotonicity (`SubconjMono`). -/
theorem subconjMono_of_isPossibleState {S : OperationalSetup} {Z : S.StateVec}
    (hZ : S.IsPossibleState Z) :
    S.SubconjMono Z := by
  rw [SubconjMono_def]
  exact ⟨fun s x hx _ ↦ state_conj_le_single_of_isPossibleState hZ s hx,
    fun s s' hsub _ ↦ state_conj_le_subconj_of_isPossibleState hZ hsub⟩

/-- Every theoretically possible state $\vec{Z}$ belongs to the state polytope $\varphi(M, S)$
(Section 3.1, equations (29)–(35)). -/
theorem mem_phiPolytope_of_isPossibleState {S : OperationalSetup} {Z : S.StateVec}
    (hZ : S.IsPossibleState Z) :
    Z ∈ S.phiPolytope := by
  obtain ⟨p₀, hp₀⟩ := S.exists_satisfiesE1
  obtain ⟨p, hE1, hE2, hE3, _, _⟩ := hZ p₀ hp₀
  have hZ_eq : S.stateOfFreq p = Z := stateOfFreq_eq_of_satisfiesE3With hE1 hE2 hE3
  rw [mem_phiPolytope_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mem_lPolytope_iff]
    refine ⟨?_, ?_, subconjMono_of_isPossibleState hZ⟩
    · intro x
      rw [← hZ_eq, stateOfFreq_inl, condEventProb_def]
      have hpos : 0 < eventProb p (S.measEvent x.1) := hE1.2.2 x.1
      refine ⟨div_nonneg (eventProb_nonneg p _) (le_of_lt hpos), ?_⟩
      rw [div_le_one hpos]
      exact eventProb_mono p Finset.inter_subset_right
    · intro s
      rw [← hZ_eq, stateOfFreq_inr, condEventProb_def]
      exact div_nonneg (eventProb_nonneg p _) (le_of_lt (prob_conjMeasEvent_conjMeasOf_pos hE1 s))
  · intro r
    simp_rw [← hZ_eq, stateOfFreq_inl]
    exact hE2.2.2.1 r
  · intro P hP
    simp_rw [← hZ_eq, stateOfFreq_inr]
    have hsum_sub :
        (∑ s : S.possibleOutcomeConj with s.1 ∈ S.fiberOutcomeConj P,
          condEventProb p (S.conjOutcomeEvent s.1) (S.conjMeasEvent (S.conjMeasOf s.1))) =
          ∑ s₀ ∈ S.fiberOutcomeConj P,
            condEventProb p (S.conjOutcomeEvent s₀) (S.conjMeasEvent P) := by
      refine Finset.sum_bij (fun s _ ↦ s.1) (fun s hs ↦ by simpa using hs)
        (fun _ _ _ _ h12 ↦ Subtype.ext h12) ?_ ?_
      · intro s₀ hs₀
        exact ⟨⟨s₀, (mem_fiberOutcomeConj.1 hs₀).1⟩, by simpa using hs₀, rfl⟩
      · intro s hs
        rw [(mem_fiberOutcomeConj.1 (by simpa using hs)).2.2]
    rw [hsum_sub]
    exact hE2.2.2.2 P hP
  · intro s hs
    have hprob0 := prob_conjOutcomeEvent_eq_zero_of_mem_conflictConj hE2 hs
    rw [hE3.2.1 s] at hprob0
    exact (mul_eq_zero.1 hprob0).resolve_right
      (ne_of_gt (prob_conjMeasEvent_conjMeasOf_pos hE1 s))

/-- Every deterministic choice vertex `S.binaryVertexOfChoice choice` is a theoretically possible
state of `S` (ensuring `IsPossibleState` is nonempty for every operational setup `S`). -/
theorem binaryVertexOfChoice_mem_isPossibleState (S : OperationalSetup) (choice : S.ChoiceIdx) :
    S.IsPossibleState (S.binaryVertexOfChoice choice) := by
  classical
  intro p₀ hp₀
  let marg : (Fin S.numMeas → Bool) → ℝ := fun η ↦ ∑ ε : S.OutcomeIdx → Bool, p₀.weights (ε, η)
  let εOf : (Fin S.numMeas → Bool) → (S.OutcomeIdx → Bool) :=
    fun η x ↦ decide (η x.1 = true ∧ x.2 = choice x.1)
  let p : S.RelFreqFunc := simplexOfFun
    (fun a ↦ if a.1 = εOf a.2 then marg a.2 else 0)
    (fun ⟨ε, η⟩ ↦ by
      dsimp only
      split_ifs
      · exact Finset.sum_nonneg fun _ _ ↦ p₀.weights_nonneg _
      · exact le_rfl)
    (by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      have hinner : ∀ η : Fin S.numMeas → Bool,
          (∑ ε : S.OutcomeIdx → Bool, if ε = εOf η then marg η else 0) = marg η := fun η ↦ by
        rw [Finset.sum_ite_eq' Finset.univ (εOf η) (fun _ ↦ marg η)]
        simp
      simp_rw [hinner]
      dsimp only [marg]
      rw [Finset.sum_comm, ← Fintype.sum_prod_type]
      exact p₀.total_of_fintype)
  have hp_meas_filter : ∀ Q : (Fin S.numMeas → Bool) → Prop, [DecidablePred Q] →
      eventProb p (Finset.univ.filter fun a : S.Atom ↦ Q a.2) =
        eventProb p₀ (Finset.univ.filter fun a : S.Atom ↦ Q a.2) := by
    intro Q _
    simp only [eventProb_def, Finset.sum_filter, Fintype.sum_prod_type]
    rw [Finset.sum_comm, Finset.sum_comm (f := fun ε η ↦ if Q η then p₀.weights (ε, η) else 0)]
    refine Finset.sum_congr rfl fun η _ ↦ ?_
    by_cases hQ : Q η
    · simp only [hQ, ↓reduceIte, p, simplexOfFun_weights,
        Finset.sum_ite_eq' Finset.univ (εOf η) (fun _ ↦ marg η), Finset.mem_univ, marg]
    · simp [hQ]
  have hmeas : ∀ r : Fin S.numMeas,
      eventProb p (S.measEvent r) = eventProb p₀ (S.measEvent r) := fun r ↦
    hp_meas_filter (fun η ↦ η r = true)
  have hconj : ∀ P : Finset (Fin S.numMeas),
      eventProb p (S.conjMeasEvent P) = eventProb p₀ (S.conjMeasEvent P) := fun P ↦
    hp_meas_filter (fun η ↦ ∀ r ∈ P, η r = true)
  have hE1 : S.SatisfiesE1 p := by
    rw [SatisfiesE1_def]
    refine ⟨fun P hP ↦ ?_, fun P hP ↦ ?_, fun r ↦ ?_⟩
    · rw [hconj P]; exact hp₀.1 P hP
    · rw [hconj P]; exact hp₀.2.1 P hP
    · rw [hmeas r]; exact hp₀.2.2 r
  have hp_outcome : ∀ (s : Finset S.OutcomeIdx) (P : Finset (Fin S.numMeas)),
      (∀ x ∈ s, x.1 ∈ P) →
      eventProb p (S.conjOutcomeEvent s ∩ S.conjMeasEvent P) =
        if ∀ x ∈ s, x.2 = choice x.1 then eventProb p (S.conjMeasEvent P) else 0 := by
    intro s P hsP
    have hL_sum : eventProb p (S.conjOutcomeEvent s ∩ S.conjMeasEvent P) =
        ∑ η : Fin S.numMeas → Bool,
          if (∀ x ∈ s, x.2 = choice x.1) ∧ (∀ r ∈ P, η r = true) then marg η else 0 := by
      rw [S.eventProb_eq_sum_univ_ite, Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun η _ ↦ ?_
      by_cases hcond : (∀ x ∈ s, x.2 = choice x.1) ∧ (∀ r ∈ P, η r = true)
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]
        have hmem_εOf : (εOf η, η) ∈ S.conjOutcomeEvent s ∩ S.conjMeasEvent P := by
          rw [Finset.mem_inter, mem_conjOutcomeEvent, mem_conjMeasEvent]
          refine ⟨fun x hx ↦ ?_, hcond.2⟩
          simp [εOf, hcond.1 x hx, hcond.2 x.1 (hsP x hx)]
        refine (Finset.sum_eq_single (εOf η) ?_
          (fun hn ↦ False.elim (hn (Finset.mem_univ _)))).trans ?_
        · intro ε _ hε
          split_ifs <;> simp [p, hε]
        · simp [p, hmem_εOf]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hcond)]
        refine Finset.sum_eq_zero fun ε _ ↦ ?_
        split_ifs with hmem
        · by_cases hε : ε = εOf η
          · subst hε
            rw [Finset.mem_inter, mem_conjOutcomeEvent, mem_conjMeasEvent] at hmem
            exfalso
            apply hcond
            refine ⟨fun x hx ↦ ?_, hmem.2⟩
            have hx' : η x.1 = true ∧ x.2 = choice x.1 := by simpa [εOf] using hmem.1 x hx
            exact hx'.2
          · simp [p, hε]
        · rfl
    have hR_sum : eventProb p (S.conjMeasEvent P) =
        ∑ η : Fin S.numMeas → Bool, if ∀ r ∈ P, η r = true then marg η else 0 := by
      rw [S.eventProb_eq_sum_univ_ite, Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun η _ ↦ ?_
      by_cases hPη : ∀ r ∈ P, η r = true
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hPη)]
        have hmem_εOf : (εOf η, η) ∈ S.conjMeasEvent P := mem_conjMeasEvent.2 hPη
        refine (Finset.sum_eq_single (εOf η) ?_
          (fun hn ↦ False.elim (hn (Finset.mem_univ _)))).trans ?_
        · intro ε _ hε; split_ifs <;> simp [p, hε]
        · simp [p, hmem_εOf]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hPη)]
        refine Finset.sum_eq_zero fun ε _ ↦ ?_
        split_ifs with hmem
        · rw [mem_conjMeasEvent] at hmem; exact False.elim (hPη hmem)
        · rfl
    rw [hL_sum, hR_sum]
    by_cases hs_c : ∀ x ∈ s, x.2 = choice x.1
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hs_c)]
      refine Finset.sum_congr rfl fun η _ ↦ ?_
      by_cases hPη : ∀ r ∈ P, η r = true
      · rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hs_c, hPη⟩),
          ite_eq_left_of_eq_true _ _ (eq_true hPη)]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false fun h ↦ hPη h.2),
          ite_eq_right_of_eq_false _ _ (eq_false hPη)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hs_c)]
      refine Finset.sum_eq_zero fun η _ ↦ ?_
      rw [ite_eq_right_of_eq_false _ _ (eq_false fun h ↦ hs_c h.1)]
  have hp_outcome_only : ∀ s : Finset S.OutcomeIdx,
      eventProb p (S.conjOutcomeEvent s) =
        if ∀ x ∈ s, x.2 = choice x.1 then
          eventProb p (S.conjMeasEvent (S.conjMeasOf s)) else 0 := by
    intro s
    have hsub : eventProb p (S.conjOutcomeEvent s) =
        eventProb p (S.conjOutcomeEvent s ∩ S.conjMeasEvent (S.conjMeasOf s)) := by
      rw [S.eventProb_eq_sum_univ_ite, S.eventProb_eq_sum_univ_ite]
      refine Finset.sum_congr rfl fun ⟨ε, η⟩ _ ↦ ?_
      by_cases hε : ε = εOf η
      · subst hε
        by_cases hs : ∀ x ∈ s, (εOf η) x = true
        · have hmeas_s : ∀ r ∈ S.conjMeasOf s, η r = true := by
            intro r hr
            rw [mem_conjMeasOf] at hr
            rcases hr with ⟨x, hx, rfl⟩
            have hx' : η x.1 = true ∧ x.2 = choice x.1 := by simpa [εOf] using hs x hx
            exact hx'.1
          have hmemL : (εOf η, η) ∈ S.conjOutcomeEvent s := mem_conjOutcomeEvent.2 hs
          have hmemR : (εOf η, η) ∈ S.conjOutcomeEvent s ∩ S.conjMeasEvent (S.conjMeasOf s) :=
            Finset.mem_inter.2 ⟨hmemL, mem_conjMeasEvent.2 hmeas_s⟩
          rw [ite_eq_left_of_eq_true _ _ (eq_true hmemL),
            ite_eq_left_of_eq_true _ _ (eq_true hmemR)]
        · have hnotL : (εOf η, η) ∉ S.conjOutcomeEvent s := fun h ↦ hs (mem_conjOutcomeEvent.1 h)
          have hnotR : (εOf η, η) ∉ S.conjOutcomeEvent s ∩ S.conjMeasEvent (S.conjMeasOf s) :=
            fun h ↦ hnotL (Finset.mem_inter.1 h).1
          rw [ite_eq_right_of_eq_false _ _ (eq_false hnotL),
            ite_eq_right_of_eq_false _ _ (eq_false hnotR)]
      · simp [p, hε]
    rw [hsub]
    exact hp_outcome s (S.conjMeasOf s) fun x hx ↦ mem_conjMeasOf.2 ⟨x, hx, rfl⟩
  have hE2 : S.SatisfiesE2 p := by
    rw [SatisfiesE2_def]
    refine ⟨fun x ↦ ?_, fun x y hr hxy ↦ ?_, fun r ↦ ?_, fun P hP ↦ ?_⟩
    · rw [← conjOutcomeEvent_singleton, ← conjMeasEvent_singleton, Finset.inter_comm]
      rw [hp_outcome {x} {x.1} (fun y hy ↦ by simp [Finset.mem_singleton.1 hy])]
      rw [hp_outcome_only {x}]
      simp [conjMeasOf_def]
    · rw [S.eventProb_eq_sum_univ_ite]
      refine Finset.sum_eq_zero fun ⟨ε, η⟩ _ ↦ ?_
      split_ifs with hmem
      · by_cases hε : ε = εOf η
        · subst hε
          rw [Finset.mem_inter, mem_outcomeEvent, mem_outcomeEvent] at hmem
          rcases x with ⟨rx, ix⟩
          rcases y with ⟨ry, iy⟩
          dsimp only at hr
          subst hr
          have hx : ix = choice rx :=
            (by simpa [εOf] using hmem.1 : η rx = true ∧ ix = choice rx).2
          have hy : iy = choice rx :=
            (by simpa [εOf] using hmem.2 : η rx = true ∧ iy = choice rx).2
          exact False.elim (hxy (by subst hx; subst hy; rfl))
        · simp [p, hε]
      · rfl
    · have hterm : ∀ i : Fin (S.numOutcomes r),
          condEventProb p (S.outcomeEvent ⟨r, i⟩) (S.measEvent r) =
            if i = choice r then 1 else 0 := fun i ↦ by
        rw [condEventProb_def, ← conjOutcomeEvent_singleton, ← conjMeasEvent_singleton,
          hp_outcome {⟨r, i⟩} {r} (fun y hy ↦ by simp [Finset.mem_singleton.1 hy])]
        simp only [Finset.mem_singleton, forall_eq, conjMeasEvent_singleton]
        split_ifs
        · exact div_self (ne_of_gt (hE1.2.2 r))
        · exact zero_div _
      simp_rw [hterm]
      simp
    · let f : Fin S.numMeas → S.OutcomeIdx := fun r ↦ ⟨r, choice r⟩
      have hf_inj : Function.Injective f := fun _ _ h ↦ congr_arg Sigma.fst h
      let s₀ : Finset S.OutcomeIdx := P.image f
      have hs₀_card : s₀.card = P.card := Finset.card_image_of_injective P hf_inj
      have hs₀_meas : S.conjMeasOf s₀ = P := by ext r; simp [s₀, f]
      have hs₀_poss : s₀ ∈ S.possibleOutcomeConj := by
        rw [mem_possibleOutcomeConj, hs₀_card, hs₀_meas]; exact mem_possibleMeas.1 hP
      have hs₀_not_conf : s₀ ∉ S.conflictConj := by
        rw [mem_conflictConj]
        rintro ⟨_, x, hx, y, hy, hne, hfst⟩
        rcases Finset.mem_image.1 hx with ⟨r₁, _, rfl⟩
        rcases Finset.mem_image.1 hy with ⟨r₂, _, rfl⟩
        dsimp only [f] at hfst
        exact hne (by rw [hfst])
      have hs₀_fib : s₀ ∈ S.fiberOutcomeConj P :=
        mem_fiberOutcomeConj.2 ⟨hs₀_poss, hs₀_not_conf, hs₀_meas⟩
      have hiff : ∀ s ∈ S.fiberOutcomeConj P,
          ((∀ x ∈ s, x.2 = choice x.1) ↔ s = s₀) := fun s hs ↦ by
        have hs_meas : S.conjMeasOf s = P := (mem_fiberOutcomeConj.1 hs).2.2
        constructor
        · intro hall
          apply Finset.Subset.antisymm
          · intro ⟨r, i⟩ hx
            have hr : r ∈ P := by rw [← hs_meas]; exact mem_conjMeasOf.2 ⟨⟨r, i⟩, hx, rfl⟩
            have hi : i = choice r := hall ⟨r, i⟩ hx
            subst hi; exact Finset.mem_image_of_mem f hr
          · intro x hx
            rcases Finset.mem_image.1 hx with ⟨r, hr, rfl⟩
            rw [← hs_meas, mem_conjMeasOf] at hr
            rcases hr with ⟨⟨r', i⟩, hx_s, hr'⟩
            dsimp only at hr'; subst hr'
            have hi : i = choice r' := hall ⟨r', i⟩ hx_s
            subst hi; exact hx_s
        · rintro rfl x hx
          rcases Finset.mem_image.1 hx with ⟨r, _, rfl⟩
          rfl
      have hterm : ∀ s ∈ S.fiberOutcomeConj P,
          condEventProb p (S.conjOutcomeEvent s) (S.conjMeasEvent P) =
            if s = s₀ then 1 else 0 := fun s hs ↦ by
        rw [condEventProb_def, hp_outcome s P (fun x hx ↦ by
          rw [← (mem_fiberOutcomeConj.1 hs).2.2]; exact mem_conjMeasOf.2 ⟨x, hx, rfl⟩)]
        rw [if_congr (hiff s hs) rfl rfl]
        split_ifs
        · exact div_self (ne_of_gt (hE1.2.1 P hP))
        · exact zero_div _
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      simp [hs₀_fib]
  have hE3 : S.SatisfiesE3With p (S.binaryVertexOfChoice choice) := by
    rw [SatisfiesE3With_def]
    refine ⟨fun ⟨r, i⟩ ↦ ?_, fun s ↦ ?_, fun s hs ↦ ?_⟩
    · rw [← conjOutcomeEvent_singleton, hp_outcome_only {⟨r, i⟩}, binaryVertexOfChoice_inl]
      simp [conjMeasOf_def]
    · rw [hp_outcome_only s.1, binaryVertexOfChoice_inr]
      split_ifs <;> ring
    · rw [hp_outcome_only s]
      have hs_imp := (mem_impossibleOutcomeConj.1 hs).2
      rw [hE1.1 (S.conjMeasOf s) hs_imp, ite_self]
  exact ⟨p, hE1, hE2, hE3, hmeas, fun P _ ↦ hconj P⟩

/-! ### 5. Lemma 3: Convexity of Possible States -/

/-- The convex linear combination $c_1 p_1 + c_2 p_2$ of two standard-simplex probability
distributions $p_1, p_2$ with $c_1, c_2 \ge 0$ and $c_1 + c_2 = 1$ (Section 3, Lemma 3). -/
noncomputable def simplexMix {α : Type*} [Fintype α] (p₁ p₂ : Convexity.StdSimplex ℝ α)
    (c₁ c₂ : ℝ) (h₁ : 0 ≤ c₁) (h₂ : 0 ≤ c₂) (hsum : c₁ + c₂ = 1) :
    Convexity.StdSimplex ℝ α :=
  simplexOfFun (fun a ↦ c₁ * p₁.weights a + c₂ * p₂.weights a)
    (fun a ↦ add_nonneg (mul_nonneg h₁ (p₁.weights_nonneg a)) (mul_nonneg h₂ (p₂.weights_nonneg a)))
    (by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        p₁.total_of_fintype, p₂.total_of_fintype, mul_one, mul_one, hsum])

@[simp, grind =]
lemma simplexMix_weights {α : Type*} [Fintype α] (p₁ p₂ : Convexity.StdSimplex ℝ α)
    (c₁ c₂ : ℝ) (h₁ : 0 ≤ c₁) (h₂ : 0 ≤ c₂) (hsum : c₁ + c₂ = 1) (a : α) :
    (simplexMix p₁ p₂ c₁ c₂ h₁ h₂ hsum).weights a = c₁ * p₁.weights a + c₂ * p₂.weights a := by
  simp [simplexMix]

@[simp, grind =]
lemma simplexMix_eventProb {α : Type*} [Fintype α] (p₁ p₂ : Convexity.StdSimplex ℝ α)
    (c₁ c₂ : ℝ) (h₁ : 0 ≤ c₁) (h₂ : 0 ≤ c₂) (hsum : c₁ + c₂ = 1) (E : Finset α) :
    eventProb (simplexMix p₁ p₂ c₁ c₂ h₁ h₂ hsum) E =
      c₁ * eventProb p₁ E + c₂ * eventProb p₂ E := by
  simp only [eventProb_def, simplexMix_weights, Finset.sum_add_distrib, ← Finset.mul_sum]

lemma simplexMix_eventProb_of_eq {α : Type*} [Fintype α] (p₁ p₂ : Convexity.StdSimplex ℝ α)
    (c₁ c₂ : ℝ) (h₁ : 0 ≤ c₁) (h₂ : 0 ≤ c₂) (hsum : c₁ + c₂ = 1) {E : Finset α}
    (hE : eventProb p₁ E = eventProb p₂ E) :
    eventProb (simplexMix p₁ p₂ c₁ c₂ h₁ h₂ hsum) E = eventProb p₁ E := by
  rw [simplexMix_eventProb, ← hE, ← add_mul, hsum, one_mul]

lemma simplexMix_condEventProb_of_prob_eq {α : Type*} [Fintype α] [DecidableEq α]
    (p₁ p₂ : Convexity.StdSimplex ℝ α) (c₁ c₂ : ℝ) (h₁ : 0 ≤ c₁) (h₂ : 0 ≤ c₂)
    (hsum : c₁ + c₂ = 1) (A B : Finset α) (hB : eventProb p₁ B = eventProb p₂ B) :
    condEventProb (simplexMix p₁ p₂ c₁ c₂ h₁ h₂ hsum) A B =
      c₁ * condEventProb p₁ A B + c₂ * condEventProb p₂ A B := by
  simp only [condEventProb_def, simplexMix_eventProb_of_eq p₁ p₂ c₁ c₂ h₁ h₂ hsum hB,
    simplexMix_eventProb, ← hB]
  ring

/-- If two relative frequency functions agree on all single-measurement and possible
joint-measurement events, then they agree on $\bigwedge_{r \in \mathrm{meas}(s)} a_r$ for every
possible outcome conjunction $s \in S$. -/
lemma prob_conjMeasEvent_conjMeasOf_eq {S : OperationalSetup} {p₁ p₂ : S.RelFreqFunc}
    (hmeas : ∀ r : Fin S.numMeas, eventProb p₁ (S.measEvent r) = eventProb p₂ (S.measEvent r))
    (hconj : ∀ P ∈ S.possibleMeas,
      eventProb p₁ (S.conjMeasEvent P) = eventProb p₂ (S.conjMeasEvent P))
    (s : S.possibleOutcomeConj) :
    eventProb p₁ (S.conjMeasEvent (S.conjMeasOf s.1)) =
      eventProb p₂ (S.conjMeasEvent (S.conjMeasOf s.1)) := by
  have hs := mem_possibleOutcomeConj.1 s.2
  have hne : (S.conjMeasOf s.1).Nonempty := by
    have hs_ne : s.1.Nonempty := Finset.card_pos.1 (by omega)
    rw [conjMeasOf_def]; exact hs_ne.image Sigma.fst
  have hcard_pos : 0 < (S.conjMeasOf s.1).card := Finset.card_pos.2 hne
  rcases lt_or_ge (S.conjMeasOf s.1).card 2 with h1 | h2
  · have hcard1 : (S.conjMeasOf s.1).card = 1 := by omega
    obtain ⟨r, hr⟩ := Finset.card_eq_one.1 hcard1
    rw [hr, conjMeasEvent_singleton]
    exact hmeas r
  · exact hconj (S.conjMeasOf s.1) (mem_possibleMeas.2 ⟨h2, hs.2⟩)

private theorem convexCombo_satisfies_E1_E2_E3 {S : OperationalSetup}
    {p₁ p₂ : S.RelFreqFunc} {Z₁ Z₂ : S.StateVec}
    (hE1₁ : S.SatisfiesE1 p₁) (hE2₁ : S.SatisfiesE2 p₁) (hE3₁ : S.SatisfiesE3With p₁ Z₁)
    (hE1₂ : S.SatisfiesE1 p₂) (hE2₂ : S.SatisfiesE2 p₂) (hE3₂ : S.SatisfiesE3With p₂ Z₂)
    (hmeas : ∀ r : Fin S.numMeas, eventProb p₁ (S.measEvent r) = eventProb p₂ (S.measEvent r))
    (hconj : ∀ P ∈ S.possibleMeas,
      eventProb p₁ (S.conjMeasEvent P) = eventProb p₂ (S.conjMeasEvent P))
    {c₁ c₂ : ℝ} (h₁ : 0 ≤ c₁) (h₂ : 0 ≤ c₂) (hsum : c₁ + c₂ = 1) :
    S.SatisfiesE1 (simplexMix p₁ p₂ c₁ c₂ h₁ h₂ hsum) ∧
    S.SatisfiesE2 (simplexMix p₁ p₂ c₁ c₂ h₁ h₂ hsum) ∧
    S.SatisfiesE3With (simplexMix p₁ p₂ c₁ c₂ h₁ h₂ hsum) (c₁ • Z₁ + c₂ • Z₂) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [SatisfiesE1_def]
    refine ⟨fun P hP ↦ ?_, fun P hP ↦ ?_, fun r ↦ ?_⟩
    · rw [simplexMix_eventProb, hE1₁.1 P hP, hE1₂.1 P hP]; ring
    · rw [simplexMix_eventProb_of_eq p₁ p₂ c₁ c₂ h₁ h₂ hsum (hconj P hP)]
      exact hE1₁.2.1 P hP
    · rw [simplexMix_eventProb_of_eq p₁ p₂ c₁ c₂ h₁ h₂ hsum (hmeas r)]
      exact hE1₁.2.2 r
  · rw [SatisfiesE2_def]
    refine ⟨fun x ↦ ?_, fun x y hr hxy ↦ ?_, fun r ↦ ?_, fun P hP ↦ ?_⟩
    · rw [simplexMix_eventProb, simplexMix_eventProb, hE2₁.1 x, hE2₂.1 x]
    · rw [simplexMix_eventProb, hE2₁.2.1 x y hr hxy, hE2₂.2.1 x y hr hxy]; ring
    · simp_rw [simplexMix_condEventProb_of_prob_eq p₁ p₂ c₁ c₂ h₁ h₂ hsum _ _ (hmeas r)]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        hE2₁.2.2.1 r, hE2₂.2.2.1 r, mul_one, mul_one, hsum]
    · simp_rw [simplexMix_condEventProb_of_prob_eq p₁ p₂ c₁ c₂ h₁ h₂ hsum _ _ (hconj P hP)]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        hE2₁.2.2.2 P hP, hE2₂.2.2.2 P hP, mul_one, mul_one, hsum]
  · rw [SatisfiesE3With_def]
    refine ⟨fun x ↦ ?_, fun s ↦ ?_, fun s hs ↦ ?_⟩
    · rw [simplexMix_eventProb, simplexMix_eventProb_of_eq p₁ p₂ c₁ c₂ h₁ h₂ hsum (hmeas x.1),
        hE3₁.1 x, hE3₂.1 x, ← hmeas x.1]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    · have hMs := prob_conjMeasEvent_conjMeasOf_eq hmeas hconj s
      rw [simplexMix_eventProb, simplexMix_eventProb_of_eq p₁ p₂ c₁ c₂ h₁ h₂ hsum hMs,
        hE3₁.2.1 s, hE3₂.2.1 s, ← hMs]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    · rw [simplexMix_eventProb, hE3₁.2.2 s hs, hE3₂.2.2 s hs]; ring

/-- **Lemma 3** (`\label{Lemma:convex}`, Section 3): If $\vec{Z}_1$ and $\vec{Z}_2$ are possible
states, then for any $\lambda_1, \lambda_2 \ge 0$ with $\lambda_1 + \lambda_2 = 1$, their convex
combination $\lambda_1 \vec{Z}_1 + \lambda_2 \vec{Z}_2$ is also a possible state. -/
theorem isPossibleState_convexCombo {S : OperationalSetup} {Z₁ Z₂ : S.StateVec}
    (hZ₁ : S.IsPossibleState Z₁) (hZ₂ : S.IsPossibleState Z₂)
    {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hsum : c₁ + c₂ = 1) :
    S.IsPossibleState (c₁ • Z₁ + c₂ • Z₂) := by
  intro p₀ hp₀
  obtain ⟨p₁, hE1₁, hE2₁, hE3₁, hm₁, hc₁'⟩ := hZ₁ p₀ hp₀
  obtain ⟨p₂, hE1₂, hE2₂, hE3₂, hm₂, hc₂'⟩ := hZ₂ p₀ hp₀
  have hmeas : ∀ r : Fin S.numMeas,
      eventProb p₁ (S.measEvent r) = eventProb p₂ (S.measEvent r) :=
    fun r ↦ (hm₁ r).trans (hm₂ r).symm
  have hconj : ∀ P ∈ S.possibleMeas,
      eventProb p₁ (S.conjMeasEvent P) = eventProb p₂ (S.conjMeasEvent P) :=
    fun P hP ↦ (hc₁' P hP).trans (hc₂' P hP).symm
  obtain ⟨hE1, hE2, hE3⟩ := convexCombo_satisfies_E1_E2_E3
    hE1₁ hE2₁ hE3₁ hE1₂ hE2₂ hE3₂ hmeas hconj hc₁ hc₂ hsum
  refine ⟨simplexMix p₁ p₂ c₁ c₂ hc₁ hc₂ hsum, hE1, hE2, hE3, fun r ↦ ?_, fun P hP ↦ ?_⟩
  · rw [simplexMix_eventProb_of_eq p₁ p₂ c₁ c₂ hc₁ hc₂ hsum (hmeas r), hm₁ r]
  · rw [simplexMix_eventProb_of_eq p₁ p₂ c₁ c₂ hc₁ hc₂ hsum (hconj P hP), hc₁' P hP]

/-- **Lemma 3** (`\label{Lemma:convex}`, `Convex ℝ` form): The set `{ Z | S.IsPossibleState Z }`
of theoretically possible states is convex. -/
theorem convex_isPossibleState (S : OperationalSetup) :
    Convex ℝ { Z : S.StateVec | S.IsPossibleState Z } := by
  intro Z₁ hZ₁ Z₂ hZ₂ c₁ c₂ hc₁ hc₂ hsum
  exact isPossibleState_convexCombo hZ₁ hZ₂ hc₁ hc₂ hsum

end OperationalSetup

end Papers.arxiv_2309_01928
