module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laszlo E. Szabo, Marton Gomori, Zalan
   Gyenis, "Questionable and Unquestionable in Quantum Mechanics", arXiv:2309.01928 (v1),
   https://arxiv.org/abs/2309.01928v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_01928.Defs
import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.Linarith

/-!
# Ontology: Non-Cross-Influence Screening Off and Elements of Reality (`arXiv:2309.01928v1`)

This module formalizes Section 5 (*Ontology*) of László E. Szabó, Márton Gömöri, and Zalán Gyenis,
*Questionable and Unquestionable in Quantum Mechanics* (`arXiv:2309.01928v1`):

1. **Case 2 (no cross-influence / screening off)**: equivalence between condition (65) and the
common-cause screening-off condition (66)
   (`condProb_inter_eq_iff_screeningOff`, `noCrossInfluence_iff_screeningOff`).
2. **Case 3 (elements of reality $\#X_i^r$ and classical correlation polytope $c(M, S)$)**:
   proof that on the extended event algebra $\mathcal{A}'$, the restriction condition (66)
   together with the element-of-reality conditions
   (`\label{eq:element1}`–`\label{eq:element6}`) force the state coordinates $Z_i^r$ and $Z_s$
   to equal $p'(\#X_i^r)$ and $p'(\bigwedge_{x \in s} \#X_x)$
   (`prob_extended_eq_condProb_of_elementOfReality`, `prob_hiddenEvent_eq_condProb`,
   `prob_hiddenEvent_eq_stateOfFreq`, `prob_conjHiddenEvent_eq_condProb`,
   `prob_conjHiddenEvent_eq_stateOfFreq`), and hence $\vec{Z} \in c(M, S)$
   (`classicalTruthVec`, `classicalCorrPolytope`,
   `stateOfFreq_mem_classicalCorrPolytope_of_elementOfReality`, eq. `\label{eq:Z*in-1}`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2309_01928

namespace OperationalSetup

/-- **Section 5, Case 2** (equivalence of (65) `\label{eq:2'-1}` and (66) `\label{eq:2-1}` for
general events): Whenever $p(A \cap A') > 0$, invariance of the conditional relative frequency
$p(X \mid A \cap A') = p(X \mid A)$ is equivalent to the screening-off relation
$p(A' \cap X \mid A) = p(A' \mid A)\, p(X \mid A)$. -/
theorem condProb_inter_eq_iff_screeningOff {S : OperationalSetup}
    (p : S.RelFreqFunc) (X A A' : S.Event) (hAA' : 0 < eventProb p (A ∩ A')) :
    condEventProb p X (A ∩ A') = condEventProb p X A ↔
      condEventProb p (A' ∩ X) A = condEventProb p A' A * condEventProb p X A := by
  have hA_pos : 0 < eventProb p A :=
    lt_of_lt_of_le hAA' (eventProb_mono p Finset.inter_subset_left)
  have hAA'_ne : eventProb p (A ∩ A') ≠ 0 := ne_of_gt hAA'
  have hA_ne : eventProb p A ≠ 0 := ne_of_gt hA_pos
  have hinter : X ∩ (A ∩ A') = (A' ∩ X) ∩ A := by
    ext a; simp only [Finset.mem_inter]; tauto
  have hcomm : A' ∩ A = A ∩ A' := Finset.inter_comm A' A
  simp only [condEventProb_def, hinter, hcomm]
  constructor
  · intro h
    have h1 : eventProb p ((A' ∩ X) ∩ A) =
        eventProb p (X ∩ A) / eventProb p A * eventProb p (A ∩ A') :=
      (div_eq_iff hAA'_ne).1 h
    rw [h1]; ring
  · intro h
    rw [div_eq_iff hAA'_ne]
    have h1 : eventProb p ((A' ∩ X) ∩ A) =
        eventProb p (A ∩ A') / eventProb p A * (eventProb p (X ∩ A) / eventProb p A) *
          eventProb p A :=
      (div_eq_iff hA_ne).1 h
    calc
      eventProb p ((A' ∩ X) ∩ A) =
          (eventProb p (X ∩ A) / eventProb p A) *
            (eventProb p (A ∩ A') / eventProb p A * eventProb p A) := by
        linarith
      _ = eventProb p (X ∩ A) / eventProb p A * eventProb p (A ∩ A') := by
        rw [div_mul_cancel₀ _ hA_ne]

/-- **Section 5, Case 2** (equations (65) `\label{eq:2'-1}` and (66) `\label{eq:2-1}`): For any
outcome conjunction $s \subseteq I^M$ and measurement sets $P, P'$ with
$p(\bigwedge_{r \in P} a_r \wedge \bigwedge_{r' \in P'} a_{r'}) > 0$, the no-cross-influence
condition (65) is equivalent to the common-cause screening-off condition (66). -/
theorem noCrossInfluence_iff_screeningOff {S : OperationalSetup}
    (p : S.RelFreqFunc) (s : Finset S.OutcomeIdx) (P P' : Finset (Fin S.numMeas))
    (hPP' : 0 < eventProb p (S.conjMeasEvent P ∩ S.conjMeasEvent P')) :
    condEventProb p (S.conjOutcomeEvent s) (S.conjMeasEvent P ∩ S.conjMeasEvent P') =
      condEventProb p (S.conjOutcomeEvent s) (S.conjMeasEvent P) ↔
    condEventProb p (S.conjMeasEvent P' ∩ S.conjOutcomeEvent s) (S.conjMeasEvent P) =
      condEventProb p (S.conjMeasEvent P') (S.conjMeasEvent P) *
        condEventProb p (S.conjOutcomeEvent s) (S.conjMeasEvent P) :=
  condProb_inter_eq_iff_screeningOff p (S.conjOutcomeEvent s)
    (S.conjMeasEvent P) (S.conjMeasEvent P') hPP'

/-- General derivation of equations (69)–(70) (`\label{eq:tul1}`–`\label{eq:tul2}`): if $p'$
restricts to $p$ on $\mathcal{A}$ and an outcome event $X \in \mathcal{A}$, measurement event
$A \in \mathcal{A}$ (with $p(A) > 0$), and hidden-reality event $H \in \mathcal{A}'$ satisfy
$p'(X \cap (A \cap H)) = p'(A \cap H)$, $p'(X \cap (A \setminus H)) = 0$, and
$p'(A \cap H) = p'(A)\, p'(H)$, then $p'(H) = p(X \mid A)$. -/
theorem prob_extended_eq_condProb_of_elementOfReality {S : OperationalSetup}
    (p : S.RelFreqFunc) (p' : S.ExtendedRelFreqFunc)
    (hrest : ∀ E : S.Event, eventProb p' (S.liftEvent E) = eventProb p E)
    (X A : S.Event) (H : S.ExtendedEvent) (hA : 0 < eventProb p A)
    (h1 : eventProb p' (S.liftEvent X ∩ (S.liftEvent A ∩ H)) = eventProb p' (S.liftEvent A ∩ H))
    (h2 : eventProb p' (S.liftEvent X ∩ (S.liftEvent A \ H)) = 0)
    (h3 : eventProb p' (S.liftEvent A ∩ H) =
      eventProb p' (S.liftEvent A) * eventProb p' H) :
    eventProb p' H = condEventProb p X A := by
  have hunion :
      (S.liftEvent X ∩ (S.liftEvent A ∩ H)) ∪ (S.liftEvent X ∩ (S.liftEvent A \ H)) =
        S.liftEvent (X ∩ A) := by
    ext a
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, mem_liftEvent]
    tauto
  have hdisj :
      Disjoint (S.liftEvent X ∩ (S.liftEvent A ∩ H))
        (S.liftEvent X ∩ (S.liftEvent A \ H)) := by
    rw [Finset.disjoint_left]
    intro a ha1 ha2
    simp only [Finset.mem_inter, Finset.mem_sdiff] at ha1 ha2
    exact ha2.2.2 ha1.2.2
  have hprob : eventProb p (X ∩ A) = eventProb p A * eventProb p' H := by
    calc
      eventProb p (X ∩ A) = eventProb p' (S.liftEvent (X ∩ A)) := (hrest (X ∩ A)).symm
      _ = eventProb p' (S.liftEvent X ∩ (S.liftEvent A ∩ H)) +
            eventProb p' (S.liftEvent X ∩ (S.liftEvent A \ H)) := by
        rw [← hunion, eventProb_union_of_disjoint p' hdisj]
      _ = eventProb p' (S.liftEvent A) * eventProb p' H := by
        rw [h1, h2, add_zero, h3]
      _ = eventProb p A * eventProb p' H := by rw [hrest A]
  rw [condEventProb_def, hprob, mul_div_cancel_left₀ (eventProb p' H) (ne_of_gt hA)]

/-- **Section 5, Case 3, equation (69)** (`\label{eq:tul1}`, conditional frequency form): If $p'$
restricts to $p$ on $\mathcal{A}$ and satisfies the single-outcome
element-of-reality conditions for outcome $x = (r, i) \in I^M$, then
$p'(\#X_i^r) = p(X_i^r \mid a_r)$. -/
theorem prob_hiddenEvent_eq_condProb {S : OperationalSetup}
    (p : S.RelFreqFunc) (p' : S.ExtendedRelFreqFunc)
    (hrest : ∀ E : S.Event, eventProb p' (S.liftEvent E) = eventProb p E)
    (x : S.OutcomeIdx) (hmeas : 0 < eventProb p (S.measEvent x.1))
    (h1 : eventProb p' (S.liftEvent (S.outcomeEvent x) ∩
            (S.liftEvent (S.measEvent x.1) ∩ S.hiddenEvent x)) =
          eventProb p' (S.liftEvent (S.measEvent x.1) ∩ S.hiddenEvent x))
    (h2 : eventProb p' (S.liftEvent (S.outcomeEvent x) ∩
            (S.liftEvent (S.measEvent x.1) \ S.hiddenEvent x)) = 0)
    (h3 : eventProb p' (S.liftEvent (S.measEvent x.1) ∩ S.hiddenEvent x) =
          eventProb p' (S.liftEvent (S.measEvent x.1)) * eventProb p' (S.hiddenEvent x)) :
    eventProb p' (S.hiddenEvent x) = condEventProb p (S.outcomeEvent x) (S.measEvent x.1) :=
  prob_extended_eq_condProb_of_elementOfReality p p' hrest
    (S.outcomeEvent x) (S.measEvent x.1) (S.hiddenEvent x) hmeas h1 h2 h3

/-- **Section 5, Case 3, equation (69)** (`\label{eq:tul1}`, state coordinate form): Under the
single-outcome element-of-reality conditions, $p'(\#X_i^r) = Z_i^r$. -/
theorem prob_hiddenEvent_eq_stateOfFreq {S : OperationalSetup}
    (p : S.RelFreqFunc) (p' : S.ExtendedRelFreqFunc)
    (hrest : ∀ E : S.Event, eventProb p' (S.liftEvent E) = eventProb p E)
    (x : S.OutcomeIdx) (hmeas : 0 < eventProb p (S.measEvent x.1))
    (h1 : eventProb p' (S.liftEvent (S.outcomeEvent x) ∩
            (S.liftEvent (S.measEvent x.1) ∩ S.hiddenEvent x)) =
          eventProb p' (S.liftEvent (S.measEvent x.1) ∩ S.hiddenEvent x))
    (h2 : eventProb p' (S.liftEvent (S.outcomeEvent x) ∩
            (S.liftEvent (S.measEvent x.1) \ S.hiddenEvent x)) = 0)
    (h3 : eventProb p' (S.liftEvent (S.measEvent x.1) ∩ S.hiddenEvent x) =
          eventProb p' (S.liftEvent (S.measEvent x.1)) * eventProb p' (S.hiddenEvent x)) :
    eventProb p' (S.hiddenEvent x) = S.stateOfFreq p (Sum.inl x) := by
  rw [stateOfFreq_inl]
  exact prob_hiddenEvent_eq_condProb p p' hrest x hmeas h1 h2 h3

/-- **Section 5, Case 3, equation (70)** (`\label{eq:tul2}`, conditional frequency form): If $p'$
restricts to $p$ on $\mathcal{A}$ and satisfies the joint
element-of-reality conditions for $s \in S$, then
$p'(\bigwedge_{x \in s} \#X_x) = p(\bigwedge_{x \in s} X_x \mid
\bigwedge_{r \in \mathrm{meas}(s)} a_r)$. -/
theorem prob_conjHiddenEvent_eq_condProb {S : OperationalSetup}
    (p : S.RelFreqFunc) (p' : S.ExtendedRelFreqFunc)
    (hrest : ∀ E : S.Event, eventProb p' (S.liftEvent E) = eventProb p E)
    (s : S.possibleOutcomeConj)
    (hmeas : 0 < eventProb p (S.conjMeasEvent (S.conjMeasOf s.1)))
    (h1 : eventProb p' (S.liftEvent (S.conjOutcomeEvent s.1) ∩
            (S.liftEvent (S.conjMeasEvent (S.conjMeasOf s.1)) ∩ S.conjHiddenEvent s.1)) =
          eventProb p' (S.liftEvent (S.conjMeasEvent (S.conjMeasOf s.1)) ∩ S.conjHiddenEvent s.1))
    (h2 : eventProb p' (S.liftEvent (S.conjOutcomeEvent s.1) ∩
            (S.liftEvent (S.conjMeasEvent (S.conjMeasOf s.1)) \ S.conjHiddenEvent s.1)) = 0)
    (h3 : eventProb p' (S.liftEvent (S.conjMeasEvent (S.conjMeasOf s.1)) ∩ S.conjHiddenEvent s.1) =
          eventProb p' (S.liftEvent (S.conjMeasEvent (S.conjMeasOf s.1))) *
            eventProb p' (S.conjHiddenEvent s.1)) :
    eventProb p' (S.conjHiddenEvent s.1) =
      condEventProb p (S.conjOutcomeEvent s.1) (S.conjMeasEvent (S.conjMeasOf s.1)) :=
  prob_extended_eq_condProb_of_elementOfReality p p' hrest
    (S.conjOutcomeEvent s.1) (S.conjMeasEvent (S.conjMeasOf s.1)) (S.conjHiddenEvent s.1)
    hmeas h1 h2 h3

/-- **Section 5, Case 3, equation (70)** (`\label{eq:tul2}`, state coordinate form): Under the
joint element-of-reality conditions for $s \in S$,
$p'(\bigwedge_{x \in s} \#X_x) = Z_s$. -/
theorem prob_conjHiddenEvent_eq_stateOfFreq {S : OperationalSetup}
    (p : S.RelFreqFunc) (p' : S.ExtendedRelFreqFunc)
    (hrest : ∀ E : S.Event, eventProb p' (S.liftEvent E) = eventProb p E)
    (s : S.possibleOutcomeConj)
    (hmeas : 0 < eventProb p (S.conjMeasEvent (S.conjMeasOf s.1)))
    (h1 : eventProb p' (S.liftEvent (S.conjOutcomeEvent s.1) ∩
            (S.liftEvent (S.conjMeasEvent (S.conjMeasOf s.1)) ∩ S.conjHiddenEvent s.1)) =
          eventProb p' (S.liftEvent (S.conjMeasEvent (S.conjMeasOf s.1)) ∩ S.conjHiddenEvent s.1))
    (h2 : eventProb p' (S.liftEvent (S.conjOutcomeEvent s.1) ∩
            (S.liftEvent (S.conjMeasEvent (S.conjMeasOf s.1)) \ S.conjHiddenEvent s.1)) = 0)
    (h3 : eventProb p' (S.liftEvent (S.conjMeasEvent (S.conjMeasOf s.1)) ∩ S.conjHiddenEvent s.1) =
          eventProb p' (S.liftEvent (S.conjMeasEvent (S.conjMeasOf s.1))) *
            eventProb p' (S.conjHiddenEvent s.1)) :
    eventProb p' (S.conjHiddenEvent s.1) = S.stateOfFreq p (Sum.inr s) := by
  rw [stateOfFreq_inr]
  exact prob_conjHiddenEvent_eq_condProb p p' hrest s hmeas h1 h2 h3

/-- The classical $\{0, 1\}$-valued truth-assignment correlation vector in $\mathbb{R}^{M+|S|}$
associated with a truth valuation $u : I^M \to \{\bot, \top\}$ on outcomes (Pitowsky 1989,
Ch. 2). -/
def classicalTruthVec (S : OperationalSetup) (u : S.OutcomeIdx → Bool) : S.StateVec
  | Sum.inl x => if u x = true then 1 else 0
  | Sum.inr s => if ∀ x ∈ s.1, u x = true then 1 else 0

@[simp, grind =]
lemma classicalTruthVec_inl (S : OperationalSetup) (u : S.OutcomeIdx → Bool) (x : S.OutcomeIdx) :
    S.classicalTruthVec u (Sum.inl x) = if u x = true then 1 else 0 := rfl

@[simp, grind =]
lemma classicalTruthVec_inr (S : OperationalSetup) (u : S.OutcomeIdx → Bool)
    (s : S.possibleOutcomeConj) :
    S.classicalTruthVec u (Sum.inr s) = if ∀ x ∈ s.1, u x = true then 1 else 0 := rfl

/-- The Pitowsky classical correlation polytope $c(M, S) \subseteq \mathbb{R}^{M + |S|}$ defined as
the convex hull of all $\{0, 1\}$-valued classical truth-assignment vectors (Section 5, Case 3,
equation `\label{eq:Z*in-1}`). -/
def classicalCorrPolytope (S : OperationalSetup) : Set S.StateVec :=
  convexHull ℝ (Set.range S.classicalTruthVec)

@[simp, grind =]
lemma mem_classicalCorrPolytope_iff {S : OperationalSetup} {Z : S.StateVec} :
    Z ∈ S.classicalCorrPolytope ↔ Z ∈ convexHull ℝ (Set.range S.classicalTruthVec) := Iff.rfl

/-- If the coordinates of $\vec{Z}$ coincide with the probabilities of the hidden-reality events
$\#X_x$ and $\bigwedge_{x \in s} \#X_x$ under an extended classical relative frequency function
$p'$, then $\vec{Z} \in c(M, S)$. -/
theorem mem_classicalCorrPolytope_of_hiddenEvent {S : OperationalSetup}
    (p' : S.ExtendedRelFreqFunc) {Z : S.StateVec}
    (hsingle : ∀ x : S.OutcomeIdx, Z (Sum.inl x) = eventProb p' (S.hiddenEvent x))
    (hconj : ∀ s : S.possibleOutcomeConj,
      Z (Sum.inr s) = eventProb p' (S.conjHiddenEvent s.1)) :
    Z ∈ S.classicalCorrPolytope := by
  let lam : (S.OutcomeIdx → Bool) → ℝ := fun u ↦ ∑ a : S.Atom, p'.weights (a, u)
  refine mem_convexHull_of_exists_fintype lam S.classicalTruthVec
    (fun u ↦ Finset.sum_nonneg fun a _ ↦ p'.weights_nonneg (a, u)) ?_
    (fun u ↦ Set.mem_range_self u) ?_
  · dsimp [lam]
    rw [Finset.sum_comm, ← Fintype.sum_prod_type]
    exact p'.total_of_fintype
  · ext (x | s)
    · rw [Finset.sum_apply, hsingle x, eventProb_def, hiddenEvent_def, Finset.sum_filter,
        Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      simp only [Pi.smul_apply, smul_eq_mul, classicalTruthVec_inl]
      split_ifs with hu
      · simp [lam]
      · simp
    · rw [Finset.sum_apply, hconj s, eventProb_def, conjHiddenEvent_def, Finset.sum_filter,
        Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      simp only [Pi.smul_apply, smul_eq_mul, classicalTruthVec_inr]
      split_ifs with hu
      · simp [lam]
      · simp

/-- **Section 5, Case 3, equation**: Under the element-of-reality
conditions (`\label{eq:egybeesik}` and `\label{eq:element1}`–`\label{eq:element6}`), the
operational state vector `S.stateOfFreq p` belongs to the classical correlation polytope
$c(M, S)$. -/
theorem stateOfFreq_mem_classicalCorrPolytope_of_elementOfReality {S : OperationalSetup}
    (p : S.RelFreqFunc) (p' : S.ExtendedRelFreqFunc)
    (hrest : ∀ E : S.Event, eventProb p' (S.liftEvent E) = eventProb p E)
    (hmeas_single : ∀ x : S.OutcomeIdx, 0 < eventProb p (S.measEvent x.1))
    (h1_single : ∀ x : S.OutcomeIdx,
      eventProb p' (S.liftEvent (S.outcomeEvent x) ∩
          (S.liftEvent (S.measEvent x.1) ∩ S.hiddenEvent x)) =
        eventProb p' (S.liftEvent (S.measEvent x.1) ∩ S.hiddenEvent x))
    (h2_single : ∀ x : S.OutcomeIdx,
      eventProb p' (S.liftEvent (S.outcomeEvent x) ∩
          (S.liftEvent (S.measEvent x.1) \ S.hiddenEvent x)) = 0)
    (h3_single : ∀ x : S.OutcomeIdx,
      eventProb p' (S.liftEvent (S.measEvent x.1) ∩ S.hiddenEvent x) =
        eventProb p' (S.liftEvent (S.measEvent x.1)) * eventProb p' (S.hiddenEvent x))
    (hmeas_conj : ∀ s : S.possibleOutcomeConj,
      0 < eventProb p (S.conjMeasEvent (S.conjMeasOf s.1)))
    (h1_conj : ∀ s : S.possibleOutcomeConj,
      eventProb p' (S.liftEvent (S.conjOutcomeEvent s.1) ∩
          (S.liftEvent (S.conjMeasEvent (S.conjMeasOf s.1)) ∩ S.conjHiddenEvent s.1)) =
        eventProb p' (S.liftEvent (S.conjMeasEvent (S.conjMeasOf s.1)) ∩ S.conjHiddenEvent s.1))
    (h2_conj : ∀ s : S.possibleOutcomeConj,
      eventProb p' (S.liftEvent (S.conjOutcomeEvent s.1) ∩
          (S.liftEvent (S.conjMeasEvent (S.conjMeasOf s.1)) \ S.conjHiddenEvent s.1)) = 0)
    (h3_conj : ∀ s : S.possibleOutcomeConj,
      eventProb p' (S.liftEvent (S.conjMeasEvent (S.conjMeasOf s.1)) ∩ S.conjHiddenEvent s.1) =
        eventProb p' (S.liftEvent (S.conjMeasEvent (S.conjMeasOf s.1))) *
          eventProb p' (S.conjHiddenEvent s.1)) :
    S.stateOfFreq p ∈ S.classicalCorrPolytope :=
  S.mem_classicalCorrPolytope_of_hiddenEvent p'
    (fun x ↦ (S.prob_hiddenEvent_eq_stateOfFreq p p' hrest x (hmeas_single x)
      (h1_single x) (h2_single x) (h3_single x)).symm)
    (fun s ↦ (S.prob_conjHiddenEvent_eq_stateOfFreq p p' hrest s (hmeas_conj s)
      (h1_conj s) (h2_conj s) (h3_conj s)).symm)

end OperationalSetup

end Papers.arxiv_2309_01928
