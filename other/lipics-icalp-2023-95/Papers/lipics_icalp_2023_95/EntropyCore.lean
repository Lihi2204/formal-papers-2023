module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rotem Oshman and Tal Roth, "The Communication
   Complexity of Set Intersection Under Product Distributions", lipics-icalp-2023-95, DOI:
   https://doi.org/10.4230/LIPIcs.ICALP.2023.95. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/


public import Papers.lipics_icalp_2023_95.BasicProtocol
public import Papers.lipics_icalp_2023_95.InfoTheory
import CslibFrontier.Probability.Conditioning
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Section 4.3 (Part 1): Near-Independence and Iterative Entropy Halving

Formalizes the information-theoretic core of Section 4.3 of Oshman and Roth (ICALP 2023,
DOI `10.4230/LIPIcs.ICALP.2023.95`):

* **Near-independence (2)** (`IsNearlyIndependent`, `chooseMaximalNearlyIndep`): maximal
  nearly-independent coordinate subsets `I` satisfying `∑_{i ∈ I} H(S_i) ≤ 2 H(S_I)`.
* **Iterative broadcast transcript and posterior product distribution** (`RoundTranscript`,
  `IterHist`, `iterState`, `runHist`, `conditionalSnd_runHist_eq`).
* **Lemma 15** (`lemma15_entropy_halving`): in each iteration `r`,
  `H_μ(S_i | Π_{<r+1}) ≤ (1/2) H_μ(S_i | Π_{<r})`.
* **Corollary 16** (`corollary16_entropy_final`): after `R = ⌈log₂ n⌉` iterations,
  `H_μ(S_i | Π_{<R}) ≤ 1 / n`.
-/

public section

namespace Papers.lipics_icalp_2023_95

open Cslib.Probability.PMF

/-! ### Section 4.3: Near-independence and maximal nearly-independent subsets -/

/-- Restriction of the intersection vector `S` to a coordinate subset `I ⊆ Fin n` (zero outside
`I`), keeping a non-dependent finite codomain `Fin n → Bool`. -/
@[expose] def restrictIntersection {n k : ℕ} (I : Finset (Fin n)) (X : Input n k) :
    Fin n → Bool :=
  fun i ↦ if i ∈ I then intersectionBit X i else false

theorem restrictIntersection_apply {n k : ℕ} (I : Finset (Fin n)) (X : Input n k) (i : Fin n) :
    restrictIntersection I X i = if i ∈ I then intersectionBit X i else false := by rfl

/-- Equation (2) (`paper.md:364`): the intersection bits on `I` are *nearly-independent* under `ν`
if `∑_{i ∈ I} H_ν(S_i) ≤ 2 H_ν(S_I)`. -/
@[expose] def IsNearlyIndependent {n k : ℕ} (ν : PMF (Input n k)) (I : Finset (Fin n)) : Prop :=
  (∑ i ∈ I, entropy (ν.map fun X ↦ intersectionBit X i)) ≤
    2 * entropy (ν.map (restrictIntersection I))

theorem isNearlyIndependent_empty {n k : ℕ} (ν : PMF (Input n k)) :
    IsNearlyIndependent ν ∅ := by
  unfold IsNearlyIndependent
  simp only [Finset.sum_empty]
  exact mul_nonneg zero_le_two (entropy_nonneg _)

/-- Deterministic choice of an inclusion-maximal (in fact maximum-cardinality) nearly-independent
subset `I ⊆ rem` under distribution `ν`. -/
noncomputable def chooseMaximalNearlyIndep {n k : ℕ} (ν : PMF (Input n k))
    (rem : Finset (Fin n)) : Finset (Fin n) := by
  classical
  let cands := rem.powerset.filter (IsNearlyIndependent ν)
  have hne : cands.Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),
      isNearlyIndependent_empty ν⟩⟩
  exact (Finset.exists_max_image cands Finset.card hne).choose

theorem chooseMaximalNearlyIndep_subset {n k : ℕ} (ν : PMF (Input n k)) (rem : Finset (Fin n)) :
    chooseMaximalNearlyIndep ν rem ⊆ rem := by
  classical
  unfold chooseMaximalNearlyIndep
  let cands := rem.powerset.filter (IsNearlyIndependent ν)
  have hne : cands.Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),
      isNearlyIndependent_empty ν⟩⟩
  have hmem := (Finset.exists_max_image cands Finset.card hne).choose_spec.1
  exact Finset.mem_powerset.mp (Finset.mem_filter.mp hmem).1

theorem chooseMaximalNearlyIndep_nearlyIndep {n k : ℕ} (ν : PMF (Input n k))
    (rem : Finset (Fin n)) :
    IsNearlyIndependent ν (chooseMaximalNearlyIndep ν rem) := by
  classical
  unfold chooseMaximalNearlyIndep
  let cands := rem.powerset.filter (IsNearlyIndependent ν)
  have hne : cands.Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),
      isNearlyIndependent_empty ν⟩⟩
  have hmem := (Finset.exists_max_image cands Finset.card hne).choose_spec.1
  exact (Finset.mem_filter.mp hmem).2

theorem chooseMaximalNearlyIndep_not_insert {n k : ℕ} (ν : PMF (Input n k))
    (rem : Finset (Fin n)) {i : Fin n} (hi_rem : i ∈ rem)
    (hi_not : i ∉ chooseMaximalNearlyIndep ν rem) :
    ¬ IsNearlyIndependent ν (insert i (chooseMaximalNearlyIndep ν rem)) := by
  classical
  intro hni
  have hspec :=
    (Finset.exists_max_image (rem.powerset.filter (IsNearlyIndependent ν)) Finset.card
      ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),
        isNearlyIndependent_empty ν⟩⟩).choose_spec
  set cands := rem.powerset.filter (IsNearlyIndependent ν)
  have hne : cands.Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),
      isNearlyIndependent_empty ν⟩⟩
  have hEq : chooseMaximalNearlyIndep ν rem =
      (Finset.exists_max_image cands Finset.card hne).choose := by
    unfold chooseMaximalNearlyIndep
    congr 1
  set I := (Finset.exists_max_image cands Finset.card hne).choose
  rw [hEq] at hi_not hni
  have hI_sub : I ⊆ rem := Finset.mem_powerset.mp (Finset.mem_filter.mp hspec.1).1
  have hins_mem : insert i I ∈ cands :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hi_rem hI_sub), hni⟩
  have hcard_le : (insert i I).card ≤ I.card := hspec.2 (insert i I) hins_mem
  rw [Finset.card_insert_of_notMem hi_not] at hcard_le
  omega

/-- Key single-step entropy halving from maximality of `I = chooseMaximalNearlyIndep ν rem`:
for any `i ∈ rem \ I`, `H_ν(S_i | S_I) ≤ (1 / 2) H_ν(S_i)`. -/
theorem conditionalEntropy_le_half_of_maximal {n k : ℕ} (ν : PMF (Input n k))
    (rem : Finset (Fin n)) {i : Fin n} (hi_rem : i ∈ rem)
    (hi_not : i ∉ chooseMaximalNearlyIndep ν rem) :
    conditionalEntropy
        (ν.map fun X ↦ (restrictIntersection (chooseMaximalNearlyIndep ν rem) X,
          intersectionBit X i)) ≤
      (1 / 2 : ℝ) * entropy (ν.map fun X ↦ intersectionBit X i) := by
  classical
  set I := chooseMaximalNearlyIndep ν rem
  have hni : IsNearlyIndependent ν I := chooseMaximalNearlyIndep_nearlyIndep ν rem
  have hnot : ¬ IsNearlyIndependent ν (insert i I) :=
    chooseMaximalNearlyIndep_not_insert ν rem hi_rem hi_not
  unfold IsNearlyIndependent at hni hnot
  push Not at hnot
  rw [Finset.sum_insert hi_not] at hnot
  have hent_eq :
      entropy (ν.map (restrictIntersection (insert i I))) =
        entropy (ν.map fun X ↦ (restrictIntersection I X, intersectionBit X i)) := by
    let e : (Fin n → Bool) × Bool → (Fin n → Bool) :=
      fun p j ↦ if j = i then p.2 else p.1 j
    have he_inj :
        Set.InjOn e (ν.map fun X ↦ (restrictIntersection I X, intersectionBit X i)).support := by
      rintro ⟨v₁, b₁⟩ h₁ ⟨v₂, b₂⟩ h₂ heq
      rw [PMF.support_map] at h₁ h₂
      obtain ⟨X₁, _, hX₁⟩ := h₁
      obtain ⟨X₂, _, hX₂⟩ := h₂
      have hv1i : v₁ i = false := by
        have := congrArg (fun p : (Fin n → Bool) × Bool ↦ p.1 i) hX₁
        simp only [restrictIntersection, ite_eq_right hi_not] at this
        exact this.symm
      have hv2i : v₂ i = false := by
        have := congrArg (fun p : (Fin n → Bool) × Bool ↦ p.1 i) hX₂
        simp only [restrictIntersection, ite_eq_right hi_not] at this
        exact this.symm
      have hb : b₁ = b₂ := by
        have := congrFun heq i
        simpa [e] using this
      have hv : v₁ = v₂ := by
        funext j
        by_cases hj : j = i
        · subst hj; rw [hv1i, hv2i]
        · have := congrFun heq j
          simpa [e, hj] using this
      exact Prod.ext hv hb
    have hcomp : ∀ X : Input n k,
        restrictIntersection (insert i I) X =
          e (restrictIntersection I X, intersectionBit X i) := by
      intro X
      funext j
      by_cases hj : j = i
      · subst hj; simp [restrictIntersection, e]
      · simp [restrictIntersection, e, hj]
    have hmap : ν.map (restrictIntersection (insert i I)) =
        (ν.map fun X ↦ (restrictIntersection I X, intersectionBit X i)).map e := by
      rw [PMF.map_comp]
      congr 1
      funext X
      exact hcomp X
    rw [hmap]
    exact entropy_map_of_injOn _ he_inj
  have hcond :
      conditionalEntropy (ν.map fun X ↦ (restrictIntersection I X, intersectionBit X i)) =
        entropy (ν.map fun X ↦ (restrictIntersection I X, intersectionBit X i)) -
          entropy (ν.map (restrictIntersection I)) := by
    simp only [conditionalEntropy, PMF.map_comp]
    rfl
  linarith

/-! ### Iterative broadcast transcript, posterior product distribution, Lemma 15 & Corollary 16 -/

/-- Semantic transcript of one broadcast iteration of `Π_base`:
Round 1 messages `(I_0 ∩ (X^ℓ)ᶜ, I_1^ℓ ∩ X^ℓ)` and Round 2 restricted bits `X^ℓ |_ T`. -/
abbrev RoundTranscript (n k : ℕ) : Type :=
  (Fin k → Finset (Fin n) × Finset (Fin n)) × (Fin k → Fin n → Bool)

/-- Finite history of the first `r` broadcast iterations. -/
abbrev IterHist (n k r : ℕ) : Type := Fin r → RoundTranscript n k

/-- Round-1 message of player `ℓ` in `Π_base` on subset `I` with marginals `a`. -/
noncomputable def round1Msg {n k : ℕ} (hk : 0 < k) (I : Finset (Fin n)) (a : Fin k → Fin n → ℝ)
    (ℓ : Fin k) (x : Fin n → Bool) : Finset (Fin n) × Finset (Fin n) := by
  classical
  exact ((estSet0 hk I a).filter fun i ↦ x i = false,
    (ownerSet hk I a ℓ).filter fun i ↦ x i = true)

theorem round1Msg_eq {n k : ℕ} (hk : 0 < k) (I : Finset (Fin n)) (a : Fin k → Fin n → ℝ)
    (ℓ : Fin k) (x : Fin n → Bool) :
    round1Msg hk I a ℓ x =
      ((estSet0 hk I a).filter fun i ↦ x i = false,
        (ownerSet hk I a ℓ).filter fun i ↦ x i = true) := by
  unfold round1Msg
  apply Prod.ext <;> (ext i; simp)

/-- Candidate set `T = ⋃_ℓ (m_1(ℓ)).2` broadcast by the coordinator after Round 1. -/
@[expose] def round1SetT {n k : ℕ} (m₁ : Fin k → Finset (Fin n) × Finset (Fin n)) :
    Finset (Fin n) :=
  Finset.univ.biUnion fun ℓ ↦ (m₁ ℓ).2

/-- Round-2 message of player `ℓ` restricted to `T` (padded with `false` outside `T`). -/
@[expose] def round2Msg {n : ℕ} (T : Finset (Fin n)) (x : Fin n → Bool) : Fin n → Bool :=
  fun i ↦ if i ∈ T then x i else false

theorem round2Msg_apply {n : ℕ} (T : Finset (Fin n)) (x : Fin n → Bool) (i : Fin n) :
    round2Msg T x i = if i ∈ T then x i else false := by rfl

/-- Full semantic transcript of one iteration of `Π_base` on subset `I` with marginals `a`. -/
noncomputable def roundTrans {n k : ℕ} (hk : 0 < k) (I : Finset (Fin n)) (a : Fin k → Fin n → ℝ)
    (X : Input n k) : RoundTranscript n k :=
  let m₁ : Fin k → Finset (Fin n) × Finset (Fin n) := fun ℓ ↦ round1Msg hk I a ℓ (X ℓ)
  (m₁, fun ℓ ↦ round2Msg (round1SetT m₁) (X ℓ))

/-- Per-player slice of the combinatorial rectangle for `roundTrans hk I a X = τ`. -/
def roundSlice {n k : ℕ} (hk : 0 < k) (I : Finset (Fin n)) (a : Fin k → Fin n → ℝ)
    (τ : RoundTranscript n k) (ℓ : Fin k) : Set (Fin n → Bool) :=
  {x | round1Msg hk I a ℓ x = τ.1 ℓ ∧ round2Msg (round1SetT τ.1) x = τ.2 ℓ}

theorem roundTrans_eq_iff_mem_roundSlice {n k : ℕ} (hk : 0 < k) (I : Finset (Fin n))
    (a : Fin k → Fin n → ℝ) (τ : RoundTranscript n k) (X : Input n k) :
    roundTrans hk I a X = τ ↔ ∀ ℓ : Fin k, X ℓ ∈ roundSlice hk I a τ ℓ := by
  constructor
  · intro h ℓ
    have h1 : (fun m ↦ round1Msg hk I a m (X m)) = τ.1 := congrArg Prod.fst h
    have h2 : (fun m ↦ round2Msg (round1SetT (fun j ↦ round1Msg hk I a j (X j))) (X m)) = τ.2 :=
      congrArg Prod.snd h
    rw [h1] at h2
    exact ⟨congrFun h1 ℓ, congrFun h2 ℓ⟩
  · intro h
    have h1 : (fun m ↦ round1Msg hk I a m (X m)) = τ.1 := funext fun ℓ ↦ (h ℓ).1
    have h2 : (fun m ↦ round2Msg (round1SetT τ.1) (X m)) = τ.2 := funext fun ℓ ↦ (h ℓ).2
    apply Prod.ext
    · exact h1
    · change (fun m ↦ round2Msg (round1SetT (fun j ↦ round1Msg hk I a j (X j))) (X m)) = τ.2
      rw [h1]
      exact h2

/-- Decoding `S ∩ I` directly from the transcript `τ = roundTrans hk I a X`. -/
noncomputable def decodeRoundIntersection {n k : ℕ} (hk : 0 < k) (I : Finset (Fin n))
    (a : Fin k → Fin n → ℝ) (τ : RoundTranscript n k) : Fin n → Bool := by
  classical
  exact fun i ↦
    if i ∈ estSet0 hk I a then
      decide (∀ ℓ : Fin k, i ∉ (τ.1 ℓ).1)
    else if i ∈ round1SetT τ.1 then
      decide (∀ ℓ : Fin k, τ.2 ℓ i = true)
    else
      false

theorem decodeRoundIntersection_roundTrans {n k : ℕ} (hk : 0 < k) (I : Finset (Fin n))
    (a : Fin k → Fin n → ℝ) (X : Input n k) :
    decodeRoundIntersection hk I a (roundTrans hk I a X) = restrictIntersection I X := by
  classical
  funext i
  unfold decodeRoundIntersection restrictIntersection
  by_cases hi0 : i ∈ estSet0 hk I a
  · have hiI : i ∈ I := ((mem_estSet0_iff hk I a i).mp hi0).1
    rw [ite_eq_left hi0, ite_eq_left hiI]
    apply Bool.eq_iff_iff.mpr
    simp [roundTrans, round1Msg, hi0, intersectionBit_eq_true_iff]
  · rw [ite_eq_right hi0]
    by_cases hiI : i ∈ I
    · rw [ite_eq_left hiI]
      have hi1 : i ∈ estSet1 hk I a := by
        by_contra hnot
        exact hi0 ((mem_estSet0_iff hk I a i).mpr ⟨hiI, hnot⟩)
      by_cases hiT : i ∈ round1SetT (roundTrans hk I a X).1
      · rw [ite_eq_left hiT]
        apply Bool.eq_iff_iff.mpr
        simp only [roundTrans] at hiT
        simp [roundTrans, round2Msg, hiT, intersectionBit_eq_true_iff]
      · rw [ite_eq_right hiT]
        symm
        rw [intersectionBit_eq_false_iff]
        refine ⟨owner hk a i, ?_⟩
        by_contra hne
        have htrue : X (owner hk a i) i = true := Bool.eq_true_of_not_eq_false hne
        apply hiT
        rw [round1SetT, Finset.mem_biUnion]
        refine ⟨owner hk a i, Finset.mem_univ _, ?_⟩
        simp only [roundTrans, round1Msg_eq, Finset.mem_filter]
        exact ⟨(mem_ownerSet_iff hk I a (owner hk a i) i).mpr ⟨hi1, rfl⟩, htrue⟩
    · rw [ite_eq_right hiI]
      have hiT : i ∉ round1SetT (roundTrans hk I a X).1 := by
        intro hmem
        rw [round1SetT, Finset.mem_biUnion] at hmem
        obtain ⟨ℓ, _, hℓ⟩ := hmem
        simp only [roundTrans, round1Msg_eq, Finset.mem_filter] at hℓ
        have hi1 : i ∈ estSet1 hk I a := ((mem_ownerSet_iff hk I a ℓ i).mp hℓ.1).1
        exact hiI ((mem_estSet1_iff hk I a i).mp hi1).1
      rw [ite_eq_right hiT]

/-- Condition a product distribution `μ` on a rectangle `∀ ℓ, X ℓ ∈ A ℓ` (returning `μ` unchanged
on zero-measure rectangles). -/
noncomputable def condProductDist {n k : ℕ} (μ : ProductDist n k)
    (A : Fin k → Set (Fin n → Bool)) : ProductDist n k := by
  classical
  exact fun ℓ ↦
    if h : ∃ x ∈ A ℓ, x ∈ (μ ℓ).support then (μ ℓ).filter (A ℓ) h else μ ℓ

/-- Posterior state `(μ_r, J_r)` after `r` broadcast iterations with transcript history `h`. -/
noncomputable def iterState {n k : ℕ} (hk : 0 < k) (μ : ProductDist n k) :
    (r : ℕ) → IterHist n k r → ProductDist n k × Finset (Fin n)
  | 0, _ => (μ, ∅)
  | r + 1, h =>
      let prev := iterState hk μ r (fun t ↦ h t.castSucc)
      let I_r := chooseMaximalNearlyIndep prev.1.toPMF (Finset.univ \ prev.2)
      let τ_r := h (Fin.last r)
      let μ_next := condProductDist prev.1 (roundSlice hk I_r (marginal prev.1) τ_r)
      (μ_next, prev.2 ∪ I_r)

/-- Chosen nearly-independent subset `I_r` at iteration `r` given history `h : IterHist n k r`. -/
noncomputable def iterSubset {n k : ℕ} (hk : 0 < k) (μ : ProductDist n k) (r : ℕ)
    (h : IterHist n k r) : Finset (Fin n) :=
  let st := iterState hk μ r h
  chooseMaximalNearlyIndep st.1.toPMF (Finset.univ \ st.2)

/-- Transcript history `Π_{<r}(X)` produced by the first `r` iterations on input `X`. -/
noncomputable def runHist {n k : ℕ} (hk : 0 < k) (μ : ProductDist n k) :
    (r : ℕ) → Input n k → IterHist n k r
  | 0, _ => Fin.elim0
  | r + 1, X =>
      let h_prev := runHist hk μ r X
      let st := iterState hk μ r h_prev
      let I_r := chooseMaximalNearlyIndep st.1.toPMF (Finset.univ \ st.2)
      Fin.snoc h_prev (roundTrans hk I_r (marginal st.1) X)

theorem iterState_zero {n k : ℕ} (hk : 0 < k) (μ : ProductDist n k) (h : IterHist n k 0) :
    iterState hk μ 0 h = (μ, ∅) := by rfl

theorem iterState_succ_snd {n k : ℕ} (hk : 0 < k) (μ : ProductDist n k) (r : ℕ)
    (h : IterHist n k (r + 1)) :
    (iterState hk μ (r + 1) h).2 =
      (iterState hk μ r (fun t ↦ h t.castSucc)).2 ∪
        iterSubset hk μ r (fun t ↦ h t.castSucc) := by rfl

theorem iterSubset_eq {n k : ℕ} (hk : 0 < k) (μ : ProductDist n k) (r : ℕ)
    (h : IterHist n k r) :
    iterSubset hk μ r h =
      chooseMaximalNearlyIndep (iterState hk μ r h).1.toPMF
        (Finset.univ \ (iterState hk μ r h).2) := by rfl

theorem runHist_zero {n k : ℕ} (hk : 0 < k) (μ : ProductDist n k) (X : Input n k) :
    runHist hk μ 0 X = Fin.elim0 := by rfl

theorem runHist_succ {n k : ℕ} (hk : 0 < k) (μ : ProductDist n k) (r : ℕ) (X : Input n k) :
    runHist hk μ (r + 1) X =
      Fin.snoc (runHist hk μ r X)
        (roundTrans hk (iterSubset hk μ r (runHist hk μ r X))
          (marginal (iterState hk μ r (runHist hk μ r X)).1) X) := by rfl

theorem roundTrans_eq {n k : ℕ} (hk : 0 < k) (I : Finset (Fin n)) (a : Fin k → Fin n → ℝ)
    (X : Input n k) :
    let m₁ := fun ℓ ↦ round1Msg hk I a ℓ (X ℓ)
    roundTrans hk I a X = (m₁, fun ℓ ↦ round2Msg (round1SetT m₁) (X ℓ)) := by rfl

theorem runHist_castSucc {n k : ℕ} (hk : 0 < k) (μ : ProductDist n k) (r : ℕ) (X : Input n k) :
    (fun t : Fin r ↦ runHist hk μ (r + 1) X t.castSucc) = runHist hk μ r X := by
  funext t
  simp [runHist]

theorem runHist_last {n k : ℕ} (hk : 0 < k) (μ : ProductDist n k) (r : ℕ) (X : Input n k) :
    runHist hk μ (r + 1) X (Fin.last r) =
      roundTrans hk (iterSubset hk μ r (runHist hk μ r X))
        (marginal (iterState hk μ r (runHist hk μ r X)).1) X := by
  simp [runHist, iterSubset]

/-- Conditioning `μ.toPMF` on `runHist hk μ r X = h` recovers the posterior product distribution
`(iterState hk μ r h).1.toPMF`. -/
theorem conditionalSnd_runHist_eq {n k : ℕ} (hk : 0 < k) (μ : ProductDist n k) (r : ℕ)
    (h : IterHist n k r) (hh : h ∈ (μ.toPMF.map (runHist hk μ r)).support) :
    conditionalSnd (μ.toPMF.map fun X ↦ (runHist hk μ r X, X)) h =
      (iterState hk μ r h).1.toPMF := by
  classical
  induction r with
  | zero =>
    have hh0 : h = Fin.elim0 := funext fun i ↦ Fin.elim0 i
    have hmap : μ.toPMF.map (runHist hk μ 0) h = 1 := by
      rw [PMF.map_apply]
      trans ∑' X : Input n k, μ.toPMF X
      · refine tsum_congr fun X ↦ ?_
        exact ite_eq_left (by rw [hh0]; funext i; exact Fin.elim0 i)
      · exact μ.toPMF.tsum_coe
    ext X
    have hne : μ.toPMF.map (runHist hk μ 0) h ≠ 0 := by rw [hmap]; exact one_ne_zero
    rw [conditionalSnd_map_prodMk_apply μ.toPMF (runHist hk μ 0) hne X, hmap, div_one]
    have hEq : runHist hk μ 0 X = h := by rw [hh0]; funext i; exact Fin.elim0 i
    rw [ite_eq_left hEq]
    rfl
  | succ r ih =>
    let h_prev : IterHist n k r := fun t ↦ h t.castSucc
    let τ_r : RoundTranscript n k := h (Fin.last r)
    rw [PMF.support_map] at hh
    obtain ⟨X₀, hX₀_supp, hX₀_eq⟩ := hh
    have hprev_eq : runHist hk μ r X₀ = h_prev := by
      funext t
      have := congrFun hX₀_eq t.castSucc
      simpa [h_prev, runHist] using this
    have hprev_supp : h_prev ∈ (μ.toPMF.map (runHist hk μ r)).support := by
      rw [PMF.support_map]
      exact ⟨X₀, hX₀_supp, hprev_eq⟩
    have hih := ih h_prev hprev_supp
    set st := iterState hk μ r h_prev
    set I_r := chooseMaximalNearlyIndep st.1.toPMF (Finset.univ \ st.2)
    set A := roundSlice hk I_r (marginal st.1) τ_r
    have hX₀_in_st : X₀ ∈ st.1.toPMF.support := by
      rw [← hih]
      have hne_prev : μ.toPMF.map (runHist hk μ r) h_prev ≠ 0 :=
        (PMF.mem_support_iff _ _).mp hprev_supp
      rw [PMF.mem_support_iff, conditionalSnd_map_prodMk_apply μ.toPMF (runHist hk μ r) hne_prev X₀,
        ite_eq_left hprev_eq]
      exact ENNReal.div_ne_zero.mpr ⟨(PMF.mem_support_iff _ _).mp hX₀_supp, PMF.apply_ne_top _ _⟩
    have hX₀_τ : roundTrans hk I_r (marginal st.1) X₀ = τ_r := by
      have hlast := congrFun hX₀_eq (Fin.last r)
      simpa [τ_r, runHist, hprev_eq, st, I_r] using hlast
    have hrect_ne : ∃ X ∈ {X : Input n k | ∀ ℓ, X ℓ ∈ A ℓ}, X ∈ st.1.toPMF.support :=
      ⟨X₀, (roundTrans_eq_iff_mem_roundSlice hk I_r (marginal st.1) τ_r X₀).mp hX₀_τ, hX₀_in_st⟩
    have hcond_eq_filter :
        (iterState hk μ (r + 1) h).1.toPMF =
          st.1.toPMF.filter {X | ∀ ℓ, X ℓ ∈ A ℓ} hrect_ne := by
      change pi (condProductDist st.1 A) = (pi st.1).filter {X | ∀ ℓ, X ℓ ∈ A ℓ} hrect_ne
      rw [filter_pi_rectangle st.1 A hrect_ne]
      congr 1
      funext ℓ
      have hℓ : ∃ x ∈ A ℓ, x ∈ (st.1 ℓ).support := by
        obtain ⟨X, hXA, hXS⟩ := hrect_ne
        exact ⟨X ℓ, hXA ℓ, (mem_support_pi_iff st.1 X).mp hXS ℓ⟩
      rw [condProductDist, dite_eq_left hℓ]
    rw [hcond_eq_filter]
    -- Verify equality of both conditioned PMFs on every input `X`.
    have hiff : ∀ X : Input n k,
        runHist hk μ (r + 1) X = h ↔
          runHist hk μ r X = h_prev ∧ ∀ ℓ : Fin k, X ℓ ∈ A ℓ := by
      intro X
      constructor
      · intro hX
        have hp : runHist hk μ r X = h_prev := by
          funext t
          have := congrFun hX t.castSucc
          simpa [h_prev, runHist] using this
        have hl : roundTrans hk I_r (marginal st.1) X = τ_r := by
          have := congrFun hX (Fin.last r)
          simpa [τ_r, runHist, hp, st, I_r] using this
        exact ⟨hp, (roundTrans_eq_iff_mem_roundSlice hk I_r (marginal st.1) τ_r X).mp hl⟩
      · rintro ⟨hp, hA⟩
        have hl : roundTrans hk I_r (marginal st.1) X = τ_r :=
          (roundTrans_eq_iff_mem_roundSlice hk I_r (marginal st.1) τ_r X).mpr hA
        funext t
        refine Fin.lastCases ?_ (fun j ↦ ?_) t
        · simpa [runHist, hp, st, I_r, τ_r] using hl
        · simpa [runHist, h_prev] using congrFun hp j
    have hne_prev : μ.toPMF.map (runHist hk μ r) h_prev ≠ 0 :=
      (PMF.mem_support_iff _ _).mp hprev_supp
    have hne_h : μ.toPMF.map (runHist hk μ (r + 1)) h ≠ 0 := by
      rw [← PMF.mem_support_iff, PMF.support_map]
      exact ⟨X₀, hX₀_supp, hX₀_eq⟩
    have hden_rel :
        (μ.toPMF.map (runHist hk μ r) h_prev).toReal *
            (st.1.toPMF.toOuterMeasure {X | ∀ ℓ, X ℓ ∈ A ℓ}).toReal =
          (μ.toPMF.map (runHist hk μ (r + 1)) h).toReal := by
      rw [toOuterMeasure_apply_toReal, Finset.mul_sum]
      have hmap_sum :
          (μ.toPMF.map (runHist hk μ (r + 1)) h).toReal =
            ∑ X : Input n k, if runHist hk μ (r + 1) X = h then (μ.toPMF X).toReal else 0 := by
        have h1 := sum_map_mul μ.toPMF (runHist hk μ (r + 1)) (fun h' ↦ if h' =
          h then (1 : ℝ) else 0)
        simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte] at h1
        exact h1
      rw [hmap_sum]
      refine Finset.sum_congr rfl fun X _ ↦ ?_
      rw [← hih, conditionalSnd_map_prodMk_apply μ.toPMF (runHist hk μ r) hne_prev X]
      by_cases hX : runHist hk μ (r + 1) X = h
      · have ⟨hp, hA⟩ := (hiff X).mp hX
        have hmemA : X ∈ {X : Input n k | ∀ ℓ, X ℓ ∈ A ℓ} := hA
        rw [ite_eq_left hmemA, ite_eq_left hX, ite_eq_left hp, ENNReal.toReal_div]
        have hpos : (μ.toPMF.map (runHist hk μ r) h_prev).toReal ≠ 0 :=
          ENNReal.toReal_ne_zero.mpr ⟨hne_prev, PMF.apply_ne_top _ _⟩
        exact mul_div_cancel₀ _ hpos
      · rw [ite_eq_right hX]
        by_cases hmemA : X ∈ {X : Input n k | ∀ ℓ, X ℓ ∈ A ℓ}
        · have hnotp : runHist hk μ r X ≠ h_prev := fun hp ↦ hX ((hiff X).mpr ⟨hp, hmemA⟩)
          rw [ite_eq_left hmemA, ite_eq_right hnotp, ENNReal.zero_div, ENNReal.toReal_zero,
            mul_zero]
        · rw [ite_eq_right hmemA, mul_zero]
    ext X
    rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
    rw [conditionalSnd_map_prodMk_apply μ.toPMF (runHist hk μ (r + 1)) hne_h X,
      filter_apply_toReal, ENNReal.toReal_div]
    rw [← hih, conditionalSnd_map_prodMk_apply μ.toPMF (runHist hk μ r) hne_prev X]
    have hpos_prev : (μ.toPMF.map (runHist hk μ r) h_prev).toReal ≠ 0 :=
      ENNReal.toReal_ne_zero.mpr ⟨hne_prev, PMF.apply_ne_top _ _⟩
    have hpos_h : (μ.toPMF.map (runHist hk μ (r + 1)) h).toReal ≠ 0 :=
      ENNReal.toReal_ne_zero.mpr ⟨hne_h, PMF.apply_ne_top _ _⟩
    by_cases hX : runHist hk μ (r + 1) X = h
    · have ⟨hp, hA⟩ := (hiff X).mp hX
      have hmemA : X ∈ {X : Input n k | ∀ ℓ, X ℓ ∈ A ℓ} := hA
      rw [ite_eq_left hX, ite_eq_left hmemA, ite_eq_left hp, ENNReal.toReal_div, div_div,
        hih, hden_rel]
    · rw [ite_eq_right hX, ENNReal.toReal_zero, zero_div]
      by_cases hmemA : X ∈ {X : Input n k | ∀ ℓ, X ℓ ∈ A ℓ}
      · have hnotp : runHist hk μ r X ≠ h_prev := fun hp ↦ hX ((hiff X).mpr ⟨hp, hmemA⟩)
        rw [ite_eq_left hmemA, ite_eq_right hnotp, ENNReal.zero_div, ENNReal.toReal_zero, zero_div]
      · rw [ite_eq_right hmemA]

/-- Decoding `S_i` for every already-solved coordinate `i ∈ (iterState hk μ r h).2` from the
transcript history `h : IterHist n k r`. -/
noncomputable def decodeHistIntersection {n k : ℕ} (hk : 0 < k) (μ : ProductDist n k) :
    (r : ℕ) → IterHist n k r → Fin n → Bool
  | 0, _ => fun _ ↦ false
  | r + 1, h =>
      let h_prev : IterHist n k r := fun t ↦ h t.castSucc
      let st := iterState hk μ r h_prev
      let I_r := chooseMaximalNearlyIndep st.1.toPMF (Finset.univ \ st.2)
      let prevOut := decodeHistIntersection hk μ r h_prev
      let curOut := decodeRoundIntersection hk I_r (marginal st.1) (h (Fin.last r))
      fun i ↦ prevOut i || curOut i

theorem decodeHistIntersection_runHist {n k : ℕ} (hk : 0 < k) (μ : ProductDist n k) (r : ℕ)
    (X : Input n k) :
    decodeHistIntersection hk μ r (runHist hk μ r X) =
      restrictIntersection (iterState hk μ r (runHist hk μ r X)).2 X := by
  induction r with
  | zero =>
    funext i
    simp [decodeHistIntersection, iterState, restrictIntersection]
  | succ r ih =>
    funext i
    simp only [decodeHistIntersection, runHist_castSucc, runHist_last, iterSubset,
      decodeRoundIntersection_roundTrans, ih, iterState, restrictIntersection]
    by_cases h1 : i ∈ (iterState hk μ r (runHist hk μ r X)).2 <;>
      by_cases h2 : i ∈ chooseMaximalNearlyIndep
        (iterState hk μ r (runHist hk μ r X)).1.toPMF
        (Finset.univ \ (iterState hk μ r (runHist hk μ r X)).2) <;>
      simp [h1, h2]

/-- **Lemma 15** (`paper.md:398`): For every coordinate `i ∈ [n]` and iteration `r`,
`H_μ(S_i | Π_{<r+1}) ≤ (1 / 2) * H_μ(S_i | Π_{<r})`. -/
theorem lemma15_entropy_halving {n k : ℕ} (hk : 0 < k) (μ : ProductDist n k) (r : ℕ) (i : Fin n) :
    conditionalEntropy (μ.toPMF.map fun X ↦ (runHist hk μ (r + 1) X, intersectionBit X i)) ≤
      (1 / 2 : ℝ) *
        conditionalEntropy (μ.toPMF.map fun X ↦ (runHist hk μ r X, intersectionBit X i)) := by
  classical
  -- Express both sides as sums over `h : IterHist n k r`.
  let proj : IterHist n k (r + 1) → IterHist n k r := fun h t ↦ h t.castSucc
  have hprev_eq : ∀ X : Input n k, runHist hk μ r X = proj (runHist hk μ (r + 1) X) :=
    fun X ↦ (runHist_castSucc hk μ r X).symm
  -- Rewrite LHS by conditioning first on `h = runHist hk μ r X`.
  have hLHS :
      conditionalEntropy (μ.toPMF.map fun X ↦ (runHist hk μ (r + 1) X, intersectionBit X i)) =
        ∑ h : IterHist n k r, ((μ.toPMF.map (runHist hk μ r)) h).toReal *
          conditionalEntropy ((conditionalSnd (μ.toPMF.map fun X ↦ (runHist hk μ r X, X)) h).map
            fun X ↦ (runHist hk μ (r + 1) X, intersectionBit X i)) := by
    have hsplit := entropy_map_prodMk_eq_add_sum μ.toPMF (runHist hk μ r)
      (fun X ↦ (runHist hk μ (r + 1) X, intersectionBit X i))
    have hsplit2 := entropy_map_prodMk_eq_add_sum μ.toPMF (runHist hk μ r) (runHist hk μ (r + 1))
    have he1 :
        entropy (μ.toPMF.map fun X ↦ (runHist hk μ r X, runHist hk μ (r +
          1) X, intersectionBit X i)) =
          entropy (μ.toPMF.map fun X ↦ (runHist hk μ (r + 1) X, intersectionBit X i)) :=
      entropy_map_eq_of_comp μ.toPMF (e := fun p ↦ (proj p.1, p.1, p.2))
        (fun a b hab ↦ by
          simp only [Prod.mk.injEq] at hab
          exact Prod.ext hab.2.1 hab.2.2)
        (fun X _ ↦ by simp [hprev_eq])
    have he2 :
        entropy (μ.toPMF.map fun X ↦ (runHist hk μ r X, runHist hk μ (r + 1) X)) =
          entropy (μ.toPMF.map (runHist hk μ (r + 1))) :=
      entropy_map_eq_of_comp μ.toPMF (e := fun p ↦ (proj p, p))
        (fun _ _ hab ↦ congrArg Prod.snd hab)
        (fun X _ ↦ by simp [hprev_eq])
    simp only [conditionalEntropy, PMF.map_comp, Function.comp_def, mul_sub,
      Finset.sum_sub_distrib] at *
    linarith
  have hRHS :
      conditionalEntropy (μ.toPMF.map fun X ↦ (runHist hk μ r X, intersectionBit X i)) =
        ∑ h : IterHist n k r, ((μ.toPMF.map (runHist hk μ r)) h).toReal *
          entropy ((conditionalSnd (μ.toPMF.map fun X ↦ (runHist hk μ r X, X)) h).map
            fun X ↦ intersectionBit X i) := by
    have hsplit := entropy_map_prodMk_eq_add_sum μ.toPMF (runHist hk μ r)
      (fun X ↦ intersectionBit X i)
    simp only [conditionalEntropy, PMF.map_comp, Function.comp_def] at *
    linarith
  rw [hLHS, hRHS, Finset.mul_sum]
  refine Finset.sum_le_sum fun h _ ↦ ?_
  by_cases hh : h ∈ (μ.toPMF.map (runHist hk μ r)).support
  · rw [← mul_assoc, mul_comm (1 / 2 : ℝ), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    have hcond_eq := conditionalSnd_runHist_eq hk μ r h hh
    set ν := (iterState hk μ r h).1.toPMF
    set J := (iterState hk μ r h).2
    set I_r := chooseMaximalNearlyIndep ν (Finset.univ \ J)
    -- Every `X` in the support of `conditionalSnd ... h` satisfies `runHist hk μ r X = h`.
    have hsupp_eq : ∀ X ∈ ν.support, runHist hk μ r X = h := by
      intro X hX
      rw [← hcond_eq] at hX
      exact eq_of_mem_support_conditionalSnd_map μ.toPMF (runHist hk μ r)
        ((PMF.mem_support_iff _ _).mp hh) hX
    rw [hcond_eq]
    by_cases hiJ : i ∈ J
    · -- Already solved before iteration `r`: `S_i` is determined by `h` (hence by `Π_{<r+1}`).
      have hdet : ∀ X ∈ ν.support,
          intersectionBit X i = decodeHistIntersection hk μ r h i := by
        intro X hX
        have hXr := hsupp_eq X hX
        have hdec := congrFun (decodeHistIntersection_runHist hk μ r X) i
        rw [hXr] at hdec
        simpa [restrictIntersection, J, hiJ] using hdec.symm
      have hzero :
          conditionalEntropy (ν.map fun X ↦ (runHist hk μ (r + 1) X, intersectionBit X i)) = 0 := by
        have hle := conditionalEntropy_le_entropy_map_snd
          (ν.map fun X ↦ (runHist hk μ (r + 1) X, intersectionBit X i))
        have hmap_const :
            (ν.map fun X ↦ (runHist hk μ (r + 1) X, intersectionBit X i)).map Prod.snd =
              PMF.pure (decodeHistIntersection hk μ r h i) := by
          rw [PMF.map_comp]
          have hcongr := map_congr_on_support ν (fun X ↦ intersectionBit X i)
            (fun _ ↦ decodeHistIntersection hk μ r h i) hdet
          change ν.map (fun X ↦ intersectionBit X i) = _
          rw [hcongr]
          ext b
          rw [PMF.map_apply, PMF.pure_apply]
          by_cases hb : b = decodeHistIntersection hk μ r h i
          · subst hb
            simp only [ite_true]
            exact ν.tsum_coe
          · simp [hb]
        rw [hmap_const, entropy_pure] at hle
        exact le_antisymm hle (conditionalEntropy_nonneg _)
      rw [hzero]
      exact mul_nonneg (by norm_num) (entropy_nonneg _)
    · by_cases hiI : i ∈ I_r
      · -- Solved during iteration `r`: `S_i` is determined by `Π_{<r+1}`.
        have hdet : ∀ X ∈ ν.support,
            intersectionBit X i =
              decodeHistIntersection hk μ (r + 1) (runHist hk μ (r + 1) X) i := by
          intro X hX
          have hXr := hsupp_eq X hX
          have hdec := congrFun (decodeHistIntersection_runHist hk μ (r + 1) X) i
          have hmem_union : i ∈ (iterState hk μ (r + 1) (runHist hk μ (r + 1) X)).2 := by
            simp only [iterState, runHist_castSucc, hXr]
            exact Finset.mem_union_right J hiI
          simpa [restrictIntersection, hmem_union] using hdec.symm
        have hzero :
            conditionalEntropy (ν.map fun X ↦ (runHist hk μ (r + 1) X, intersectionBit X i)) =
              0 := by
          have heq :
              entropy (ν.map fun X ↦ (runHist hk μ (r + 1) X, intersectionBit X i)) =
                entropy (ν.map (runHist hk μ (r + 1))) :=
            entropy_map_eq_of_comp ν
              (e := fun h' ↦ (h', decodeHistIntersection hk μ (r + 1) h' i))
              (fun _ _ hab ↦ congrArg Prod.fst hab)
              (fun X hX ↦ by simp [hdet X hX])
          simp only [conditionalEntropy, PMF.map_comp, Function.comp_def, heq, sub_self]
        rw [hzero]
        exact mul_nonneg (by norm_num) (entropy_nonneg _)
      · -- Not solved in iteration `r`: `S_{I_r}` is determined by `Π_{<r+1}`, and maximality of
        -- `I_r` yields `H_ν(S_i | S_{I_r}) ≤ (1 / 2) * H_ν(S_i)`.
        have hdet_I : ∀ X ∈ ν.support,
            restrictIntersection I_r X =
              decodeRoundIntersection hk I_r (marginal (iterState hk μ r h).1)
                (runHist hk μ (r + 1) X (Fin.last r)) := by
          intro X hX
          have hXr := hsupp_eq X hX
          rw [runHist_last, hXr]
          exact (decodeRoundIntersection_roundTrans hk I_r _ X).symm
        have hobs_le :
            conditionalEntropy (ν.map fun X ↦ (runHist hk μ (r + 1) X, intersectionBit X i)) ≤
              conditionalEntropy (ν.map fun X ↦ (restrictIntersection I_r X,
                intersectionBit X i)) := by
          have h1 := conditionalEntropy_map_fst_ge
            (ν.map fun X ↦ (runHist hk μ (r + 1) X, intersectionBit X i))
            (fun h' ↦ decodeRoundIntersection hk I_r (marginal (iterState hk μ r h).1)
              (h' (Fin.last r)))
          have hcongr :
              (ν.map fun X ↦ (runHist hk μ (r + 1) X, intersectionBit X i)).map
                (fun p ↦ (decodeRoundIntersection hk I_r (marginal (iterState hk μ r h).1)
                  (p.1 (Fin.last r)), p.2)) =
                ν.map fun X ↦ (restrictIntersection I_r X, intersectionBit X i) := by
            rw [PMF.map_comp]
            exact map_congr_on_support ν _ _ fun X hX ↦ by
              simp only [Function.comp_def, hdet_I X hX]
          rwa [hcongr] at h1
        have hrem : i ∈ Finset.univ \ J := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiJ⟩
        exact hobs_le.trans (conditionalEntropy_le_half_of_maximal ν (Finset.univ \ J) hrem hiI)
  · have hz : (μ.toPMF.map (runHist hk μ r)) h = 0 := (PMF.apply_eq_zero_iff _ _).mpr hh
    simp [hz]

/-- **Corollary 16** (`paper.md:436`): After `R = Nat.clog 2 n` iterations (`n ≥ 1`), for every
coordinate `i ∈ [n]`, `H_μ(S_i | Π_{<R}) ≤ 1 / n`. -/
theorem corollary16_entropy_final {n k : ℕ} (hn : 0 < n) (hk : 0 < k) (μ : ProductDist n k)
    (i : Fin n) :
    conditionalEntropy
        (μ.toPMF.map fun X ↦ (runHist hk μ (Nat.clog 2 n) X, intersectionBit X i)) ≤
      1 / (n : ℝ) := by
  have hind : ∀ r : ℕ,
      conditionalEntropy (μ.toPMF.map fun X ↦ (runHist hk μ r X, intersectionBit X i)) ≤
        (1 / 2 : ℝ) ^ r := by
    intro r
    induction r with
    | zero =>
      simpa using conditionalEntropy_bool_le_one
        (μ.toPMF.map fun X ↦ (runHist hk μ 0 X, intersectionBit X i))
    | succ r ih =>
      calc
        conditionalEntropy (μ.toPMF.map fun X ↦ (runHist hk μ (r + 1) X, intersectionBit X i))
            ≤ (1 / 2 : ℝ) *
                conditionalEntropy (μ.toPMF.map fun X ↦ (runHist hk μ r X, intersectionBit X i)) :=
              lemma15_entropy_halving hk μ r i
        _ ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ r := mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = (1 / 2 : ℝ) ^ (r + 1) := by ring
  have hpow : (n : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 n := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) n
  have h1 : (1 / 2 : ℝ) ^ Nat.clog 2 n ≤ 1 / (n : ℝ) := by
    rw [one_div_pow]
    exact one_div_le_one_div_of_le (Nat.cast_pos.mpr hn) hpow
  exact (hind (Nat.clog 2 n)).trans h1


/-- Bit cost of one broadcast iteration `r` on input `X`. -/
noncomputable def iterBroadcastCost {n k : ℕ} (hk : 0 < k) (μ : ProductDist n k) (r : ℕ)
    (X : Input n k) : ℕ := by
  classical
  let h_r := runHist hk μ r X
  let st := iterState hk μ r h_r
  let I_r := chooseMaximalNearlyIndep st.1.toPMF (Finset.univ \ st.2)
  let m₁ := fun ℓ ↦ round1Msg hk I_r (marginal st.1) ℓ (X ℓ)
  let T := round1SetT m₁
  exact (k + 1) * (∑ ℓ : Fin k, (encodeFinsetPair n (m₁ ℓ)).length) + (k + k * k) * T.card

/-- Bit cost of the final `Π_base` call after `R` iterations on input `X`. -/
noncomputable def finalStepCost {n k : ℕ} (hk : 0 < k) (μ : ProductDist n k) (R : ℕ)
    (X : Input n k) : ℕ :=
  let h_R := runHist hk μ R X
  let st := iterState hk μ R h_R
  (baseProtocolOn hk (Finset.univ \ st.2) (marginal st.1)).totalCost X

theorem iterBroadcastCost_eq {n k : ℕ} (hk : 0 < k) (μ : ProductDist n k) (r : ℕ)
    (X : Input n k) :
    let h_r := runHist hk μ r X
    let st := iterState hk μ r h_r
    let I_r := chooseMaximalNearlyIndep st.1.toPMF (Finset.univ \ st.2)
    let m₁ := fun ℓ ↦ round1Msg hk I_r (marginal st.1) ℓ (X ℓ)
    let T := round1SetT m₁
    iterBroadcastCost hk μ r X =
      (k + 1) * (∑ ℓ : Fin k, (encodeFinsetPair n (m₁ ℓ)).length) + (k + k * k) * T.card := by
  classical
  rfl

theorem finalStepCost_eq {n k : ℕ} (hk : 0 < k) (μ : ProductDist n k) (R : ℕ) (X : Input n k) :
    let h_R := runHist hk μ R X
    let st := iterState hk μ R h_R
    finalStepCost hk μ R X =
      (baseProtocolOn hk (Finset.univ \ st.2) (marginal st.1)).totalCost X := by rfl

/-- Expected cost of a single broadcast iteration `r` conditioned on `runHist hk μ r X = h`. -/
theorem iterBroadcastCost_cond_le {n k : ℕ} (hn : 2 ≤ n) (hk : 0 < k)
    (μ : ProductDist n k) (r : ℕ) (h : IterHist n k r)
    (hh : h ∈ (μ.toPMF.map (runHist hk μ r)).support) :
    let ν := (iterState hk μ r h).1
    let I_r := chooseMaximalNearlyIndep ν.toPMF (Finset.univ \ (iterState hk μ r h).2)
    ∑ X : Input n k, (ν.toPMF X).toReal * (iterBroadcastCost hk μ r X : ℝ) ≤
      16 * (k : ℝ) ^ 2 * Real.logb 2 n *
        (I_r.card : ℝ) ^ (1 - 1 / (k : ℝ)) *
        (entropy (ν.toPMF.map (restrictIntersection I_r))) ^ (1 / (k : ℝ)) +
      4 * (k : ℝ) ^ 2 := by
  classical
  dsimp only
  set ν := (iterState hk μ r h).1
  set J := (iterState hk μ r h).2
  set I_r := chooseMaximalNearlyIndep ν.toPMF (Finset.univ \ J)
  have hcond_eq := conditionalSnd_runHist_eq hk μ r h hh
  have hsupp_eq : ∀ X ∈ ν.toPMF.support, runHist hk μ r X = h := by
    intro X hX
    rw [← hcond_eq] at hX
    exact eq_of_mem_support_conditionalSnd_map μ.toPMF (runHist hk μ r)
      ((PMF.mem_support_iff _ _).mp hh) hX
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hlog1 : 1 ≤ Real.logb 2 n := by
    rw [Real.le_logb_iff_rpow_le one_lt_two (by positivity)]
    simpa using (show (2 : ℝ) ≤ n by exact_mod_cast hn)
  have hclog := clog_two_add_one_le hn
  -- Pointwise bound on `iterBroadcastCost hk μ r X` for `X ∈ ν.toPMF.support`.
  have hpt : ∀ X ∈ ν.toPMF.support,
      (iterBroadcastCost hk μ r X : ℝ) ≤
        ((k + 1 : ℕ) : ℝ) * ((Nat.clog 2 n + 1 : ℕ) : ℝ) *
          (∑ ℓ : Fin k, (((estSet0 hk I_r (marginal ν)).filter fun i ↦ X ℓ i = false).card : ℝ)) +
        (((k + 1) * (Nat.clog 2 n + 1) + (k + k * k) : ℕ) : ℝ) *
          (∑ ℓ : Fin k, (((ownerSet hk I_r (marginal ν) ℓ).filter fun i ↦ X ℓ i = true).card : ℝ)) +
        (2 * (k + 1) * k : ℝ) := by
    intro X hX
    have hXr := hsupp_eq X hX
    have hnat :
        iterBroadcastCost hk μ r X ≤
          (k + 1) * (Nat.clog 2 n + 1) *
            (∑ ℓ : Fin k, ((estSet0 hk I_r (marginal ν)).filter fun i ↦ X ℓ i = false).card) +
          ((k + 1) * (Nat.clog 2 n + 1) + (k + k * k)) *
            (∑ ℓ : Fin k, ((ownerSet hk I_r (marginal ν) ℓ).filter fun i ↦ X ℓ i = true).card) +
          2 * (k + 1) * k := by
      simp only [iterBroadcastCost, hXr, ν, J, I_r, round1Msg_eq, length_encodeFinsetPair]
      set S0 := ∑ ℓ : Fin k, ((estSet0 hk I_r (marginal ν)).filter fun i ↦ X ℓ i = false).card
      set S1 := ∑ ℓ : Fin k, ((ownerSet hk I_r (marginal ν) ℓ).filter fun i ↦ X ℓ i = true).card
      have hsum1 :
          ∑ ℓ : Fin k,
              ((((estSet0 hk I_r (marginal ν)).filter fun i ↦ X ℓ i = false).card +
                ((ownerSet hk I_r (marginal ν) ℓ).filter fun i ↦ X ℓ i = true).card) *
                (Nat.clog 2 n + 1) + 2) =
            (S0 + S1) * (Nat.clog 2 n + 1) + 2 * k := by
        simp only [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, smul_eq_mul, S0, S1]
        ring
      have hT_le : (round1SetT fun ℓ ↦
          ((estSet0 hk I_r (marginal ν)).filter fun i ↦ X ℓ i = false,
           (ownerSet hk I_r (marginal ν) ℓ).filter fun i ↦ X ℓ i = true)).card ≤ S1 :=
        Finset.card_biUnion_le
      rw [hsum1]
      nlinarith
    exact_mod_cast hnat
  -- Compute exact expectations under `ν.toPMF`.
  have hexp0 :
      ∑ X : Input n k, (ν.toPMF X).toReal *
          ∑ ℓ : Fin k, (((estSet0 hk I_r (marginal ν)).filter fun i ↦ X ℓ i = false).card : ℝ) =
        ∑ i ∈ estSet0 hk I_r (marginal ν), zeroStrategyCost ν i := by
    have h1 := sum_pi_mul_sum ν
      (fun _ (x : Fin n →
        Bool) ↦ (((estSet0 hk I_r (marginal ν)).filter fun i ↦ x i = false).card : ℝ))
    rw [ProductDist.toPMF_eq_pi, h1]
    have hterm : ∀ ℓ : Fin k,
        ∑ x : Fin n → Bool, (ν ℓ x).toReal *
            (((estSet0 hk I_r (marginal ν)).filter fun i ↦ x i = false).card : ℝ) =
          ∑ i ∈ estSet0 hk I_r (marginal ν), (1 - marginal ν ℓ i) := by
      intro ℓ
      simp_rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [one_sub_marginal_eq_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      cases x i <;> simp
    simp_rw [hterm]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ (zeroStrategyCost_eq ν i).symm
  have hexp1 :
      ∑ X : Input n k, (ν.toPMF X).toReal *
          ∑ ℓ : Fin k, (((ownerSet hk I_r (marginal ν) ℓ).filter fun i ↦ X ℓ i = true).card : ℝ) =
        ∑ i ∈ estSet1 hk I_r (marginal ν), marginal ν (owner hk (marginal ν) i) i := by
    have h1 := sum_pi_mul_sum ν
      (fun ℓ (x : Fin n →
        Bool) ↦ (((ownerSet hk I_r (marginal ν) ℓ).filter fun i ↦ x i = true).card : ℝ))
    rw [ProductDist.toPMF_eq_pi, h1]
    have hterm : ∀ ℓ : Fin k,
        ∑ x : Fin n → Bool, (ν ℓ x).toReal *
            (((ownerSet hk I_r (marginal ν) ℓ).filter fun i ↦ x i = true).card : ℝ) =
          ∑ i ∈ ownerSet hk I_r (marginal ν) ℓ, marginal ν ℓ i := by
      intro ℓ
      simp_rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [marginal_eq_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      cases x i <;> simp
    simp_rw [hterm]
    have hpart :
        ∑ ℓ : Fin k, ∑ i ∈ ownerSet hk I_r (marginal ν) ℓ, marginal ν ℓ i =
          ∑ ℓ : Fin k, ∑ i ∈ estSet1 hk I_r (marginal ν),
            if owner hk (marginal ν) i = ℓ then marginal ν ℓ i else 0 := by
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
      ext i
      simp [mem_ownerSet_iff]
    rw [hpart, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp
  have hsum_raw :
      ∑ X : Input n k, (ν.toPMF X).toReal * (iterBroadcastCost hk μ r X : ℝ) ≤
        ((k + 1 : ℕ) : ℝ) * ((Nat.clog 2 n + 1 : ℕ) : ℝ) *
          (∑ i ∈ estSet0 hk I_r (marginal ν), zeroStrategyCost ν i) +
        (((k + 1) * (Nat.clog 2 n + 1) + (k + k * k) : ℕ) : ℝ) *
          (∑ i ∈ estSet1 hk I_r (marginal ν), marginal ν (owner hk (marginal ν) i) i) +
        (2 * (k + 1) * k : ℝ) := by
    have hle :
        ∑ X : Input n k, (ν.toPMF X).toReal * (iterBroadcastCost hk μ r X : ℝ) ≤
          ∑ X : Input n k, (ν.toPMF X).toReal *
            (((k + 1 : ℕ) : ℝ) * ((Nat.clog 2 n + 1 : ℕ) : ℝ) *
              (∑ ℓ : Fin k, (((estSet0 hk I_r (marginal ν)).filter fun i ↦ X ℓ i =
                false).card : ℝ)) +
            (((k + 1) * (Nat.clog 2 n + 1) + (k + k * k) : ℕ) : ℝ) *
              (∑ ℓ : Fin k, (((ownerSet hk I_r (marginal ν) ℓ).filter fun i ↦ X ℓ i =
                true).card : ℝ)) +
            (2 * (k + 1) * k : ℝ)) := by
      refine Finset.sum_le_sum fun X _ ↦ ?_
      by_cases hX : X ∈ ν.toPMF.support
      · exact mul_le_mul_of_nonneg_left (hpt X hX) ENNReal.toReal_nonneg
      · have hz : ν.toPMF X = 0 := (PMF.apply_eq_zero_iff _ _).mpr hX
        simp [hz]
    refine hle.trans_eq ?_
    have hrearr1 :
        ∑ X : Input n k, (ν.toPMF X).toReal *
            (((k + 1 : ℕ) : ℝ) * ((Nat.clog 2 n + 1 : ℕ) : ℝ) *
              ∑ ℓ : Fin k, (((estSet0 hk I_r (marginal ν)).filter fun i ↦ X ℓ i =
                false).card : ℝ)) =
          ((k + 1 : ℕ) : ℝ) * ((Nat.clog 2 n + 1 : ℕ) : ℝ) *
            (∑ i ∈ estSet0 hk I_r (marginal ν), zeroStrategyCost ν i) := by
      rw [← hexp0, Finset.mul_sum]
      exact Finset.sum_congr rfl fun X _ ↦ by ring
    have hrearr2 :
        ∑ X : Input n k, (ν.toPMF X).toReal *
            ((((k + 1) * (Nat.clog 2 n + 1) + (k + k * k) : ℕ) : ℝ) *
              ∑ ℓ : Fin k, (((ownerSet hk I_r (marginal ν) ℓ).filter fun i ↦ X ℓ i =
                true).card : ℝ)) =
          (((k + 1) * (Nat.clog 2 n + 1) + (k + k * k) : ℕ) : ℝ) *
            (∑ i ∈ estSet1 hk I_r (marginal ν), marginal ν (owner hk (marginal ν) i) i) := by
      rw [← hexp1, Finset.mul_sum]
      exact Finset.sum_congr rfl fun X _ ↦ by ring
    calc
      ∑ X : Input n k, (ν.toPMF X).toReal *
          (((k + 1 : ℕ) : ℝ) * ((Nat.clog 2 n + 1 : ℕ) : ℝ) *
            (∑ ℓ : Fin k, (((estSet0 hk I_r (marginal ν)).filter fun i ↦ X ℓ i = false).card : ℝ)) +
          (((k + 1) * (Nat.clog 2 n + 1) + (k + k * k) : ℕ) : ℝ) *
            (∑ ℓ : Fin k, (((ownerSet hk I_r (marginal ν) ℓ).filter fun i ↦ X ℓ i =
              true).card : ℝ)) +
          (2 * (k + 1) * k : ℝ))
        = ∑ X : Input n k,
            ((ν.toPMF X).toReal *
              (((k + 1 : ℕ) : ℝ) * ((Nat.clog 2 n + 1 : ℕ) : ℝ) *
                ∑ ℓ : Fin k, (((estSet0 hk I_r (marginal ν)).filter fun i ↦ X ℓ i =
                  false).card : ℝ)) +
            (ν.toPMF X).toReal *
              ((((k + 1) * (Nat.clog 2 n + 1) + (k + k * k) : ℕ) : ℝ) *
                ∑ ℓ : Fin k, (((ownerSet hk I_r (marginal ν) ℓ).filter fun i ↦ X ℓ i =
                  true).card : ℝ)) +
            (ν.toPMF X).toReal * (2 * (k + 1) * k : ℝ)) :=
          Finset.sum_congr rfl fun X _ ↦ by ring
      _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hrearr1, hrearr2, ← Finset.sum_mul,
            sum_toReal, one_mul]
  -- Relate the raw sum to `∑_{i ∈ I_r} min (E[S_i]^(1/k)) ((1 - E[S_i])^(1/k))` via Lemma 13,
  -- then to `H_ν(S_{I_r})^(1/k)` via Fact 4, Hölder, and near-independence.
  have hraw_le := baseProtocolOn_raw_cost_le hk I_r ν le_rfl zero_lt_one le_rfl
    (isMarginalApprox_self ν)
  simp only [add_zero, sub_zero, div_one, one_mul, zero_mul, mul_zero] at hraw_le
  have hcoeff1 : ((k + 1 : ℕ) : ℝ) * ((Nat.clog 2 n + 1 : ℕ) : ℝ) ≤
    8 * (k : ℝ) * Real.logb 2 n := by
    rw [Nat.cast_add, Nat.cast_one]
    nlinarith [hclog, hk1, hlog1]
  have hcoeff2 :
      (((k + 1) * (Nat.clog 2 n + 1) + (k + k * k) : ℕ) : ℝ) ≤
        8 * (k : ℝ) * Real.logb 2 n * (k : ℝ) := by
    have hcast :
        (((k + 1) * (Nat.clog 2 n + 1) + (k + k * k) : ℕ) : ℝ) =
          ((k : ℝ) + 1) * ((Nat.clog 2 n + 1 : ℕ) : ℝ) + (k : ℝ) + (k : ℝ) * (k : ℝ) := by
      push_cast; ring
    rw [hcast]
    have h6 : ((k : ℝ) + 1) * ((Nat.clog 2 n + 1 : ℕ) : ℝ) ≤
        6 * (k : ℝ) * Real.logb 2 n * (k : ℝ) := by
      have h1 : ((k : ℝ) + 1) * ((Nat.clog 2 n + 1 : ℕ) : ℝ) ≤
          6 * (k : ℝ) * Real.logb 2 n := by nlinarith [hclog, hk1, hlog1]
      have h2 : 6 * (k : ℝ) * Real.logb 2 n ≤ 6 * (k : ℝ) * Real.logb 2 n * (k : ℝ) := by
        simpa using mul_le_mul_of_nonneg_left hk1 (by positivity : 0 ≤ 6 * (k : ℝ) * Real.logb 2 n)
      linarith
    have hkk : (k : ℝ) * (k : ℝ) ≤ (k : ℝ) * Real.logb 2 n * (k : ℝ) := by
      have := mul_le_mul_of_nonneg_left hlog1 (mul_nonneg hk_pos.le hk_pos.le)
      linarith
    nlinarith [hk1, hlog1, h6, hkk]
  have h2kk : (2 * (k + 1) * k : ℝ) ≤ 4 * (k : ℝ) ^ 2 := by nlinarith
  have hnn0 : 0 ≤ ∑ i ∈ estSet0 hk I_r (marginal ν), zeroStrategyCost ν i :=
    Finset.sum_nonneg fun i _ ↦ zeroStrategyCost_nonneg ν i
  have hnn1 : 0 ≤ ∑ i ∈ estSet1 hk I_r (marginal ν), marginal ν (owner hk (marginal ν) i) i :=
    Finset.sum_nonneg fun i _ ↦ marginal_nonneg ν _ i
  have hfact4_sum :
      ∑ i ∈ I_r, min ((expectedIntersectionBit ν.toPMF i) ^ (1 / (k : ℝ)))
          ((1 - expectedIntersectionBit ν.toPMF i) ^ (1 / (k : ℝ))) ≤
        2 * (I_r.card : ℝ) ^ (1 - 1 / (k : ℝ)) *
          (entropy (ν.toPMF.map (restrictIntersection I_r))) ^ (1 / (k : ℝ)) := by
    have hstep1 :
        ∑ i ∈ I_r, min ((expectedIntersectionBit ν.toPMF i) ^ (1 / (k : ℝ)))
            ((1 - expectedIntersectionBit ν.toPMF i) ^ (1 / (k : ℝ))) ≤
          ∑ i ∈ I_r, (entropy (ν.toPMF.map fun X ↦ intersectionBit X i)) ^ (1 / (k : ℝ)) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hmin_eq :
          min ((expectedIntersectionBit ν.toPMF i) ^ (1 / (k : ℝ)))
              ((1 - expectedIntersectionBit ν.toPMF i) ^ (1 / (k : ℝ))) =
            (min (expectedIntersectionBit ν.toPMF i)
              (1 - expectedIntersectionBit ν.toPMF i)) ^ (1 / (k : ℝ)) := by
        by_cases hcmp : expectedIntersectionBit ν.toPMF i ≤ 1 - expectedIntersectionBit ν.toPMF i
        · rw [min_eq_left hcmp, min_eq_left
            (Real.rpow_le_rpow (expectedIntersectionBit_nonneg _ _) hcmp (by positivity))]
        · push Not at hcmp
          rw [min_eq_right hcmp.le, min_eq_right
            (Real.rpow_le_rpow (sub_nonneg.mpr (expectedIntersectionBit_le_one _ _))
              hcmp.le (by positivity))]
      rw [hmin_eq]
      exact Real.rpow_le_rpow
        (le_min (expectedIntersectionBit_nonneg _ _)
          (sub_nonneg.mpr (expectedIntersectionBit_le_one _ _)))
        (by rw [expectedIntersectionBit_eq]; exact min_le_entropy_bool _)
        (by positivity)
    have hstep2 := sum_rpow_inv_le I_r hk
      (f := fun i ↦ entropy (ν.toPMF.map fun X ↦ intersectionBit X i))
      (fun i _ ↦ entropy_nonneg _)
    have hni := chooseMaximalNearlyIndep_nearlyIndep ν.toPMF (Finset.univ \ J)
    have hstep3 :
        (∑ i ∈ I_r, entropy (ν.toPMF.map fun X ↦ intersectionBit X i)) ^ (1 / (k : ℝ)) ≤
          2 * (entropy (ν.toPMF.map (restrictIntersection I_r))) ^ (1 / (k : ℝ)) := by
      have h1 := Real.rpow_le_rpow (Finset.sum_nonneg fun i _ ↦ entropy_nonneg _) hni
        (by positivity : (0 : ℝ) ≤ 1 / k)
      rw [Real.mul_rpow zero_le_two (entropy_nonneg _)] at h1
      have h2pow : (2 : ℝ) ^ (1 / (k : ℝ)) ≤ 2 := by
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le one_le_two
          (show 1 / (k : ℝ) ≤ 1 by rw [div_le_one hk_pos]; exact_mod_cast hk)
      exact h1.trans (mul_le_mul_of_nonneg_right h2pow (Real.rpow_nonneg (entropy_nonneg _) _))
    calc
      _ ≤ ∑ i ∈ I_r, (entropy (ν.toPMF.map fun X ↦ intersectionBit X i)) ^ (1 / (k : ℝ)) := hstep1
      _ ≤ (I_r.card : ℝ) ^ (1 - 1 / (k : ℝ)) *
            (∑ i ∈ I_r, entropy (ν.toPMF.map fun X ↦ intersectionBit X i)) ^ (1 / (k : ℝ)) := hstep2
      _ ≤ (I_r.card : ℝ) ^ (1 - 1 / (k : ℝ)) *
            (2 * (entropy (ν.toPMF.map (restrictIntersection I_r))) ^ (1 / (k : ℝ))) :=
            mul_le_mul_of_nonneg_left hstep3 (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      _ = 2 * (I_r.card : ℝ) ^ (1 - 1 / (k : ℝ)) *
            (entropy (ν.toPMF.map (restrictIntersection I_r))) ^ (1 / (k : ℝ)) := by ring
  calc
    ∑ X : Input n k, (ν.toPMF X).toReal * (iterBroadcastCost hk μ r X : ℝ)
        ≤ ((k + 1 : ℕ) : ℝ) * ((Nat.clog 2 n + 1 : ℕ) : ℝ) *
            (∑ i ∈ estSet0 hk I_r (marginal ν), zeroStrategyCost ν i) +
          (((k + 1) * (Nat.clog 2 n + 1) + (k + k * k) : ℕ) : ℝ) *
            (∑ i ∈ estSet1 hk I_r (marginal ν), marginal ν (owner hk (marginal ν) i) i) +
          (2 * (k + 1) * k : ℝ) := hsum_raw
    _ ≤ (8 * (k : ℝ) * Real.logb 2 n) *
            (∑ i ∈ estSet0 hk I_r (marginal ν), zeroStrategyCost ν i) +
          (8 * (k : ℝ) * Real.logb 2 n * (k : ℝ)) *
            (∑ i ∈ estSet1 hk I_r (marginal ν), marginal ν (owner hk (marginal ν) i) i) +
          4 * (k : ℝ) ^ 2 := by
          gcongr
    _ = 8 * (k : ℝ) * Real.logb 2 n *
          ((∑ i ∈ estSet0 hk I_r (marginal ν), zeroStrategyCost ν i) +
            (k : ℝ) * ∑ i ∈ estSet1 hk I_r (marginal ν), marginal ν (owner hk (marginal ν) i) i) +
          4 * (k : ℝ) ^ 2 := by ring
    _ ≤ 8 * (k : ℝ) * Real.logb 2 n *
          ((k : ℝ) * ∑ i ∈ I_r, min ((expectedIntersectionBit ν.toPMF i) ^ (1 / (k : ℝ)))
            ((1 - expectedIntersectionBit ν.toPMF i) ^ (1 / (k : ℝ)))) +
          4 * (k : ℝ) ^ 2 := by
          have hcoeff : 0 ≤ 8 * (k : ℝ) * Real.logb 2 n := by positivity
          linarith [mul_le_mul_of_nonneg_left hraw_le hcoeff]
    _ ≤ 8 * (k : ℝ) * Real.logb 2 n *
          ((k : ℝ) * (2 * (I_r.card : ℝ) ^ (1 - 1 / (k : ℝ)) *
            (entropy (ν.toPMF.map (restrictIntersection I_r))) ^ (1 / (k : ℝ)))) +
          4 * (k : ℝ) ^ 2 := by
          have hcoeff : 0 ≤ 8 * (k : ℝ) * Real.logb 2 n * (k : ℝ) := by positivity
          have hmul := mul_le_mul_of_nonneg_left hfact4_sum hcoeff
          linarith
    _ = 16 * (k : ℝ) ^ 2 * Real.logb 2 n *
          (I_r.card : ℝ) ^ (1 - 1 / (k : ℝ)) *
          (entropy (ν.toPMF.map (restrictIntersection I_r))) ^ (1 / (k : ℝ)) +
        4 * (k : ℝ) ^ 2 := by ring

/-- Telescoping entropy bound: the sum over iterations `r < R` of `E[H_{μ_r}(S_{I_r})]` is at
most the total intersection entropy `H_μ(S)`. -/
theorem sum_iter_entropy_le {n k : ℕ} (hk : 0 < k) (μ : ProductDist n k) (R : ℕ) :
    ∑ r : Fin R, ∑ h : IterHist n k r.val,
        ((μ.toPMF.map (runHist hk μ r.val)) h).toReal *
          entropy ((iterState hk μ r.val h).1.toPMF.map
            (restrictIntersection (iterSubset hk μ r.val h))) ≤
      intersectionEntropy μ.toPMF := by
  classical
  have hstep : ∀ r : ℕ,
      ∑ h : IterHist n k r,
          ((μ.toPMF.map (runHist hk μ r)) h).toReal *
            entropy ((iterState hk μ r h).1.toPMF.map
              (restrictIntersection (iterSubset hk μ r h))) ≤
        conditionalEntropy (μ.toPMF.map fun X ↦ (runHist hk μ r X, intersection X)) -
          conditionalEntropy (μ.toPMF.map fun X ↦ (runHist hk μ (r + 1) X, intersection X)) := by
    intro r
    let proj : IterHist n k (r + 1) → IterHist n k r := fun h t ↦ h t.castSucc
    have hprev_eq : ∀ X : Input n k, runHist hk μ r X = proj (runHist hk μ (r + 1) X) :=
      fun X ↦ (runHist_castSucc hk μ r X).symm
    -- Expand both conditional entropies as expectations over `h : IterHist n k r`.
    have hC1 :
        conditionalEntropy (μ.toPMF.map fun X ↦ (runHist hk μ r X, intersection X)) =
          ∑ h : IterHist n k r, ((μ.toPMF.map (runHist hk μ r)) h).toReal *
            entropy ((conditionalSnd (μ.toPMF.map fun X ↦ (runHist hk μ r X, X)) h).map
              intersection) := by
      have h1 := entropy_map_prodMk_eq_add_sum μ.toPMF (runHist hk μ r) intersection
      simp only [conditionalEntropy, PMF.map_comp, Function.comp_def] at *
      linarith
    have hC2 :
        conditionalEntropy (μ.toPMF.map fun X ↦ (runHist hk μ (r + 1) X, intersection X)) =
          ∑ h : IterHist n k r, ((μ.toPMF.map (runHist hk μ r)) h).toReal *
            conditionalEntropy ((conditionalSnd (μ.toPMF.map fun X ↦ (runHist hk μ r X, X)) h).map
              fun X ↦ (runHist hk μ (r + 1) X, intersection X)) := by
      have h1 := entropy_map_prodMk_eq_add_sum μ.toPMF (runHist hk μ r)
        (fun X ↦ (runHist hk μ (r + 1) X, intersection X))
      have h2 := entropy_map_prodMk_eq_add_sum μ.toPMF (runHist hk μ r) (runHist hk μ (r + 1))
      have he1 :
          entropy (μ.toPMF.map fun X ↦ (runHist hk μ r X, runHist hk μ (r + 1) X, intersection X)) =
            entropy (μ.toPMF.map fun X ↦ (runHist hk μ (r + 1) X, intersection X)) :=
        entropy_map_eq_of_comp μ.toPMF (e := fun p ↦ (proj p.1, p.1, p.2))
          (fun _ _ hab ↦ by
            simp only [Prod.mk.injEq] at hab
            exact Prod.ext hab.2.1 hab.2.2)
          (fun X _ ↦ by simp [hprev_eq])
      have he2 :
          entropy (μ.toPMF.map fun X ↦ (runHist hk μ r X, runHist hk μ (r + 1) X)) =
            entropy (μ.toPMF.map (runHist hk μ (r + 1))) :=
        entropy_map_eq_of_comp μ.toPMF (e := fun p ↦ (proj p, p))
          (fun _ _ hab ↦ congrArg Prod.snd hab)
          (fun X _ ↦ by simp [hprev_eq])
      simp only [conditionalEntropy, PMF.map_comp, Function.comp_def, mul_sub,
        Finset.sum_sub_distrib] at *
      linarith
    rw [hC1, hC2, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun h _ ↦ ?_
    rw [← mul_sub]
    by_cases hh : h ∈ (μ.toPMF.map (runHist hk μ r)).support
    · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      have hcond := conditionalSnd_runHist_eq hk μ r h hh
      set ν := (iterState hk μ r h).1.toPMF
      set I_r := iterSubset hk μ r h
      have hsupp_eq : ∀ X ∈ ν.support, runHist hk μ r X = h := by
        intro X hX
        rw [← hcond] at hX
        exact eq_of_mem_support_conditionalSnd_map μ.toPMF (runHist hk μ r)
          ((PMF.mem_support_iff _ _).mp hh) hX
      rw [hcond]
      -- Since `S_{I_r}` is a function of `S` and also determined by `Π_{<r+1}` on `ν.support`:
      -- `H_ν(S_{I_r}) = H_ν(S) - H_ν(S | S_{I_r}) ≤ H_ν(S) - H_ν(S | Π_{<r+1})`.
      have hchain :
          entropy (ν.map (restrictIntersection I_r)) +
              conditionalEntropy (ν.map fun X ↦ (restrictIntersection I_r X, intersection X)) =
            entropy (ν.map intersection) := by
        have he :
            entropy (ν.map fun X ↦ (restrictIntersection I_r X, intersection X)) =
              entropy (ν.map intersection) :=
          entropy_map_eq_of_comp ν
            (e := fun s : Fin n → Bool ↦ (fun i ↦ if i ∈ I_r then s i else false, s))
            (fun _ _ hab ↦ congrArg Prod.snd hab)
            (fun _ _ ↦ rfl)
        simp only [conditionalEntropy, PMF.map_comp, Function.comp_def, he]
        ring
      have hdet_I : ∀ X ∈ ν.support,
          restrictIntersection I_r X =
            decodeRoundIntersection hk I_r (marginal (iterState hk μ r h).1)
              (runHist hk μ (r + 1) X (Fin.last r)) := by
        intro X hX
        have hXr := hsupp_eq X hX
        rw [runHist_last, hXr]
        exact (decodeRoundIntersection_roundTrans hk I_r _ X).symm
      have hle_cond :
          conditionalEntropy (ν.map fun X ↦ (runHist hk μ (r + 1) X, intersection X)) ≤
            conditionalEntropy (ν.map fun X ↦ (restrictIntersection I_r X, intersection X)) := by
        have h1 := conditionalEntropy_map_fst_ge
          (ν.map fun X ↦ (runHist hk μ (r + 1) X, intersection X))
          (fun h' ↦ decodeRoundIntersection hk I_r (marginal (iterState hk μ r h).1)
            (h' (Fin.last r)))
        have hcongr :
            (ν.map fun X ↦ (runHist hk μ (r + 1) X, intersection X)).map
              (fun p ↦ (decodeRoundIntersection hk I_r (marginal (iterState hk μ r h).1)
                (p.1 (Fin.last r)), p.2)) =
              ν.map fun X ↦ (restrictIntersection I_r X, intersection X) := by
          rw [PMF.map_comp]
          exact map_congr_on_support ν _ _ fun X hX ↦ by
            simp only [Function.comp_def, hdet_I X hX]
        rwa [hcongr] at h1
      linarith
    · have hz : (μ.toPMF.map (runHist hk μ r)) h = 0 := (PMF.apply_eq_zero_iff _ _).mpr hh
      simp [hz]
  have htel :
      ∑ r : Fin R,
          (conditionalEntropy (μ.toPMF.map fun X ↦ (runHist hk μ r.val X, intersection X)) -
            conditionalEntropy (μ.toPMF.map fun X ↦ (runHist hk μ (r.val + 1) X, intersection X))) =
        conditionalEntropy (μ.toPMF.map fun X ↦ (runHist hk μ 0 X, intersection X)) -
          conditionalEntropy (μ.toPMF.map fun X ↦ (runHist hk μ R X, intersection X)) := by
    induction R with
    | zero => simp
    | succ R ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih]
      ring
  have h0 :
      conditionalEntropy (μ.toPMF.map fun X ↦ (runHist hk μ 0 X, intersection X)) =
        intersectionEntropy μ.toPMF := by
    rw [intersectionEntropy_eq]
    have hmap : (μ.toPMF.map fun X ↦ (runHist hk μ 0 X, intersection X)) =
        (μ.toPMF.map intersection).map (Fin.elim0, ·) := by
      rw [PMF.map_comp]
      rfl
    rw [hmap, conditionalEntropy_map_const]
  calc
    _ ≤ ∑ r : Fin R,
          (conditionalEntropy (μ.toPMF.map fun X ↦ (runHist hk μ r.val X, intersection X)) -
            conditionalEntropy (μ.toPMF.map fun X ↦ (runHist hk μ (r.val +
              1) X, intersection X))) :=
          Finset.sum_le_sum fun r _ ↦ hstep r.val
    _ = intersectionEntropy μ.toPMF -
          conditionalEntropy (μ.toPMF.map fun X ↦ (runHist hk μ R X, intersection X)) := by
          rw [htel, h0]
    _ ≤ intersectionEntropy μ.toPMF := by
          linarith [conditionalEntropy_nonneg
            (μ.toPMF.map fun X ↦ (runHist hk μ R X, intersection X))]

/-- Disjointness invariant: `∑_{r < R} |I_r(X)| ≤ n` for every input `X`. -/
theorem sum_iterSubset_card_le {n k : ℕ} (hk : 0 < k) (μ : ProductDist n k) (R : ℕ)
    (X : Input n k) :
    ∑ r : Fin R, (iterSubset hk μ r.val (runHist hk μ r.val X)).card =
      (iterState hk μ R (runHist hk μ R X)).2.card := by
  induction R with
  | zero =>
    simp [iterState_zero]
  | succ R ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, iterState_succ_snd, runHist_castSucc]
    have hsub :
        iterSubset hk μ R (runHist hk μ R X) ⊆
          Finset.univ \ (iterState hk μ R (runHist hk μ R X)).2 := by
      rw [iterSubset_eq]
      exact chooseMaximalNearlyIndep_subset _ _
    have hdisj :
        Disjoint (iterState hk μ R (runHist hk μ R X)).2
          (iterSubset hk μ R (runHist hk μ R X)) :=
      Finset.disjoint_of_subset_right hsub Finset.disjoint_sdiff
    exact (Finset.card_union_of_disjoint hdisj).symm

end Papers.lipics_icalp_2023_95
