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


public import Papers.lipics_icalp_2023_95.EntropyCore
import CslibFrontier.Probability.Conditioning
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Section 4.3 (Part 2): Entropy-Based Coordinator Protocol (Theorem 2)

Formalizes the coordinator-model protocol and **Theorem 2** of Oshman and Roth (ICALP 2023,
DOI `10.4230/LIPIcs.ICALP.2023.95`):

* `entropyProtocol`: zero-error `O(log n)`-round coordinator-model protocol running `⌈log₂ n⌉`
  broadcast iterations of `Π_base` on maximal nearly-independent subsets followed by a final
  `Π_base` call on the remaining coordinates.
* **Theorem 2** (`theorem2_entropy_protocol`): expected communication cost at most
  `35 * k^2 * n^(1 - 1/k) * (H(S) + 1)^(1/k) * log₂ n + 3 * k`.
-/

public section

namespace Papers.lipics_icalp_2023_95

open Cslib.Probability.PMF

/-! ### Coordinator-model implementation of the entropy protocol and Theorem 2 -/

/-- Prefix-free encoding of a `RoundTranscript n k` pair of broadcast messages as two bitstrings
`(d₁, d₂)` sent down by the coordinator. -/
noncomputable def encodeRound1Tuple {n k : ℕ} (m₁ : Fin k → Finset (Fin n) × Finset (Fin n)) :
    List Bool :=
  encodeTuple (encodeFinsetPair n) m₁

/-- Prefix-free encoding of Round-2 tuple given `T = round1SetT m₁`. -/
noncomputable def encodeRound2Tuple {n k : ℕ} (T : Finset (Fin n)) (m₂ : Fin k → T → Bool) :
    List Bool :=
  encodeTuple (encodeRestriction T) m₂

/-- Decode a transcript history `IterHist n k r` from the `2 * r` downstream broadcast bitstrings
in a player's private channel view `v : List (List Bool)`. -/
noncomputable def decodeIterHist {n k : ℕ} : (r : ℕ) → List (List Bool) → IterHist n k r
  | 0, _ => Fin.elim0
  | r + 1, v =>
      let prev := decodeIterHist r v
      let m₁ := decodeOfPrefixFree (encodeRound1Tuple (n := n) (k := k)) (v.getD (2 * r) [])
      let T := round1SetT m₁
      let w := decodeOfPrefixFree (encodeRound2Tuple (n := n) (k := k) T) (v.getD (2 * r + 1) [])
      let m₂ : Fin k → Fin n → Bool := fun ℓ i ↦ if hi : i ∈ T then w ℓ ⟨i, hi⟩ else false
      Fin.snoc prev (m₁, m₂)

/-- Recursive loop building the `2 * remaining + 2`-round coordinator-model entropy protocol
starting from step `cur_r` with public transcript history `cur_h`. -/
noncomputable def entropyProtocolLoop {n k : ℕ} (hk : 0 < k) (μ : ProductDist n k) :
    (remaining cur_r : ℕ) → IterHist n k cur_r →
      CoordinatorProtocol (fun _ : Fin k ↦ Fin n → Bool) (Fin n → Bool)
  | 0, cur_r, cur_h =>
      let st := iterState hk μ cur_r cur_h
      let rem := Finset.univ \ st.2
      let a := marginal st.1
      let I0 := estSet0 hk rem a
      let I1Of := ownerSet hk rem a
      let decPair : List Bool → Finset (Fin n) × Finset (Fin n) :=
        decodeOfPrefixFree (encodeFinsetPair n)
      let decSet : List Bool → Finset (Fin n) := decodeOfPrefixFree (encodeFinset n)
      let prevOut := decodeHistIntersection hk μ cur_r cur_h
      CoordinatorProtocol.round
        (fun ℓ x _ ↦
          encodeFinsetPair n
            (I0.filter (fun i ↦ x i = false), (I1Of ℓ).filter (fun i ↦ x i = true)))
        (fun _ _ _ _ hpre ↦
          congrArg (encodeFinsetPair n) (isPrefixFree_encodeFinsetPair n _ _ hpre))
        (fun u _ ↦
          let T := Finset.univ.biUnion fun ℓ ↦ (decPair (u ℓ)).2
          encodeFinset n T)
        (fun _ _ _ hpre ↦
          congrArg (encodeFinset n) (isPrefixFree_encodeFinset n _ _ hpre))
        (fun u₁ ↦
          let T := Finset.univ.biUnion fun ℓ ↦ (decPair (u₁ ℓ)).2
          CoordinatorProtocol.round
            (fun _ x v ↦
              let T' := decSet (v.getD (2 * cur_r) [])
              encodeRestriction T' (fun i ↦ x i.1))
            (fun _ v _ _ hpre ↦
              congrArg (encodeRestriction (decSet (v.getD (2 * cur_r) [])))
                (isPrefixFree_encodeRestriction _ _ _ hpre))
            (fun _ _ ↦ [])
            (fun _ _ _ _ ↦ rfl)
            (fun u₂ ↦
              let decR : List Bool → (T → Bool) := decodeOfPrefixFree (encodeRestriction T)
              CoordinatorProtocol.halt fun i ↦
                if prevOut i then true
                else if i ∈ I0 then decide (∀ ℓ : Fin k, i ∉ (decPair (u₁ ℓ)).1)
                else if hi : i ∈ T then decide (∀ ℓ : Fin k, decR (u₂ ℓ) ⟨i, hi⟩ = true)
                else false))
  | remaining + 1, cur_r, cur_h =>
      let decPair : List Bool → Finset (Fin n) × Finset (Fin n) :=
        decodeOfPrefixFree (encodeFinsetPair n)
      let decTup1 : List Bool → (Fin k → Finset (Fin n) × Finset (Fin n)) :=
        decodeOfPrefixFree (encodeRound1Tuple (n := n) (k := k))
      CoordinatorProtocol.round
        (fun ℓ x v ↦
          let h_v := decodeIterHist cur_r v
          let st_v := iterState hk μ cur_r h_v
          let I_v := chooseMaximalNearlyIndep st_v.1.toPMF (Finset.univ \ st_v.2)
          encodeFinsetPair n (round1Msg hk I_v (marginal st_v.1) ℓ x))
        (fun _ _ _ _ hpre ↦
          congrArg (encodeFinsetPair n) (isPrefixFree_encodeFinsetPair n _ _ hpre))
        (fun u _ ↦ encodeRound1Tuple (fun ℓ ↦ decPair (u ℓ)))
        (fun _ _ _ hpre ↦
          congrArg encodeRound1Tuple
            (isPrefixFree_encodeTuple (isPrefixFree_encodeFinsetPair n) _ _ hpre))
        (fun u₁ ↦
          let m₁ := fun ℓ ↦ decPair (u₁ ℓ)
          let T := round1SetT m₁
          let decR : List Bool → (T → Bool) := decodeOfPrefixFree (encodeRestriction T)
          CoordinatorProtocol.round
            (fun _ x v ↦
              let m₁_v := decTup1 (v.getD (2 * cur_r) [])
              let T_v := round1SetT m₁_v
              encodeRestriction T_v (fun i ↦ x i.1))
            (fun _ v _ _ hpre ↦
              let T_v := round1SetT (decTup1 (v.getD (2 * cur_r) []))
              congrArg (encodeRestriction T_v) (isPrefixFree_encodeRestriction T_v _ _ hpre))
            (fun u₂ _ ↦ encodeRound2Tuple T (fun ℓ ↦ decR (u₂ ℓ)))
            (fun _ _ _ hpre ↦
              congrArg (encodeRound2Tuple T)
                (isPrefixFree_encodeTuple (isPrefixFree_encodeRestriction T) _ _ hpre))
            (fun u₂ ↦
              let w := fun ℓ ↦ decR (u₂ ℓ)
              let m₂ : Fin k → Fin n → Bool :=
                fun ℓ i ↦ if hi : i ∈ T then w ℓ ⟨i, hi⟩ else false
              entropyProtocolLoop hk μ remaining (cur_r + 1) (Fin.snoc cur_h (m₁, m₂))))

/-- **Entropy-based coordinator-model protocol** (Section 4.3, `paper.md:376-383`):
runs `R = ⌈log₂ n⌉` broadcast iterations of `Π_base` on maximal nearly-independent subsets,
followed by one final call to `Π_base` on the remaining coordinates. -/
noncomputable def entropyProtocol {n k : ℕ} (hk : 0 < k) (μ : ProductDist n k) :
    CoordinatorProtocol (fun _ : Fin k ↦ Fin n → Bool) (Fin n → Bool) :=
  entropyProtocolLoop hk μ (Nat.clog 2 n) 0 Fin.elim0

private theorem decodeIterHist_append_ge {n k : ℕ} (r : ℕ) (v extra : List (List Bool))
    (hlen : 2 * r ≤ v.length) :
    decodeIterHist (n := n) (k := k) r (v ++ extra) = decodeIterHist r v := by
  induction r with
  | zero =>
    funext i; exact Fin.elim0 i
  | succ r ih =>
    have hprev := ih (by omega)
    have h1 : (v ++ extra).getD (2 * r) [] = v.getD (2 * r) [] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : 2 * r < v.length)]
    have h2 : (v ++ extra).getD (2 * r + 1) [] = v.getD (2 * r + 1) [] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : 2 * r + 1 < v.length)]
    have hstep : ∀ (a₁ a₂ b₁ b₂ : List Bool), a₁ = a₂ → b₁ = b₂ →
        (let m₁ := decodeOfPrefixFree (encodeRound1Tuple (n := n) (k := k)) a₁
         let T := round1SetT m₁
         let w := decodeOfPrefixFree (encodeRound2Tuple (n := n) (k := k) T) b₁
         (m₁, fun ℓ i ↦ if hi : i ∈ T then w ℓ ⟨i, hi⟩ else false)) =
        (let m₁ := decodeOfPrefixFree (encodeRound1Tuple (n := n) (k := k)) a₂
         let T := round1SetT m₁
         let w := decodeOfPrefixFree (encodeRound2Tuple (n := n) (k := k) T) b₂
         (m₁, fun ℓ i ↦ if hi : i ∈ T then w ℓ ⟨i, hi⟩ else false)) := by
      rintro _ _ _ _ rfl rfl; rfl
    exact congrArg₂ (Fin.snoc (α := fun _ ↦ RoundTranscript n k)) hprev (hstep _ _ _ _ h1 h2)

/-- Single-round reduction lemma for `CoordinatorProtocol.round`, avoiding dependent rewrites. -/
private theorem round_spec_step {k : ℕ} {X : Fin k → Type*} {Z : Type*}
    {sendUp : ∀ ℓ, X ℓ → List (List Bool) → List Bool} {hUp}
    {coordDown : (Fin k → List Bool) → (Fin k → List Bool)} {hDown}
    {next : (Fin k → List Bool) → CoordinatorProtocol X Z}
    (x : ∀ ℓ, X ℓ) (v : Fin k → List (List Bool)) (u' : Fin k → List Bool)
    (hu : (fun ℓ ↦ sendUp ℓ (x ℓ) (v ℓ)) = u') :
    let P := CoordinatorProtocol.round sendUp hUp coordDown hDown next
    let v₁ := fun ℓ ↦ v ℓ ++ [coordDown u' ℓ]
    P.roundsOn x v = 1 + (next u').roundsOn x v₁ ∧
    P.run x v = (next u').run x v₁ ∧
    P.commCost x v = (∑ ℓ : Fin k, (u' ℓ).length) + (∑ ℓ : Fin k, (coordDown u' ℓ).length) +
      (next u').commCost x v₁ := by
  subst hu
  exact ⟨rfl, rfl, rfl⟩

/-- Loop invariant for `entropyProtocolLoop`: rounds, exactness, and bit-cost decomposition. -/
private theorem entropyProtocolLoop_spec {n k : ℕ} (hk : 0 < k) (μ : ProductDist n k)
    (remaining cur_r : ℕ) (X : Input n k) (v : Fin k → List (List Bool))
    (hlen : ∀ ℓ, (v ℓ).length = 2 * cur_r)
    (hdec : ∀ ℓ, decodeIterHist cur_r (v ℓ) = runHist hk μ cur_r X) :
    let P := entropyProtocolLoop hk μ remaining cur_r (runHist hk μ cur_r X)
    P.roundsOn X v = 2 * remaining + 2 ∧
    P.run X v = intersection X ∧
    P.commCost X v =
      (∑ t ∈ Finset.range remaining, iterBroadcastCost hk μ (cur_r + t) X) +
        finalStepCost hk μ (cur_r + remaining) X := by
  classical
  induction remaining generalizing cur_r v with
  | zero =>
    dsimp only
    set h_r := runHist hk μ cur_r X
    set st := iterState hk μ cur_r h_r
    set rem := Finset.univ \ st.2
    set a := marginal st.1
    set m₁ : Fin k → Finset (Fin n) × Finset (Fin n) := fun ℓ ↦
      ((estSet0 hk rem a).filter fun i ↦ X ℓ i = false,
       (ownerSet hk rem a ℓ).filter fun i ↦ X ℓ i = true)
    have hdecPair : ∀ p, decodeOfPrefixFree (encodeFinsetPair n) (encodeFinsetPair n p) = p :=
      decodeOfPrefixFree_encode (isPrefixFree_encodeFinsetPair n)
    set T : Finset (Fin n) := Finset.univ.biUnion fun ℓ ↦ (m₁ ℓ).2
    have hdecT : decodeOfPrefixFree (encodeFinset n) (encodeFinset n T) = T :=
      decodeOfPrefixFree_encode (isPrefixFree_encodeFinset n) T
    have hget : ∀ ℓ : Fin k, (v ℓ ++ [encodeFinset n T]).getD (2 * cur_r) [] =
        encodeFinset n T := fun ℓ ↦ by
      simp [List.getD_eq_getElem?_getD, hlen ℓ]
    have hEncR : ∀ (T₁ T₂ : Finset (Fin n)) (_ : T₁ = T₂) (ℓ : Fin k),
        encodeRestriction T₁ (fun j ↦ X ℓ j.1) = encodeRestriction T₂ (fun j ↦ X ℓ j.1) := by
      rintro _ _ rfl _; rfl
    have hdec2_gen : ∀ (T₁ T₂ : Finset (Fin n)) (_ : T₁ = T₂) (i : Fin n) (hi₁ : i ∈ T₁)
        (ℓ : Fin k),
        decodeOfPrefixFree (encodeRestriction T₁)
          (encodeRestriction T₂ (fun j ↦ X ℓ j.1)) ⟨i, hi₁⟩ = X ℓ i := by
      rintro T₁ _ rfl i hi₁ ℓ
      rw [decodeOfPrefixFree_encode (isPrefixFree_encodeRestriction T₁)]
    have hR1 := round_spec_step (x := X) (v := v)
      (u' := fun ℓ ↦ encodeFinsetPair n (m₁ ℓ)) (by funext ℓ; rfl)
      (sendUp := fun ℓ x _ ↦ encodeFinsetPair n
        ((estSet0 hk rem a).filter (fun i ↦ x i = false),
         (ownerSet hk rem a ℓ).filter (fun i ↦ x i = true)))
      (hUp := fun _ _ _ _ hpre ↦
        congrArg (encodeFinsetPair n) (isPrefixFree_encodeFinsetPair n _ _ hpre))
      (coordDown := fun u _ ↦
        encodeFinset n (Finset.univ.biUnion fun ℓ ↦
          (decodeOfPrefixFree (encodeFinsetPair n) (u ℓ)).2))
      (hDown := fun _ _ _ hpre ↦
        congrArg (encodeFinset n) (isPrefixFree_encodeFinset n _ _ hpre))
      (next := fun u₁ ↦
        let T₁ := Finset.univ.biUnion fun ℓ ↦ (decodeOfPrefixFree (encodeFinsetPair n) (u₁ ℓ)).2
        CoordinatorProtocol.round
          (fun _ x v' ↦
            encodeRestriction (decodeOfPrefixFree (encodeFinset n) (v'.getD (2 * cur_r) []))
              (fun i ↦ x i.1))
          (fun _ v' _ _ hpre ↦
            congrArg (encodeRestriction
                (decodeOfPrefixFree (encodeFinset n) (v'.getD (2 * cur_r) [])))
              (isPrefixFree_encodeRestriction _ _ _ hpre))
          (fun _ _ ↦ []) (fun _ _ _ _ ↦ rfl)
          (fun u₂ ↦
            let decR := decodeOfPrefixFree (encodeRestriction T₁)
            CoordinatorProtocol.halt fun i ↦
              if decodeHistIntersection hk μ cur_r h_r i then true
              else if i ∈ estSet0 hk rem a then
                decide (∀ ℓ : Fin k, i ∉ (decodeOfPrefixFree (encodeFinsetPair n) (u₁ ℓ)).1)
              else if hi : i ∈ T₁ then decide (∀ ℓ : Fin k, decR (u₂ ℓ) ⟨i, hi⟩ = true)
              else false))
    have hd1 : (fun ℓ ↦ v ℓ ++ [encodeFinset n
        (Finset.univ.biUnion fun m ↦ (decodeOfPrefixFree (encodeFinsetPair n)
          (encodeFinsetPair n (m₁ m))).2)]) = fun ℓ ↦ v ℓ ++ [encodeFinset n T] := by
      funext ℓ; simp only [hdecPair, T]
    have hT1 : (Finset.univ.biUnion fun ℓ ↦ (decodeOfPrefixFree (encodeFinsetPair n)
        (encodeFinsetPair n (m₁ ℓ))).2) = T := by simp only [hdecPair, T]
    refine ⟨?_, ?_, ?_⟩
    · simp [entropyProtocolLoop, CoordinatorProtocol.roundsOn_round,
        CoordinatorProtocol.roundsOn_halt]
    · have hrun0 : (entropyProtocolLoop hk μ 0 cur_r h_r).run X v = _ := hR1.2.1
      rw [hrun0, hd1]
      funext i
      simp only [CoordinatorProtocol.run_round, CoordinatorProtocol.run_halt]
      have hprev := congrFun (decodeHistIntersection_runHist hk μ cur_r X) i
      simp only [h_r, restrictIntersection_apply] at hprev ⊢
      by_cases hiJ : i ∈ st.2
      · rw [hprev, ite_eq_left hiJ]
        cases hS : intersectionBit X i
        · have hi_not_rem : i ∉ rem := by simp [rem, hiJ]
          have hi_not_I0 : i ∉ estSet0 hk rem a := fun h ↦
            hi_not_rem ((mem_estSet0_iff hk rem a i).mp h).1
          have hi_not_T : i ∉ T := by
            intro hmem
            rw [Finset.mem_biUnion] at hmem
            obtain ⟨ℓ, _, hℓ⟩ := hmem
            have hi1 := ((mem_ownerSet_iff hk rem a ℓ i).mp (Finset.mem_filter.mp hℓ).1).1
            exact hi_not_rem ((mem_estSet1_iff hk rem a i).mp hi1).1
          have hi_not_T1 : i ∉ Finset.univ.biUnion fun ℓ ↦
              (decodeOfPrefixFree (encodeFinsetPair n) (encodeFinsetPair n (m₁ ℓ))).2 := by
            rwa [hT1]
          rw [ite_eq_right (Bool.false_ne_true), ite_eq_right hi_not_I0, dite_eq_right hi_not_T1]
          simp [intersection_apply, hS]
        · simp [intersection_apply, hS]
      · rw [hprev, ite_eq_right hiJ, ite_eq_right Bool.false_ne_true]
        have hi_rem : i ∈ rem := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiJ⟩
        by_cases hi0 : i ∈ estSet0 hk rem a
        · rw [ite_eq_left hi0]
          apply Bool.eq_iff_iff.mpr
          simp only [hdecPair, m₁, decide_eq_true_eq, Finset.mem_filter, hi0, true_and,
            Bool.not_eq_false, intersection_apply, intersectionBit_eq_true_iff]
        · rw [ite_eq_right hi0]
          have hi1 : i ∈ estSet1 hk rem a := by
            by_contra hnot
            exact hi0 ((mem_estSet0_iff hk rem a i).mpr ⟨hi_rem, hnot⟩)
          by_cases hiT : i ∈ T
          · have hiT1 : i ∈ Finset.univ.biUnion fun ℓ ↦
                (decodeOfPrefixFree (encodeFinsetPair n) (encodeFinsetPair n (m₁ ℓ))).2 := by
              rwa [hT1]
            rw [dite_eq_left hiT1]
            apply Bool.eq_iff_iff.mpr
            simp only [decide_eq_true_eq, intersection_apply, intersectionBit_eq_true_iff]
            refine forall_congr' fun ℓ ↦ ?_
            rw [hdec2_gen _ _ (by rw [hT1, hget ℓ, hdecT]) i hiT1 ℓ]
          · have hiT1 : i ∉ Finset.univ.biUnion fun ℓ ↦
                (decodeOfPrefixFree (encodeFinsetPair n) (encodeFinsetPair n (m₁ ℓ))).2 := by
              rwa [hT1]
            rw [dite_eq_right hiT1]
            symm
            rw [intersection_apply, intersectionBit_eq_false_iff]
            refine ⟨owner hk a i, ?_⟩
            by_contra hne
            have htrue : X (owner hk a i) i = true := Bool.eq_true_of_not_eq_false hne
            apply hiT
            rw [Finset.mem_biUnion]
            exact ⟨owner hk a i, Finset.mem_univ _,
              Finset.mem_filter.mpr ⟨(mem_ownerSet_iff hk rem a _ i).mpr ⟨hi1, rfl⟩, htrue⟩⟩
    · have hcost0 : (entropyProtocolLoop hk μ 0 cur_r h_r).commCost X v = _ := hR1.2.2
      rw [hcost0, hd1]
      simp only [Finset.range_zero, Finset.sum_empty, zero_add, finalStepCost_eq,
        CoordinatorProtocol.commCost_round, CoordinatorProtocol.commCost_halt,
        length_encodeRestriction, List.length_nil, hget, hdecT, hT1,
        Finset.sum_const_zero, add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul]
      rw [baseProtocolOn_totalCost_eq hk rem a X]
  | succ remaining ih =>
    dsimp only
    set h_r := runHist hk μ cur_r X
    set st := iterState hk μ cur_r h_r
    set I_r := chooseMaximalNearlyIndep st.1.toPMF (Finset.univ \ st.2)
    set m₁ : Fin k → Finset (Fin n) × Finset (Fin n) :=
      fun ℓ ↦ round1Msg hk I_r (marginal st.1) ℓ (X ℓ)
    set T : Finset (Fin n) := round1SetT m₁
    set d₁ : List Bool := encodeRound1Tuple m₁
    set w : Fin k → T → Bool := fun ℓ i ↦ X ℓ i.1
    set d₂ : List Bool := encodeRound2Tuple T w
    have hdecPair : ∀ p, decodeOfPrefixFree (encodeFinsetPair n) (encodeFinsetPair n p) = p :=
      decodeOfPrefixFree_encode (isPrefixFree_encodeFinsetPair n)
    have hdecTup1 : decodeOfPrefixFree (encodeRound1Tuple (n := n) (k := k)) d₁ = m₁ :=
      decodeOfPrefixFree_encode (isPrefixFree_encodeTuple (isPrefixFree_encodeFinsetPair n)) m₁
    have hdecTup2 : decodeOfPrefixFree (encodeRound2Tuple (n := n) (k := k) T) d₂ = w := by
      unfold encodeRound2Tuple at *
      exact decodeOfPrefixFree_encode
        (isPrefixFree_encodeTuple (isPrefixFree_encodeRestriction T)) w
    have hEncR_eq : ∀ (T₁ T₂ : Finset (Fin n)) (_ : T₁ = T₂) (ℓ : Fin k),
        encodeRestriction T₁ (fun j ↦ X ℓ j.1) = encodeRestriction T₂ (fun j ↦ X ℓ j.1) := by
      rintro _ _ rfl _; rfl
    have hdecR : ∀ ℓ : Fin k,
        decodeOfPrefixFree (encodeRestriction T) (encodeRestriction T (w ℓ)) = w ℓ := fun ℓ ↦
      decodeOfPrefixFree_encode (isPrefixFree_encodeRestriction T) (w ℓ)
    let v' : Fin k → List (List Bool) := fun ℓ ↦ (v ℓ ++ [d₁]) ++ [d₂]
    have hget1 : ∀ ℓ : Fin k, (v ℓ ++ [d₁]).getD (2 * cur_r) [] = d₁ := fun ℓ ↦ by
      simp [List.getD_eq_getElem?_getD, hlen ℓ]
    have hlen' : ∀ ℓ : Fin k, (v' ℓ).length = 2 * (cur_r + 1) := fun ℓ ↦ by
      simp [v', hlen ℓ]; omega
    have hnext_hist :
        Fin.snoc h_r (m₁, fun ℓ (i : Fin n) ↦ if hi : i ∈ T then w ℓ ⟨i, hi⟩ else false) =
          runHist hk μ (cur_r + 1) X := by
      rw [runHist_succ, roundTrans_eq]
      congr 1
      apply Prod.ext
      · funext ℓ; rw [iterSubset_eq]
      · funext ℓ i
        rw [iterSubset_eq]
        change (if hi : i ∈ T then w ℓ ⟨i, hi⟩ else false) = round2Msg T (X ℓ) i
        by_cases hi : i ∈ T <;> simp [w, round2Msg_apply, hi]
    have hdec' : ∀ ℓ : Fin k, decodeIterHist (cur_r + 1) (v' ℓ) = runHist hk μ (cur_r + 1) X := by
      intro ℓ
      have hprev_v : decodeIterHist cur_r (v' ℓ) = h_r := by
        have hrew : v' ℓ = v ℓ ++ [d₁, d₂] := by simp [v']
        have hl : 2 * cur_r ≤ (v ℓ).length := by have := hlen ℓ; omega
        rw [hrew, decodeIterHist_append_ge cur_r (v ℓ) [d₁, d₂] hl, hdec ℓ]
      have hg1 : (v' ℓ).getD (2 * cur_r) [] = d₁ := by
        have hrew : v' ℓ = v ℓ ++ [d₁, d₂] := by simp [v']
        rw [hrew]; simp [List.getD_eq_getElem?_getD, hlen ℓ]
      have hg2 : (v' ℓ).getD (2 * cur_r + 1) [] = d₂ := by
        have hrew : v' ℓ = v ℓ ++ [d₁, d₂] := by simp [v']
        rw [hrew]; simp [List.getD_eq_getElem?_getD, hlen ℓ]
      have hmk : ∀ (a₁ a₂ b₁ b₂ : List Bool), a₁ = a₂ → b₁ = b₂ →
          (let m := decodeOfPrefixFree (encodeRound1Tuple (n := n) (k := k)) a₁
           let S := round1SetT m
           let u := decodeOfPrefixFree (encodeRound2Tuple (n := n) (k := k) S) b₁
           (m, fun j i ↦ if hi : i ∈ S then u j ⟨i, hi⟩ else false)) =
          (let m := decodeOfPrefixFree (encodeRound1Tuple (n := n) (k := k)) a₂
           let S := round1SetT m
           let u := decodeOfPrefixFree (encodeRound2Tuple (n := n) (k := k) S) b₂
           (m, fun j i ↦ if hi : i ∈ S then u j ⟨i, hi⟩ else false)) := by
        rintro _ _ _ _ rfl rfl; rfl
      have hmk2 : ∀ (m m' : Fin k → Finset (Fin n) × Finset (Fin n)) (_ : m = m'),
          (let S := round1SetT m
           let u := decodeOfPrefixFree (encodeRound2Tuple (n := n) (k := k) S) d₂
           (m, fun j i ↦ if hi : i ∈ S then u j ⟨i, hi⟩ else false)) =
          (let S := round1SetT m'
           let u := decodeOfPrefixFree (encodeRound2Tuple (n := n) (k := k) S) d₂
           (m', fun j i ↦ if hi : i ∈ S then u j ⟨i, hi⟩ else false)) := by
        rintro _ _ rfl; rfl
      change Fin.snoc (α := fun _ ↦ RoundTranscript n k) (decodeIterHist cur_r (v' ℓ)) _ = _
      rw [hprev_v, hmk _ d₁ _ d₂ hg1 hg2, hmk2 _ m₁ hdecTup1]
      dsimp only
      rw [show round1SetT m₁ = T from rfl, hdecTup2, hnext_hist]
    -- Apply single-round reduction to Round 1 and Round 2 cleanly.
    let u₁' : Fin k → List Bool := fun ℓ ↦ encodeFinsetPair n (m₁ ℓ)
    have hu₁ : (fun ℓ ↦
        let h_v := decodeIterHist cur_r (v ℓ)
        let st_v := iterState hk μ cur_r h_v
        let I_v := chooseMaximalNearlyIndep st_v.1.toPMF (Finset.univ \ st_v.2)
        encodeFinsetPair n (round1Msg hk I_v (marginal st_v.1) ℓ (X ℓ))) = u₁' := by
      funext ℓ; simp only [hdec ℓ, h_r, st, I_r, m₁, u₁']
    have hR1 := round_spec_step X v u₁' hu₁
      (sendUp := fun ℓ x v_in ↦
        let h_v := decodeIterHist cur_r v_in
        let st_v := iterState hk μ cur_r h_v
        let I_v := chooseMaximalNearlyIndep st_v.1.toPMF (Finset.univ \ st_v.2)
        encodeFinsetPair n (round1Msg hk I_v (marginal st_v.1) ℓ x))
      (hUp := fun _ _ _ _ hpre ↦
        congrArg (encodeFinsetPair n) (isPrefixFree_encodeFinsetPair n _ _ hpre))
      (coordDown := fun u _ ↦
        encodeRound1Tuple (fun ℓ ↦ decodeOfPrefixFree (encodeFinsetPair n) (u ℓ)))
      (hDown := fun _ _ _ hpre ↦
        congrArg encodeRound1Tuple
          (isPrefixFree_encodeTuple (isPrefixFree_encodeFinsetPair n) _ _ hpre))
      (next := fun u₁ ↦
        let m := fun ℓ ↦ decodeOfPrefixFree (encodeFinsetPair n) (u₁ ℓ)
        let S := round1SetT m
        let decR := decodeOfPrefixFree (encodeRestriction S)
        CoordinatorProtocol.round
          (fun _ x v_in ↦
            encodeRestriction (round1SetT
              (decodeOfPrefixFree (encodeRound1Tuple (n := n) (k := k))
                (v_in.getD (2 * cur_r) []))) (fun i ↦ x i.1))
          (fun _ v_in _ _ hpre ↦
            let T_v := round1SetT (decodeOfPrefixFree (encodeRound1Tuple (n := n) (k := k))
              (v_in.getD (2 * cur_r) []))
            congrArg (encodeRestriction T_v) (isPrefixFree_encodeRestriction T_v _ _ hpre))
          (fun u₂ _ ↦ encodeRound2Tuple S (fun ℓ ↦ decR (u₂ ℓ)))
          (fun _ _ _ hpre ↦
            congrArg (encodeRound2Tuple S)
              (isPrefixFree_encodeTuple (isPrefixFree_encodeRestriction S) _ _ hpre))
          (fun u₂ ↦
            let w' := fun ℓ ↦ decR (u₂ ℓ)
            let m₂ : Fin k → Fin n → Bool :=
              fun ℓ i ↦ if hi : i ∈ S then w' ℓ ⟨i, hi⟩ else false
            entropyProtocolLoop hk μ remaining (cur_r + 1) (Fin.snoc h_r (m, m₂))))
    have hm1_eq : (fun ℓ ↦ decodeOfPrefixFree (encodeFinsetPair n) (u₁' ℓ)) = m₁ :=
      funext fun ℓ ↦ hdecPair (m₁ ℓ)
    have hcd1 : encodeRound1Tuple
        (fun ℓ ↦ decodeOfPrefixFree (encodeFinsetPair n) (u₁' ℓ)) = d₁ := by
      simp only [hm1_eq, d₁]
    let next1_clean : CoordinatorProtocol (fun _ : Fin k ↦ Fin n → Bool) (Fin n → Bool) :=
      CoordinatorProtocol.round
        (fun _ x v_in ↦
          encodeRestriction (round1SetT
            (decodeOfPrefixFree (encodeRound1Tuple (n := n) (k := k))
              (v_in.getD (2 * cur_r) []))) (fun i ↦ x i.1))
        (fun _ v_in _ _ hpre ↦
          let T_v := round1SetT (decodeOfPrefixFree (encodeRound1Tuple (n := n) (k := k))
            (v_in.getD (2 * cur_r) []))
          congrArg (encodeRestriction T_v) (isPrefixFree_encodeRestriction T_v _ _ hpre))
        (fun u₂ _ ↦ encodeRound2Tuple T (fun ℓ ↦ decodeOfPrefixFree (encodeRestriction T) (u₂ ℓ)))
        (fun _ _ _ hpre ↦
          congrArg (encodeRound2Tuple T)
            (isPrefixFree_encodeTuple (isPrefixFree_encodeRestriction T) _ _ hpre))
        (fun u₂ ↦
          let w' := fun ℓ ↦ decodeOfPrefixFree (encodeRestriction T) (u₂ ℓ)
          let m₂ : Fin k → Fin n → Bool :=
            fun ℓ i ↦ if hi : i ∈ T then w' ℓ ⟨i, hi⟩ else false
          entropyProtocolLoop hk μ remaining (cur_r + 1) (Fin.snoc h_r (m₁, m₂)))
    have hnext1_eq : (fun u₁ ↦
        let m := fun ℓ ↦ decodeOfPrefixFree (encodeFinsetPair n) (u₁ ℓ)
        let S := round1SetT m
        let decR := decodeOfPrefixFree (encodeRestriction S)
        CoordinatorProtocol.round
          (fun _ x v_in ↦
            encodeRestriction (round1SetT
              (decodeOfPrefixFree (encodeRound1Tuple (n := n) (k := k))
                (v_in.getD (2 * cur_r) []))) (fun i ↦ x i.1))
          (fun _ v_in _ _ hpre ↦
            let T_v := round1SetT (decodeOfPrefixFree (encodeRound1Tuple (n := n) (k := k))
              (v_in.getD (2 * cur_r) []))
            congrArg (encodeRestriction T_v) (isPrefixFree_encodeRestriction T_v _ _ hpre))
          (fun u₂ _ ↦ encodeRound2Tuple S (fun ℓ ↦ decR (u₂ ℓ)))
          (fun _ _ _ hpre ↦
            congrArg (encodeRound2Tuple S)
              (isPrefixFree_encodeTuple (isPrefixFree_encodeRestriction S) _ _ hpre))
          (fun u₂ ↦
            let w' := fun ℓ ↦ decR (u₂ ℓ)
            let m₂ : Fin k → Fin n → Bool :=
              fun ℓ i ↦ if hi : i ∈ S then w' ℓ ⟨i, hi⟩ else false
            entropyProtocolLoop hk μ remaining (cur_r + 1) (Fin.snoc h_r (m, m₂)))) u₁' =
        next1_clean := by
      have hgen : ∀ (m m' : Fin k → Finset (Fin n) × Finset (Fin n)), m = m' →
          (let S := round1SetT m
           let decR := decodeOfPrefixFree (encodeRestriction S)
           CoordinatorProtocol.round
             (fun _ x v_in ↦
               encodeRestriction (round1SetT
                 (decodeOfPrefixFree (encodeRound1Tuple (n := n) (k := k))
                   (v_in.getD (2 * cur_r) []))) (fun i ↦ x i.1))
             (fun _ v_in _ _ hpre ↦
               let T_v := round1SetT (decodeOfPrefixFree (encodeRound1Tuple (n := n) (k := k))
                 (v_in.getD (2 * cur_r) []))
               congrArg (encodeRestriction T_v) (isPrefixFree_encodeRestriction T_v _ _ hpre))
             (fun u₂ _ ↦ encodeRound2Tuple S (fun ℓ ↦ decR (u₂ ℓ)))
             (fun _ _ _ hpre ↦
               congrArg (encodeRound2Tuple S)
                 (isPrefixFree_encodeTuple (isPrefixFree_encodeRestriction S) _ _ hpre))
             (fun u₂ ↦
               let w' := fun ℓ ↦ decR (u₂ ℓ)
               let m₂ : Fin k → Fin n → Bool :=
                 fun ℓ i ↦ if hi : i ∈ S then w' ℓ ⟨i, hi⟩ else false
               entropyProtocolLoop hk μ remaining (cur_r + 1) (Fin.snoc h_r (m, m₂)))) =
          (let S := round1SetT m'
           let decR := decodeOfPrefixFree (encodeRestriction S)
           CoordinatorProtocol.round
             (fun _ x v_in ↦
               encodeRestriction (round1SetT
                 (decodeOfPrefixFree (encodeRound1Tuple (n := n) (k := k))
                   (v_in.getD (2 * cur_r) []))) (fun i ↦ x i.1))
             (fun _ v_in _ _ hpre ↦
               let T_v := round1SetT (decodeOfPrefixFree (encodeRound1Tuple (n := n) (k := k))
                 (v_in.getD (2 * cur_r) []))
               congrArg (encodeRestriction T_v) (isPrefixFree_encodeRestriction T_v _ _ hpre))
             (fun u₂ _ ↦ encodeRound2Tuple S (fun ℓ ↦ decR (u₂ ℓ)))
             (fun _ _ _ hpre ↦
               congrArg (encodeRound2Tuple S)
                 (isPrefixFree_encodeTuple (isPrefixFree_encodeRestriction S) _ _ hpre))
             (fun u₂ ↦
               let w' := fun ℓ ↦ decR (u₂ ℓ)
               let m₂ : Fin k → Fin n → Bool :=
                 fun ℓ i ↦ if hi : i ∈ S then w' ℓ ⟨i, hi⟩ else false
               entropyProtocolLoop hk μ remaining (cur_r + 1) (Fin.snoc h_r (m', m₂)))) := by
        rintro _ _ rfl; rfl
      exact hgen _ m₁ hm1_eq
    let v₁ : Fin k → List (List Bool) := fun ℓ ↦ v ℓ ++ [d₁]
    let u₂' : Fin k → List Bool := fun ℓ ↦ encodeRestriction T (w ℓ)
    have hu₂ : (fun ℓ ↦ encodeRestriction (round1SetT
        (decodeOfPrefixFree (encodeRound1Tuple (n := n) (k := k))
          ((v₁ ℓ).getD (2 * cur_r) []))) (fun i ↦ X ℓ i.1)) = u₂' := by
      funext ℓ
      exact hEncR_eq _ T (by rw [hget1 ℓ, hdecTup1]) ℓ
    have hR2 := round_spec_step X v₁ u₂' hu₂
      (sendUp := fun _ x v_in ↦
        encodeRestriction (round1SetT
          (decodeOfPrefixFree (encodeRound1Tuple (n := n) (k := k))
            (v_in.getD (2 * cur_r) []))) (fun i ↦ x i.1))
      (hUp := fun _ v_in _ _ hpre ↦
        let T_v := round1SetT (decodeOfPrefixFree (encodeRound1Tuple (n := n) (k := k))
          (v_in.getD (2 * cur_r) []))
        congrArg (encodeRestriction T_v) (isPrefixFree_encodeRestriction T_v _ _ hpre))
      (coordDown := fun u₂ _ ↦
        encodeRound2Tuple T (fun ℓ ↦ decodeOfPrefixFree (encodeRestriction T) (u₂ ℓ)))
      (hDown := fun _ _ _ hpre ↦
        congrArg (encodeRound2Tuple T)
          (isPrefixFree_encodeTuple (isPrefixFree_encodeRestriction T) _ _ hpre))
      (next := fun u₂ ↦
        let w' := fun ℓ ↦ decodeOfPrefixFree (encodeRestriction T) (u₂ ℓ)
        let m₂ : Fin k → Fin n → Bool :=
          fun ℓ i ↦ if hi : i ∈ T then w' ℓ ⟨i, hi⟩ else false
        entropyProtocolLoop hk μ remaining (cur_r + 1) (Fin.snoc h_r (m₁, m₂)))
    have hcd2 : encodeRound2Tuple T
        (fun ℓ ↦ decodeOfPrefixFree (encodeRestriction T) (u₂' ℓ)) = d₂ := by
      simp only [u₂', hdecR, d₂]
    have hnext2 : (let w' := fun ℓ ↦ decodeOfPrefixFree (encodeRestriction T) (u₂' ℓ)
        let m₂ : Fin k → Fin n → Bool :=
          fun ℓ i ↦ if hi : i ∈ T then w' ℓ ⟨i, hi⟩ else false
        entropyProtocolLoop hk μ remaining (cur_r + 1) (Fin.snoc h_r (m₁, m₂))) =
        entropyProtocolLoop hk μ remaining (cur_r + 1) (runHist hk μ (cur_r + 1) X) := by
      simp only [u₂', hdecR, hnext_hist]
    dsimp only at hnext1_eq
    have hih := ih (cur_r + 1) v' hlen' hdec'
    refine ⟨?_, ?_, ?_⟩
    · have h1 : (entropyProtocolLoop hk μ (remaining + 1) cur_r h_r).roundsOn X v = _ := hR1.1
      have h2 : next1_clean.roundsOn X v₁ = _ := hR2.1
      rw [hnext1_eq, hcd1] at h1
      rw [hnext2, hcd2] at h2
      rw [h1, h2, hih.1]
      omega
    · have h1 : (entropyProtocolLoop hk μ (remaining + 1) cur_r h_r).run X v = _ := hR1.2.1
      have h2 : next1_clean.run X v₁ = _ := hR2.2.1
      rw [hnext1_eq, hcd1] at h1
      rw [hnext2, hcd2] at h2
      rw [h1, h2]
      exact hih.2.1
    · have h1 : (entropyProtocolLoop hk μ (remaining + 1) cur_r h_r).commCost X v = _ := hR1.2.2
      have h2 : next1_clean.commCost X v₁ = _ := hR2.2.2
      rw [hnext1_eq, hcd1] at h1
      rw [hnext2, hcd2] at h2
      rw [h1, h2, hih.2.2]
      have hlen_d1 : d₁.length = ∑ ℓ : Fin k, (encodeFinsetPair n (m₁ ℓ)).length :=
        length_encodeTuple (encodeFinsetPair n) m₁
      have hlen_d2 : d₂.length = k * T.card := by
        rw [show d₂ = encodeTuple (encodeRestriction T) w from rfl, length_encodeTuple]
        simp [length_encodeRestriction]
      have hstep_cost :
          (∑ ℓ : Fin k, (u₁' ℓ).length) + (∑ _ℓ : Fin k, d₁.length) +
            ((∑ ℓ : Fin k, (u₂' ℓ).length) + (∑ _ℓ : Fin k, d₂.length)) =
            iterBroadcastCost hk μ cur_r X := by
        simp only [u₁', u₂', hlen_d1, hlen_d2, length_encodeRestriction, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, smul_eq_mul, iterBroadcastCost_eq]
        ring
      have hsum_range :
          ∑ t ∈ Finset.range (remaining + 1), iterBroadcastCost hk μ (cur_r + t) X =
            iterBroadcastCost hk μ cur_r X +
              ∑ t ∈ Finset.range remaining, iterBroadcastCost hk μ (cur_r + 1 + t) X := by
        rw [Finset.sum_range_succ']
        simp only [Nat.add_zero, add_comm]
        congr 1
        refine Finset.sum_congr rfl fun t _ ↦ by ring_nf
      have hfinal_eq : cur_r + (remaining + 1) = cur_r + 1 + remaining := by omega
      rw [hsum_range, hfinal_eq]
      linarith


/-- **Theorem 2** (`paper.md:45`): Let `μ` be a known product distribution (for `n ≥ 2, k ≥ 1`).
In the coordinator model, `entropyProtocol hk μ` is a zero-error deterministic protocol using at
most `2 * ⌈log₂ n⌉ + 2 = O(log n)` rounds, with expected communication cost at most
`35 * k^2 * n^(1 - 1/k) * (H(S) + 1)^(1/k) * log₂ n + 3 * k`. -/
theorem theorem2_entropy_protocol {n k : ℕ} (hn : 2 ≤ n) (hk : 0 < k) (μ : ProductDist n k) :
    (entropyProtocol hk μ).IsZeroError intersection ∧
    (entropyProtocol hk μ).HasRoundBound (2 * Nat.clog 2 n + 2) ∧
    (entropyProtocol hk μ).expectedCost μ.toPMF ≤
      35 * (k : ℝ) ^ 2 * (n : ℝ) ^ (1 - 1 / (k : ℝ)) *
        (intersectionEntropy μ.toPMF + 1) ^ (1 / (k : ℝ)) * Real.logb 2 n +
      3 * (k : ℝ) := by
  classical
  set R := Nat.clog 2 n
  have hspec : ∀ X : Input n k,
      (entropyProtocol hk μ).totalRounds X = 2 * R + 2 ∧
      (entropyProtocol hk μ).eval X = intersection X ∧
      (entropyProtocol hk μ).totalCost X =
        (∑ t ∈ Finset.range R, iterBroadcastCost hk μ t X) + finalStepCost hk μ R X := by
    intro X
    have h := entropyProtocolLoop_spec hk μ R 0 X (fun _ ↦ [])
      (fun _ ↦ rfl) (fun _ ↦ by funext i; exact Fin.elim0 i)
    simpa [entropyProtocol, CoordinatorProtocol.totalRounds_eq_roundsOn,
      CoordinatorProtocol.eval_eq_run, CoordinatorProtocol.totalCost_eq_commCost,
      runHist_zero] using h
  refine ⟨fun X ↦ (hspec X).2.1, fun X ↦ (hspec X).1.le, ?_⟩
  have hn_pos : (0 : ℝ) < n := by positivity
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hlog1 : 1 ≤ Real.logb 2 n := by
    rw [Real.le_logb_iff_rpow_le one_lt_two hn_pos]
    simpa using (show (2 : ℝ) ≤ n by exact_mod_cast hn)
  have hH_nn : 0 ≤ intersectionEntropy μ.toPMF := by
    rw [intersectionEntropy_eq]; exact entropy_nonneg _
  have hH1_ge : 1 ≤ (intersectionEntropy μ.toPMF + 1) ^ (1 / (k : ℝ)) :=
    Real.one_le_rpow (by linarith) (by positivity)
  have hH_le : (intersectionEntropy μ.toPMF) ^ (1 / (k : ℝ)) ≤
      (intersectionEntropy μ.toPMF + 1) ^ (1 / (k : ℝ)) :=
    Real.rpow_le_rpow hH_nn (by linarith) (by positivity)
  have hn_rpow_ge : 1 ≤ (n : ℝ) ^ (1 - 1 / (k : ℝ)) :=
    Real.one_le_rpow (by exact_mod_cast (show 1 ≤ n by omega))
      (by rw [sub_nonneg, div_le_one hk_pos]; exact_mod_cast hk)
  -- Split expected cost into the `R` broadcast iterations plus the final `Π_base` call.
  rw [CoordinatorProtocol.expectedCost_eq]
  have hcost_split :
      ∑ X : Input n k, (μ.toPMF X).toReal * ((entropyProtocol hk μ).totalCost X : ℝ) =
        (∑ r : Fin R, ∑ X : Input n k, (μ.toPMF X).toReal * (iterBroadcastCost hk μ r.val X : ℝ)) +
          ∑ X : Input n k, (μ.toPMF X).toReal * (finalStepCost hk μ R X : ℝ) := by
    have hpt : ∀ X : Input n k,
        ((entropyProtocol hk μ).totalCost X : ℝ) =
          (∑ r : Fin R, (iterBroadcastCost hk μ r.val X : ℝ)) + (finalStepCost hk μ R X : ℝ) := by
      intro X
      rw [(hspec X).2.2, Nat.cast_add, Nat.cast_sum, ← Fin.sum_univ_eq_sum_range]
    simp_rw [hpt, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    exact Finset.sum_comm
  rw [hcost_split]
  -- Bound Part 1: the `R` broadcast iterations via `iterBroadcastCost_cond_le` + Hölder +
  -- telescoping.
  have hpart1 :
      ∑ r : Fin R, ∑ X : Input n k, (μ.toPMF X).toReal * (iterBroadcastCost hk μ r.val X : ℝ) ≤
        24 * (k : ℝ) ^ 2 * (n : ℝ) ^ (1 - 1 / (k : ℝ)) *
          (intersectionEntropy μ.toPMF + 1) ^ (1 / (k : ℝ)) * Real.logb 2 n := by
    have hiter_le : ∀ r : Fin R,
        ∑ X : Input n k, (μ.toPMF X).toReal * (iterBroadcastCost hk μ r.val X : ℝ) ≤
          16 * (k : ℝ) ^ 2 * Real.logb 2 n *
            (∑ h : IterHist n k r.val,
              ((μ.toPMF.map (runHist hk μ r.val)) h).toReal *
                ((iterSubset hk μ r.val h).card : ℝ) ^ (1 - 1 / (k : ℝ)) *
                (entropy ((iterState hk μ r.val h).1.toPMF.map
                  (restrictIntersection (iterSubset hk μ r.val h)))) ^ (1 / (k : ℝ))) +
          4 * (k : ℝ) ^ 2 := by
      intro r
      have hdisint :
          ∑ X : Input n k, (μ.toPMF X).toReal * (iterBroadcastCost hk μ r.val X : ℝ) =
            ∑ h : IterHist n k r.val, ((μ.toPMF.map (runHist hk μ r.val)) h).toReal *
              ∑ X : Input n k,
                (conditionalSnd (μ.toPMF.map fun X ↦ (runHist hk μ r.val X, X)) h X).toReal *
                  (iterBroadcastCost hk μ r.val X : ℝ) := by
        have h1 := sum_conditionalSnd_map μ.toPMF (runHist hk μ r.val)
          (fun _ X ↦ (iterBroadcastCost hk μ r.val X : ℝ))
        rw [← sum_map_mul μ.toPMF (runHist hk μ r.val)
          (fun h ↦ ∑ X : Input n k,
            (conditionalSnd (μ.toPMF.map fun X ↦ (runHist hk μ r.val X, X)) h X).toReal *
              (iterBroadcastCost hk μ r.val X : ℝ))] at h1
        exact h1.symm
      rw [hdisint]
      have hterm : ∀ h : IterHist n k r.val,
          ((μ.toPMF.map (runHist hk μ r.val)) h).toReal *
            ∑ X : Input n k,
              (conditionalSnd (μ.toPMF.map fun X ↦ (runHist hk μ r.val X, X)) h X).toReal *
                (iterBroadcastCost hk μ r.val X : ℝ) ≤
          ((μ.toPMF.map (runHist hk μ r.val)) h).toReal *
            (16 * (k : ℝ) ^ 2 * Real.logb 2 n *
              ((iterSubset hk μ r.val h).card : ℝ) ^ (1 - 1 / (k : ℝ)) *
              (entropy ((iterState hk μ r.val h).1.toPMF.map
                (restrictIntersection (iterSubset hk μ r.val h)))) ^ (1 / (k : ℝ)) +
            4 * (k : ℝ) ^ 2) := by
        intro h
        by_cases hh : h ∈ (μ.toPMF.map (runHist hk μ r.val)).support
        · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          rw [conditionalSnd_runHist_eq hk μ r.val h hh]
          simpa only [iterSubset_eq] using iterBroadcastCost_cond_le hn hk μ r.val h hh
        · have hz : (μ.toPMF.map (runHist hk μ r.val)) h = 0 :=
            (PMF.apply_eq_zero_iff _ _).mpr hh
          simp [hz]
      calc
        _ ≤ ∑ h : IterHist n k r.val,
              ((μ.toPMF.map (runHist hk μ r.val)) h).toReal *
                (16 * (k : ℝ) ^ 2 * Real.logb 2 n *
                  ((iterSubset hk μ r.val h).card : ℝ) ^ (1 - 1 / (k : ℝ)) *
                  (entropy ((iterState hk μ r.val h).1.toPMF.map
                    (restrictIntersection (iterSubset hk μ r.val h)))) ^ (1 / (k : ℝ)) +
                4 * (k : ℝ) ^ 2) := Finset.sum_le_sum fun h _ ↦ hterm h
        _ = _ := by
              simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_toReal, one_mul]
              congr 1
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun h _ ↦ by ring
    -- Apply Hölder over `(r, X) : Fin R × Input n k` to bound the double sum.
    have hholder :
        ∑ r : Fin R, ∑ h : IterHist n k r.val,
            ((μ.toPMF.map (runHist hk μ r.val)) h).toReal *
              ((iterSubset hk μ r.val h).card : ℝ) ^ (1 - 1 / (k : ℝ)) *
              (entropy ((iterState hk μ r.val h).1.toPMF.map
                (restrictIntersection (iterSubset hk μ r.val h)))) ^ (1 / (k : ℝ)) ≤
          (n : ℝ) ^ (1 - 1 / (k : ℝ)) * (intersectionEntropy μ.toPMF) ^ (1 / (k : ℝ)) := by
      -- Rewrite each inner sum over `h` as an expectation over `X ~ μ.toPMF`.
      have hrew : ∀ r : Fin R,
          ∑ h : IterHist n k r.val,
              ((μ.toPMF.map (runHist hk μ r.val)) h).toReal *
                ((iterSubset hk μ r.val h).card : ℝ) ^ (1 - 1 / (k : ℝ)) *
                (entropy ((iterState hk μ r.val h).1.toPMF.map
                  (restrictIntersection (iterSubset hk μ r.val h)))) ^ (1 / (k : ℝ)) =
            ∑ X : Input n k, (μ.toPMF X).toReal *
              (((iterSubset hk μ r.val (runHist hk μ r.val X)).card : ℝ) ^ (1 - 1 / (k : ℝ)) *
                (entropy ((iterState hk μ r.val (runHist hk μ r.val X)).1.toPMF.map
                  (restrictIntersection (iterSubset hk μ r.val (runHist hk μ r.val X))))) ^
                    (1 / (k : ℝ))) := by
        intro r
        have h1 := sum_map_mul μ.toPMF (runHist hk μ r.val)
          (fun h ↦ ((iterSubset hk μ r.val h).card : ℝ) ^ (1 - 1 / (k : ℝ)) *
            (entropy ((iterState hk μ r.val h).1.toPMF.map
              (restrictIntersection (iterSubset hk μ r.val h)))) ^ (1 / (k : ℝ)))
        simpa only [mul_assoc] using h1
      simp_rw [hrew]
      rw [← Fintype.sum_prod_type']
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk) with h1 | hk2
      · -- Case `k = 1`: exponent `1 - 1/1 = 0`, `1/1 = 1`.
        subst h1
        simp only [Nat.cast_one, div_one, sub_self, Real.rpow_zero, one_mul, Real.rpow_one]
        rw [Fintype.sum_prod_type]
        have hrew2 : ∀ r : Fin R,
            ∑ X : Input n 1, (μ.toPMF X).toReal *
                entropy ((iterState hk μ r.val (runHist hk μ r.val X)).1.toPMF.map
                  (restrictIntersection (iterSubset hk μ r.val (runHist hk μ r.val X)))) =
              ∑ h : IterHist n 1 r.val,
                ((μ.toPMF.map (runHist hk μ r.val)) h).toReal *
                  entropy ((iterState hk μ r.val h).1.toPMF.map
                    (restrictIntersection (iterSubset hk μ r.val h))) := fun r ↦
          (sum_map_mul μ.toPMF (runHist hk μ r.val)
            (fun h ↦ entropy ((iterState hk μ r.val h).1.toPMF.map
              (restrictIntersection (iterSubset hk μ r.val h))))).symm
        simp_rw [hrew2]
        exact sum_iter_entropy_le hk μ R
      · -- Case `k ≥ 2`: Hölder with `p = k / (k - 1)` and `q = k`.
        have hk_gt1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast hk2
        let p : ℝ := (k : ℝ) / ((k : ℝ) - 1)
        let q : ℝ := (k : ℝ)
        have hconj : Real.HolderConjugate p q := by
          refine Real.holderConjugate_iff.mpr ⟨by
            rw [one_lt_div (by linarith : (0 : ℝ) < (k : ℝ) - 1)]
            linarith, ?_⟩
          have hne : (k : ℝ) - 1 ≠ 0 := by linarith
          simp only [p, q]
          field_simp [hk_pos.ne', hne]
          ring
        have hp_inv : 1 / p = 1 - 1 / (k : ℝ) := by
          simp only [p]
          field_simp [hk_pos.ne']
        let aF : Fin R × Input n k → ℝ := fun z ↦
          ((μ.toPMF z.2).toReal *
            ((iterSubset hk μ z.1.val (runHist hk μ z.1.val z.2)).card : ℝ)) ^ (1 / p)
        let bF : Fin R × Input n k → ℝ := fun z ↦
          ((μ.toPMF z.2).toReal *
            entropy ((iterState hk μ z.1.val (runHist hk μ z.1.val z.2)).1.toPMF.map
              (restrictIntersection (iterSubset hk μ z.1.val (runHist hk μ z.1.val z.2))))) ^
                (1 / q)
        have hprod_eq : ∀ z : Fin R × Input n k,
            (μ.toPMF z.2).toReal *
              (((iterSubset hk μ z.1.val (runHist hk μ z.1.val z.2)).card : ℝ) ^ (1 - 1 / (k : ℝ)) *
                (entropy ((iterState hk μ z.1.val (runHist hk μ z.1.val z.2)).1.toPMF.map
                  (restrictIntersection (iterSubset hk μ z.1.val (runHist hk μ z.1.val z.2))))) ^
                    (1 / (k : ℝ))) =
              aF z * bF z := by
          intro z
          simp only [aF, bF, q, hp_inv]
          rw [Real.mul_rpow ENNReal.toReal_nonneg (Nat.cast_nonneg _),
            Real.mul_rpow ENNReal.toReal_nonneg (entropy_nonneg _)]
          have hmu_pow :
              (μ.toPMF z.2).toReal ^ (1 - 1 / (k : ℝ)) * (μ.toPMF z.2).toReal ^ (1 / (k : ℝ)) =
                (μ.toPMF z.2).toReal := by
            by_cases hz : (μ.toPMF z.2).toReal = 0
            · have hp_pos : 0 < p := div_pos hk_pos (by linarith)
              rw [hz, Real.zero_rpow (by rw [← hp_inv]; positivity), zero_mul]
            · have hpos : 0 < (μ.toPMF z.2).toReal :=
                lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hz)
              rw [← Real.rpow_add hpos, sub_add_cancel, Real.rpow_one]
          calc
            (μ.toPMF z.2).toReal * _ =
                ((μ.toPMF z.2).toReal ^ (1 - 1 / (k : ℝ)) * (μ.toPMF z.2).toReal ^ (1 / (k : ℝ))) *
                  _ := by rw [hmu_pow]
            _ = _ := by ring
        simp_rw [hprod_eq]
        have hhold := Real.inner_le_Lp_mul_Lq Finset.univ aF bF hconj
        have hLp :
            (∑ z : Fin R × Input n k, |aF z| ^ p) ^ (1 / p) ≤ (n : ℝ) ^ (1 - 1 / (k : ℝ)) := by
          have hp_pos : 0 < p := div_pos hk_pos (by linarith)
          have hsum_eq :
              ∑ z : Fin R × Input n k, |aF z| ^ p =
                ∑ X : Input n k, (μ.toPMF X).toReal *
                  ∑ r : Fin R, ((iterSubset hk μ r.val (runHist hk μ r.val X)).card : ℝ) := by
            have hpt_a : ∀ z : Fin R × Input n k,
                |aF z| ^ p = (μ.toPMF z.2).toReal *
                  ((iterSubset hk μ z.1.val (runHist hk μ z.1.val z.2)).card : ℝ) := by
              intro z
              have hnn : 0 ≤ (μ.toPMF z.2).toReal *
                  ((iterSubset hk μ z.1.val (runHist hk μ z.1.val z.2)).card : ℝ) :=
                mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)
              simp only [aF, abs_of_nonneg (Real.rpow_nonneg hnn _), ← Real.rpow_mul hnn,
                one_div_mul_cancel hp_pos.ne', Real.rpow_one]
            simp_rw [hpt_a]
            rw [Fintype.sum_prod_type, Finset.sum_comm]
            exact Finset.sum_congr rfl fun X _ ↦ by
              dsimp only
              exact (Finset.mul_sum _ _ _).symm
          have hsum_le_n : ∑ z : Fin R × Input n k, |aF z| ^ p ≤ (n : ℝ) := by
            rw [hsum_eq]
            calc
              ∑ X : Input n k, (μ.toPMF X).toReal *
                  ∑ r : Fin R, ((iterSubset hk μ r.val (runHist hk μ r.val X)).card : ℝ)
                  ≤ ∑ X : Input n k, (μ.toPMF X).toReal * (n : ℝ) := by
                    refine Finset.sum_le_sum fun X _ ↦
                      mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
                    have hcard :
                        ∑ r : Fin R, (iterSubset hk μ r.val (runHist hk μ r.val X)).card ≤ n := by
                      rw [sum_iterSubset_card_le]
                      exact (Finset.card_le_univ _).trans (by simp)
                    exact_mod_cast hcard
              _ = (n : ℝ) := by rw [← Finset.sum_mul, sum_toReal, one_mul]
          rw [hp_inv]
          exact Real.rpow_le_rpow
            (Finset.sum_nonneg fun z _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
            hsum_le_n (by rw [← hp_inv]; positivity)
        have hLq :
            (∑ z : Fin R × Input n k, |bF z| ^ q) ^ (1 / q) ≤
              (intersectionEntropy μ.toPMF) ^ (1 / (k : ℝ)) := by
          have hsum_eq :
              ∑ z : Fin R × Input n k, |bF z| ^ q =
                ∑ r : Fin R, ∑ h : IterHist n k r.val,
                  ((μ.toPMF.map (runHist hk μ r.val)) h).toReal *
                    entropy ((iterState hk μ r.val h).1.toPMF.map
                      (restrictIntersection (iterSubset hk μ r.val h))) := by
            have hpt_b : ∀ z : Fin R × Input n k,
                |bF z| ^ q = (μ.toPMF z.2).toReal *
                  entropy ((iterState hk μ z.1.val (runHist hk μ z.1.val z.2)).1.toPMF.map
                    (restrictIntersection (iterSubset hk μ z.1.val (runHist hk μ z.1.val z.2))))
                      := by
              intro z
              have hnn : 0 ≤ (μ.toPMF z.2).toReal *
                  entropy ((iterState hk μ z.1.val (runHist hk μ z.1.val z.2)).1.toPMF.map
                    (restrictIntersection (iterSubset hk μ z.1.val (runHist hk μ z.1.val z.2)))) :=
                mul_nonneg ENNReal.toReal_nonneg (entropy_nonneg _)
              simp only [bF, q, abs_of_nonneg (Real.rpow_nonneg hnn _), ← Real.rpow_mul hnn,
                one_div_mul_cancel hk_pos.ne', Real.rpow_one]
            simp_rw [hpt_b]
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            exact (sum_map_mul μ.toPMF (runHist hk μ r.val)
              (fun h ↦ entropy ((iterState hk μ r.val h).1.toPMF.map
                (restrictIntersection (iterSubset hk μ r.val h))))).symm
          have hsum_le_H : ∑ z : Fin R × Input n k, |bF z| ^ q ≤ intersectionEntropy μ.toPMF := by
            rw [hsum_eq]
            exact sum_iter_entropy_le hk μ R
          exact Real.rpow_le_rpow
            (Finset.sum_nonneg fun z _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
            hsum_le_H (by positivity)
        exact hhold.trans (mul_le_mul hLp hLq (Real.rpow_nonneg
          (Finset.sum_nonneg fun z _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _)
          (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    have hR_le : (R : ℝ) ≤ 2 * Real.logb 2 n := by
      have hclog_pos : 0 < Nat.clog 2 n := Nat.clog_pos (by decide : 1 < 2) (by omega)
      have hpow_lt : 2 ^ (Nat.clog 2 n - 1) < n := by
        by_contra hle
        push Not at hle
        have h1 := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hle
        omega
      have hlog_ge : ((Nat.clog 2 n - 1 : ℕ) : ℝ) ≤ Real.logb 2 n := by
        rw [Real.le_logb_iff_rpow_le one_lt_two hn_pos]
        simpa [Real.rpow_natCast] using (show (2 : ℝ) ^ (Nat.clog 2 n - 1) ≤ n by
          exact_mod_cast hpow_lt.le)
      have hsub : ((Nat.clog 2 n - 1 : ℕ) : ℝ) = (Nat.clog 2 n : ℝ) - 1 := by
        simpa using Nat.cast_sub (R := ℝ) (Nat.succ_le_of_lt hclog_pos)
      change (Nat.clog 2 n : ℝ) ≤ 2 * Real.logb 2 n
      linarith [hlog_ge, hsub, hlog1]
    have hsum_iters :
        ∑ r : Fin R, ∑ X : Input n k, (μ.toPMF X).toReal * (iterBroadcastCost hk μ r.val X : ℝ) ≤
          16 * (k : ℝ) ^ 2 * Real.logb 2 n *
            ((n : ℝ) ^ (1 - 1 / (k : ℝ)) * (intersectionEntropy μ.toPMF) ^ (1 / (k : ℝ))) +
          (R : ℝ) * (4 * (k : ℝ) ^ 2) := by
      calc
        _ ≤ ∑ r : Fin R,
              (16 * (k : ℝ) ^ 2 * Real.logb 2 n *
                (∑ h : IterHist n k r.val,
                  ((μ.toPMF.map (runHist hk μ r.val)) h).toReal *
                    ((iterSubset hk μ r.val h).card : ℝ) ^ (1 - 1 / (k : ℝ)) *
                    (entropy ((iterState hk μ r.val h).1.toPMF.map
                      (restrictIntersection (iterSubset hk μ r.val h)))) ^ (1 / (k : ℝ))) +
              4 * (k : ℝ) ^ 2) := Finset.sum_le_sum fun r _ ↦ hiter_le r
        _ = 16 * (k : ℝ) ^ 2 * Real.logb 2 n *
              (∑ r : Fin R, ∑ h : IterHist n k r.val,
                ((μ.toPMF.map (runHist hk μ r.val)) h).toReal *
                  ((iterSubset hk μ r.val h).card : ℝ) ^ (1 - 1 / (k : ℝ)) *
                  (entropy ((iterState hk μ r.val h).1.toPMF.map
                    (restrictIntersection (iterSubset hk μ r.val h)))) ^ (1 / (k : ℝ))) +
              (R : ℝ) * (4 * (k : ℝ) ^ 2) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum]
              simp
        _ ≤ _ := by
              have hc : 0 ≤ 16 * (k : ℝ) ^ 2 * Real.logb 2 n := by positivity
              linarith [mul_le_mul_of_nonneg_left hholder hc]
    have hR_term :
        (R : ℝ) * (4 * (k : ℝ) ^ 2) ≤
          8 * (k : ℝ) ^ 2 * (n : ℝ) ^ (1 - 1 / (k : ℝ)) *
            (intersectionEntropy μ.toPMF + 1) ^ (1 / (k : ℝ)) * Real.logb 2 n := by
      have hprod1 : 1 ≤ (n : ℝ) ^ (1 - 1 / (k : ℝ)) *
          (intersectionEntropy μ.toPMF + 1) ^ (1 / (k : ℝ)) := by
        nlinarith [mul_le_mul hn_rpow_ge hH1_ge zero_le_one (by positivity)]
      have h1 : (R : ℝ) * (4 * (k : ℝ) ^ 2) ≤ 8 * (k : ℝ) ^ 2 * Real.logb 2 n := by nlinarith
      have h2 := mul_le_mul_of_nonneg_left hprod1 (show 0 ≤
        8 * (k : ℝ) ^ 2 * Real.logb 2 n by positivity)
      linarith
    have hmain_term :
        16 * (k : ℝ) ^ 2 * Real.logb 2 n *
            ((n : ℝ) ^ (1 - 1 / (k : ℝ)) * (intersectionEntropy μ.toPMF) ^ (1 / (k : ℝ))) ≤
          16 * (k : ℝ) ^ 2 * (n : ℝ) ^ (1 - 1 / (k : ℝ)) *
            (intersectionEntropy μ.toPMF + 1) ^ (1 / (k : ℝ)) * Real.logb 2 n := by
      have hc : 0 ≤ 16 * (k : ℝ) ^ 2 * Real.logb 2 n * (n : ℝ) ^ (1 - 1 / (k : ℝ)) := by positivity
      have hm := mul_le_mul_of_nonneg_left hH_le hc
      linarith
    linarith
  -- Bound Part 2: the final `Π_base` call via Claim 12 + Fact 4 + Hölder + Corollary 16.
  have hpart2 :
      ∑ X : Input n k, (μ.toPMF X).toReal * (finalStepCost hk μ R X : ℝ) ≤
        7 * (k : ℝ) ^ 2 * (n : ℝ) ^ (1 - 1 / (k : ℝ)) *
          (intersectionEntropy μ.toPMF + 1) ^ (1 / (k : ℝ)) * Real.logb 2 n +
        3 * (k : ℝ) := by
    have hdisint :
        ∑ X : Input n k, (μ.toPMF X).toReal * (finalStepCost hk μ R X : ℝ) =
          ∑ h : IterHist n k R, ((μ.toPMF.map (runHist hk μ R)) h).toReal *
            ∑ X : Input n k,
              (conditionalSnd (μ.toPMF.map fun X ↦ (runHist hk μ R X, X)) h X).toReal *
                (finalStepCost hk μ R X : ℝ) := by
      have h1 := sum_conditionalSnd_map μ.toPMF (runHist hk μ R)
        (fun _ X ↦ (finalStepCost hk μ R X : ℝ))
      rw [← sum_map_mul μ.toPMF (runHist hk μ R)
        (fun h ↦ ∑ X : Input n k,
          (conditionalSnd (μ.toPMF.map fun X ↦ (runHist hk μ R X, X)) h X).toReal *
            (finalStepCost hk μ R X : ℝ))] at h1
      exact h1.symm
    rw [hdisint]
    have hcond_final : ∀ h : IterHist n k R,
        h ∈ (μ.toPMF.map (runHist hk μ R)).support →
        ∑ X : Input n k,
            (conditionalSnd (μ.toPMF.map fun X ↦ (runHist hk μ R X, X)) h X).toReal *
              (finalStepCost hk μ R X : ℝ) ≤
          7 * (k : ℝ) * Real.logb 2 n *
            (∑ i : Fin n, (entropy ((iterState hk μ R h).1.toPMF.map
              fun X ↦ intersectionBit X i)) ^ (1 / (k : ℝ))) +
          3 * (k : ℝ) := by
      intro h hh
      have hcond := conditionalSnd_runHist_eq hk μ R h hh
      set ν := (iterState hk μ R h).1
      set rem := Finset.univ \ (iterState hk μ R h).2
      rw [hcond]
      have hsupp_eq : ∀ X ∈ ν.toPMF.support, runHist hk μ R X = h := by
        intro X hX
        rw [← hcond] at hX
        exact eq_of_mem_support_conditionalSnd_map μ.toPMF (runHist hk μ R)
          ((PMF.mem_support_iff _ _).mp hh) hX
      have hEq :
          ∑ X : Input n k, (ν.toPMF X).toReal * (finalStepCost hk μ R X : ℝ) =
            (baseProtocolOn hk rem (marginal ν)).expectedCost ν.toPMF := by
        rw [CoordinatorProtocol.expectedCost_eq]
        refine Finset.sum_congr rfl fun X _ ↦ ?_
        by_cases hX : X ∈ ν.toPMF.support
        · simp [finalStepCost_eq, hsupp_eq X hX, ν, rem]
        · have hz : ν.toPMF X = 0 := (PMF.apply_eq_zero_iff _ _).mpr hX
          simp [hz]
      rw [hEq]
      have h12 := claim12_baseProtocolOn_expectedCost hn hk rem ν le_rfl zero_lt_one le_rfl
        (isMarginalApprox_self ν)
      simp only [add_zero, sub_zero, div_one] at h12
      have hsum_le :
          ∑ i ∈ rem, min ((expectedIntersectionBit ν.toPMF i) ^ (1 / (k : ℝ)))
              ((1 - expectedIntersectionBit ν.toPMF i) ^ (1 / (k : ℝ))) ≤
            ∑ i : Fin n, (entropy (ν.toPMF.map fun X ↦ intersectionBit X i)) ^ (1 / (k : ℝ)) := by
        calc
          _ ≤ ∑ i : Fin n, min ((expectedIntersectionBit ν.toPMF i) ^ (1 / (k : ℝ)))
                ((1 - expectedIntersectionBit ν.toPMF i) ^ (1 / (k : ℝ))) :=
              Finset.sum_le_univ_sum_of_nonneg fun i ↦
                le_min (Real.rpow_nonneg (expectedIntersectionBit_nonneg _ _) _)
                  (Real.rpow_nonneg (sub_nonneg.mpr (expectedIntersectionBit_le_one _ _)) _)
          _ ≤ ∑ i : Fin n, (entropy (ν.toPMF.map fun X ↦ intersectionBit X i)) ^ (1 / (k : ℝ)) := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              have hmin_eq :
                  min ((expectedIntersectionBit ν.toPMF i) ^ (1 / (k : ℝ)))
                      ((1 - expectedIntersectionBit ν.toPMF i) ^ (1 / (k : ℝ))) =
                    (min (expectedIntersectionBit ν.toPMF i)
                      (1 - expectedIntersectionBit ν.toPMF i)) ^ (1 / (k : ℝ)) := by
                by_cases hcmp : expectedIntersectionBit ν.toPMF i ≤
                  1 - expectedIntersectionBit ν.toPMF i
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
      have hc : 0 ≤ 7 * (k : ℝ) * Real.logb 2 n := by positivity
      linarith [mul_le_mul_of_nonneg_left hsum_le hc]
    -- Average over `h` and apply Hölder + Corollary 16 to each coordinate `i : Fin n`.
    have hcoord_avg : ∀ i : Fin n,
        ∑ h : IterHist n k R, ((μ.toPMF.map (runHist hk μ R)) h).toReal *
            (entropy ((iterState hk μ R h).1.toPMF.map fun X ↦ intersectionBit X i)) ^
              (1 / (k : ℝ)) ≤
          (1 / (n : ℝ)) ^ (1 / (k : ℝ)) := by
      intro i
      -- Use Hölder with weights `p_h = (μ.map (runHist R) h).toReal`:
      -- `∑ p_h * e_h^(1/k) ≤ (∑ p_h)^(1 - 1/k) * (∑ p_h * e_h)^(1/k) = (H(S_i | Π_{<R}))^(1/k)`.
      have havg_ent :
          ∑ h : IterHist n k R, ((μ.toPMF.map (runHist hk μ R)) h).toReal *
              entropy ((iterState hk μ R h).1.toPMF.map fun X ↦ intersectionBit X i) =
            conditionalEntropy (μ.toPMF.map fun X ↦ (runHist hk μ R X, intersectionBit X i)) := by
        have hsplit := entropy_map_prodMk_eq_add_sum μ.toPMF (runHist hk μ R)
          (fun X ↦ intersectionBit X i)
        have hce :
            conditionalEntropy (μ.toPMF.map fun X ↦ (runHist hk μ R X, intersectionBit X i)) =
              ∑ h : IterHist n k R, ((μ.toPMF.map (runHist hk μ R)) h).toReal *
                entropy ((conditionalSnd (μ.toPMF.map fun X ↦ (runHist hk μ R X, X)) h).map
                  fun X ↦ intersectionBit X i) := by
          simp only [conditionalEntropy, PMF.map_comp, Function.comp_def] at *
          linarith
        rw [hce]
        refine Finset.sum_congr rfl fun h _ ↦ ?_
        by_cases hh : h ∈ (μ.toPMF.map (runHist hk μ R)).support
        · rw [conditionalSnd_runHist_eq hk μ R h hh]
        · have hz : (μ.toPMF.map (runHist hk μ R)) h = 0 := (PMF.apply_eq_zero_iff _ _).mpr hh
          simp [hz]
      have hcor16 := corollary16_entropy_final (by omega : 0 < n) hk μ i
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk) with h1 | hk2
      · subst h1
        simp only [Nat.cast_one, div_one, Real.rpow_one]
        rw [havg_ent]
        exact hcor16
      · have hk_gt1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast hk2
        let p : ℝ := (k : ℝ) / ((k : ℝ) - 1)
        let q : ℝ := (k : ℝ)
        have hconj : Real.HolderConjugate p q := by
          refine Real.holderConjugate_iff.mpr ⟨by
            rw [one_lt_div (by linarith : (0 : ℝ) < (k : ℝ) - 1)]; linarith, ?_⟩
          have hne : (k : ℝ) - 1 ≠ 0 := by linarith
          simp only [p, q]; field_simp [hk_pos.ne', hne]; ring
        have hp_inv : 1 / p = 1 - 1 / (k : ℝ) := by simp only [p]; field_simp [hk_pos.ne']
        have hp_pos : 0 < p := div_pos hk_pos (by linarith)
        let u : IterHist n k R → ℝ := fun h ↦ ((μ.toPMF.map (runHist hk μ R)) h).toReal ^ (1 / p)
        let v : IterHist n k R → ℝ := fun h ↦
          (((μ.toPMF.map (runHist hk μ R)) h).toReal *
            entropy ((iterState hk μ R h).1.toPMF.map fun X ↦ intersectionBit X i)) ^ (1 / q)
        have hprod_eq : ∀ h : IterHist n k R,
            ((μ.toPMF.map (runHist hk μ R)) h).toReal *
              (entropy ((iterState hk μ R h).1.toPMF.map fun X ↦ intersectionBit X i)) ^
                (1 / (k : ℝ)) = u h * v h := by
          intro h
          simp only [u, v, q, hp_inv]
          rw [Real.mul_rpow ENNReal.toReal_nonneg (entropy_nonneg _), ← mul_assoc]
          congr 1
          by_cases hz : ((μ.toPMF.map (runHist hk μ R)) h).toReal = 0
          · rw [hz, Real.zero_rpow (by rw [← hp_inv]; positivity), zero_mul]
          · have hpos : 0 < ((μ.toPMF.map (runHist hk μ R)) h).toReal :=
              lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hz)
            rw [← Real.rpow_add hpos, sub_add_cancel, Real.rpow_one]
        simp_rw [hprod_eq]
        have hhold := Real.inner_le_Lp_mul_Lq Finset.univ u v hconj
        have hLu : (∑ h : IterHist n k R, |u h| ^ p) ^ (1 / p) = 1 := by
          have hpt : ∀ h : IterHist n k R, |u h| ^ p =
            ((μ.toPMF.map (runHist hk μ R)) h).toReal := by
            intro h
            simp only [u, abs_of_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _),
              ← Real.rpow_mul ENNReal.toReal_nonneg, one_div_mul_cancel hp_pos.ne', Real.rpow_one]
          simp_rw [hpt, sum_toReal, Real.one_rpow]
        have hLv :
            (∑ h : IterHist n k R, |v h| ^ q) ^ (1 / q) ≤ (1 / (n : ℝ)) ^ (1 / (k : ℝ)) := by
          have hpt : ∀ h : IterHist n k R,
              |v h| ^ q = ((μ.toPMF.map (runHist hk μ R)) h).toReal *
                entropy ((iterState hk μ R h).1.toPMF.map fun X ↦ intersectionBit X i) := by
            intro h
            have hnn : 0 ≤ ((μ.toPMF.map (runHist hk μ R)) h).toReal *
                entropy ((iterState hk μ R h).1.toPMF.map fun X ↦ intersectionBit X i) :=
              mul_nonneg ENNReal.toReal_nonneg (entropy_nonneg _)
            simp only [v, q, abs_of_nonneg (Real.rpow_nonneg hnn _), ← Real.rpow_mul hnn,
              one_div_mul_cancel hk_pos.ne', Real.rpow_one]
          simp_rw [hpt, havg_ent]
          exact Real.rpow_le_rpow (conditionalEntropy_nonneg _) hcor16 (by positivity)
        rw [hLu, one_mul] at hhold
        exact hhold.trans hLv
    have hsum_final :
        ∑ h : IterHist n k R, ((μ.toPMF.map (runHist hk μ R)) h).toReal *
            ∑ X : Input n k,
              (conditionalSnd (μ.toPMF.map fun X ↦ (runHist hk μ R X, X)) h X).toReal *
                (finalStepCost hk μ R X : ℝ) ≤
          7 * (k : ℝ) * Real.logb 2 n * (n : ℝ) ^ (1 - 1 / (k : ℝ)) + 3 * (k : ℝ) := by
      calc
        _ ≤ ∑ h : IterHist n k R, ((μ.toPMF.map (runHist hk μ R)) h).toReal *
              (7 * (k : ℝ) * Real.logb 2 n *
                (∑ i : Fin n, (entropy ((iterState hk μ R h).1.toPMF.map
                  fun X ↦ intersectionBit X i)) ^ (1 / (k : ℝ))) +
              3 * (k : ℝ)) := by
              refine Finset.sum_le_sum fun h _ ↦ ?_
              by_cases hh : h ∈ (μ.toPMF.map (runHist hk μ R)).support
              · exact mul_le_mul_of_nonneg_left (hcond_final h hh) ENNReal.toReal_nonneg
              · have hz : (μ.toPMF.map (runHist hk μ R)) h = 0 :=
                  (PMF.apply_eq_zero_iff _ _).mpr hh
                simp [hz]
        _ = 7 * (k : ℝ) * Real.logb 2 n *
              (∑ i : Fin n, ∑ h : IterHist n k R, ((μ.toPMF.map (runHist hk μ R)) h).toReal *
                (entropy ((iterState hk μ R h).1.toPMF.map fun X ↦ intersectionBit X i)) ^
                  (1 / (k : ℝ))) +
              3 * (k : ℝ) := by
              simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_toReal, one_mul]
              congr 1
              calc
                ∑ h : IterHist n k R, ((μ.toPMF.map (runHist hk μ R)) h).toReal *
                    (7 * (k : ℝ) * Real.logb 2 n *
                      ∑ i : Fin n, (entropy ((iterState hk μ R h).1.toPMF.map
                        fun X ↦ intersectionBit X i)) ^ (1 / (k : ℝ)))
                  = ∑ h : IterHist n k R, ∑ i : Fin n,
                      (7 * (k : ℝ) * Real.logb 2 n) *
                        (((μ.toPMF.map (runHist hk μ R)) h).toReal *
                          (entropy ((iterState hk μ R h).1.toPMF.map
                            fun X ↦ intersectionBit X i)) ^ (1 / (k : ℝ))) := by
                      refine Finset.sum_congr rfl fun h _ ↦ ?_
                      rw [Finset.mul_sum, Finset.mul_sum]
                      exact Finset.sum_congr rfl fun i _ ↦ by ring
                _ = ∑ i : Fin n, ∑ h : IterHist n k R,
                      (7 * (k : ℝ) * Real.logb 2 n) *
                        (((μ.toPMF.map (runHist hk μ R)) h).toReal *
                          (entropy ((iterState hk μ R h).1.toPMF.map
                            fun X ↦ intersectionBit X i)) ^ (1 / (k : ℝ))) := Finset.sum_comm
                _ = _ := by
                      rw [Finset.mul_sum]
                      exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
        _ ≤ 7 * (k : ℝ) * Real.logb 2 n * (∑ _i : Fin n, (1 / (n : ℝ)) ^ (1 / (k : ℝ))) +
              3 * (k : ℝ) := by
              have hc : 0 ≤ 7 * (k : ℝ) * Real.logb 2 n := by positivity
              have hs : _ ≤ ∑ _i : Fin n, (1 / (n : ℝ)) ^ (1 / (k : ℝ)) :=
                Finset.sum_le_sum fun i _ ↦ hcoord_avg i
              linarith [mul_le_mul_of_nonneg_left hs hc]
        _ = 7 * (k : ℝ) * Real.logb 2 n * (n : ℝ) ^ (1 - 1 / (k : ℝ)) + 3 * (k : ℝ) := by
              congr 2
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                one_div, Real.inv_rpow hn_pos.le, ← Real.rpow_neg hn_pos.le]
              conv_lhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
              rw [← Real.rpow_add hn_pos, ← sub_eq_add_neg]
    have hupgrade :
        7 * (k : ℝ) * Real.logb 2 n * (n : ℝ) ^ (1 - 1 / (k : ℝ)) ≤
          7 * (k : ℝ) ^ 2 * (n : ℝ) ^ (1 - 1 / (k : ℝ)) *
            (intersectionEntropy μ.toPMF + 1) ^ (1 / (k : ℝ)) * Real.logb 2 n := by
      have hk_le_sq : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
      have h1 : 7 * (k : ℝ) * Real.logb 2 n * (n : ℝ) ^ (1 - 1 / (k : ℝ)) ≤
          7 * (k : ℝ) ^ 2 * Real.logb 2 n * (n : ℝ) ^ (1 - 1 / (k : ℝ)) := by
        have hnn : 0 ≤ 7 * Real.logb 2 n * (n : ℝ) ^ (1 - 1 / (k : ℝ)) := by positivity
        nlinarith
      have h2 := mul_le_mul_of_nonneg_left hH1_ge
        (show 0 ≤ 7 * (k : ℝ) ^ 2 * (n : ℝ) ^ (1 - 1 / (k : ℝ)) * Real.logb 2 n by positivity)
      linarith
    linarith
  have hmain_nn :
      0 ≤ (k : ℝ) ^ 2 * (n : ℝ) ^ (1 - 1 / (k : ℝ)) *
        (intersectionEntropy μ.toPMF + 1) ^ (1 / (k : ℝ)) * Real.logb 2 n := by
    positivity
  linarith


end Papers.lipics_icalp_2023_95
