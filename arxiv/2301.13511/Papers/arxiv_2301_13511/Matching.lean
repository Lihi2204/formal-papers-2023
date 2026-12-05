module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiyu Huang, "Privacy-Preserving Online
   Sharing Charging Pile Scheme with Different Needs Matching", arXiv:2301.13511,
   https://arxiv.org/abs/2301.13511, DOI: https://doi.org/10.5121/csit.2023.130212. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Papers.arxiv_2301_13511.CRTDecryption
public import Papers.arxiv_2301_13511.Paillier
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Data.ZMod.ValMinAbs

/-!
# Privacy-Preserving Charging Pile Matching Scheme (Sections 3.1–3.6)

Formalizes the shared charging pile system model (Section 3.1), encrypted request submission
(Section 3.2, Eqs. (6)–(7)), proxy-server homomorphic ciphertext processing (Section 3.3,
Eqs. (8)–(9)), cloud-server CRT decryption (Section 3.4, Eqs. (10)–(18)), distance/demand
filtering and matching index `W_ij` (Section 3.5, Eqs. (19)–(20)), greedy round-by-round
matching and parameter-optimized secret-key return (Section 3.6, Eqs. (21)–(23)) from Zhiyu Huang,
*Privacy-Preserving Online Sharing Charging Pile Scheme with Different Needs Matching*
(`arXiv:2301.13511`), under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2301_13511.EVBuyer`, `Papers.arxiv_2301_13511.ChargingPileSeller`:
  electric vehicle buyer and private charging pile seller profiles (Sections 3.1–3.2).
* `Papers.arxiv_2301_13511.euclideanDistance`, `Papers.arxiv_2301_13511.demandSum`,
  `Papers.arxiv_2301_13511.IsEligible`, `Papers.arxiv_2301_13511.matchingIndex`:
  distance (Eq. (19), repaired), 3-case binary demand sum, eligibility filter, and matching
  evaluation index `W_ij` (Eq. (20)).
* `Papers.arxiv_2301_13511.selectBestSeller`, `Papers.arxiv_2301_13511.greedyMatch`:
  minimum-`W_ij` seller selection and greedy round-by-round matching (Sections 3.5–3.6).
* `Papers.arxiv_2301_13511.encryptBuyer`, `Papers.arxiv_2301_13511.encryptSeller`,
  `Papers.arxiv_2301_13511.proxyProcess`, `Papers.arxiv_2301_13511.cloudDecryptCRT`:
  end-to-end encrypted protocol pipeline (Sections 3.2–3.4).

## Main results

* `Papers.arxiv_2301_13511.demandSum_cases`,
  `Papers.arxiv_2301_13511.demandSum_eq_zero_iff`,
  `Papers.arxiv_2301_13511.demandSum_eq_one_iff`,
  `Papers.arxiv_2301_13511.demandSum_eq_two_iff`: exact 3-case demand analysis (Section 3.5).
* `Papers.arxiv_2301_13511.greedyMatch_valid`,
  `Papers.arxiv_2301_13511.greedyMatch_card_le`: the greedy matching algorithm produces a valid
  injective eligible matching of size at most `min I J`, with every step selecting a minimum-`W_ij`
  remaining eligible seller.
* `Papers.arxiv_2301_13511.cloudDecryptCRT_proxyProcess_eq`,
  `Papers.arxiv_2301_13511.encrypted_eligibility_and_index_eq`: end-to-end correctness of the
  encrypted proxy + CRT cloud matching pipeline.
* `Papers.arxiv_2301_13511.result_return_decrypt_sk_and_counterparty`: correctness of the
  Section 3.6 result-return protocol (Eqs. (21)–(23)).
* `Papers.arxiv_2301_13511.distance_formula_typo_counterexample`: counterexample documenting
  the typographical repetition `d_x ^ 2 + d_x ^ 2` in Equation (19) (line 178).
-/

public section

namespace Papers.arxiv_2301_13511

/-! ### System Model: Buyers and Charging Pile Sellers (Sections 3.1–3.2) -/

/-- An electric vehicle (EV) buyer profile with `numDemands` binary auxiliary demands
(Sections 3.1–3.2, 3.5): location `(x, y)`, proposed base price, maximum acceptable distance
`maxDist`, binary demand flags `demand`, proposed demand prices `demandPrice`, and preference
weights `(weightDist, weightPrice, weightDemand)`. -/
@[ext]
structure EVBuyer (numDemands : ℕ) where
  /-- Location `x`-coordinate `x_i`. -/
  x : ℤ
  /-- Location `y`-coordinate `y_i`. -/
  y : ℤ
  /-- Proposed charging base price `r_i`. -/
  price : ℤ
  /-- Maximum acceptable Euclidean distance `d_{i,max}`. -/
  maxDist : ℝ
  /-- Binary auxiliary demand requirements `α_{i,d} ∈ {0, 1}`. -/
  demand : Fin numDemands → Bool
  /-- Proposed prices for auxiliary demands `r_{α_{i,d}}`. -/
  demandPrice : Fin numDemands → ℤ
  /-- Preference weight `w_{d_i}` for distance. -/
  weightDist : ℝ
  /-- Preference weight `w_{r_i}` for base price difference. -/
  weightPrice : ℝ
  /-- Preference weights `w_{α_{i,d}}` for auxiliary demand price differences. -/
  weightDemand : Fin numDemands → ℝ

/-- A private charging pile (PCP) seller profile with `numDemands` binary auxiliary capabilities
(Sections 3.1–3.2, 3.5): location `(x, y)`, base price, binary demand supply flags `demand`,
and demand prices `demandPrice`. -/
@[ext]
structure ChargingPileSeller (numDemands : ℕ) where
  /-- Location `x`-coordinate `x_j`. -/
  x : ℤ
  /-- Location `y`-coordinate `y_j`. -/
  y : ℤ
  /-- Offered charging base price `r_j`. -/
  price : ℤ
  /-- Binary auxiliary demand capabilities `α_{j,d} ∈ {0, 1}`. -/
  demand : Fin numDemands → Bool
  /-- Offered prices for auxiliary demands `r_{α_{j,d}}`. -/
  demandPrice : Fin numDemands → ℤ

/-! ### Distance, Demand Analysis, Eligibility, and Matching Index (Section 3.5) -/

/-- Euclidean distance between two grid points with coordinate differences `(dx, dy)` (repaired
Equation (19): `√(dx ^ 2 + dy ^ 2)`). -/
@[expose] noncomputable def euclideanDistance (dx dy : ℤ) : ℝ :=
  Real.sqrt ((dx : ℝ) ^ 2 + (dy : ℝ) ^ 2)

/-- Euclidean distance is always nonnegative. -/
theorem euclideanDistance_nonneg (dx dy : ℤ) : 0 ≤ euclideanDistance dx dy :=
  Real.sqrt_nonneg _

/-- Euclidean distance is symmetric under negating coordinate differences. -/
theorem euclideanDistance_neg (dx dy : ℤ) :
    euclideanDistance (-dx) (-dy) = euclideanDistance dx dy := by
  unfold euclideanDistance
  simp only [Int.cast_neg, neg_sq]

/-- Equal squared displacements yield equal Euclidean distances. -/
theorem euclideanDistance_eq_of_sq_add_sq_eq {dx₁ dy₁ dx₂ dy₂ : ℤ}
    (h : dx₁ ^ 2 + dy₁ ^ 2 = dx₂ ^ 2 + dy₂ ^ 2) :
    euclideanDistance dx₁ dy₁ = euclideanDistance dx₂ dy₂ := by
  unfold euclideanDistance
  congr 1
  exact_mod_cast h

/-- If `d ≥ 0` and `dx ^ 2 + dy ^ 2 = d ^ 2`, then `euclideanDistance dx dy = d`. -/
theorem euclideanDistance_eq_of_sq_eq {dx dy : ℤ} {d : ℝ} (hd : 0 ≤ d)
    (h : (dx : ℝ) ^ 2 + (dy : ℝ) ^ 2 = d ^ 2) :
    euclideanDistance dx dy = d := by
  unfold euclideanDistance
  rw [h, Real.sqrt_sq hd]

/-- If `d > 0` and `dx ^ 2 + dy ^ 2 < d ^ 2`, then `euclideanDistance dx dy < d`. -/
theorem euclideanDistance_lt_of_sq_lt {dx dy : ℤ} {d : ℝ} (hd : 0 < d)
    (h : (dx : ℝ) ^ 2 + (dy : ℝ) ^ 2 < d ^ 2) :
    euclideanDistance dx dy < d := by
  unfold euclideanDistance
  exact (Real.sqrt_lt' hd).mpr h

/-- **Counterexample to literal Equation (19) typo (Section 3.5, line 178)**: the source writes
`√(d_{x_ij} ^ 2 + d_{x_ij} ^ 2)` instead of `√(d_{x_ij} ^ 2 + d_{y_ij} ^ 2)`. At coordinate
differences `dx = 0`, `dy = 3`, the literal expression evaluates to `0` whereas the true Euclidean
distance is `3`. -/
theorem distance_formula_typo_counterexample :
    Real.sqrt (((0 : ℤ) : ℝ) ^ 2 + ((0 : ℤ) : ℝ) ^ 2) ≠ euclideanDistance 0 3 := by
  unfold euclideanDistance
  have hpos : (0 : ℝ) < Real.sqrt 9 := Real.sqrt_pos.mpr (by norm_num)
  norm_num
  linarith

/-- Homomorphically computed demand sum `a_{α_{ij}} = α_i + α_j ∈ {0, 1, 2}` for a pair of binary
demand indicators (Section 3.5). -/
@[expose] def demandSum (a b : Bool) : ℕ :=
  a.toNat + b.toNat

/-- **Three-case demand partition (Section 3.5, Cases 1–3)**: `a_{α_{ij}}` takes only the values
`0`, `1`, or `2`. -/
theorem demandSum_cases (a b : Bool) :
    demandSum a b = 0 ∨ demandSum a b = 1 ∨ demandSum a b = 2 := by
  cases a <;> cases b <;> decide

/-- **Case 1 (Section 3.5, line 185)**: `a_{α_{ij}} = 0` iff neither buyer nor seller has the
demand. -/
theorem demandSum_eq_zero_iff (a b : Bool) :
    demandSum a b = 0 ↔ a = false ∧ b = false := by
  cases a <;> cases b <;> decide

/-- **Case 2 (Section 3.5, line 187)**: `a_{α_{ij}} = 1` iff exactly one of buyer or seller has
the demand. -/
theorem demandSum_eq_one_iff (a b : Bool) :
    demandSum a b = 1 ↔ a ≠ b := by
  cases a <;> cases b <;> decide

/-- **Case 3 (Section 3.5, line 189)**: `a_{α_{ij}} = 2` iff both buyer and seller have the
demand. -/
theorem demandSum_eq_two_iff (a b : Bool) :
    demandSum a b = 2 ↔ a = true ∧ b = true := by
  cases a <;> cases b <;> decide

/-- Combined eligibility condition for matching buyer `b` with seller `s` (Section 3.5,
lines 181–190): Euclidean distance strictly below `b.maxDist`, and for every demand attribute `d`,
both buyer and seller have the demand (`demandSum = 2`, Case 3) with positive demand price
difference `0 < b.demandPrice d - s.demandPrice d` (Case 3(ii)). -/
def IsEligible {numDemands : ℕ} (b : EVBuyer numDemands)
    (s : ChargingPileSeller numDemands) : Prop :=
  euclideanDistance (b.x - s.x) (b.y - s.y) < b.maxDist ∧
    ∀ d : Fin numDemands,
      demandSum (b.demand d) (s.demand d) = 2 ∧ 0 < b.demandPrice d - s.demandPrice d

/-- Characterization of `IsEligible` in terms of distance, demand flags, and demand prices. -/
theorem isEligible_iff {numDemands : ℕ} (b : EVBuyer numDemands)
    (s : ChargingPileSeller numDemands) :
    IsEligible b s ↔
      euclideanDistance (b.x - s.x) (b.y - s.y) < b.maxDist ∧
        ∀ d : Fin numDemands,
          (b.demand d = true ∧ s.demand d = true) ∧ s.demandPrice d < b.demandPrice d := by
  unfold IsEligible
  constructor
  · rintro ⟨hd, hall⟩
    exact ⟨hd, fun d => by
      have ⟨hsum, hpos⟩ := hall d
      exact ⟨(demandSum_eq_two_iff _ _).mp hsum, by omega⟩⟩
  · rintro ⟨hd, hall⟩
    exact ⟨hd, fun d => by
      have ⟨hboth, hlt⟩ := hall d
      exact ⟨(demandSum_eq_two_iff _ _).mpr hboth, by omega⟩⟩

/-- **Equation (20) (matching evaluation index `W_{ij}`)**:
`W_{ij} = d_{d_{ij}} * w_{d_i} + d_{r_{ij}} * w_{r_i} + ∑_d d_{α_{ijd}} * w_{α_{ijd}}`. -/
@[expose] noncomputable def matchingIndex {numDemands : ℕ} (b : EVBuyer numDemands)
    (s : ChargingPileSeller numDemands) : ℝ :=
  euclideanDistance (b.x - s.x) (b.y - s.y) * b.weightDist +
    ((b.price - s.price : ℤ) : ℝ) * b.weightPrice +
    ∑ d : Fin numDemands, ((b.demandPrice d - s.demandPrice d : ℤ) : ℝ) * b.weightDemand d

/-- Expansion of the matching evaluation index `W_{ij}` (Equation (20)). -/
theorem matchingIndex_eq_weighted_sum {numDemands : ℕ} (b : EVBuyer numDemands)
    (s : ChargingPileSeller numDemands) :
    matchingIndex b s =
      euclideanDistance (b.x - s.x) (b.y - s.y) * b.weightDist +
        ((b.price - s.price : ℤ) : ℝ) * b.weightPrice +
        ∑ d : Fin numDemands,
          ((b.demandPrice d - s.demandPrice d : ℤ) : ℝ) * b.weightDemand d :=
  rfl

/-! ### Greedy Minimum-Index Matching Algorithm (Sections 3.5–3.6) -/

/-- Select an eligible seller from `avail` minimizing the matching index `W_{ij}` for buyer `b`,
or `none` if no seller in `avail` is eligible (Section 3.5, line 198). -/
noncomputable def selectBestSeller {numDemands numSellers : ℕ} (b : EVBuyer numDemands)
    (sellers : Fin numSellers → ChargingPileSeller numDemands)
    (avail : Finset (Fin numSellers)) : Option (Fin numSellers) :=
  let _ := Classical.decPred (fun j : Fin numSellers ↦ IsEligible b (sellers j))
  let elig := avail.filter (fun j ↦ IsEligible b (sellers j))
  if h : elig.Nonempty then
    some (Finset.exists_min_image elig (fun j ↦ matchingIndex b (sellers j)) h).choose
  else
    none

/-- `selectBestSeller` returns `none` iff no available seller is eligible for buyer `b`. -/
theorem selectBestSeller_eq_none_iff {numDemands numSellers : ℕ} (b : EVBuyer numDemands)
    (sellers : Fin numSellers → ChargingPileSeller numDemands)
    (avail : Finset (Fin numSellers)) :
    selectBestSeller b sellers avail = none ↔ ∀ j ∈ avail, ¬ IsEligible b (sellers j) := by
  classical
  unfold selectBestSeller
  dsimp only
  split_ifs with h
  · constructor
    · intro hEq; cases hEq
    · intro hall
      obtain ⟨j, hj⟩ := h
      rw [Finset.mem_filter] at hj
      exact absurd hj.2 (hall j hj.1)
  · constructor
    · intro _ j hj helig
      exact h ⟨j, Finset.mem_filter.mpr ⟨hj, helig⟩⟩
    · intro _; rfl

/-- If `selectBestSeller` returns `some j`, then `j` belongs to `avail`, is eligible for `b`,
and minimizes `matchingIndex b (sellers ·)` over all eligible sellers in `avail`. -/
theorem selectBestSeller_some_spec {numDemands numSellers : ℕ} {b : EVBuyer numDemands}
    {sellers : Fin numSellers → ChargingPileSeller numDemands}
    {avail : Finset (Fin numSellers)} {j : Fin numSellers}
    (hsel : selectBestSeller b sellers avail = some j) :
    j ∈ avail ∧ IsEligible b (sellers j) ∧
      ∀ j' ∈ avail, IsEligible b (sellers j') →
        matchingIndex b (sellers j) ≤ matchingIndex b (sellers j') := by
  classical
  unfold selectBestSeller at hsel
  dsimp only at hsel
  split_ifs at hsel with h
  have hj_eq : (Finset.exists_min_image (avail.filter fun j ↦ IsEligible b (sellers j))
      (fun j ↦ matchingIndex b (sellers j)) h).choose = j := Option.some.inj hsel
  have hspec := (Finset.exists_min_image (avail.filter fun j ↦ IsEligible b (sellers j))
    (fun j ↦ matchingIndex b (sellers j)) h).choose_spec
  rw [hj_eq] at hspec
  obtain ⟨hj_mem, hj_min⟩ := hspec
  rw [Finset.mem_filter] at hj_mem
  exact ⟨hj_mem.1, hj_mem.2, fun j' hj' helig' =>
    hj_min j' (Finset.mem_filter.mpr ⟨hj', helig'⟩)⟩

/-- Recursive round-by-round matching over a list of buyers (Section 3.6, line 220): match each
buyer to a minimum-`W_ij` remaining eligible seller and remove that seller from `avail`. -/
noncomputable def greedyMatchList {numDemands numBuyers numSellers : ℕ}
    (buyers : Fin numBuyers → EVBuyer numDemands)
    (sellers : Fin numSellers → ChargingPileSeller numDemands) :
    List (Fin numBuyers) → Finset (Fin numSellers) → List (Fin numBuyers × Fin numSellers)
  | [], _ => []
  | i :: rest, avail =>
    match selectBestSeller (buyers i) sellers avail with
    | none => greedyMatchList buyers sellers rest avail
    | some j => (i, j) :: greedyMatchList buyers sellers rest (avail.erase j)

/-- Full greedy round-by-round matching across all `numBuyers` buyers and `numSellers` sellers
(Section 3.6, line 220). -/
noncomputable def greedyMatch {numDemands numBuyers numSellers : ℕ}
    (buyers : Fin numBuyers → EVBuyer numDemands)
    (sellers : Fin numSellers → ChargingPileSeller numDemands) :
    List (Fin numBuyers × Fin numSellers) :=
  greedyMatchList buyers sellers (List.finRange numBuyers) Finset.univ

/-- Every pair produced by `greedyMatchList` draws its buyer from `l` and its seller from
`avail`, and satisfies `IsEligible`. -/
theorem greedyMatchList_mem_spec {numDemands numBuyers numSellers : ℕ}
    (buyers : Fin numBuyers → EVBuyer numDemands)
    (sellers : Fin numSellers → ChargingPileSeller numDemands)
    (l : List (Fin numBuyers)) (avail : Finset (Fin numSellers)) :
    ∀ p ∈ greedyMatchList buyers sellers l avail,
      p.1 ∈ l ∧ p.2 ∈ avail ∧ IsEligible (buyers p.1) (sellers p.2) := by
  induction l generalizing avail with
  | nil =>
    intro p hp
    cases hp
  | cons i rest ih =>
    intro p hp
    unfold greedyMatchList at hp
    cases hsel : selectBestSeller (buyers i) sellers avail with
    | none =>
      rw [hsel] at hp
      obtain ⟨h1, h2, h3⟩ := ih avail p hp
      exact ⟨List.mem_cons_of_mem i h1, h2, h3⟩
    | some j =>
      rw [hsel] at hp
      obtain ⟨hj_mem, hj_elig, _⟩ := selectBestSeller_some_spec hsel
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact ⟨List.mem_cons_self, hj_mem, hj_elig⟩
      · obtain ⟨h1, h2, h3⟩ := ih (avail.erase j) p hp'
        exact ⟨List.mem_cons_of_mem i h1, Finset.mem_of_mem_erase h2, h3⟩

/-- No buyer appears more than once in `greedyMatchList` when the input buyer list has no
duplicates. -/
theorem greedyMatchList_buyers_nodup {numDemands numBuyers numSellers : ℕ}
    (buyers : Fin numBuyers → EVBuyer numDemands)
    (sellers : Fin numSellers → ChargingPileSeller numDemands)
    {l : List (Fin numBuyers)} (hl : l.Nodup) (avail : Finset (Fin numSellers)) :
    ((greedyMatchList buyers sellers l avail).map Prod.fst).Nodup := by
  induction l generalizing avail with
  | nil => exact List.nodup_nil
  | cons i rest ih =>
    obtain ⟨hi_not_mem, hrest⟩ := List.nodup_cons.mp hl
    unfold greedyMatchList
    cases hsel : selectBestSeller (buyers i) sellers avail with
    | none => exact ih hrest avail
    | some j =>
      rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih hrest (avail.erase j)⟩
      intro hmem
      rw [List.mem_map] at hmem
      obtain ⟨p, hp_mem, hp_fst⟩ := hmem
      have h1 := (greedyMatchList_mem_spec buyers sellers rest (avail.erase j) p hp_mem).1
      rw [hp_fst] at h1
      exact hi_not_mem h1

/-- No seller is assigned to more than one buyer in `greedyMatchList` (Section 3.6 seller
elimination invariant). -/
theorem greedyMatchList_sellers_nodup {numDemands numBuyers numSellers : ℕ}
    (buyers : Fin numBuyers → EVBuyer numDemands)
    (sellers : Fin numSellers → ChargingPileSeller numDemands)
    (l : List (Fin numBuyers)) (avail : Finset (Fin numSellers)) :
    ((greedyMatchList buyers sellers l avail).map Prod.snd).Nodup := by
  induction l generalizing avail with
  | nil => exact List.nodup_nil
  | cons i rest ih =>
    unfold greedyMatchList
    cases hsel : selectBestSeller (buyers i) sellers avail with
    | none => exact ih avail
    | some j =>
      rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih (avail.erase j)⟩
      intro hmem
      rw [List.mem_map] at hmem
      obtain ⟨p, hp_mem, hp_snd⟩ := hmem
      have h2 := (greedyMatchList_mem_spec buyers sellers rest (avail.erase j) p hp_mem).2.1
      rw [hp_snd] at h2
      exact (Finset.mem_erase.mp h2).1 rfl

/-- Cardinality bound: `greedyMatchList` produces at most `min l.length avail.card` matches. -/
theorem greedyMatchList_length_le {numDemands numBuyers numSellers : ℕ}
    (buyers : Fin numBuyers → EVBuyer numDemands)
    (sellers : Fin numSellers → ChargingPileSeller numDemands)
    (l : List (Fin numBuyers)) (avail : Finset (Fin numSellers)) :
    (greedyMatchList buyers sellers l avail).length ≤ min l.length avail.card := by
  induction l generalizing avail with
  | nil => simp [greedyMatchList]
  | cons i rest ih =>
    unfold greedyMatchList
    cases hsel : selectBestSeller (buyers i) sellers avail with
    | none =>
      have hrec := ih avail
      simp only [List.length_cons, le_min_iff] at hrec ⊢
      exact ⟨Nat.le_succ_of_le hrec.1, hrec.2⟩
    | some j =>
      have hj_mem := (selectBestSeller_some_spec hsel).1
      have hrec := ih (avail.erase j)
      have hcard : (avail.erase j).card + 1 = avail.card := Finset.card_erase_add_one hj_mem
      simp only [List.length_cons, le_min_iff] at hrec ⊢
      exact ⟨Nat.succ_le_succ hrec.1, by omega⟩

/-- **Validity of greedy charging-pile matching (Sections 3.5–3.6)**: `greedyMatch` outputs a
one-to-one partial matching (no duplicate buyers or sellers) in which every matched pair `(i, j)`
satisfies the distance and demand eligibility constraints `IsEligible`. -/
theorem greedyMatch_valid {numDemands numBuyers numSellers : ℕ}
    (buyers : Fin numBuyers → EVBuyer numDemands)
    (sellers : Fin numSellers → ChargingPileSeller numDemands) :
    (∀ p ∈ greedyMatch buyers sellers, IsEligible (buyers p.1) (sellers p.2)) ∧
      ((greedyMatch buyers sellers).map Prod.fst).Nodup ∧
      ((greedyMatch buyers sellers).map Prod.snd).Nodup := by
  unfold greedyMatch
  refine ⟨fun p hp => (greedyMatchList_mem_spec buyers sellers _ _ p hp).2.2,
    greedyMatchList_buyers_nodup buyers sellers (List.nodup_finRange numBuyers) Finset.univ,
    greedyMatchList_sellers_nodup buyers sellers (List.finRange numBuyers) Finset.univ⟩

/-- The total number of matched pairs is at most `min numBuyers numSellers`. -/
theorem greedyMatch_card_le {numDemands numBuyers numSellers : ℕ}
    (buyers : Fin numBuyers → EVBuyer numDemands)
    (sellers : Fin numSellers → ChargingPileSeller numDemands) :
    (greedyMatch buyers sellers).length ≤ min numBuyers numSellers := by
  unfold greedyMatch
  have h := greedyMatchList_length_le buyers sellers (List.finRange numBuyers) Finset.univ
  simpa only [List.length_finRange, Finset.card_univ, Fintype.card_fin] using h

/-- **Per-round minimum-`W_ij` optimality of `greedyMatchList`**: the `idx`-th matched pair
`(i, j)` achieves the minimum matching index `W_{ij}` over all eligible sellers in `avail`
that were not already assigned in an earlier round `idx' < idx`. -/
theorem greedyMatchList_round_optimal {numDemands numBuyers numSellers : ℕ}
    (buyers : Fin numBuyers → EVBuyer numDemands)
    (sellers : Fin numSellers → ChargingPileSeller numDemands)
    (l : List (Fin numBuyers)) (avail : Finset (Fin numSellers)) :
    ∀ (idx : ℕ) (hidx : idx < (greedyMatchList buyers sellers l avail).length)
      (j' : Fin numSellers), j' ∈ avail →
      (∀ idx' (hidx' : idx' < idx),
        ((greedyMatchList buyers sellers l avail)[idx']'(lt_trans hidx' hidx)).2 ≠ j') →
      IsEligible (buyers (greedyMatchList buyers sellers l avail)[idx].1) (sellers j') →
      matchingIndex (buyers (greedyMatchList buyers sellers l avail)[idx].1)
          (sellers (greedyMatchList buyers sellers l avail)[idx].2) ≤
        matchingIndex (buyers (greedyMatchList buyers sellers l avail)[idx].1) (sellers j') := by
  induction l generalizing avail with
  | nil =>
    intro idx hidx
    simp [greedyMatchList] at hidx
  | cons i rest ih =>
    intro idx hidx
    have hcons : greedyMatchList buyers sellers (i :: rest) avail =
        match selectBestSeller (buyers i) sellers avail with
        | none => greedyMatchList buyers sellers rest avail
        | some j => (i, j) :: greedyMatchList buyers sellers rest (avail.erase j) := rfl
    cases hsel : selectBestSeller (buyers i) sellers avail with
    | none =>
      have heq : greedyMatchList buyers sellers (i :: rest) avail =
          greedyMatchList buyers sellers rest avail := by
        rw [hcons, hsel]
      revert hidx
      rw [heq]
      intro hidx
      exact ih avail idx hidx
    | some j =>
      have heq : greedyMatchList buyers sellers (i :: rest) avail =
          (i, j) :: greedyMatchList buyers sellers rest (avail.erase j) := by
        rw [hcons, hsel]
      obtain ⟨_, _, hmin⟩ := selectBestSeller_some_spec hsel
      revert hidx
      rw [heq]
      intro hidx
      cases idx with
      | zero =>
        intro j' hj' _ helig'
        exact hmin j' hj' helig'
      | succ m =>
        intro j' hj' hprev helig'
        have hj_ne : j' ≠ j := Ne.symm (hprev 0 (Nat.zero_lt_succ m))
        have hj'_erase : j' ∈ avail.erase j := Finset.mem_erase.mpr ⟨hj_ne, hj'⟩
        have hm : m < (greedyMatchList buyers sellers rest (avail.erase j)).length := by
          simp only [List.length_cons] at hidx
          omega
        have hprev' : ∀ idx' (hidx' : idx' < m),
            ((greedyMatchList buyers sellers rest (avail.erase j))[idx']'(lt_trans hidx' hm)).2 ≠
              j' := fun idx' hidx' =>
          hprev (idx' + 1) (Nat.succ_lt_succ hidx')
        exact ih (avail.erase j) m hm j' hj'_erase hprev' helig'

/-- **Per-round minimum-`W_ij` optimality of `greedyMatch` (Sections 3.5–3.6)**: every matched
pair `(i, j)` in `greedyMatch` attains the minimum matching index `W_{ij}` over all eligible
sellers not already consumed in an earlier round. -/
theorem greedyMatch_round_optimal {numDemands numBuyers numSellers : ℕ}
    (buyers : Fin numBuyers → EVBuyer numDemands)
    (sellers : Fin numSellers → ChargingPileSeller numDemands) :
    ∀ (idx : ℕ) (hidx : idx < (greedyMatch buyers sellers).length)
      (j' : Fin numSellers),
      (∀ idx' (hidx' : idx' < idx),
        ((greedyMatch buyers sellers)[idx']'(lt_trans hidx' hidx)).2 ≠ j') →
      IsEligible (buyers (greedyMatch buyers sellers)[idx].1) (sellers j') →
      matchingIndex (buyers (greedyMatch buyers sellers)[idx].1)
          (sellers (greedyMatch buyers sellers)[idx].2) ≤
        matchingIndex (buyers (greedyMatch buyers sellers)[idx].1) (sellers j') := by
  intro idx hidx j' hprev helig'
  exact greedyMatchList_round_optimal buyers sellers (List.finRange numBuyers) Finset.univ
    idx hidx j' (Finset.mem_univ j') hprev helig'

/-- Auxiliary saturation lemma for `greedyMatchList`: if a subset `pool ⊆ avail` of at least
`l.length` sellers are all eligible for every buyer in `l`, then every buyer in `l` is matched. -/
private theorem greedyMatchList_length_eq_of_eligible_pool {numDemands numBuyers numSellers : ℕ}
    (buyers : Fin numBuyers → EVBuyer numDemands)
    (sellers : Fin numSellers → ChargingPileSeller numDemands)
    (l : List (Fin numBuyers)) (avail pool : Finset (Fin numSellers))
    (hsub : pool ⊆ avail) (hcard : l.length ≤ pool.card)
    (helig : ∀ i ∈ l, ∀ j ∈ pool, IsEligible (buyers i) (sellers j)) :
    (greedyMatchList buyers sellers l avail).length = l.length := by
  induction l generalizing avail pool with
  | nil => rfl
  | cons i rest ih =>
    have hpool_ne : pool.Nonempty := Finset.card_pos.mp (by
      simp only [List.length_cons] at hcard; omega)
    obtain ⟨s0, hs0⟩ := hpool_ne
    have hsel_ne : selectBestSeller (buyers i) sellers avail ≠ none := by
      intro hnone
      exact (selectBestSeller_eq_none_iff _ _ _).mp hnone s0 (hsub hs0)
        (helig i List.mem_cons_self s0 hs0)
    unfold greedyMatchList
    cases hsel : selectBestSeller (buyers i) sellers avail with
    | none => exact absurd hsel hsel_ne
    | some j =>
      simp only [List.length_cons]
      have hsub' : pool.erase j ⊆ avail.erase j := Finset.erase_subset_erase j hsub
      have hcard' : rest.length ≤ (pool.erase j).card := by
        have hle := Finset.pred_card_le_card_erase (s := pool) (a := j)
        simp only [List.length_cons] at hcard
        omega
      have helig' : ∀ i' ∈ rest, ∀ j' ∈ pool.erase j, IsEligible (buyers i') (sellers j') :=
        fun i' hi' j' hj' => helig i' (List.mem_cons_of_mem i hi') j' (Finset.mem_of_mem_erase hj')
      rw [ih (avail.erase j) (pool.erase j) hsub' hcard' helig']

/-- **Full-matching guarantee under a sufficient eligible seller pool**: if there is a subset
`pool` of at least `numBuyers` sellers that are all eligible for every buyer, then `greedyMatch`
matches every buyer (`(greedyMatch buyers sellers).length = numBuyers`). -/
theorem greedyMatch_length_eq_of_eligible_pool {numDemands numBuyers numSellers : ℕ}
    (buyers : Fin numBuyers → EVBuyer numDemands)
    (sellers : Fin numSellers → ChargingPileSeller numDemands)
    (pool : Finset (Fin numSellers)) (hcard : numBuyers ≤ pool.card)
    (helig : ∀ i : Fin numBuyers, ∀ j ∈ pool, IsEligible (buyers i) (sellers j)) :
    (greedyMatch buyers sellers).length = numBuyers := by
  unfold greedyMatch
  have h := greedyMatchList_length_eq_of_eligible_pool buyers sellers (List.finRange numBuyers)
    Finset.univ pool (Finset.subset_univ pool) (by simpa only [List.length_finRange] using hcard)
    (fun i _ j hj => helig i j hj)
  simpa only [List.length_finRange] using h

/-! ### End-to-End Encrypted Matching Protocol (Sections 3.2–3.6, Eqs. (6)–(23)) -/

/-- Randomness tuple `(r_x, r_y, r_price, r_demand, r_demandPrice)` drawn by a participant in
`(ZMod k.modulus)ˣ` to encrypt its attributes under Paillier key `k` (Section 3.2). -/
@[ext]
structure ParticipantRandomness (k : PaillierKey) (numDemands : ℕ) where
  /-- Randomness for encrypting location `x`-coordinate. -/
  rx : (ZMod k.modulus)ˣ
  /-- Randomness for encrypting location `y`-coordinate. -/
  ry : (ZMod k.modulus)ˣ
  /-- Randomness for encrypting base price. -/
  rPrice : (ZMod k.modulus)ˣ
  /-- Randomness for encrypting binary demand flags. -/
  rDemand : Fin numDemands → (ZMod k.modulus)ˣ
  /-- Randomness for encrypting demand prices. -/
  rDemandPrice : Fin numDemands → (ZMod k.modulus)ˣ

/-- Encrypted attribute tuple uploaded by an EV buyer or PCP seller to the edge proxy server
(Section 3.2, Eqs. (6)–(7)). -/
@[ext]
structure EncryptedProfile (k : PaillierKey) (numDemands : ℕ) where
  /-- Ciphertext of location `x`-coordinate. -/
  cx : (ZMod (k.modulus ^ 2))ˣ
  /-- Ciphertext of location `y`-coordinate. -/
  cy : (ZMod (k.modulus ^ 2))ˣ
  /-- Ciphertext of base price. -/
  cPrice : (ZMod (k.modulus ^ 2))ˣ
  /-- Ciphertexts of binary demand indicators `α_d ∈ {0, 1}`. -/
  cDemand : Fin numDemands → (ZMod (k.modulus ^ 2))ˣ
  /-- Ciphertexts of demand prices. -/
  cDemandPrice : Fin numDemands → (ZMod (k.modulus ^ 2))ˣ

/-- Equation (6): buyer encrypts location, base price, binary demands, and demand prices with
public key `k` and randomness `rb`. -/
@[expose] def encryptBuyer (k : PaillierKey) {numDemands : ℕ} (b : EVBuyer numDemands)
    (rb : ParticipantRandomness k numDemands) : EncryptedProfile k numDemands where
  cx := k.encrypt (b.x : ZMod k.modulus) rb.rx
  cy := k.encrypt (b.y : ZMod k.modulus) rb.ry
  cPrice := k.encrypt (b.price : ZMod k.modulus) rb.rPrice
  cDemand d := k.encrypt ((b.demand d).toNat : ZMod k.modulus) (rb.rDemand d)
  cDemandPrice d := k.encrypt (b.demandPrice d : ZMod k.modulus) (rb.rDemandPrice d)

/-- Equation (7): seller encrypts location, base price, binary demands, and demand prices with
public key `k` and randomness `rs`. -/
@[expose] def encryptSeller (k : PaillierKey) {numDemands : ℕ}
    (s : ChargingPileSeller numDemands)
    (rs : ParticipantRandomness k numDemands) : EncryptedProfile k numDemands where
  cx := k.encrypt (s.x : ZMod k.modulus) rs.rx
  cy := k.encrypt (s.y : ZMod k.modulus) rs.ry
  cPrice := k.encrypt (s.price : ZMod k.modulus) rs.rPrice
  cDemand d := k.encrypt ((s.demand d).toNat : ZMod k.modulus) (rs.rDemand d)
  cDemandPrice d := k.encrypt (s.demandPrice d : ZMod k.modulus) (rs.rDemandPrice d)

/-- Ciphertexts produced by the edge proxy server for a buyer-seller pair `(i, j)`
(Section 3.3, Eqs. (8)–(9)): homomorphic divisions for coordinate/price differences and
homomorphic products for demand sums. -/
@[ext]
structure ProcessedPairCiphertexts (k : PaillierKey) (numDemands : ℕ) where
  /-- Homomorphic difference ciphertext `C_{d_{x_{ij}}} = C_{x_i} / C_{x_j}` (Eq. (9)). -/
  cdx : (ZMod (k.modulus ^ 2))ˣ
  /-- Homomorphic difference ciphertext `C_{d_{y_{ij}}} = C_{y_i} / C_{y_j}` (Eq. (9)). -/
  cdy : (ZMod (k.modulus ^ 2))ˣ
  /-- Homomorphic difference ciphertext `C_{d_{r_{ij}}} = C_{r_i} / C_{r_j}` (Eq. (9)). -/
  cdPrice : (ZMod (k.modulus ^ 2))ˣ
  /-- Homomorphic sum ciphertexts `C_{a_{α_{ijd}}} = C_{α_{id}} * C_{α_{jd}}` (Eq. (8)). -/
  caDemand : Fin numDemands → (ZMod (k.modulus ^ 2))ˣ
  /-- Homomorphic difference ciphertexts for demand prices (Eq. (9)). -/
  cdDemandPrice : Fin numDemands → (ZMod (k.modulus ^ 2))ˣ

/-- Edge proxy server homomorphic processing of encrypted buyer and seller profiles
(Section 3.3, Eqs. (8)–(9)). -/
@[expose] def proxyProcess {k : PaillierKey} {numDemands : ℕ}
    (eb es : EncryptedProfile k numDemands) : ProcessedPairCiphertexts k numDemands where
  cdx := eb.cx / es.cx
  cdy := eb.cy / es.cy
  cdPrice := eb.cPrice / es.cPrice
  caDemand d := eb.cDemand d * es.cDemand d
  cdDemandPrice d := eb.cDemandPrice d / es.cDemandPrice d

/-- Decrypted differences and demand sums obtained at the cloud server via CRT decryption
(Section 3.4, Eqs. (10)–(18)). -/
@[ext]
structure DecryptedPairInfo (numDemands : ℕ) where
  /-- Decrypted signed `x`-coordinate difference `d_{x_{ij}}`. -/
  dx : ℤ
  /-- Decrypted signed `y`-coordinate difference `d_{y_{ij}}`. -/
  dy : ℤ
  /-- Decrypted signed base price difference `d_{r_{ij}}`. -/
  dPrice : ℤ
  /-- Decrypted demand sums `a_{α_{ijd}} ∈ {0, 1, 2}`. -/
  aDemand : Fin numDemands → ℕ
  /-- Decrypted signed demand price differences `d_{r_{α_{ijd}}}`. -/
  dDemandPrice : Fin numDemands → ℤ

/-- Cloud server CRT-accelerated decryption of proxy-processed ciphertexts (Section 3.4,
Eqs. (10)–(18)): sums are read in `[0, n)` via `ZMod.val`, and signed differences are decoded
via centered representatives `ZMod.valMinAbs`. -/
@[expose] def cloudDecryptCRT (k : PaillierKey) {numDemands : ℕ}
    (ct : ProcessedPairCiphertexts k numDemands) : DecryptedPairInfo numDemands where
  dx := (k.crtDecrypt ct.cdx).valMinAbs
  dy := (k.crtDecrypt ct.cdy).valMinAbs
  dPrice := (k.crtDecrypt ct.cdPrice).valMinAbs
  aDemand d := (k.crtDecrypt (ct.caDemand d)).val
  dDemandPrice d := (k.crtDecrypt (ct.cdDemandPrice d)).valMinAbs

/-- Eligibility predicate evaluated at the cloud server solely from `DecryptedPairInfo` and the
buyer's non-private maximum distance `b.maxDist` (Section 3.5). -/
def CloudEligible {numDemands : ℕ} (maxDist : ℝ) (info : DecryptedPairInfo numDemands) : Prop :=
  euclideanDistance info.dx info.dy < maxDist ∧
    ∀ d : Fin numDemands, info.aDemand d = 2 ∧ 0 < info.dDemandPrice d

/-- Matching index `W_{ij}` evaluated at the cloud server from `DecryptedPairInfo` and the
buyer's non-private preference weights (Section 3.5, Eq. (20)). -/
@[expose] noncomputable def cloudMatchingIndex {numDemands : ℕ}
    (weightDist weightPrice : ℝ) (weightDemand : Fin numDemands → ℝ)
    (info : DecryptedPairInfo numDemands) : ℝ :=
  euclideanDistance info.dx info.dy * weightDist +
    (info.dPrice : ℝ) * weightPrice +
    ∑ d : Fin numDemands, (info.dDemandPrice d : ℝ) * weightDemand d

/-- No-wraparound plaintext range condition ensuring all signed differences fit strictly inside
`(-n/2, n/2)` and binary demand sums `{0, 1, 2}` fit inside `[0, n)`. -/
def InPlaintextRange (n : ℕ) {numDemands : ℕ} (b : EVBuyer numDemands)
    (s : ChargingPileSeller numDemands) : Prop :=
  2 < n ∧
    2 * (b.x - s.x).natAbs < n ∧
    2 * (b.y - s.y).natAbs < n ∧
    2 * (b.price - s.price).natAbs < n ∧
    ∀ d : Fin numDemands, 2 * (b.demandPrice d - s.demandPrice d).natAbs < n

/-- Characterization of `InPlaintextRange` in terms of modulus and signed difference bounds. -/
theorem inPlaintextRange_iff (n : ℕ) {numDemands : ℕ} (b : EVBuyer numDemands)
    (s : ChargingPileSeller numDemands) :
    InPlaintextRange n b s ↔
      2 < n ∧
        2 * (b.x - s.x).natAbs < n ∧
        2 * (b.y - s.y).natAbs < n ∧
        2 * (b.price - s.price).natAbs < n ∧
        ∀ d : Fin numDemands, 2 * (b.demandPrice d - s.demandPrice d).natAbs < n :=
  Iff.rfl

/-- **End-to-end ciphertext processing and CRT decryption correctness (Sections 3.2–3.4,
Eqs. (6)–(18))**: under `InPlaintextRange`, CRT decryption of the proxy-processed ciphertexts
recovers the exact plaintext differences `dx, dy, dPrice, dDemandPrice` and demand sums
`aDemand`. -/
theorem cloudDecryptCRT_proxyProcess_eq (k : PaillierKey) {numDemands : ℕ}
    (b : EVBuyer numDemands) (s : ChargingPileSeller numDemands)
    (hrange : InPlaintextRange k.modulus b s)
    (rb rs : ParticipantRandomness k numDemands) :
    cloudDecryptCRT k (proxyProcess (encryptBuyer k b rb) (encryptSeller k s rs)) =
      { dx := b.x - s.x
        dy := b.y - s.y
        dPrice := b.price - s.price
        aDemand := fun d ↦ demandSum (b.demand d) (s.demand d)
        dDemandPrice := fun d ↦ b.demandPrice d - s.demandPrice d } := by
  obtain ⟨h2, hx, hy, hp, hdp⟩ := hrange
  ext
  · simp only [cloudDecryptCRT, proxyProcess, encryptBuyer, encryptSeller,
      PaillierKey.crtDecrypt_eq_decrypt]
    exact k.valMinAbs_decrypt_encrypt_div hx rb.rx rs.rx
  · simp only [cloudDecryptCRT, proxyProcess, encryptBuyer, encryptSeller,
      PaillierKey.crtDecrypt_eq_decrypt]
    exact k.valMinAbs_decrypt_encrypt_div hy rb.ry rs.ry
  · simp only [cloudDecryptCRT, proxyProcess, encryptBuyer, encryptSeller,
      PaillierKey.crtDecrypt_eq_decrypt]
    exact k.valMinAbs_decrypt_encrypt_div hp rb.rPrice rs.rPrice
  · rename_i d
    simp only [cloudDecryptCRT, proxyProcess, encryptBuyer, encryptSeller,
      PaillierKey.crtDecrypt_encrypt_mul, ← Nat.cast_add, ZMod.val_natCast]
    have hle : demandSum (b.demand d) (s.demand d) ≤ 2 := by
      cases b.demand d <;> cases s.demand d <;> decide
    exact Nat.mod_eq_of_lt (lt_of_le_of_lt hle h2)
  · rename_i d
    simp only [cloudDecryptCRT, proxyProcess, encryptBuyer, encryptSeller,
      PaillierKey.crtDecrypt_eq_decrypt]
    exact k.valMinAbs_decrypt_encrypt_div (hdp d) (rb.rDemandPrice d) (rs.rDemandPrice d)

/-- **End-to-end encrypted matching faithfulness (Sections 3.2–3.5)**: the eligibility decision
and matching evaluation index `W_{ij}` computed by the cloud server from CRT-decrypted proxy
ciphertexts coincide identically with plaintext `IsEligible b s` and `matchingIndex b s`. -/
theorem encrypted_eligibility_and_index_eq (k : PaillierKey) {numDemands : ℕ}
    (b : EVBuyer numDemands) (s : ChargingPileSeller numDemands)
    (hrange : InPlaintextRange k.modulus b s)
    (rb rs : ParticipantRandomness k numDemands) :
    (CloudEligible b.maxDist
        (cloudDecryptCRT k (proxyProcess (encryptBuyer k b rb) (encryptSeller k s rs))) ↔
      IsEligible b s) ∧
      cloudMatchingIndex b.weightDist b.weightPrice b.weightDemand
        (cloudDecryptCRT k (proxyProcess (encryptBuyer k b rb) (encryptSeller k s rs))) =
        matchingIndex b s := by
  rw [cloudDecryptCRT_proxyProcess_eq k b s hrange rb rs]
  exact ⟨Iff.rfl, rfl⟩

/-- **Section 3.6 result-return protocol correctness (Equations (21)–(23))**:
after matching buyer `b` with seller `s`, the cloud server encrypts the main secret-key pair
`(k.lambda, k.mu.val)` under the user's parameter-optimized Paillier key `kRet` (`g = n_ret + 1`,
`τ * λ_ret ≡ 1 [MOD n_ret]`) via Equation (21). Decrypting via Equation (22) recovers exact
`(k.lambda, k.mu.val)`, and using `k`'s Equation (23) decryption on the proxy server's stored
ciphertexts `(C_{x_j}, C_{y_j}, C_{r_j})` recovers the exact counterparty location `(s.x, s.y)`
and price `s.price` whenever their magnitudes fit within `(-n/2, n/2)`. -/
theorem result_return_decrypt_sk_and_counterparty (k kRet : PaillierKey) {numDemands : ℕ}
    {tau rLam rMu : ℕ}
    (htau : tau * kRet.lambda ≡ 1 [MOD kRet.modulus])
    (hlam_lt : k.lambda < kRet.modulus)
    (hmu_lt : k.mu.val < kRet.modulus)
    (hrLam : rLam.Coprime kRet.modulus)
    (hrMu : rMu.Coprime kRet.modulus)
    (s : ChargingPileSeller numDemands)
    (rs : ParticipantRandomness k numDemands)
    (hx_range : 2 * s.x.natAbs < k.modulus)
    (hy_range : 2 * s.y.natAbs < k.modulus)
    (hp_range : 2 * s.price.natAbs < k.modulus) :
    optDecryptNat kRet.modulus (tau * kRet.lambda)
        (optEncrypt kRet.modulus k.lambda rLam) = k.lambda ∧
      optDecryptNat kRet.modulus (tau * kRet.lambda)
        (optEncrypt kRet.modulus k.mu.val rMu) = k.mu.val ∧
      (k.decrypt (encryptSeller k s rs).cx).valMinAbs = s.x ∧
      (k.decrypt (encryptSeller k s rs).cy).valMinAbs = s.y ∧
      (k.decrypt (encryptSeller k s rs).cPrice).valMinAbs = s.price := by
  refine ⟨(optDecryptNat_optEncrypt kRet htau hlam_lt hrLam).1,
    (optDecryptNat_optEncrypt kRet htau hmu_lt hrMu).1, ?_, ?_, ?_⟩
  · simp only [encryptSeller, PaillierKey.decrypt_encrypt]
    exact TauCeti.ZMod.valMinAbs_intCast_of_two_mul_natAbs_lt hx_range
  · simp only [encryptSeller, PaillierKey.decrypt_encrypt]
    exact TauCeti.ZMod.valMinAbs_intCast_of_two_mul_natAbs_lt hy_range
  · simp only [encryptSeller, PaillierKey.decrypt_encrypt]
    exact TauCeti.ZMod.valMinAbs_intCast_of_two_mul_natAbs_lt hp_range

end Papers.arxiv_2301_13511
