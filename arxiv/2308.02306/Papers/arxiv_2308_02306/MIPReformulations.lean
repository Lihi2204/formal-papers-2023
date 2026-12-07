module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Braden L. Crimmins, J. Alex Halderman,
   Bradley Sturt, "Improving the Security of United States Elections with Robust Optimization",
   arXiv:2308.02306 (v2), https://arxiv.org/abs/2308.02306v2. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2308_02306.CuttingPlane
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-!
# Robust Logic and Accuracy Testing: Mixed-Integer Linear Reformulations

Formalizes the mixed-integer linear programming reformulation of the master subproblem `(RO-Σ̂-B)`
(Section 4.2.1) and the binary linear reformulation of the separation problem `(CUT)`
(Section 4.2.2) from Crimmins, Halderman, and Sturt (`arXiv:2308.02306v2`) under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2308_02306.deckOfBinary` and `Papers.arxiv_2308_02306.binaryOfDeck`: mutual
  conversions between `{0, 1}`-valued matrices and ballot decks (`prob:complete_transposition`).
- `Papers.arxiv_2308_02306.BallotStyle.MasterMIPFeasible`,
  `BallotStyle.isFeasibleROSubsetB_deckOfBinary`,
  `BallotStyle.exists_masterMIPFeasible_of_isFeasibleROSubsetB`, and
  `BallotStyle.isFeasibleROSubsetB_iff_exists_masterMIPFeasible`: master mixed-integer linear
  reformulation of `(RO-Σ̂-B)` and its exact equivalence (`prob:complete_transposition`).
- `Papers.arxiv_2308_02306.permMatrix`, `BallotStyle.OracleMIPFeasible`,
  `BallotStyle.oracleMIPFeasible_permMatrix_iff`, and
  `BallotStyle.oracleMIPFeasible_iff_exists_perm`: permutation-matrix encoding and binary linear
  reformulation of `(CUT)` (`prob:oracle_mip`).

## Source correspondence

- `main.tex` (`arXiv:2308.02306v2`), lines 639–695
  (`appx:mip:robust-subset`, `prob:complete_transposition`, `appx:mip:oracle`, `prob:oracle_mip`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_02306

/-! ### Binary Encodings and Master MIP Reformulation (`prob:complete_transposition`) -/

section MasterMIP

/-- Decodes a binary matrix `β_bin : Fin B → Cand → ℝ` into a test deck by collecting targets
with entry `1` (`prob:complete_transposition`). -/
noncomputable def deckOfBinary {Cand : Type*} [Fintype Cand] {B : ℕ}
    (β_bin : Fin B → Cand → ℝ) : Fin B → Finset Cand := by
  classical
  exact fun b ↦ Finset.univ.filter fun i ↦ β_bin b i = 1

theorem deckOfBinary_apply {Cand : Type*} [Fintype Cand] {B : ℕ}
    (β_bin : Fin B → Cand → ℝ) (b : Fin B) [DecidablePred fun i : Cand ↦ β_bin b i = 1] :
    deckOfBinary β_bin b = Finset.univ.filter fun i ↦ β_bin b i = 1 := by
  classical
  rw [deckOfBinary]
  ext i
  simp

@[simp]
theorem mem_deckOfBinary_iff {Cand : Type*} [Fintype Cand] {B : ℕ}
    {β_bin : Fin B → Cand → ℝ} {b : Fin B} {i : Cand} :
    i ∈ deckOfBinary β_bin b ↔ β_bin b i = 1 := by
  classical
  simp [deckOfBinary]

/-- Encodes a test deck `β : Fin B → Finset Cand` as a `{0, 1}`-valued matrix
(`prob:complete_transposition`). -/
noncomputable def binaryOfDeck {Cand : Type*} {B : ℕ}
    (β : Fin B → Finset Cand) : Fin B → Cand → ℝ := by
  classical
  exact fun b i ↦ if i ∈ β b then 1 else 0

theorem binaryOfDeck_apply {Cand : Type*} {B : ℕ} (β : Fin B → Finset Cand)
    (b : Fin B) (i : Cand) [Decidable (i ∈ β b)] :
    binaryOfDeck β b i = if i ∈ β b then 1 else 0 := by
  classical
  rw [binaryOfDeck]
  by_cases h : i ∈ β b <;> simp [h]

@[simp]
theorem binaryOfDeck_eq_one_iff {Cand : Type*} {B : ℕ} {β : Fin B → Finset Cand}
    {b : Fin B} {i : Cand} :
    binaryOfDeck β b i = 1 ↔ i ∈ β b := by
  classical
  rw [binaryOfDeck]
  split_ifs with h <;> simp [h]

@[simp]
theorem binaryOfDeck_eq_zero_iff {Cand : Type*} {B : ℕ} {β : Fin B → Finset Cand}
    {b : Fin B} {i : Cand} :
    binaryOfDeck β b i = 0 ↔ i ∉ β b := by
  classical
  rw [binaryOfDeck]
  split_ifs with h <;> simp [h]

theorem binaryOfDeck_eq_zero_or_one {Cand : Type*} {B : ℕ} (β : Fin B → Finset Cand)
    (b : Fin B) (i : Cand) :
    binaryOfDeck β b i = 0 ∨ binaryOfDeck β b i = 1 := by
  classical
  rw [binaryOfDeck]
  by_cases h : i ∈ β b <;> simp [h]

@[simp]
theorem deckOfBinary_binaryOfDeck {Cand : Type*} [Fintype Cand] {B : ℕ}
    (β : Fin B → Finset Cand) :
    deckOfBinary (binaryOfDeck β) = β := by
  ext b i
  simp

theorem binaryOfDeck_deckOfBinary {Cand : Type*} [Fintype Cand] {B : ℕ}
    {β_bin : Fin B → Cand → ℝ}
    (hbin : ∀ (b : Fin B) (i : Cand), β_bin b i = 0 ∨ β_bin b i = 1) :
    binaryOfDeck (deckOfBinary β_bin) = β_bin := by
  classical
  ext b i
  rw [binaryOfDeck_apply]
  rcases hbin b i with h0 | h1
  · simp [h0]
  · simp [h1]

private lemma nonneg_of_zero_or_one {x : ℝ} (hx : x = 0 ∨ x = 1) : 0 ≤ x := by
  rcases hx with rfl | rfl <;> norm_num

private lemma le_one_of_zero_or_one {x : ℝ} (hx : x = 0 ∨ x = 1) : x ≤ 1 := by
  rcases hx with rfl | rfl <;> norm_num

/-- Any `{0, 1}`-valued function on a finite type whose sum equals `1` takes the value `1` at a
unique element. -/
theorem existsUnique_eq_one_of_sum_eq_one {α : Type*} [Fintype α] {f : α → ℝ}
    (h01 : ∀ a : α, f a = 0 ∨ f a = 1) (hsum : ∑ a : α, f a = 1) :
    ∃! a : α, f a = 1 := by
  classical
  have hex : ∃ a : α, f a = 1 := by
    by_contra hno
    push Not at hno
    have hall0 : ∀ a : α, f a = 0 := fun a ↦ (h01 a).resolve_right (hno a)
    have h0 : ∑ a : α, f a = 0 := Finset.sum_eq_zero fun a _ ↦ hall0 a
    linarith
  obtain ⟨a₀, ha₀⟩ := hex
  refine ⟨a₀, ha₀, fun a₁ ha₁ ↦ ?_⟩
  by_contra hne
  have hpair : ∑ a ∈ ({a₁, a₀} : Finset α), f a ≤ ∑ a : α, f a :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun a _ _ ↦ nonneg_of_zero_or_one (h01 a)
  rw [Finset.sum_pair hne, ha₁, ha₀] at hpair
  linarith

private lemma sum_binary_comp_eq_card_filter {α Cand : Type*} [Fintype Cand] {B : ℕ}
    {β_bin : Fin B → Cand → ℝ}
    (hbin : ∀ (b : Fin B) (i : Cand), β_bin b i = 0 ∨ β_bin b i = 1)
    (s : Finset α) (b : Fin B) (f : α → Cand)
    [DecidablePred fun a : α ↦ f a ∈ deckOfBinary β_bin b] :
    ∑ a ∈ s, β_bin b (f a) = ((s.filter fun a ↦ f a ∈ deckOfBinary β_bin b).card : ℝ) := by
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rcases hbin b (f a) with h0 | h1
  · have hnot : f a ∉ deckOfBinary β_bin b := by simp [h0]
    simp [h0, hnot]
  · have hmem : f a ∈ deckOfBinary β_bin b := by simp [h1]
    simp [h1, hmem]

/-- Summing a `{0, 1}`-valued ballot matrix `β_bin` over all ballots yields the vote count of the
decoded deck `deckOfBinary β_bin`. -/
theorem sum_binary_ballots_eq_voteCount {Cand : Type*} [Fintype Cand] {B : ℕ}
    {β_bin : Fin B → Cand → ℝ}
    (hbin : ∀ (b : Fin B) (i : Cand), β_bin b i = 0 ∨ β_bin b i = 1) (i : Cand) :
    ∑ b : Fin B, β_bin b i = (voteCount (deckOfBinary β_bin) i : ℝ) := by
  classical
  rw [voteCount_eq_sum_ite, Nat.cast_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rcases hbin b i with h0 | h1
  · simp [h0]
  · simp [h1]

variable {Cand Contest : Type*} [Fintype Cand] [Fintype Contest]

namespace BallotStyle

/-- Feasibility of `(β_bin, γ, y, p)` for the master mixed-integer linear reformulation of
`(RO-Σ̂-B)` (`prob:complete_transposition`). -/
def MasterMIPFeasible (S : BallotStyle Cand Contest)
    (SigmaHat : Finset (Equiv.Perm Cand)) (B : ℕ)
    (β_bin : Fin B → Cand → ℝ) (γ : Cand → Fin (B + 1) → ℝ)
    (y : Cand → Cand → ℝ) (p : Equiv.Perm Cand → Fin B → Contest → ℝ) : Prop :=
  (∀ (b : Fin B) (i : Cand), β_bin b i = 0 ∨ β_bin b i = 1) ∧
    (∀ (i : Cand) (g : Fin (B + 1)), γ i g = 0 ∨ γ i g = 1) ∧
    (∀ i j : Cand, 0 ≤ y i j) ∧
    (∀ σ ∈ SigmaHat, ∀ (b : Fin B) (c : Contest), p σ b c = 0 ∨ p σ b c = 1) ∧
    (∀ (b : Fin B) (c : Contest),
      ∑ i ∈ S.candidates c, β_bin b i ≤ (S.maxVotes c : ℝ)) ∧
    (∀ i : Cand, ∑ g : Fin (B + 1), γ i g = 1) ∧
    (∀ i : Cand,
      ∑ b : Fin B, β_bin b i = ∑ g : Fin (B + 1), (g.val : ℝ) * γ i g) ∧
    (∀ (i j : Cand) (g : Fin (B + 1)), y i j ≥ -1 + γ i g + γ j g) ∧
    (∀ σ ∈ SigmaHat, ∀ (b : Fin B) (c : Contest),
      p σ b c ≥ 1 - (1 / ((S.maxVotes c : ℝ) + 1)) * ∑ i ∈ S.candidates c, β_bin b (σ i)) ∧
    (∀ σ ∈ SigmaHat,
      ∑ i : Cand, (1 - y i (σ i)) + ∑ b : Fin B, ∑ c : Contest, (1 - p σ b c) ≥ 1)

@[simp]
theorem masterMIPFeasible_iff (S : BallotStyle Cand Contest)
    (SigmaHat : Finset (Equiv.Perm Cand)) (B : ℕ)
    (β_bin : Fin B → Cand → ℝ) (γ : Cand → Fin (B + 1) → ℝ)
    (y : Cand → Cand → ℝ) (p : Equiv.Perm Cand → Fin B → Contest → ℝ) :
    S.MasterMIPFeasible SigmaHat B β_bin γ y p ↔
      (∀ (b : Fin B) (i : Cand), β_bin b i = 0 ∨ β_bin b i = 1) ∧
        (∀ (i : Cand) (g : Fin (B + 1)), γ i g = 0 ∨ γ i g = 1) ∧
        (∀ i j : Cand, 0 ≤ y i j) ∧
        (∀ σ ∈ SigmaHat, ∀ (b : Fin B) (c : Contest), p σ b c = 0 ∨ p σ b c = 1) ∧
        (∀ (b : Fin B) (c : Contest),
          ∑ i ∈ S.candidates c, β_bin b i ≤ (S.maxVotes c : ℝ)) ∧
        (∀ i : Cand, ∑ g : Fin (B + 1), γ i g = 1) ∧
        (∀ i : Cand,
          ∑ b : Fin B, β_bin b i = ∑ g : Fin (B + 1), (g.val : ℝ) * γ i g) ∧
        (∀ (i j : Cand) (g : Fin (B + 1)), y i j ≥ -1 + γ i g + γ j g) ∧
        (∀ σ ∈ SigmaHat, ∀ (b : Fin B) (c : Contest),
          p σ b c ≥ 1 - (1 / ((S.maxVotes c : ℝ) + 1)) * ∑ i ∈ S.candidates c, β_bin b (σ i)) ∧
        (∀ σ ∈ SigmaHat,
          ∑ i : Cand, (1 - y i (σ i)) + ∑ b : Fin B, ∑ c : Contest, (1 - p σ b c) ≥ 1) := by
  rfl

/-- Summing a `{0, 1}`-valued ballot row over `S.candidates c` gives `S.contestCount` on the
decoded ballot. -/
theorem sum_binary_candidates_eq_contestCount (S : BallotStyle Cand Contest) {B : ℕ}
    {β_bin : Fin B → Cand → ℝ}
    (hbin : ∀ (b : Fin B) (i : Cand), β_bin b i = 0 ∨ β_bin b i = 1)
    (b : Fin B) (c : Contest) :
    ∑ i ∈ S.candidates c, β_bin b i = (S.contestCount c (deckOfBinary β_bin b) : ℝ) := by
  classical
  rw [sum_binary_comp_eq_card_filter hbin (S.candidates c) b (fun i ↦ i),
    S.contestCount_eq_card_filter]

/-- Summing `β_bin b (σ i)` over `i ∈ S.candidates c` gives `S.swapContestCount σ c` on the
decoded ballot. -/
theorem sum_binary_swap_eq_swapContestCount (S : BallotStyle Cand Contest) {B : ℕ}
    {β_bin : Fin B → Cand → ℝ}
    (hbin : ∀ (b : Fin B) (i : Cand), β_bin b i = 0 ∨ β_bin b i = 1)
    (σ : Equiv.Perm Cand) (b : Fin B) (c : Contest) :
    ∑ i ∈ S.candidates c, β_bin b (σ i) = (S.swapContestCount σ c (deckOfBinary β_bin b) : ℝ) := by
  classical
  rw [sum_binary_comp_eq_card_filter hbin (S.candidates c) b σ, S.swapContestCount_eq_card_filter]

/-- Every feasible solution `(β_bin, γ, y, p)` of the master MIP decodes via `deckOfBinary` to a
feasible test deck of `(RO-Σ̂-B)` (`prob:complete_transposition`). -/
theorem isFeasibleROSubsetB_deckOfBinary (S : BallotStyle Cand Contest)
    {SigmaHat : Finset (Equiv.Perm Cand)} {B : ℕ}
    {β_bin : Fin B → Cand → ℝ} {γ : Cand → Fin (B + 1) → ℝ}
    {y : Cand → Cand → ℝ} {p : Equiv.Perm Cand → Fin B → Contest → ℝ}
    (hmip : S.MasterMIPFeasible SigmaHat B β_bin γ y p) :
    S.IsFeasibleROSubsetB SigmaHat B (deckOfBinary β_bin) := by
  classical
  rcases (S.masterMIPFeasible_iff SigmaHat B β_bin γ y p).mp hmip with
    ⟨hβ01, hγ01, _, hp01, h1a, h1b, h1c, h1d, h1e, h1f⟩
  have hvalid : ∀ b : Fin B, deckOfBinary β_bin b ∈ S.validBallots := by
    intro b
    rw [S.mem_validBallots_iff]
    intro c
    have hc := h1a b c
    rw [S.sum_binary_candidates_eq_contestCount hβ01 b c] at hc
    exact_mod_cast hc
  rw [S.isFeasibleROSubsetB_iff]
  refine ⟨hvalid, fun σ hσ heq ↦ ?_⟩
  obtain ⟨hvotes, hover⟩ := (S.swapTally_eq_honestTally_iff hvalid σ).mp heq
  have hγ_vote : ∀ i : Cand,
      ∃ g : Fin (B + 1), g.val = voteCount (deckOfBinary β_bin) i ∧ γ i g = 1 := by
    intro i
    obtain ⟨g₀, hg₀, huniq⟩ := existsUnique_eq_one_of_sum_eq_one (hγ01 i) (h1b i)
    refine ⟨g₀, ?_, hg₀⟩
    have hc := h1c i
    rw [sum_binary_ballots_eq_voteCount hβ01 i] at hc
    have hsum_g : ∑ g : Fin (B + 1), (g.val : ℝ) * γ i g = (g₀.val : ℝ) := by
      rw [Finset.sum_eq_single g₀]
      · simp [hg₀]
      · intro g _ hgne
        have h0 : γ i g = 0 := (hγ01 i g).resolve_right fun h1 ↦ hgne (huniq g h1)
        simp [h0]
      · intro hnot
        exact absurd (Finset.mem_univ g₀) hnot
    rw [hsum_g] at hc
    exact_mod_cast hc.symm
  have hy_ge_one : ∀ i : Cand, 1 ≤ y i (σ i) := by
    intro i
    obtain ⟨g₁, hg₁_val, hg₁⟩ := hγ_vote i
    obtain ⟨g₂, hg₂_val, hg₂⟩ := hγ_vote (σ i)
    have hg_eq : g₁ = g₂ := Fin.ext (hg₁_val.trans ((hvotes i).trans hg₂_val.symm))
    rw [← hg_eq] at hg₂
    have hd := h1d i (σ i) g₁
    linarith
  have hp_eq_one : ∀ (b : Fin B) (c : Contest), p σ b c = 1 := by
    intro b c
    have hpe := h1e σ hσ b c
    rw [S.sum_binary_swap_eq_swapContestCount hβ01 σ b c] at hpe
    have hsc : (S.swapContestCount σ c (deckOfBinary β_bin b) : ℝ) ≤ (S.maxVotes c : ℝ) := by
      exact_mod_cast hover c b
    have hpos : (0 : ℝ) < (S.maxVotes c : ℝ) + 1 := by positivity
    have hfrac : (1 / ((S.maxVotes c : ℝ) + 1)) *
        (S.swapContestCount σ c (deckOfBinary β_bin b) : ℝ) < 1 := by
      rw [one_div, inv_mul_lt_iff₀ hpos]
      linarith
    rcases hp01 σ hσ b c with hp0 | hp1
    · linarith
    · exact hp1
  have hsum_y : ∑ i : Cand, (1 - y i (σ i)) ≤ 0 :=
    Finset.sum_nonpos fun i _ ↦ by linarith [hy_ge_one i]
  have hsum_p : ∑ b : Fin B, ∑ c : Contest, (1 - p σ b c) = 0 :=
    Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun c _ ↦ by simp [hp_eq_one b c]
  have hdef := h1f σ hσ
  linarith

/-- Every feasible test deck `β` of `(RO-Σ̂-B)` lifts via `binaryOfDeck` to a feasible solution
`(binaryOfDeck β, γ, y, p)` of the master MIP (`prob:complete_transposition`). -/
theorem exists_masterMIPFeasible_of_isFeasibleROSubsetB (S : BallotStyle Cand Contest)
    {SigmaHat : Finset (Equiv.Perm Cand)}
    {B : ℕ} {β : Fin B → Finset Cand} (hfeas : S.IsFeasibleROSubsetB SigmaHat B β) :
    ∃ (γ : Cand → Fin (B + 1) → ℝ) (y : Cand → Cand → ℝ)
      (p : Equiv.Perm Cand → Fin B → Contest → ℝ),
      S.MasterMIPFeasible SigmaHat B (binaryOfDeck β) γ y p := by
  classical
  obtain ⟨hvalid, hdet⟩ := (S.isFeasibleROSubsetB_iff SigmaHat B β).mp hfeas
  let gOf : Cand → Fin (B + 1) :=
    fun i ↦ ⟨voteCount β i, Nat.lt_succ_of_le (voteCount_le_length β i)⟩
  let γ : Cand → Fin (B + 1) → ℝ := fun i g ↦ if g = gOf i then 1 else 0
  let y : Cand → Cand → ℝ := fun i j ↦ if voteCount β i = voteCount β j then 1 else 0
  let p : Equiv.Perm Cand → Fin B → Contest → ℝ :=
    fun σ b c ↦ if S.swapContestCount σ c (β b) ≤ S.maxVotes c then 1 else 0
  refine ⟨γ, y, p, ?_⟩
  rw [S.masterMIPFeasible_iff]
  have hβ01 : ∀ (b : Fin B) (i : Cand), binaryOfDeck β b i = 0 ∨ binaryOfDeck β b i = 1 :=
    binaryOfDeck_eq_zero_or_one β
  refine ⟨hβ01, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i g
    dsimp only [γ]
    by_cases h : g = gOf i <;> simp [h]
  · intro i j
    dsimp only [y]
    split_ifs <;> norm_num
  · intro σ _ b c
    dsimp only [p]
    split_ifs <;> simp
  · intro b c
    rw [S.sum_binary_candidates_eq_contestCount hβ01 b c, deckOfBinary_binaryOfDeck]
    exact_mod_cast (S.mem_validBallots_iff.mp (hvalid b)) c
  · intro i
    dsimp only [γ]
    simp
  · intro i
    rw [sum_binary_ballots_eq_voteCount hβ01 i, deckOfBinary_binaryOfDeck]
    dsimp only [γ]
    simp [gOf]
  · intro i j g
    dsimp only [y, γ]
    by_cases hij : voteCount β i = voteCount β j
    · simp only [hij, ↓reduceIte]
      split_ifs <;> norm_num
    · simp only [hij, ↓reduceIte]
      have hgne : gOf i ≠ gOf j := fun heq ↦ hij (congr_arg Fin.val heq)
      by_cases hgi : g = gOf i
      · simp [hgi, hgne]
      · split_ifs <;> norm_num
  · intro σ _ b c
    rw [S.sum_binary_swap_eq_swapContestCount hβ01 σ b c, deckOfBinary_binaryOfDeck]
    have hpos : (0 : ℝ) < (S.maxVotes c : ℝ) + 1 := by positivity
    dsimp only [p]
    by_cases hle : S.swapContestCount σ c (β b) ≤ S.maxVotes c
    · simp only [hle, ↓reduceIte]
      have hnn : (0 : ℝ) ≤ (1 / ((S.maxVotes c : ℝ) + 1)) *
          (S.swapContestCount σ c (β b) : ℝ) := by positivity
      linarith
    · simp only [hle, ↓reduceIte]
      have hge_nat : S.maxVotes c + 1 ≤ S.swapContestCount σ c (β b) := Nat.gt_of_not_le hle
      have hge : (S.maxVotes c : ℝ) + 1 ≤ (S.swapContestCount σ c (β b) : ℝ) := by
        exact_mod_cast hge_nat
      have hfrac : 1 ≤ (1 / ((S.maxVotes c : ℝ) + 1)) * (S.swapContestCount σ c (β b) : ℝ) := by
        rw [one_div, le_inv_mul_iff₀ hpos]
        linarith
      linarith
  · intro σ hσ
    have hy_nonneg : ∀ i : Cand, 0 ≤ 1 - y i (σ i) := by
      intro i
      dsimp only [y]
      split_ifs <;> norm_num
    have hp_nonneg : ∀ (b : Fin B) (c : Contest), 0 ≤ 1 - p σ b c := by
      intro b c
      dsimp only [p]
      split_ifs <;> norm_num
    rcases (S.swapTally_ne_honestTally_iff hvalid σ).mp (hdet σ hσ) with
      ⟨i₀, hi₀⟩ | ⟨c₀, b₀, hc₀⟩
    · have hy₀ : 1 - y i₀ (σ i₀) = 1 := by simp [y, hi₀]
      have h1 : 1 ≤ ∑ i : Cand, (1 - y i (σ i)) := by
        calc
          (1 : ℝ) = 1 - y i₀ (σ i₀) := hy₀.symm
          _ ≤ ∑ i : Cand, (1 - y i (σ i)) :=
            Finset.single_le_sum (fun i _ ↦ hy_nonneg i) (Finset.mem_univ i₀)
      have h2 : 0 ≤ ∑ b : Fin B, ∑ c : Contest, (1 - p σ b c) :=
        Finset.sum_nonneg fun b _ ↦ Finset.sum_nonneg fun c _ ↦ hp_nonneg b c
      linarith
    · have hp₀ : 1 - p σ b₀ c₀ = 1 := by simp [p, not_le.mpr hc₀]
      have h1 : 0 ≤ ∑ i : Cand, (1 - y i (σ i)) :=
        Finset.sum_nonneg fun i _ ↦ hy_nonneg i
      have h2 : 1 ≤ ∑ b : Fin B, ∑ c : Contest, (1 - p σ b c) := by
        calc
          (1 : ℝ) = 1 - p σ b₀ c₀ := hp₀.symm
          _ ≤ ∑ c : Contest, (1 - p σ b₀ c) :=
            Finset.single_le_sum (fun c _ ↦ hp_nonneg b₀ c) (Finset.mem_univ c₀)
          _ ≤ ∑ b : Fin B, ∑ c : Contest, (1 - p σ b c) :=
            Finset.single_le_sum
              (fun b _ ↦ Finset.sum_nonneg fun c _ ↦ hp_nonneg b c) (Finset.mem_univ b₀)
      linarith

/-- Exact equivalence between `(RO-Σ̂-B)` and solvability of the master MIP at `binaryOfDeck β`
(`prob:complete_transposition`). -/
theorem isFeasibleROSubsetB_iff_exists_masterMIPFeasible (S : BallotStyle Cand Contest)
    (SigmaHat : Finset (Equiv.Perm Cand))
    {B : ℕ} {β : Fin B → Finset Cand} :
    S.IsFeasibleROSubsetB SigmaHat B β ↔
      ∃ (γ : Cand → Fin (B + 1) → ℝ) (y : Cand → Cand → ℝ)
        (p : Equiv.Perm Cand → Fin B → Contest → ℝ),
        S.MasterMIPFeasible SigmaHat B (binaryOfDeck β) γ y p := by
  constructor
  · exact S.exists_masterMIPFeasible_of_isFeasibleROSubsetB
  · rintro ⟨γ, y, p, hmip⟩
    simpa only [deckOfBinary_binaryOfDeck] using S.isFeasibleROSubsetB_deckOfBinary hmip

end BallotStyle

end MasterMIP

/-! ### Oracle Binary Linear Reformulation (`prob:oracle_mip`) -/

section OracleMIP

/-- Permutation matrix `permMatrix σ : Cand → Cand → ℝ` with entry `1` when `σ i = j` and `0`
otherwise (`prob:oracle_mip`). -/
noncomputable def permMatrix {Cand : Type*} (σ : Equiv.Perm Cand) : Cand → Cand → ℝ := by
  classical
  exact fun i j ↦ if σ i = j then 1 else 0

theorem permMatrix_apply {Cand : Type*} (σ : Equiv.Perm Cand) (i j : Cand)
    [Decidable (σ i = j)] :
    permMatrix σ i j = if σ i = j then 1 else 0 := by
  classical
  rw [permMatrix]
  by_cases h : σ i = j <;> simp [h]

@[simp]
theorem permMatrix_eq_one_iff {Cand : Type*} {σ : Equiv.Perm Cand} {i j : Cand} :
    permMatrix σ i j = 1 ↔ σ i = j := by
  classical
  rw [permMatrix]
  split_ifs with h <;> simp [h]

@[simp]
theorem permMatrix_eq_zero_iff {Cand : Type*} {σ : Equiv.Perm Cand} {i j : Cand} :
    permMatrix σ i j = 0 ↔ σ i ≠ j := by
  classical
  rw [permMatrix]
  split_ifs with h <;> simp [h]

theorem permMatrix_eq_zero_or_one {Cand : Type*} (σ : Equiv.Perm Cand) (i j : Cand) :
  permMatrix σ i j = 0 ∨ permMatrix σ i j = 1 := by
  classical
  rw [permMatrix]
  by_cases h : σ i = j <;> simp [h]

/-- A `{0, 1}`-matrix `x` equals `permMatrix σ` if and only if `σ i = j ↔ x i j = 1` for all
`i, j` (`prob:oracle_mip`). -/
theorem eq_permMatrix_iff {Cand : Type*} {x : Cand → Cand → ℝ} {σ : Equiv.Perm Cand}
    (hbin : ∀ i j : Cand, x i j = 0 ∨ x i j = 1) :
    x = permMatrix σ ↔ ∀ i j : Cand, σ i = j ↔ x i j = 1 := by
  constructor
  · rintro rfl i j
    exact permMatrix_eq_one_iff.symm
  · intro h
    ext i j
    rcases hbin i j with h0 | h1
    · have hne : σ i ≠ j := fun heq ↦ by linarith [(h i j).mp heq]
      rw [h0, permMatrix_eq_zero_iff.mpr hne]
    · rw [h1, permMatrix_eq_one_iff.mpr ((h i j).mpr h1)]

variable {Cand Contest : Type*} [Fintype Cand] [Fintype Contest]

namespace BallotStyle

/-- Feasibility of `x : Cand → Cand → ℝ` for the binary linear reformulation of `(CUT)`
(`prob:oracle_mip`). -/
def OracleMIPFeasible (S : BallotStyle Cand Contest) {B : ℕ}
    (β : Fin B → Finset Cand) (x : Cand → Cand → ℝ) : Prop :=
  (∀ i j : Cand, x i j = 0 ∨ x i j = 1) ∧
    (∀ i : Cand, ∑ j : Cand, x i j = 1) ∧
    (∀ j : Cand, ∑ i : Cand, x i j = 1) ∧
    (∑ i : Cand, x i i ≤ (Fintype.card Cand : ℝ) - 2) ∧
    (∀ (b : Fin B) (c : Contest),
      ∑ i ∈ S.candidates c, ∑ j ∈ β b, x i j ≤ (S.maxVotes c : ℝ)) ∧
    (∀ i j : Cand, voteCount β i ≠ voteCount β j → x i j = 0)

@[simp]
theorem oracleMIPFeasible_iff (S : BallotStyle Cand Contest) {B : ℕ}
    (β : Fin B → Finset Cand) (x : Cand → Cand → ℝ) :
    S.OracleMIPFeasible β x ↔
      (∀ i j : Cand, x i j = 0 ∨ x i j = 1) ∧
        (∀ i : Cand, ∑ j : Cand, x i j = 1) ∧
        (∀ j : Cand, ∑ i : Cand, x i j = 1) ∧
        (∑ i : Cand, x i i ≤ (Fintype.card Cand : ℝ) - 2) ∧
        (∀ (b : Fin B) (c : Contest),
          ∑ i ∈ S.candidates c, ∑ j ∈ β b, x i j ≤ (S.maxVotes c : ℝ)) ∧
        (∀ i j : Cand, voteCount β i ≠ voteCount β j → x i j = 0) := by
  rfl

private lemma sum_permMatrix_ballot (S : BallotStyle Cand Contest)
    (σ : Equiv.Perm Cand) (c : Contest) (β_b : Finset Cand) :
    ∑ i ∈ S.candidates c, ∑ j ∈ β_b, permMatrix σ i j = (S.swapContestCount σ c β_b : ℝ) := by
  classical
  rw [S.swapContestCount_eq_card_filter, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hmem : σ i ∈ β_b
  · simp only [hmem, ↓reduceIte, Nat.cast_one]
    rw [Finset.sum_eq_single (σ i)]
    · exact permMatrix_eq_one_iff.mpr rfl
    · intro j _ hj
      exact permMatrix_eq_zero_iff.mpr hj.symm
    · intro hnot
      exact absurd hmem hnot
  · simp only [hmem, ↓reduceIte, Nat.cast_zero]
    refine Finset.sum_eq_zero fun j hj ↦ permMatrix_eq_zero_iff.mpr ?_
    intro heq
    exact hmem (heq ▸ hj)

private lemma trace_permMatrix_le_iff_mem_swapSet (σ : Equiv.Perm Cand) :
    ∑ i : Cand, permMatrix σ i i ≤ (Fintype.card Cand : ℝ) - 2 ↔ σ ∈ swapSet Cand := by
  classical
  constructor
  · intro htr
    rw [mem_swapSet_iff]
    rintro rfl
    have hsum : ∑ i : Cand, permMatrix (1 : Equiv.Perm Cand) i i = (Fintype.card Cand : ℝ) := by
      simp [permMatrix_apply]
    linarith
  · intro hσ
    obtain ⟨i₁, hi₁⟩ := mem_swapSet_iff_exists_ne.mp hσ
    let i₂ := σ i₁
    have hi₁₂ : i₁ ≠ i₂ := hi₁.symm
    have hi₂ : σ i₂ ≠ i₂ := fun heq ↦ hi₁ (σ.injective heq)
    let rest : Finset Cand := Finset.univ \ {i₁, i₂}
    have hsub : ({i₁, i₂} : Finset Cand) ⊆ Finset.univ := Finset.subset_univ _
    have hcard_pair : ({i₁, i₂} : Finset Cand).card = 2 := Finset.card_pair hi₁₂
    have htwo_le : 2 ≤ Fintype.card Cand := by
      rw [← hcard_pair, ← Finset.card_univ]
      exact Finset.card_le_card hsub
    have hsum_eq : ∑ i : Cand, permMatrix σ i i = ∑ i ∈ rest, permMatrix σ i i := by
      rw [← Finset.sum_sdiff hsub]
      have hzero : ∑ i ∈ ({i₁, i₂} : Finset Cand), permMatrix σ i i = 0 := by
        rw [Finset.sum_pair hi₁₂, permMatrix_eq_zero_iff.mpr hi₁, permMatrix_eq_zero_iff.mpr hi₂]
        norm_num
      linarith
    rw [hsum_eq]
    calc
      ∑ i ∈ rest, permMatrix σ i i ≤ ∑ _i ∈ rest, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ ↦ le_one_of_zero_or_one (permMatrix_eq_zero_or_one σ i i)
      _ = (rest.card : ℝ) := by simp
      _ = (Fintype.card Cand : ℝ) - 2 := by
        rw [Finset.card_sdiff_of_subset hsub, Finset.card_univ, hcard_pair, Nat.cast_sub htwo_le]
        norm_num

/-- On any overvote-free deck `β`, `permMatrix σ` is feasible for the oracle MIP if and only if
`σ` is feasible for `(CUT)` (`prob:oracle_mip`). -/
theorem oracleMIPFeasible_permMatrix_iff (S : BallotStyle Cand Contest) {B : ℕ}
    {β : Fin B → Finset Cand} (hβ : ∀ b : Fin B, β b ∈ S.validBallots) (σ : Equiv.Perm Cand) :
    S.OracleMIPFeasible β (permMatrix σ) ↔ S.IsFeasibleOracle β σ := by
  classical
  rw [S.oracleMIPFeasible_iff, S.isFeasibleOracle_iff, S.swapTally_eq_honestTally_iff hβ σ]
  have hrow : ∀ i : Cand, ∑ j : Cand, permMatrix σ i j = 1 := by
    intro i
    rw [Finset.sum_eq_single (σ i)]
    · exact permMatrix_eq_one_iff.mpr rfl
    · intro j _ hj
      exact permMatrix_eq_zero_iff.mpr hj.symm
    · intro hnot
      exact absurd (Finset.mem_univ (σ i)) hnot
  have hcol : ∀ j : Cand, ∑ i : Cand, permMatrix σ i j = 1 := by
    intro j
    rw [Finset.sum_eq_single (σ.symm j)]
    · exact permMatrix_eq_one_iff.mpr (σ.apply_symm_apply j)
    · intro i _ hi
      refine permMatrix_eq_zero_iff.mpr fun heq ↦ hi ?_
      simpa using congr_arg σ.symm heq
    · intro hnot
      exact absurd (Finset.mem_univ (σ.symm j)) hnot
  constructor
  · rintro ⟨_, _, _, h2c, h2d, h2e⟩
    refine ⟨trace_permMatrix_le_iff_mem_swapSet σ |>.mp h2c, ?_, ?_⟩
    · intro i
      by_contra hne
      have h0 := h2e i (σ i) hne
      exact permMatrix_eq_zero_iff.mp h0 rfl
    · intro c b
      have hd := h2d b c
      rw [S.sum_permMatrix_ballot σ c (β b)] at hd
      exact_mod_cast hd
  · rintro ⟨hσ, hvotes, hover⟩
    refine ⟨permMatrix_eq_zero_or_one σ, hrow, hcol,
      trace_permMatrix_le_iff_mem_swapSet σ |>.mpr hσ, ?_, ?_⟩
    · intro b c
      rw [S.sum_permMatrix_ballot σ c (β b)]
      exact_mod_cast hover c b
    · intro i j hij
      refine permMatrix_eq_zero_iff.mpr fun heq ↦ hij ?_
      rw [← heq]
      exact hvotes i

/-- Exact correspondence between feasible solutions `x` of the oracle MIP and feasible
non-identity bijections `σ` of `(CUT)` on any overvote-free deck `β` (`prob:oracle_mip`). -/
theorem oracleMIPFeasible_iff_exists_perm (S : BallotStyle Cand Contest) {B : ℕ}
    {β : Fin B → Finset Cand} (hβ : ∀ b : Fin B, β b ∈ S.validBallots)
    (x : Cand → Cand → ℝ) :
    S.OracleMIPFeasible β x ↔
      ∃ σ : Equiv.Perm Cand, S.IsFeasibleOracle β σ ∧ x = permMatrix σ := by
  constructor
  · intro hx
    rcases (S.oracleMIPFeasible_iff β x).mp hx with ⟨hx01, h2a, h2b, _, _, _⟩
    have hrow : ∀ i : Cand, ∃! j : Cand, x i j = 1 :=
      fun i ↦ existsUnique_eq_one_of_sum_eq_one (hx01 i) (h2a i)
    have hcol : ∀ j : Cand, ∃! i : Cand, x i j = 1 :=
      fun j ↦ existsUnique_eq_one_of_sum_eq_one (fun i ↦ hx01 i j) (h2b j)
    let toF : Cand → Cand := fun i ↦ (hrow i).choose
    let invF : Cand → Cand := fun j ↦ (hcol j).choose
    have hto : ∀ i : Cand, x i (toF i) = 1 := fun i ↦ (hrow i).choose_spec.1
    have hto_uniq : ∀ (i j : Cand), x i j = 1 → j = toF i :=
      fun i j h1 ↦ (hrow i).choose_spec.2 j h1
    have hinv : ∀ j : Cand, x (invF j) j = 1 := fun j ↦ (hcol j).choose_spec.1
    have hinv_uniq : ∀ (j i : Cand), x i j = 1 → i = invF j :=
      fun j i h1 ↦ (hcol j).choose_spec.2 i h1
    let σ : Equiv.Perm Cand :=
      { toFun := toF
        invFun := invF
        left_inv := fun i ↦ (hinv_uniq (toF i) i (hto i)).symm
        right_inv := fun j ↦ (hto_uniq (invF j) j (hinv j)).symm }
    have hx_eq : x = permMatrix σ := by
      rw [eq_permMatrix_iff hx01]
      intro i j
      exact ⟨fun heq ↦ heq ▸ hto i, fun h1 ↦ (hto_uniq i j h1).symm⟩
    rw [hx_eq] at hx
    exact ⟨σ, (S.oracleMIPFeasible_permMatrix_iff hβ σ).mp hx, hx_eq⟩
  · rintro ⟨σ, horacle, rfl⟩
    exact (S.oracleMIPFeasible_permMatrix_iff hβ σ).mpr horacle

end BallotStyle

end OracleMIP

end Papers.arxiv_2308_02306
