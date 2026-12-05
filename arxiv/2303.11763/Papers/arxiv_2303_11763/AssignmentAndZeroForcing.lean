module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Najam Us Saqib, Shumei Hou, Sung Ho Chae,
   Sang-Woon Jeon, "Reconfigurable Intelligent Surface Aided Hybrid Beamforming: Optimal
   Placement and Beamforming Design", arXiv:2303.11763 (v1), https://arxiv.org/abs/2303.11763v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2303_11763.BeamformingScheme
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Section IV-C (Part 2): Sub-Array and RIS Assignment and Zero-Forcing Digital Beamforming

This module formalizes the second half of Section IV-C (lines 500–546) and verifies the
Table II system configuration (Section V-B) of `arXiv:2303.11763v1` under standard Lean axioms:
- **Algorithm 3 (`\label{alg:user_selection}`, lines 500–545)**:
  Greedy argmax-driven iterative sub-array and RIS assignment `alg3GreedyStep`, full $K$-iteration
  loop `alg3Run` and output `alg3Output`, invariant preservation, termination in $K$ iterations
  (`remainingUsers = ∅`), RIS assignment uniqueness, and both eq. (26) capacity conditions.
- **Wired Post-Assignment $\mathbf{F}_A$ and $\mathbf{\Sigma}_j$ (lines 510–513)**:
  Canonical constructors `postAssignmentSubarrayVec`, `postAssignmentFA`, and `postAssignmentSigma`
  selecting argmax direct/RIS codewords, zeroing unassigned sub-arrays and RISs, and satisfying
  $\|\mathbf{f}_{A,l}\|^2 \le 1$.
- **Generalized Zero-Forcing Digital Beamforming (eq. 27 / `\label{eq:digtal_beamforming}`,
  lines 514–525)**:
  Effective channel matrix $\mathbf{W}$, rank necessity $K \le L$ for invertibility of
  $\mathbf{W}\mathbf{W}^\dagger$ (Section II-A, line 175), normalized right pseudo-inverse
  beamformer $\mathbf{F}_D$, exact interference cancellation ($\mathbf{w}_k\mathbf{f}_{D,j} = 0$
  for $k \neq j$), $\|\mathbf{F}_D\|_F^2 = K$, end-to-end Loewner-order transmit power bound
  $E[\|\mathbf{x}\|^2] \le P$, closed-form SINR and achievable sum rate $R_{\mathrm{sum}}$, and
  a full end-to-end Table II physical-channel non-vacuity witness ($K = 2, L = 2, M = 16,
  N = 64, J = 2$).
-/

public section

namespace Papers.arxiv_2303_11763

open scoped BigOperators ComplexConjugate ComplexOrder Matrix

/-! ## Algorithm 3 — Assignment Conditions (Equation 26) and State Transitions -/

/-- Indicator $\mathbf{1}(u_k = j) \in \{0, 1\}$ of whether user $k$ is assigned to RIS $j$
(Section I-B Notation, line 139; Section IV-C, eq. 26 / `\label{eq:assign_condition}`). -/
def isAssignedToRis {K J : ℕ} (u : UserAssignment K J) (k : Fin K) (j : Fin J) : ℕ :=
  if u k = some j then 1 else 0

theorem isAssignedToRis_def {K J : ℕ} (u : UserAssignment K J) (k : Fin K) (j : Fin J) :
    isAssignedToRis u k j = if u k = some j then 1 else 0 := by rfl

/-- First assignment condition in equation (26) (`\label{eq:assign_condition}`, line 504):
$\sum_{k \in [1:K]} \mathbf{1}(u_k = j) \le 1$ for all $j \in [1:J]$. -/
def satisfiesRisCapacityCondition {K J : ℕ} (u : UserAssignment K J) : Prop :=
  ∀ j : Fin J, (∑ k : Fin K, isAssignedToRis u k j) ≤ 1

theorem satisfiesRisCapacityCondition_iff {K J : ℕ} (u : UserAssignment K J) :
    satisfiesRisCapacityCondition u ↔
      ∀ j : Fin J, (∑ k : Fin K, isAssignedToRis u k j) ≤ 1 := by rfl

/-- Second assignment condition in equation (26) (`\label{eq:assign_condition}`, line 505):
$\sum_{j \in [1:J]} \mathbf{1}(u_k = j) \le 1$ for all $k \in [1:K]$. -/
def satisfiesUserCapacityCondition {K J : ℕ} (u : UserAssignment K J) : Prop :=
  ∀ k : Fin K, (∑ j : Fin J, isAssignedToRis u k j) ≤ 1

theorem satisfiesUserCapacityCondition_iff {K J : ℕ} (u : UserAssignment K J) :
    satisfiesUserCapacityCondition u ↔
      ∀ k : Fin K, (∑ j : Fin J, isAssignedToRis u k j) ≤ 1 := by rfl

/-- Every single-valued assignment vector $\mathbf{u} : \mathrm{Fin}\,K \to
\mathrm{Option}(\mathrm{Fin}\,J)$ automatically satisfies the second condition in equation (26). -/
theorem satisfiesUserCapacityCondition_of_assignment {K J : ℕ} (u : UserAssignment K J) :
    satisfiesUserCapacityCondition u := by
  rw [satisfiesUserCapacityCondition_iff]
  intro k
  simp_rw [isAssignedToRis_def]
  cases h : u k with
  | none => simp
  | some j₀ =>
      rw [Finset.sum_eq_single j₀]
      · simp
      · intro j _ hj
        simp [show some j₀ ≠ some j from fun hEq => hj (Option.some.inj hEq).symm]
      · intro hj₀; exact (hj₀ (Finset.mem_univ j₀)).elim

/-- Under the RIS capacity condition in equation (26), each RIS $j$ is assigned to at most one
user: if $u_{k_1} = j$ and $u_{k_2} = j$, then $k_1 = k_2$. -/
theorem ris_unique_of_satisfiesRisCapacityCondition {K J : ℕ} {u : UserAssignment K J}
    (hCap : satisfiesRisCapacityCondition u) {k₁ k₂ : Fin K} {j : Fin J}
    (h₁ : u k₁ = some j) (h₂ : u k₂ = some j) : k₁ = k₂ := by
  by_contra hne
  have hle :
      isAssignedToRis u k₁ j + isAssignedToRis u k₂ j ≤ ∑ k : Fin K, isAssignedToRis u k j := by
    calc isAssignedToRis u k₁ j + isAssignedToRis u k₂ j
      _ = ∑ k ∈ ({k₁, k₂} : Finset (Fin K)), isAssignedToRis u k j :=
          (Finset.sum_pair (f := fun k => isAssignedToRis u k j) hne).symm
      _ ≤ ∑ k ∈ Finset.univ, isAssignedToRis u k j :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have hval₁ : isAssignedToRis u k₁ j = 1 := by simp [isAssignedToRis_def, h₁]
  have hval₂ : isAssignedToRis u k₂ j = 1 := by simp [isAssignedToRis_def, h₂]
  have hbound := (satisfiesRisCapacityCondition_iff u).mp hCap j
  omega

/-- Invariant maintained by Algorithm 3 across all iterations: unassigned users have `none`,
available RISs have not been assigned to any user, and each RIS is assigned to at most one user. -/
def Alg3Invariant {K J : ℕ} (st : Alg3State K J) : Prop :=
  (∀ k ∈ st.remainingUsers, st.assignment k = none) ∧
  (∀ j ∈ st.availableRis, ∀ k : Fin K, st.assignment k ≠ some j) ∧
  satisfiesRisCapacityCondition st.assignment

theorem alg3Invariant_iff {K J : ℕ} (st : Alg3State K J) :
    Alg3Invariant st ↔
      (∀ k ∈ st.remainingUsers, st.assignment k = none) ∧
      (∀ j ∈ st.availableRis, ∀ k : Fin K, st.assignment k ≠ some j) ∧
      satisfiesRisCapacityCondition st.assignment := by rfl

/-- Initial state of Algorithm 3 (Line 2, line 530): $\mathcal{K} = [1:K]$, $\mathcal{J} = [1:J]$,
and all users initialized to direct BS service (`none`). -/
def alg3InitState (K J : ℕ) : Alg3State K J where
  remainingUsers := Finset.univ
  availableRis := Finset.univ
  assignment := fun _ => none

@[simp] theorem alg3InitState_remainingUsers (K J : ℕ) :
    (alg3InitState K J).remainingUsers = Finset.univ := by rfl
@[simp] theorem alg3InitState_availableRis (K J : ℕ) :
    (alg3InitState K J).availableRis = Finset.univ := by rfl
@[simp] theorem alg3InitState_assignment (K J : ℕ) :
    (alg3InitState K J).assignment = fun _ => none := by rfl

/-- The initial state of Algorithm 3 satisfies `Alg3Invariant`. -/
theorem alg3InitState_invariant (K J : ℕ) : Alg3Invariant (alg3InitState K J) := by
  rw [alg3Invariant_iff]
  refine ⟨fun _ _ => rfl, fun _ _ _ => by simp, ?_⟩
  rw [satisfiesRisCapacityCondition_iff]
  intro j; simp [isAssignedToRis_def]

/-- Direct-BS assignment branch of Algorithm 3 (Lines 7–8, lines 535–536): set $u^*_{\bar{k}} = 0$
(`none`) and remove $\bar{k}$ from $\mathcal{K}$. -/
def alg3AssignDirect {K J : ℕ} (st : Alg3State K J) (kBar : Fin K) : Alg3State K J where
  remainingUsers := st.remainingUsers.erase kBar
  availableRis := st.availableRis
  assignment := Function.update st.assignment kBar none

@[simp] theorem alg3AssignDirect_remainingUsers {K J : ℕ} (st : Alg3State K J) (kBar : Fin K) :
    (alg3AssignDirect st kBar).remainingUsers = st.remainingUsers.erase kBar := by rfl
@[simp] theorem alg3AssignDirect_availableRis {K J : ℕ} (st : Alg3State K J) (kBar : Fin K) :
    (alg3AssignDirect st kBar).availableRis = st.availableRis := by rfl
@[simp] theorem alg3AssignDirect_assignment {K J : ℕ} (st : Alg3State K J) (kBar : Fin K) :
    (alg3AssignDirect st kBar).assignment = Function.update st.assignment kBar none := by rfl

/-- RIS assignment branch of Algorithm 3 (Lines 10–11, lines 538–539): set $u^*_{\bar{k}} = \bar{j}$
and remove $\bar{k}$ from $\mathcal{K}$ and $\bar{j}$ from $\mathcal{J}$. -/
def alg3AssignRis {K J : ℕ} (st : Alg3State K J) (kBar : Fin K) (jBar : Fin J) :
    Alg3State K J where
  remainingUsers := st.remainingUsers.erase kBar
  availableRis := st.availableRis.erase jBar
  assignment := Function.update st.assignment kBar (some jBar)

@[simp] theorem alg3AssignRis_remainingUsers {K J : ℕ} (st : Alg3State K J) (kBar : Fin K)
    (jBar : Fin J) : (alg3AssignRis st kBar jBar).remainingUsers = st.remainingUsers.erase kBar :=
  by rfl
@[simp] theorem alg3AssignRis_availableRis {K J : ℕ} (st : Alg3State K J) (kBar : Fin K)
    (jBar : Fin J) :
    (alg3AssignRis st kBar jBar).availableRis = st.availableRis.erase jBar := by rfl
@[simp] theorem alg3AssignRis_assignment {K J : ℕ} (st : Alg3State K J) (kBar : Fin K)
    (jBar : Fin J) :
    (alg3AssignRis st kBar jBar).assignment =
      Function.update st.assignment kBar (some jBar) := by rfl

/-- The direct-BS assignment step (Lines 7–8 of Algorithm 3) preserves `Alg3Invariant`. -/
theorem alg3AssignDirect_preserves_invariant {K J : ℕ} (st : Alg3State K J)
    (kBar : Fin K) (hkBar : kBar ∈ st.remainingUsers) (hInv : Alg3Invariant st) :
    Alg3Invariant (alg3AssignDirect st kBar) := by
  rw [alg3Invariant_iff] at hInv ⊢
  rcases hInv with ⟨hRem, hAvail, hCap⟩
  have hEq : Function.update st.assignment kBar none = st.assignment := by
    funext k
    by_cases hk : k = kBar
    · subst hk; rw [Function.update_self]; exact (hRem k hkBar).symm
    · rw [Function.update_of_ne hk]
  refine ⟨fun k hk => ?_, fun j hj k => ?_, ?_⟩
  · rw [alg3AssignDirect_assignment, hEq]
    exact hRem k (Finset.mem_of_mem_erase hk)
  · rw [alg3AssignDirect_assignment, hEq]
    exact hAvail j hj k
  · rw [alg3AssignDirect_assignment, hEq]; exact hCap

/-- The RIS assignment step (Lines 10–11 of Algorithm 3) preserves `Alg3Invariant` whenever
$\bar{k} \in \mathcal{K}$ and $\bar{j} \in \mathcal{J}$. -/
theorem alg3AssignRis_preserves_invariant {K J : ℕ} (st : Alg3State K J)
    (kBar : Fin K) (jBar : Fin J) (hkBar : kBar ∈ st.remainingUsers)
    (hjBar : jBar ∈ st.availableRis) (hInv : Alg3Invariant st) :
    Alg3Invariant (alg3AssignRis st kBar jBar) := by
  rw [alg3Invariant_iff] at hInv ⊢
  rcases hInv with ⟨hRem, hAvail, hCap⟩
  refine ⟨fun k hk => ?_, fun j hj k => ?_, ?_⟩
  · rw [alg3AssignRis_remainingUsers] at hk
    rw [alg3AssignRis_assignment, Function.update_of_ne (Finset.mem_erase.mp hk).1]
    exact hRem k (Finset.mem_of_mem_erase hk)
  · rw [alg3AssignRis_availableRis] at hj
    rw [alg3AssignRis_assignment]
    have hjne : j ≠ jBar := (Finset.mem_erase.mp hj).1
    by_cases hk : k = kBar
    · subst hk; rw [Function.update_self]; exact fun hEq => hjne (Option.some.inj hEq).symm
    · rw [Function.update_of_ne hk]; exact hAvail j (Finset.mem_of_mem_erase hj) k
  · rw [satisfiesRisCapacityCondition_iff]
    intro j
    rw [alg3AssignRis_assignment]
    simp_rw [isAssignedToRis_def]
    by_cases hj : j = jBar
    · subst hj
      rw [Finset.sum_eq_single kBar]
      · simp
      · intro k _ hk; simp [Function.update_of_ne hk, hAvail j hjBar k]
      · intro hk; exact (hk (Finset.mem_univ kBar)).elim
    · have hterm : ∀ k : Fin K,
          (if Function.update st.assignment kBar (some jBar) k = some j then 1 else 0) =
            isAssignedToRis st.assignment k j := by
        intro k
        rw [isAssignedToRis_def]
        by_cases hk : k = kBar
        · subst hk
          have hne : (some jBar : Option (Fin J)) ≠ some j :=
            fun hEq => hj (Option.some.inj hEq).symm
          simp [hRem k hkBar, hne]
        · simp [Function.update_of_ne hk]
      simp_rw [hterm]
      exact (satisfiesRisCapacityCondition_iff st.assignment).mp hCap j

/-- Single step of Algorithm 3 (`\label{alg:user_selection}`, Lines 4–12, lines 532–542)
parameterized by maximizing direct and RIS choices. -/
noncomputable def alg3Step {K J : ℕ} (st : Alg3State K J) (snrMax snrRisMax : ℝ)
    (kDirect : Fin K) (risChoice : Option (Fin K × Fin J)) : Alg3State K J :=
  match risChoice with
  | none => alg3AssignDirect st kDirect
  | some (kRis, jRis) =>
      let _ := Classical.propDecidable (snrMax ≥ snrRisMax)
      if snrMax ≥ snrRisMax then alg3AssignDirect st kDirect else alg3AssignRis st kRis jRis

theorem alg3Step_def {K J : ℕ} (st : Alg3State K J) (snrMax snrRisMax : ℝ)
    (kDirect : Fin K) (risChoice : Option (Fin K × Fin J)) :
    alg3Step st snrMax snrRisMax kDirect risChoice =
      match risChoice with
      | none => alg3AssignDirect st kDirect
      | some (kRis, jRis) =>
          let _ := Classical.propDecidable (snrMax ≥ snrRisMax)
          if snrMax ≥ snrRisMax then alg3AssignDirect st kDirect
          else alg3AssignRis st kRis jRis := by rfl

/-- Every valid step of Algorithm 3 preserves `Alg3Invariant`. -/
theorem alg3Step_preserves_invariant {K J : ℕ} (st : Alg3State K J) (snrMax snrRisMax : ℝ)
    (kDirect : Fin K) (hkDirect : kDirect ∈ st.remainingUsers)
    (risChoice : Option (Fin K × Fin J))
    (hRisChoice : ∀ p, risChoice = some p → p.1 ∈ st.remainingUsers ∧ p.2 ∈ st.availableRis)
    (hInv : Alg3Invariant st) :
    Alg3Invariant (alg3Step st snrMax snrRisMax kDirect risChoice) := by
  rw [alg3Step_def]
  cases hChoice : risChoice with
  | none => exact alg3AssignDirect_preserves_invariant st kDirect hkDirect hInv
  | some p =>
      obtain ⟨hkRis, hjRis⟩ := hRisChoice p hChoice
      dsimp only
      split_ifs
      · exact alg3AssignDirect_preserves_invariant st kDirect hkDirect hInv
      · exact alg3AssignRis_preserves_invariant st p.1 p.2 hkRis hjRis hInv

/-- Any state satisfying `Alg3Invariant` satisfies both capacity conditions in equation (26)
(`\label{eq:assign_condition}`, lines 503–509). -/
theorem alg3State_satisfies_assign_conditions {K J : ℕ} (st : Alg3State K J)
    (hInv : Alg3Invariant st) :
    satisfiesRisCapacityCondition st.assignment ∧ satisfiesUserCapacityCondition st.assignment :=
  ⟨((alg3Invariant_iff st).mp hInv).2.2, satisfiesUserCapacityCondition_of_assignment st.assignment⟩

/-! ## Genuine Argmax-Driven Greedy Algorithm 3 Loop -/

private theorem directDomain_nonempty {K J V : ℕ} (hV : 0 < V) (st : Alg3State K J)
    (hRem : st.remainingUsers.Nonempty) :
    (st.remainingUsers ×ˢ (Finset.univ : Finset (Fin V))).Nonempty := by
  rcases hRem with ⟨k, hk⟩
  exact ⟨(k, ⟨0, hV⟩), Finset.mem_product.mpr ⟨hk, Finset.mem_univ _⟩⟩

private theorem risDomain_nonempty {K J W : ℕ} (hW : 0 < W) (st : Alg3State K J)
    (hRem : st.remainingUsers.Nonempty) (hAvail : st.availableRis.Nonempty) :
    (st.remainingUsers ×ˢ (st.availableRis ×ˢ (Finset.univ : Finset (Fin W)))).Nonempty := by
  rcases hRem with ⟨k, hk⟩
  rcases hAvail with ⟨j, hj⟩
  exact ⟨(k, j, ⟨0, hW⟩),
    Finset.mem_product.mpr ⟨hk, Finset.mem_product.mpr ⟨hj, Finset.mem_univ _⟩⟩⟩

/-- Maximizing user-codeword pair $(\bar{k}, \bar{i}) \in \mathcal{K} \times [1:V]$ for the
direct BS SNR in Algorithm 3, Line 4 (`\label{alg:user_selection}`, line 532). -/
noncomputable def alg3BestDirectPair {K J V : ℕ} (hV : 0 < V) (snrDirect : Fin K → Fin V → ℝ)
    (st : Alg3State K J) (hRem : st.remainingUsers.Nonempty) : Fin K × Fin V :=
  Classical.choose
    (Finset.exists_max_image (st.remainingUsers ×ˢ (Finset.univ : Finset (Fin V)))
      (fun p : Fin K × Fin V => snrDirect p.1 p.2) (directDomain_nonempty hV st hRem))

/-- The selected direct user $\bar{k}$ belongs to $\mathcal{K}$. -/
theorem alg3BestDirectPair_mem_remainingUsers {K J V : ℕ} (hV : 0 < V)
    (snrDirect : Fin K → Fin V → ℝ) (st : Alg3State K J) (hRem : st.remainingUsers.Nonempty) :
    (alg3BestDirectPair hV snrDirect st hRem).1 ∈ st.remainingUsers :=
  (Finset.mem_product.mp
    (Classical.choose_spec (Finset.exists_max_image
      (st.remainingUsers ×ˢ (Finset.univ : Finset (Fin V)))
      (fun p : Fin K × Fin V => snrDirect p.1 p.2) (directDomain_nonempty hV st hRem))).1).1

/-- Maximum direct BS SNR $\mathrm{SNR}_{\max} = \max_{k \in \mathcal{K},\, i \in [1:V]}
\mathrm{SNR}_k(i)$ in Algorithm 3, Line 4 (`\label{alg:user_selection}`, line 532). -/
noncomputable def alg3MaxDirectSNR {K J V : ℕ} (hV : 0 < V) (snrDirect : Fin K → Fin V → ℝ)
    (st : Alg3State K J) (hRem : st.remainingUsers.Nonempty) : ℝ :=
  let p := alg3BestDirectPair hV snrDirect st hRem
  snrDirect p.1 p.2

theorem alg3MaxDirectSNR_def {K J V : ℕ} (hV : 0 < V) (snrDirect : Fin K → Fin V → ℝ)
    (st : Alg3State K J) (hRem : st.remainingUsers.Nonempty) :
    alg3MaxDirectSNR hV snrDirect st hRem =
      snrDirect (alg3BestDirectPair hV snrDirect st hRem).1
        (alg3BestDirectPair hV snrDirect st hRem).2 := by rfl

/-- Every remaining user-codeword pair $(k, i) \in \mathcal{K} \times [1:V]$ has direct SNR at
most `alg3MaxDirectSNR`. -/
theorem le_alg3MaxDirectSNR {K J V : ℕ} (hV : 0 < V) (snrDirect : Fin K → Fin V → ℝ)
    (st : Alg3State K J) (hRem : st.remainingUsers.Nonempty)
    {k : Fin K} (hk : k ∈ st.remainingUsers) (i : Fin V) :
    snrDirect k i ≤ alg3MaxDirectSNR hV snrDirect st hRem :=
  (Classical.choose_spec (Finset.exists_max_image
    (st.remainingUsers ×ˢ (Finset.univ : Finset (Fin V)))
    (fun p : Fin K × Fin V => snrDirect p.1 p.2) (directDomain_nonempty hV st hRem))).2
    (k, i) (Finset.mem_product.mpr ⟨hk, Finset.mem_univ i⟩)

/-- Maximizing user-RIS-codeword triple $(\tilde{k}, \bar{j}, \bar{i}) \in
\mathcal{K} \times \mathcal{J} \times [1:W]$ for the RIS SNR in Algorithm 3, Line 5
(`\label{alg:user_selection}`, line 533). -/
noncomputable def alg3BestRisTriple {K J W : ℕ} (hW : 0 < W)
    (snrRis : Fin K → Fin J → Fin W → ℝ) (st : Alg3State K J)
    (hRem : st.remainingUsers.Nonempty) (hAvail : st.availableRis.Nonempty) :
    Fin K × Fin J × Fin W :=
  Classical.choose
    (Finset.exists_max_image
      (st.remainingUsers ×ˢ (st.availableRis ×ˢ (Finset.univ : Finset (Fin W))))
      (fun t : Fin K × Fin J × Fin W => snrRis t.1 t.2.1 t.2.2)
      (risDomain_nonempty hW st hRem hAvail))

/-- The selected RIS-served user $\tilde{k}$ belongs to $\mathcal{K}$. -/
theorem alg3BestRisTriple_mem_remainingUsers {K J W : ℕ} (hW : 0 < W)
    (snrRis : Fin K → Fin J → Fin W → ℝ) (st : Alg3State K J)
    (hRem : st.remainingUsers.Nonempty) (hAvail : st.availableRis.Nonempty) :
    (alg3BestRisTriple hW snrRis st hRem hAvail).1 ∈ st.remainingUsers :=
  (Finset.mem_product.mp
    (Classical.choose_spec (Finset.exists_max_image
      (st.remainingUsers ×ˢ (st.availableRis ×ˢ (Finset.univ : Finset (Fin W))))
      (fun t : Fin K × Fin J × Fin W => snrRis t.1 t.2.1 t.2.2)
      (risDomain_nonempty hW st hRem hAvail))).1).1

/-- The selected RIS $\bar{j}$ belongs to $\mathcal{J}$. -/
theorem alg3BestRisTriple_mem_availableRis {K J W : ℕ} (hW : 0 < W)
    (snrRis : Fin K → Fin J → Fin W → ℝ) (st : Alg3State K J)
    (hRem : st.remainingUsers.Nonempty) (hAvail : st.availableRis.Nonempty) :
    (alg3BestRisTriple hW snrRis st hRem hAvail).2.1 ∈ st.availableRis :=
  (Finset.mem_product.mp (Finset.mem_product.mp
    (Classical.choose_spec (Finset.exists_max_image
      (st.remainingUsers ×ˢ (st.availableRis ×ˢ (Finset.univ : Finset (Fin W))))
      (fun t : Fin K × Fin J × Fin W => snrRis t.1 t.2.1 t.2.2)
      (risDomain_nonempty hW st hRem hAvail))).1).2).1

/-- Maximum RIS SNR $\mathrm{SNR}_{\max}^{[\mathrm{RIS}]}$ in Algorithm 3, Line 5
(`\label{alg:user_selection}`, line 533). -/
noncomputable def alg3MaxRisSNR {K J W : ℕ} (hW : 0 < W) (snrRis : Fin K → Fin J → Fin W → ℝ)
    (st : Alg3State K J) (hRem : st.remainingUsers.Nonempty)
    (hAvail : st.availableRis.Nonempty) : ℝ :=
  let t := alg3BestRisTriple hW snrRis st hRem hAvail
  snrRis t.1 t.2.1 t.2.2

theorem alg3MaxRisSNR_def {K J W : ℕ} (hW : 0 < W) (snrRis : Fin K → Fin J → Fin W → ℝ)
    (st : Alg3State K J) (hRem : st.remainingUsers.Nonempty)
    (hAvail : st.availableRis.Nonempty) :
    alg3MaxRisSNR hW snrRis st hRem hAvail =
      snrRis (alg3BestRisTriple hW snrRis st hRem hAvail).1
        (alg3BestRisTriple hW snrRis st hRem hAvail).2.1
        (alg3BestRisTriple hW snrRis st hRem hAvail).2.2 := by rfl

/-- Every triple $(k, j, i) \in \mathcal{K} \times \mathcal{J} \times [1:W]$ has RIS SNR at most
`alg3MaxRisSNR`. -/
theorem le_alg3MaxRisSNR {K J W : ℕ} (hW : 0 < W) (snrRis : Fin K → Fin J → Fin W → ℝ)
    (st : Alg3State K J) (hRem : st.remainingUsers.Nonempty) (hAvail : st.availableRis.Nonempty)
    {k : Fin K} (hk : k ∈ st.remainingUsers) {j : Fin J} (hj : j ∈ st.availableRis) (i : Fin W) :
    snrRis k j i ≤ alg3MaxRisSNR hW snrRis st hRem hAvail :=
  (Classical.choose_spec (Finset.exists_max_image
    (st.remainingUsers ×ˢ (st.availableRis ×ˢ (Finset.univ : Finset (Fin W))))
    (fun t : Fin K × Fin J × Fin W => snrRis t.1 t.2.1 t.2.2)
    (risDomain_nonempty hW st hRem hAvail))).2
    (k, j, i) (Finset.mem_product.mpr ⟨hk, Finset.mem_product.mpr ⟨hj, Finset.mem_univ i⟩⟩)

/-- Genuine argmax-driven greedy iteration of Algorithm 3 (`\label{alg:user_selection}`,
Lines 4–12, lines 532–542): returns `st` if $\mathcal{K} = \emptyset$, assigns the direct
maximizer if $\mathcal{J} = \emptyset$ or
$\mathrm{SNR}_{\max} \ge \mathrm{SNR}_{\max}^{[\mathrm{RIS}]}$,
and assigns the RIS maximizer otherwise. -/
noncomputable def alg3GreedyStep {K J V W : ℕ} (hV : 0 < V) (hW : 0 < W)
    (snrDirect : Fin K → Fin V → ℝ) (snrRis : Fin K → Fin J → Fin W → ℝ)
    (st : Alg3State K J) : Alg3State K J :=
  if hRem : st.remainingUsers.Nonempty then
    if hAvail : st.availableRis.Nonempty then
      let _ := Classical.propDecidable
        (alg3MaxDirectSNR hV snrDirect st hRem ≥ alg3MaxRisSNR hW snrRis st hRem hAvail)
      if alg3MaxDirectSNR hV snrDirect st hRem ≥ alg3MaxRisSNR hW snrRis st hRem hAvail then
        alg3AssignDirect st (alg3BestDirectPair hV snrDirect st hRem).1
      else
        let t := alg3BestRisTriple hW snrRis st hRem hAvail
        alg3AssignRis st t.1 t.2.1
    else
      alg3AssignDirect st (alg3BestDirectPair hV snrDirect st hRem).1
  else
    st

theorem alg3GreedyStep_def {K J V W : ℕ} (hV : 0 < V) (hW : 0 < W)
    (snrDirect : Fin K → Fin V → ℝ) (snrRis : Fin K → Fin J → Fin W → ℝ)
    (st : Alg3State K J) :
    alg3GreedyStep hV hW snrDirect snrRis st =
      if hRem : st.remainingUsers.Nonempty then
        if hAvail : st.availableRis.Nonempty then
          let _ := Classical.propDecidable
            (alg3MaxDirectSNR hV snrDirect st hRem ≥ alg3MaxRisSNR hW snrRis st hRem hAvail)
          if alg3MaxDirectSNR hV snrDirect st hRem ≥ alg3MaxRisSNR hW snrRis st hRem hAvail then
            alg3AssignDirect st (alg3BestDirectPair hV snrDirect st hRem).1
          else
            let t := alg3BestRisTriple hW snrRis st hRem hAvail
            alg3AssignRis st t.1 t.2.1
        else
          alg3AssignDirect st (alg3BestDirectPair hV snrDirect st hRem).1
      else
        st := by rfl

/-- Every greedy iteration of Algorithm 3 preserves `Alg3Invariant`. -/
theorem alg3GreedyStep_preserves_invariant {K J V W : ℕ} (hV : 0 < V) (hW : 0 < W)
    (snrDirect : Fin K → Fin V → ℝ) (snrRis : Fin K → Fin J → Fin W → ℝ)
    (st : Alg3State K J) (hInv : Alg3Invariant st) :
    Alg3Invariant (alg3GreedyStep hV hW snrDirect snrRis st) := by
  rw [alg3GreedyStep_def]
  split_ifs with hRem hAvail hCmp
  · exact alg3AssignDirect_preserves_invariant st _
      (alg3BestDirectPair_mem_remainingUsers hV snrDirect st hRem) hInv
  · exact alg3AssignRis_preserves_invariant st _ _
      (alg3BestRisTriple_mem_remainingUsers hW snrRis st hRem hAvail)
      (alg3BestRisTriple_mem_availableRis hW snrRis st hRem hAvail) hInv
  · exact alg3AssignDirect_preserves_invariant st _
      (alg3BestDirectPair_mem_remainingUsers hV snrDirect st hRem) hInv
  · exact hInv

/-- Whenever $\mathcal{K} \neq \emptyset$, one greedy iteration of Algorithm 3 reduces
$|\mathcal{K}|$ by exactly $1$. -/
theorem alg3GreedyStep_card_remainingUsers {K J V W : ℕ} (hV : 0 < V) (hW : 0 < W)
    (snrDirect : Fin K → Fin V → ℝ) (snrRis : Fin K → Fin J → Fin W → ℝ)
    (st : Alg3State K J) (hRem : st.remainingUsers.Nonempty) :
    (alg3GreedyStep hV hW snrDirect snrRis st).remainingUsers.card + 1 =
      st.remainingUsers.card := by
  rw [alg3GreedyStep_def]
  split_ifs with hAvail hCmp
  · rw [alg3AssignDirect_remainingUsers]
    exact Finset.card_erase_add_one (alg3BestDirectPair_mem_remainingUsers hV snrDirect st hRem)
  · rw [alg3AssignRis_remainingUsers]
    exact Finset.card_erase_add_one (alg3BestRisTriple_mem_remainingUsers hW snrRis st hRem hAvail)
  · rw [alg3AssignDirect_remainingUsers]
    exact Finset.card_erase_add_one (alg3BestDirectPair_mem_remainingUsers hV snrDirect st hRem)

/-- Full $K$-iteration execution of Algorithm 3 (`\label{alg:user_selection}`, Lines 2–13). -/
noncomputable def alg3Run {K J V W : ℕ} (hV : 0 < V) (hW : 0 < W)
    (snrDirect : Fin K → Fin V → ℝ) (snrRis : Fin K → Fin J → Fin W → ℝ) : Alg3State K J :=
  (alg3GreedyStep hV hW snrDirect snrRis)^[K] (alg3InitState K J)

theorem alg3Run_def {K J V W : ℕ} (hV : 0 < V) (hW : 0 < W)
    (snrDirect : Fin K → Fin V → ℝ) (snrRis : Fin K → Fin J → Fin W → ℝ) :
    alg3Run hV hW snrDirect snrRis =
      (alg3GreedyStep hV hW snrDirect snrRis)^[K] (alg3InitState K J) := by rfl

/-- Output assignment vector $\mathbf{u}^*$ returned by Algorithm 3 (`\label{alg:user_selection}`,
Line 14, line 544). -/
noncomputable def alg3Output {K J V W : ℕ} (hV : 0 < V) (hW : 0 < W)
    (snrDirect : Fin K → Fin V → ℝ) (snrRis : Fin K → Fin J → Fin W → ℝ) : UserAssignment K J :=
  (alg3Run hV hW snrDirect snrRis).assignment

theorem alg3Output_def {K J V W : ℕ} (hV : 0 < V) (hW : 0 < W)
    (snrDirect : Fin K → Fin V → ℝ) (snrRis : Fin K → Fin J → Fin W → ℝ) :
    alg3Output hV hW snrDirect snrRis = (alg3Run hV hW snrDirect snrRis).assignment := by rfl

private theorem alg3GreedyStep_iterate_invariant {K J V W : ℕ} (hV : 0 < V) (hW : 0 < W)
    (snrDirect : Fin K → Fin V → ℝ) (snrRis : Fin K → Fin J → Fin W → ℝ) (n : ℕ) :
    Alg3Invariant ((alg3GreedyStep hV hW snrDirect snrRis)^[n] (alg3InitState K J)) := by
  induction n with
  | zero => exact alg3InitState_invariant K J
  | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact alg3GreedyStep_preserves_invariant hV hW snrDirect snrRis _ ih

/-- The final state returned by Algorithm 3 satisfies `Alg3Invariant`. -/
theorem alg3Run_invariant {K J V W : ℕ} (hV : 0 < V) (hW : 0 < W)
    (snrDirect : Fin K → Fin V → ℝ) (snrRis : Fin K → Fin J → Fin W → ℝ) :
    Alg3Invariant (alg3Run hV hW snrDirect snrRis) :=
  alg3GreedyStep_iterate_invariant hV hW snrDirect snrRis K

private theorem alg3GreedyStep_iterate_card_remainingUsers {K J V W : ℕ} (hV : 0 < V) (hW : 0 < W)
    (snrDirect : Fin K → Fin V → ℝ) (snrRis : Fin K → Fin J → Fin W → ℝ) :
    ∀ n : ℕ, n ≤ K →
      ((alg3GreedyStep hV hW snrDirect snrRis)^[n] (alg3InitState K J)).remainingUsers.card + n =
        K := by
  intro n
  induction n with
  | zero => intro _; simp
  | succ m ih =>
      intro hm
      have hcard := ih (Nat.le_of_succ_le hm)
      have hRem :
          ((alg3GreedyStep hV hW snrDirect snrRis)^[m]
            (alg3InitState K J)).remainingUsers.Nonempty :=
        Finset.card_pos.mp (by omega)
      rw [Function.iterate_succ_apply']
      have hstep := alg3GreedyStep_card_remainingUsers hV hW snrDirect snrRis _ hRem
      omega

/-- Termination of Algorithm 3 (`\label{alg:user_selection}`, Lines 3–13): after $K$ greedy
iterations, all $K$ users have been assigned ($\mathcal{K} = \emptyset$). -/
theorem alg3Run_remainingUsers_empty {K J V W : ℕ} (hV : 0 < V) (hW : 0 < W)
    (snrDirect : Fin K → Fin V → ℝ) (snrRis : Fin K → Fin J → Fin W → ℝ) :
    (alg3Run hV hW snrDirect snrRis).remainingUsers = ∅ := by
  have hcard := alg3GreedyStep_iterate_card_remainingUsers hV hW snrDirect snrRis K (le_refl K)
  exact Finset.card_eq_zero.mp (by rw [alg3Run_def]; omega)

/-- Unconditional guarantee of equation (26) (`\label{eq:assign_condition}`, line 509):
`alg3Output` satisfies both the RIS capacity condition and the user capacity condition. -/
theorem alg3Output_satisfies_assign_conditions {K J V W : ℕ} (hV : 0 < V) (hW : 0 < W)
    (snrDirect : Fin K → Fin V → ℝ) (snrRis : Fin K → Fin J → Fin W → ℝ) :
    satisfiesRisCapacityCondition (alg3Output hV hW snrDirect snrRis) ∧
      satisfiesUserCapacityCondition (alg3Output hV hW snrDirect snrRis) := by
  rw [alg3Output_def]
  exact alg3State_satisfies_assign_conditions _ (alg3Run_invariant hV hW snrDirect snrRis)

/-- RIS assignment uniqueness for Algorithm 3: if two users $k_1, k_2 \in [1:K]$ are both assigned
to the same RIS $j \in [1:J]$ by `alg3Output`, then $k_1 = k_2$. -/
theorem alg3Output_ris_unique {K J V W : ℕ} (hV : 0 < V) (hW : 0 < W)
    (snrDirect : Fin K → Fin V → ℝ) (snrRis : Fin K → Fin J → Fin W → ℝ)
    {k₁ k₂ : Fin K} {j : Fin J}
    (h₁ : alg3Output hV hW snrDirect snrRis k₁ = some j)
    (h₂ : alg3Output hV hW snrDirect snrRis k₂ = some j) : k₁ = k₂ :=
  ris_unique_of_satisfiesRisCapacityCondition
    (alg3Output_satisfies_assign_conditions hV hW snrDirect snrRis).1 h₁ h₂

/-! ## Wired Post-Assignment $\mathbf{F}_A$ and $\mathbf{\Sigma}_j$ (Lines 510–513) -/

/-- Post-assignment sub-array analog beamforming vector construction (Section IV-C, lines 510–513):
assigned sub-arrays use either the best direct codeword (`uStar k = none`) or the RIS LoS steering
vector (`uStar k = some j`), while unassigned sub-arrays are set to $\mathbf{0}_M$. -/
def assignedSubarrayAnalogVec {L K J M : ℕ}
    (subarrayToUser : Fin L → Option (Fin K)) (uStar : UserAssignment K J)
    (bestDirectVec : Fin K → Fin M → ℂ) (risSteeringVec : Fin J → Fin M → ℂ)
    (l : Fin L) : Fin M → ℂ :=
  match subarrayToUser l with
  | none => 0
  | some k =>
      match uStar k with
      | none => bestDirectVec k
      | some j => risSteeringVec j

theorem assignedSubarrayAnalogVec_def {L K J M : ℕ}
    (subarrayToUser : Fin L → Option (Fin K)) (uStar : UserAssignment K J)
    (bestDirectVec : Fin K → Fin M → ℂ) (risSteeringVec : Fin J → Fin M → ℂ) (l : Fin L) :
    assignedSubarrayAnalogVec subarrayToUser uStar bestDirectVec risSteeringVec l =
      match subarrayToUser l with
      | none => 0
      | some k =>
          match uStar k with
          | none => bestDirectVec k
          | some j => risSteeringVec j := by rfl

/-- Post-assignment RIS reflection matrix construction (Section IV-C, lines 511–513): assigned
RISs apply their maximizing reflection codeword while unassigned RISs are set to $\mathbf{0}$. -/
def assignedRisReflectionMatrix {K J N : ℕ} (risToUser : Fin J → Option (Fin K))
    (bestRisCodeword : Fin K → Fin J → Matrix (Fin N) (Fin N) ℂ)
    (j : Fin J) : Matrix (Fin N) (Fin N) ℂ :=
  match risToUser j with
  | none => 0
  | some k => bestRisCodeword k j

theorem assignedRisReflectionMatrix_def {K J N : ℕ} (risToUser : Fin J → Option (Fin K))
    (bestRisCodeword : Fin K → Fin J → Matrix (Fin N) (Fin N) ℂ) (j : Fin J) :
    assignedRisReflectionMatrix risToUser bestRisCodeword j =
      match risToUser j with
      | none => 0
      | some k => bestRisCodeword k j := by rfl

/-- Canonical sub-array-to-user mapping assigning sub-array $l$ to user $l$ when $l < K$ and
leaving sub-arrays $l \ge K$ unassigned (`none`) (Section IV-C, lines 510–513). -/
def defaultSubarrayToUser {K L : ℕ} (l : Fin L) : Option (Fin K) :=
  if h : l.val < K then some ⟨l.val, h⟩ else none

theorem defaultSubarrayToUser_def {K L : ℕ} (l : Fin L) :
    defaultSubarrayToUser (K := K) l =
      if h : l.val < K then some ⟨l.val, h⟩ else none := by rfl

/-- Under $K \le L$, every user $k \in \mathrm{Fin}\,K$ is assigned to sub-array
`Fin.castLE hKL k`. -/
theorem defaultSubarrayToUser_castLE {K L : ℕ} (hKL : K ≤ L) (k : Fin K) :
    defaultSubarrayToUser (Fin.castLE hKL k) = some k := by
  rw [defaultSubarrayToUser_def]; simp [k.isLt]

/-- Unique user $k \in \mathrm{Fin}\,K$ assigned to RIS $j$ under `uStar`, or `none` if RIS $j$
is unassigned (Section IV-C, lines 511–513). -/
noncomputable def uniqueUserOfRis {K J : ℕ} (uStar : UserAssignment K J) (j : Fin J) :
    Option (Fin K) :=
  if h : ∃ k : Fin K, uStar k = some j then some (Classical.choose h) else none

theorem uniqueUserOfRis_def {K J : ℕ} (uStar : UserAssignment K J) (j : Fin J) :
    uniqueUserOfRis uStar j =
      if h : ∃ k : Fin K, uStar k = some j then some (Classical.choose h) else none := by
  rfl

/-- Under the RIS capacity condition in equation (26), `uniqueUserOfRis uStar j = some k` if and
only if $u^*_k = j$. -/
theorem uniqueUserOfRis_eq_some_iff {K J : ℕ} {uStar : UserAssignment K J}
    (hCap : satisfiesRisCapacityCondition uStar) (j : Fin J) (k : Fin K) :
    uniqueUserOfRis uStar j = some k ↔ uStar k = some j := by
  rw [uniqueUserOfRis_def]
  split_ifs with hex
  · constructor
    · intro hEq
      have hk : Classical.choose hex = k := Option.some.inj hEq
      rw [← hk]; exact Classical.choose_spec hex
    · intro hk
      exact congrArg some (ris_unique_of_satisfiesRisCapacityCondition hCap
        (Classical.choose_spec hex) hk)
  · exact ⟨fun hEq => by simp at hEq, fun hk => (hex ⟨k, hk⟩).elim⟩

/-- `uniqueUserOfRis uStar j = none` if and only if no user is assigned to RIS $j$. -/
theorem uniqueUserOfRis_eq_none_iff {K J : ℕ} (uStar : UserAssignment K J) (j : Fin J) :
    uniqueUserOfRis uStar j = none ↔ ∀ k : Fin K, uStar k ≠ some j := by
  rw [uniqueUserOfRis_def]
  split_ifs with hex
  · exact ⟨fun hEq => by simp at hEq, fun hnone =>
      let ⟨k, hk⟩ := hex; (hnone k hk).elim⟩
  · exact ⟨fun _ k hk => hex ⟨k, hk⟩, fun _ => rfl⟩

/-- Direct BS codeword index $i^*_k \in \mathrm{Fin}\,V$ maximizing $\mathrm{SNR}_k(i)$ for
user $k$ (Section IV-C, line 510). -/
noncomputable def bestDirectCodewordIdx {K V : ℕ} (hV : 0 < V)
    (snrDirect : Fin K → Fin V → ℝ) (k : Fin K) : Fin V :=
  Classical.choose
    (Finset.exists_max_image (Finset.univ : Finset (Fin V)) (snrDirect k)
      ⟨⟨0, hV⟩, Finset.mem_univ _⟩)

/-- Optimality of `bestDirectCodewordIdx`: $\mathrm{SNR}_k(i) \le \mathrm{SNR}_k(i^*_k)$. -/
theorem le_snrDirect_bestDirectCodewordIdx {K V : ℕ} (hV : 0 < V)
    (snrDirect : Fin K → Fin V → ℝ) (k : Fin K) (i : Fin V) :
    snrDirect k i ≤ snrDirect k (bestDirectCodewordIdx hV snrDirect k) :=
  (Classical.choose_spec (Finset.exists_max_image (Finset.univ : Finset (Fin V)) (snrDirect k)
    ⟨⟨0, hV⟩, Finset.mem_univ _⟩)).2 i (Finset.mem_univ i)

/-- RIS codeword index $i^*_{k,j} \in \mathrm{Fin}\,W$ maximizing
$\mathrm{SNR}_k^{[\mathrm{RIS}]}(j, i)$ (Section IV-C, line 511). -/
noncomputable def bestRisCodewordIdx {K J W : ℕ} (hW : 0 < W)
    (snrRis : Fin K → Fin J → Fin W → ℝ) (k : Fin K) (j : Fin J) : Fin W :=
  Classical.choose
    (Finset.exists_max_image (Finset.univ : Finset (Fin W)) (snrRis k j)
      ⟨⟨0, hW⟩, Finset.mem_univ _⟩)

/-- Optimality of `bestRisCodewordIdx`:
$\mathrm{SNR}_k^{[\mathrm{RIS}]}(j, i) \le \mathrm{SNR}_k^{[\mathrm{RIS}]}(j, i^*_{k,j})$. -/
theorem le_snrRis_bestRisCodewordIdx {K J W : ℕ} (hW : 0 < W)
    (snrRis : Fin K → Fin J → Fin W → ℝ) (k : Fin K) (j : Fin J) (i : Fin W) :
    snrRis k j i ≤ snrRis k j (bestRisCodewordIdx hW snrRis k j) :=
  (Classical.choose_spec (Finset.exists_max_image (Finset.univ : Finset (Fin W)) (snrRis k j)
    ⟨⟨0, hW⟩, Finset.mem_univ _⟩)).2 i (Finset.mem_univ i)

/-- Wired post-assignment per-sub-array analog beamforming vectors $\mathbf{f}_{A,l}$
(Section IV-C, lines 510–513). -/
noncomputable def postAssignmentSubarrayVec {L K J M V : ℕ} (hV : 0 < V)
    (uStar : UserAssignment K J) (snrDirect : Fin K → Fin V → ℝ)
    (bsCodebook : Fin V → Fin M → ℂ) (risSteeringVec : Fin J → Fin M → ℂ) :
    Fin L → Fin M → ℂ :=
  assignedSubarrayAnalogVec defaultSubarrayToUser uStar
    (fun k => bsCodebook (bestDirectCodewordIdx hV snrDirect k)) risSteeringVec

theorem postAssignmentSubarrayVec_def {L K J M V : ℕ} (hV : 0 < V)
    (uStar : UserAssignment K J) (snrDirect : Fin K → Fin V → ℝ)
    (bsCodebook : Fin V → Fin M → ℂ) (risSteeringVec : Fin J → Fin M → ℂ) :
    postAssignmentSubarrayVec (L := L) hV uStar snrDirect bsCodebook risSteeringVec =
      assignedSubarrayAnalogVec defaultSubarrayToUser uStar
        (fun k => bsCodebook (bestDirectCodewordIdx hV snrDirect k)) risSteeringVec := by rfl

/-- Wired post-assignment block-diagonal BS analog beamforming matrix $\mathbf{F}_A$
(Section II-A eq. 1 & Section IV-C, lines 510–513). -/
noncomputable def postAssignmentFA {L K J M V : ℕ} (hV : 0 < V)
    (uStar : UserAssignment K J) (snrDirect : Fin K → Fin V → ℝ)
    (bsCodebook : Fin V → Fin M → ℂ) (risSteeringVec : Fin J → Fin M → ℂ) :
    Matrix (Fin L × Fin M) (Fin L) ℂ :=
  analogBeamformingMatrix (postAssignmentSubarrayVec hV uStar snrDirect bsCodebook risSteeringVec)

theorem postAssignmentFA_def {L K J M V : ℕ} (hV : 0 < V)
    (uStar : UserAssignment K J) (snrDirect : Fin K → Fin V → ℝ)
    (bsCodebook : Fin V → Fin M → ℂ) (risSteeringVec : Fin J → Fin M → ℂ) :
    postAssignmentFA (L := L) hV uStar snrDirect bsCodebook risSteeringVec =
      analogBeamformingMatrix
        (postAssignmentSubarrayVec hV uStar snrDirect bsCodebook risSteeringVec) := by rfl

/-- Wired post-assignment RIS reflection matrices $\{\mathbf{\Sigma}_j\}_{j=1}^J$
(Section IV-C, lines 511–513). -/
noncomputable def postAssignmentSigma {K J N W : ℕ} (hW : 0 < W)
    (uStar : UserAssignment K J) (snrRis : Fin K → Fin J → Fin W → ℝ)
    (risCodebook : Fin J → Fin W → Matrix (Fin N) (Fin N) ℂ) :
    Fin J → Matrix (Fin N) (Fin N) ℂ :=
  assignedRisReflectionMatrix (uniqueUserOfRis uStar)
    (fun k j => risCodebook j (bestRisCodewordIdx hW snrRis k j))

theorem postAssignmentSigma_def {K J N W : ℕ} (hW : 0 < W)
    (uStar : UserAssignment K J) (snrRis : Fin K → Fin J → Fin W → ℝ)
    (risCodebook : Fin J → Fin W → Matrix (Fin N) (Fin N) ℂ) :
    postAssignmentSigma hW uStar snrRis risCodebook =
      assignedRisReflectionMatrix (uniqueUserOfRis uStar)
        (fun k j => risCodebook j (bestRisCodewordIdx hW snrRis k j)) := by rfl

/-- Whenever every BS codebook vector and RIS steering vector has unit squared Euclidean norm,
every column of `postAssignmentSubarrayVec` has squared norm at most $1$ ($1$ for assigned
sub-arrays, $0$ for unassigned sub-arrays). -/
theorem vecNormSq_postAssignmentSubarrayVec_le_one {L K J M V : ℕ} (hV : 0 < V)
    (uStar : UserAssignment K J) (snrDirect : Fin K → Fin V → ℝ)
    (bsCodebook : Fin V → Fin M → ℂ) (risSteeringVec : Fin J → Fin M → ℂ)
    (hBS : ∀ i : Fin V, vecNormSq (bsCodebook i) = 1)
    (hRIS : ∀ j : Fin J, vecNormSq (risSteeringVec j) = 1) (l : Fin L) :
    vecNormSq (postAssignmentSubarrayVec hV uStar snrDirect bsCodebook risSteeringVec l) ≤ 1 := by
  rw [postAssignmentSubarrayVec_def, assignedSubarrayAnalogVec_def]
  cases defaultSubarrayToUser (K := K) l with
  | none => simp
  | some k =>
      dsimp only
      cases uStar k with
      | none => exact le_of_eq (hBS _)
      | some j => exact le_of_eq (hRIS j)

/-! ## Generalized Zero-Forcing Digital Beamforming (Equation 27) -/

/-- Concatenated effective channel matrix
$\mathbf{W} = [\mathbf{w}_1^T, \dots, \mathbf{w}_K^T]^T \in \mathbb{C}^{K \times L}$
(Section IV-C, line 514). -/
def effectiveChannelMatrix {K L : ℕ} (w : Fin K → Fin L → ℂ) : Matrix (Fin K) (Fin L) ℂ :=
  fun k l => w k l

theorem effectiveChannelMatrix_def {K L : ℕ} (w : Fin K → Fin L → ℂ) :
    effectiveChannelMatrix w = fun k l => w k l := by rfl

@[simp] theorem effectiveChannelMatrix_apply {K L : ℕ} (w : Fin K → Fin L → ℂ)
    (k : Fin K) (l : Fin L) : effectiveChannelMatrix w k l = w k l := by rfl

/-- Unnormalized zero-forcing (right pseudo-inverse) matrix
$\mathbf{W}^\dagger (\mathbf{W}\mathbf{W}^\dagger)^{-1} \in \mathbb{C}^{L \times K}$
inside equation (27) (`\label{eq:digtal_beamforming}`, line 517). -/
noncomputable def rightPseudoInverse {K L : ℕ} (W : Matrix (Fin K) (Fin L) ℂ) :
    Matrix (Fin L) (Fin K) ℂ :=
  Wᴴ * (W * Wᴴ)⁻¹

theorem rightPseudoInverse_def {K L : ℕ} (W : Matrix (Fin K) (Fin L) ℂ) :
    rightPseudoInverse W = Wᴴ * (W * Wᴴ)⁻¹ := by rfl

/-- The $k$-th column vector $[\mathbf{W}^\dagger (\mathbf{W}\mathbf{W}^\dagger)^{-1}]_k
\in \mathbb{C}^L$ of the right pseudo-inverse matrix (Section IV-C, lines 517–520). -/
noncomputable def rightPseudoInverseCol {K L : ℕ} (W : Matrix (Fin K) (Fin L) ℂ)
    (k : Fin K) : Fin L → ℂ :=
  fun l => rightPseudoInverse W l k

theorem rightPseudoInverseCol_def {K L : ℕ} (W : Matrix (Fin K) (Fin L) ℂ) (k : Fin K) :
    rightPseudoInverseCol W k = fun l => rightPseudoInverse W l k := by rfl

@[simp] theorem rightPseudoInverseCol_apply {K L : ℕ} (W : Matrix (Fin K) (Fin L) ℂ)
    (k : Fin K) (l : Fin L) : rightPseudoInverseCol W k l = rightPseudoInverse W l k := by rfl

/-- When $\mathbf{W}\mathbf{W}^\dagger$ is invertible,
$\mathbf{W} (\mathbf{W}^\dagger (\mathbf{W}\mathbf{W}^\dagger)^{-1}) = \mathbf{I}_K$. -/
theorem mul_rightPseudoInverse_eq_one {K L : ℕ} (W : Matrix (Fin K) (Fin L) ℂ)
    (hInv : IsUnit (W * Wᴴ).det) : W * rightPseudoInverse W = 1 := by
  rw [rightPseudoInverse_def, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hInv]

/-- Rank necessity $K \le L$ (Section II-A, line 175): invertibility of
$\mathbf{W}\mathbf{W}^\dagger$ for $\mathbf{W} \in \mathbb{C}^{K \times L}$ requires at least as
many RF chains $L$ as users $K$. -/
theorem le_of_isUnit_det_mul_conjTranspose {K L : ℕ} (W : Matrix (Fin K) (Fin L) ℂ)
    (hInv : IsUnit (W * Wᴴ).det) : K ≤ L := by
  have hSurj : Function.Surjective W.mulVecLin := by
    intro y
    refine ⟨(rightPseudoInverse W).mulVec y, ?_⟩
    change W.mulVec ((rightPseudoInverse W).mulVec y) = y
    rw [Matrix.mulVec_mulVec, mul_rightPseudoInverse_eq_one W hInv, Matrix.one_mulVec]
  simpa [Module.finrank_fin_fun] using LinearMap.finrank_le_finrank_of_surjective hSurj

/-- Entrywise orthogonality of $\mathbf{W}$ and the columns of
$\mathbf{W}^\dagger (\mathbf{W}\mathbf{W}^\dagger)^{-1}$:
$\sum_{l=1}^L W_{k,l}[\mathbf{W}^\dagger (\mathbf{W}\mathbf{W}^\dagger)^{-1}]_{l,j}
= \delta_{k,j}$. -/
theorem effectiveBeamGain_rightPseudoInverseCol {K L : ℕ} (w : Fin K → Fin L → ℂ)
    (hInv : IsUnit (effectiveChannelMatrix w * (effectiveChannelMatrix w)ᴴ).det) (k j : Fin K) :
    effectiveBeamGain (w k) (rightPseudoInverseCol (effectiveChannelMatrix w) j) =
      if k = j then 1 else 0 := by
  have hmul :=
    congr_fun (congr_fun (mul_rightPseudoInverse_eq_one (effectiveChannelMatrix w) hInv) k) j
  rw [effectiveBeamGain_def]
  simpa [rightPseudoInverseCol_apply, effectiveChannelMatrix_apply, Matrix.mul_apply,
    Matrix.one_apply] using hmul

/-- When $\mathbf{W}\mathbf{W}^\dagger$ is invertible, every column
$[\mathbf{W}^\dagger (\mathbf{W}\mathbf{W}^\dagger)^{-1}]_k$ has strictly positive norm. -/
theorem vecNormSq_rightPseudoInverseCol_pos {K L : ℕ} (w : Fin K → Fin L → ℂ)
    (hInv : IsUnit (effectiveChannelMatrix w * (effectiveChannelMatrix w)ᴴ).det) (k : Fin K) :
    0 < vecNormSq (rightPseudoInverseCol (effectiveChannelMatrix w) k) := by
  by_contra hnot
  have hzero : vecNormSq (rightPseudoInverseCol (effectiveChannelMatrix w) k) = 0 :=
    le_antisymm (not_lt.mp hnot) (vecNormSq_nonneg _)
  have hall : ∀ l : Fin L, rightPseudoInverseCol (effectiveChannelMatrix w) k l = 0 := by
    intro l
    have hsum :
        (∑ l' : Fin L, ‖rightPseudoInverseCol (effectiveChannelMatrix w) k l'‖ ^ 2) = 0 := by
      rwa [← vecNormSq_def]
    have hle := Finset.single_le_sum
      (f := fun l' : Fin L => ‖rightPseudoInverseCol (effectiveChannelMatrix w) k l'‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ l)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (hsum ▸ hle) (sq_nonneg _)))
  have h1 := effectiveBeamGain_rightPseudoInverseCol w hInv k k
  simp only [↓reduceIte, effectiveBeamGain_def] at h1
  simp_rw [hall, mul_zero, Finset.sum_const_zero] at h1
  exact zero_ne_one h1

/-- Equation (27) (`\label{eq:digtal_beamforming}`, Section IV-C, lines 516–520):
The generalized zero-forcing digital beamforming matrix
$\mathbf{F}_D = [\mathbf{f}_{D,1}, \dots, \mathbf{f}_{D,K}] \in \mathbb{C}^{L \times K}$ with
$\mathbf{f}_{D,k} = \frac{[\mathbf{W}^\dagger (\mathbf{W}\mathbf{W}^\dagger)^{-1}]_k}
{\|[\mathbf{W}^\dagger (\mathbf{W}\mathbf{W}^\dagger)^{-1}]_k\|}$. -/
noncomputable def zfDigitalBeamformingMatrix {K L : ℕ} (w : Fin K → Fin L → ℂ) :
    Matrix (Fin L) (Fin K) ℂ :=
  let W := effectiveChannelMatrix w
  fun l k =>
    ((1 / Real.sqrt (vecNormSq (rightPseudoInverseCol W k)) : ℝ) : ℂ) *
      rightPseudoInverseCol W k l

theorem zfDigitalBeamformingMatrix_def {K L : ℕ} (w : Fin K → Fin L → ℂ) :
    zfDigitalBeamformingMatrix w = fun l k =>
      ((1 / Real.sqrt (vecNormSq
        (rightPseudoInverseCol (effectiveChannelMatrix w) k)) : ℝ) : ℂ) *
        rightPseudoInverseCol (effectiveChannelMatrix w) k l := by rfl

theorem zfDigitalBeamformingMatrix_apply {K L : ℕ} (w : Fin K → Fin L → ℂ)
    (l : Fin L) (k : Fin K) :
    zfDigitalBeamformingMatrix w l k =
      ((1 / Real.sqrt (vecNormSq
        (rightPseudoInverseCol (effectiveChannelMatrix w) k)) : ℝ) : ℂ) *
        rightPseudoInverseCol (effectiveChannelMatrix w) k l := by rfl

/-- Exact inter-user interference elimination under generalized zero-forcing digital beamforming
(Section IV-C, lines 515–521): for all $k \neq j$, $\mathbf{w}_k \mathbf{f}_{D,j} = 0$. -/
theorem zfDigitalBeamformingMatrix_interference_zero {K L : ℕ} (w : Fin K → Fin L → ℂ)
    (hInv : IsUnit (effectiveChannelMatrix w * (effectiveChannelMatrix w)ᴴ).det)
    {k j : Fin K} (hne : k ≠ j) :
    effectiveBeamGain (w k) (fun l => zfDigitalBeamformingMatrix w l j) = 0 := by
  rw [effectiveBeamGain_def]
  simp_rw [zfDigitalBeamformingMatrix_apply]
  have hpull :
      (∑ l : Fin L, w k l * (((1 / Real.sqrt (vecNormSq
        (rightPseudoInverseCol (effectiveChannelMatrix w) j)) : ℝ) : ℂ) *
        rightPseudoInverseCol (effectiveChannelMatrix w) j l)) =
      ((1 / Real.sqrt (vecNormSq
        (rightPseudoInverseCol (effectiveChannelMatrix w) j)) : ℝ) : ℂ) *
        effectiveBeamGain (w k) (rightPseudoInverseCol (effectiveChannelMatrix w) j) := by
    rw [effectiveBeamGain_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [hpull, effectiveBeamGain_rightPseudoInverseCol w hInv k j]
  simp [hne]

/-- Intended-user signal gain under generalized zero-forcing digital beamforming:
$\mathbf{w}_k \mathbf{f}_{D,k} =
\frac{1}{\|[\mathbf{W}^\dagger (\mathbf{W}\mathbf{W}^\dagger)^{-1}]_k\|}$. -/
theorem zfDigitalBeamformingMatrix_signal_gain {K L : ℕ} (w : Fin K → Fin L → ℂ)
    (hInv : IsUnit (effectiveChannelMatrix w * (effectiveChannelMatrix w)ᴴ).det) (k : Fin K) :
    effectiveBeamGain (w k) (fun l => zfDigitalBeamformingMatrix w l k) =
      ((1 / Real.sqrt (vecNormSq
        (rightPseudoInverseCol (effectiveChannelMatrix w) k)) : ℝ) : ℂ) := by
  rw [effectiveBeamGain_def]
  simp_rw [zfDigitalBeamformingMatrix_apply]
  have hpull :
      (∑ l : Fin L, w k l * (((1 / Real.sqrt (vecNormSq
        (rightPseudoInverseCol (effectiveChannelMatrix w) k)) : ℝ) : ℂ) *
        rightPseudoInverseCol (effectiveChannelMatrix w) k l)) =
      ((1 / Real.sqrt (vecNormSq
        (rightPseudoInverseCol (effectiveChannelMatrix w) k)) : ℝ) : ℂ) *
        effectiveBeamGain (w k) (rightPseudoInverseCol (effectiveChannelMatrix w) k) := by
    rw [effectiveBeamGain_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [hpull, effectiveBeamGain_rightPseudoInverseCol w hInv k k]
  simp

/-- Each column $\mathbf{f}_{D,k}$ of the zero-forcing digital beamforming matrix in equation (27)
has unit squared Euclidean norm $\|\mathbf{f}_{D,k}\|^2 = 1$. -/
theorem vecNormSq_zfDigitalBeamformingMatrix_col {K L : ℕ} (w : Fin K → Fin L → ℂ)
    (hInv : IsUnit (effectiveChannelMatrix w * (effectiveChannelMatrix w)ᴴ).det) (k : Fin K) :
    vecNormSq (fun l => zfDigitalBeamformingMatrix w l k) = 1 := by
  have hpos := vecNormSq_rightPseudoInverseCol_pos w hInv k
  rw [vecNormSq_def]
  simp_rw [zfDigitalBeamformingMatrix_apply]
  have hterm : ∀ l : Fin L,
      ‖((1 / Real.sqrt (vecNormSq
        (rightPseudoInverseCol (effectiveChannelMatrix w) k)) : ℝ) : ℂ) *
        rightPseudoInverseCol (effectiveChannelMatrix w) k l‖ ^ 2 =
      (1 / vecNormSq (rightPseudoInverseCol (effectiveChannelMatrix w) k)) *
        ‖rightPseudoInverseCol (effectiveChannelMatrix w) k l‖ ^ 2 := by
    intro l
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      div_pow, one_pow, Real.sq_sqrt (le_of_lt hpos)]
  simp_rw [hterm, ← Finset.mul_sum, ← vecNormSq_def]
  exact one_div_mul_cancel (ne_of_gt hpos)

/-- The generalized zero-forcing digital beamforming matrix $\mathbf{F}_D$ in equation (27)
satisfies $\|\mathbf{F}_D\|_F^2 = K$, meeting the BS average power constraint of Section II-A
with equality. -/
theorem frobeniusNormSq_zfDigitalBeamformingMatrix {K L : ℕ} (w : Fin K → Fin L → ℂ)
    (hInv : IsUnit (effectiveChannelMatrix w * (effectiveChannelMatrix w)ᴴ).det) :
    frobeniusNormSq (zfDigitalBeamformingMatrix w) = (K : ℝ) := by
  rw [frobeniusNormSq_def, Finset.sum_comm]
  have hcol : ∀ k : Fin K, (∑ l : Fin L, ‖zfDigitalBeamformingMatrix w l k‖ ^ 2) = 1 :=
    fun k => by rw [← vecNormSq_def]; exact vecNormSq_zfDigitalBeamformingMatrix_col w hInv k
  simp [hcol]

/-- End-to-end BS average transmit power constraint combining post-assignment analog beamforming
`postAssignmentFA`, generalized zero-forcing digital beamforming `zfDigitalBeamformingMatrix`,
and the Loewner-order covariance bound (Section II-A, lines 181–188):
$E[\|\mathbf{x}\|^2] \le P$. -/
theorem postAssignment_zf_expectedTransmitPowerCov_le {L K J M V : ℕ}
    (hK : 0 < K) (hV : 0 < V) (P : ℝ) (hP : 0 ≤ P)
    (uStar : UserAssignment K J) (snrDirect : Fin K → Fin V → ℝ)
    (bsCodebook : Fin V → Fin M → ℂ) (risSteeringVec : Fin J → Fin M → ℂ)
    (hBS : ∀ i : Fin V, vecNormSq (bsCodebook i) = 1)
    (hRIS : ∀ j : Fin J, vecNormSq (risSteeringVec j) = 1)
    (w : Fin K → Fin L → ℂ)
    (hInv : IsUnit (effectiveChannelMatrix w * (effectiveChannelMatrix w)ᴴ).det)
    (Rs : Matrix (Fin K) (Fin K) ℂ)
    (hCov : (((P / (K : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin K) (Fin K) ℂ) - Rs).PosSemidef) :
    expectedTransmitPowerCov
      (postAssignmentFA hV uStar snrDirect bsCodebook risSteeringVec)
      (zfDigitalBeamformingMatrix w) Rs ≤ P := by
  rw [postAssignmentFA_def]
  exact expectedTransmitPowerCov_le_of_posSemidef_of_normSq_le_one hK P hP
    (postAssignmentSubarrayVec hV uStar snrDirect bsCodebook risSteeringVec)
    (vecNormSq_postAssignmentSubarrayVec_le_one hV uStar snrDirect bsCodebook risSteeringVec
      hBS hRIS)
    (zfDigitalBeamformingMatrix w)
    (le_of_eq (frobeniusNormSq_zfDigitalBeamformingMatrix w hInv)) Rs hCov

/-- Closed-form user SINR under generalized zero-forcing digital beamforming
(Section IV-C, lines 516–521). -/
theorem userSINR_zfDigitalBeamformingMatrix {K L : ℕ} (P N0 : ℝ) (w : Fin K → Fin L → ℂ)
    (hInv : IsUnit (effectiveChannelMatrix w * (effectiveChannelMatrix w)ᴴ).det) (k : Fin K) :
    userSINR P N0 w (zfDigitalBeamformingMatrix w) k =
      (P / (K : ℝ)) /
        (vecNormSq (rightPseudoInverseCol (effectiveChannelMatrix w) k) * N0) := by
  have hpos := vecNormSq_rightPseudoInverseCol_pos w hInv k
  rw [userSINR_def]
  have hinterf :
      (∑ j ∈ Finset.univ.erase k,
        ‖effectiveBeamGain (w k) (fun l => zfDigitalBeamformingMatrix w l j)‖ ^ 2) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    rw [zfDigitalBeamformingMatrix_interference_zero w hInv
      (Ne.symm (Finset.ne_of_mem_erase hj)), norm_zero, sq, mul_zero]
  rw [hinterf, mul_zero, zero_add, zfDigitalBeamformingMatrix_signal_gain w hInv k,
    Complex.norm_real, Real.norm_of_nonneg (by positivity), div_pow, one_pow,
    Real.sq_sqrt (le_of_lt hpos), mul_one_div, div_div]

/-- Closed-form achievable sum rate $R_{\mathrm{sum}}$ (eq. 12 / `\label{eq:16}`) under
generalized zero-forcing digital beamforming (Section IV-C, line 521). -/
theorem achievableSumRate_zfDigitalBeamformingMatrix {K L : ℕ} (P N0 : ℝ) (w : Fin K → Fin L → ℂ)
    (hInv : IsUnit (effectiveChannelMatrix w * (effectiveChannelMatrix w)ᴴ).det) :
    achievableSumRate P N0 w (zfDigitalBeamformingMatrix w) =
      ∑ k : Fin K, Real.log (1 + (P / (K : ℝ)) /
        (vecNormSq (rightPseudoInverseCol (effectiveChannelMatrix w) k) * N0)) := by
  rw [achievableSumRate_def]
  exact Finset.sum_congr rfl fun k _ => by rw [userSINR_zfDigitalBeamformingMatrix P N0 w hInv k]

/-! ## End-to-End Table II Physical-Channel Non-Vacuity Witness -/

private theorem cexp_nat_mul_pi (n : ℕ) : cexp ((n : ℝ) * Real.pi) = (-1 : ℂ) ^ n := by
  rw [cexp_def]
  have h : (((n : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I = (n : ℂ) * (Real.pi * Complex.I) := by
    push_cast; ring
  rw [h, Complex.exp_nat_mul, Complex.exp_pi_mul_I]

private theorem cexp_neg_nat_mul_pi (n : ℕ) : cexp (-((n : ℝ) * Real.pi)) = (-1 : ℂ) ^ n := by
  rw [← star_cexp, cexp_nat_mul_pi, star_pow, star_neg, star_one]

private theorem cexp_neg_nat_mul_two_pi (n : ℕ) : cexp (-((n : ℝ) * (2 * Real.pi))) = 1 := by
  simpa using cexp_add_two_pi_mul_int 0 (-(n : ℤ))

private theorem table2_losChannelCoeff :
    losChannelCoeff true (mkPoint3D 0 0 0) (mkPoint3D 0 0 2) 2 = (1 / 2 : ℂ) := by
  rw [losChannelCoeff_def]; simp only [↓reduceIte]
  have hnorm : ‖mkPoint3D 0 0 0 - mkPoint3D 0 0 2‖ = 2 := by
    rw [EuclideanSpace.norm_eq]
    have hsum : (∑ i : Fin 3, ‖(mkPoint3D 0 0 0 - mkPoint3D 0 0 2) i‖ ^ 2) = 4 := by
      simp [Fin.sum_univ_three]; norm_num
    rw [hsum, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hnorm]; norm_num

private theorem table2_bsCodeword_zero (m : Fin 4 × Fin 4) :
    bsCodeword (M₁ := 4) (M₂ := 4) Axis.x Axis.y 1 (1 / 2) (1 / 2)
      (![0, Real.pi / 2] : Fin 2 → ℝ) (![0] : Fin 1 → ℝ) (0, 0) m = (1 / 4 : ℂ) := by
  rw [bsCodeword_apply, bsAnalogSteeringVec_apply, bsSteeringPhase_def]
  have hsqrt : Real.sqrt 16 = 4 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  simp [dirCosine_x, dirCosine_y, hsqrt]

private theorem table2_bsCodeword_one (m : Fin 4 × Fin 4) :
    bsCodeword (M₁ := 4) (M₂ := 4) Axis.x Axis.y 1 (1 / 2) (1 / 2)
      (![0, Real.pi / 2] : Fin 2 → ℝ) (![0] : Fin 1 → ℝ) (1, 0) m =
      (1 / 4 : ℂ) * (-1 : ℂ) ^ m.1.val := by
  rw [bsCodeword_apply, bsAnalogSteeringVec_apply, bsSteeringPhase_def]
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero, dirCosine_x, dirCosine_y,
    Real.sin_pi_div_two, Real.cos_zero, Real.sin_zero, mul_one, mul_zero, add_zero]
  have hphase : -(2 * Real.pi / 1) * ((m.1.val : ℝ) * (1 / 2)) = -((m.1.val : ℝ) * Real.pi) := by
    ring
  have hsqrt : Real.sqrt ((4 * 4 : ℕ) : ℝ) = 4 := by
    rw [show ((4 * 4 : ℕ) : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hphase, cexp_neg_nat_mul_pi, hsqrt]; push_cast; rfl

private theorem table2_risCodeword_zero :
    risCodeword (N₁ := 8) (N₂ := 8) Axis.x Axis.z 1 (1 / 2) (1 / 2) 0 0
      (![0] : Fin 1 → ℝ) (![0] : Fin 1 → ℝ) (0, 0) = 1 := by
  ext n₁ n₂
  rw [risCodeword_def, risSteeredReflectionMatrix_apply, Matrix.one_apply]
  split_ifs with h
  · simp only [risPhaseCoeff_def, Matrix.cons_val_zero, dirCosine_x, dirCosine_z,
      Real.sin_zero, Real.cos_zero, zero_mul, mul_zero, zero_add]
    have hphase :
        -(2 * Real.pi / 1) * ((1 / 2) * (n₁.2.val : ℝ) * (1 + 1)) =
          -((n₁.2.val : ℝ) * (2 * Real.pi)) := by ring
    rw [hphase, cexp_neg_nat_mul_two_pi]
  · rfl

private theorem table2_planar_xy_pi_div_two (l : Fin 2 × Fin 1) (m : Fin 4 × Fin 4) :
    planarResponseVec Axis.x Axis.y 1 (1 / 2) (1 / 2) 8 4 (Real.pi / 2) 0
      (subarrayToFullGrid 2 1 4 4 (l, m)) = (-1 : ℂ) ^ m.1.val := by
  rw [planarResponseVec_apply, subarrayToFullGrid_fst_val, dirCosine_x, dirCosine_y,
    Real.sin_pi_div_two, Real.cos_zero, Real.sin_zero]
  have hphase :
      (2 * Real.pi / 1) *
          ((((l.1.val * 4 + m.1.val : ℕ) : ℝ) * (1 / 2) * (1 * 1) +
            ((subarrayToFullGrid 2 1 4 4 (l, m)).2.val : ℝ) * (1 / 2) * (1 * 0))) =
        (((l.1.val * 4 + m.1.val : ℕ) : ℝ) * Real.pi) := by ring
  rw [hphase, cexp_nat_mul_pi, pow_add, mul_comm l.1.val 4, pow_mul]
  have h4 : ((-1 : ℂ) ^ 4) = 1 := by norm_num
  rw [h4, one_pow, one_mul]

private theorem table2_planar_xz_zero (n : Fin 8 × Fin 8) :
    planarResponseVec Axis.x Axis.z 1 (1 / 2) (1 / 2) 8 8 0 0 n = (-1 : ℂ) ^ n.2.val := by
  rw [planarResponseVec_apply, dirCosine_x, dirCosine_z, Real.sin_zero, Real.cos_zero]
  have hphase :
      (2 * Real.pi / 1) *
          ((n.1.val : ℝ) * (1 / 2) * (0 * 1) + (n.2.val : ℝ) * (1 / 2) * 1) =
        ((n.2.val : ℝ) * Real.pi) := by ring
  rw [hphase, cexp_nat_mul_pi]

private theorem table2_index2DTo1D_2_1_zero :
    (index2DTo1D 2 1).symm 0 = ((0 : Fin 2), (0 : Fin 1)) := by
  apply (index2DTo1D 2 1).injective
  rw [Equiv.apply_symm_apply]; apply Fin.ext; rw [index2DTo1D_formula]; rfl

private theorem table2_index2DTo1D_2_1_one :
    (index2DTo1D 2 1).symm 1 = ((1 : Fin 2), (0 : Fin 1)) := by
  apply (index2DTo1D 2 1).injective
  rw [Equiv.apply_symm_apply]; apply Fin.ext; rw [index2DTo1D_formula]; rfl

private theorem sum_neg_one_pow_fin4 : (∑ m : Fin 4, (-1 : ℂ) ^ m.val) = 0 := by
  simp [Fin.sum_univ_four]; norm_num

/-- End-to-end Table II physical-channel non-vacuity witness (Sections II, IV, and V-B):
on Table II parameters ($K = 2, L_1 = 2, L_2 = 1, M_1 = 4, M_2 = 4, N_1 = 8, N_2 = 8, J = 2,
\gamma = 2, \lambda = 1, \delta_x = \delta_y = \delta_z = 1/2, P = 2, N_0 = 1$) with physical
Saleh--Valenzuela LoS channels (eqs. 5–8), Algorithm 2 beam-scanning SNRs (`bsBeamScanSNR` and
`risBeamScanSNR`), the genuine greedy Algorithm 3 loop (`alg3Output`), wired post-assignment
`postAssignmentFA` and `postAssignmentSigma`, eq. (10) effective channels `effectiveChannelVec`,
and eq. (27) zero-forcing digital beamforming `zfDigitalBeamformingMatrix`:
1. Algorithm 3 exercises both branches (`uStar 0 = none`, `uStar 1 = some 0`) and satisfies
   eq. (26);
2. $\mathbf{W} = \mathrm{diag}(2, 64)$ with $\det(\mathbf{W}\mathbf{W}^\dagger) = 16384 \neq 0$;
3. $\|\mathbf{F}_D\|_F^2 = 2$, $E[\|\mathbf{x}\|^2] \le P = 2$, and $R_{\mathrm{sum}} > 0$. -/
theorem nonvacuity_table2_end_to_end :
    let eL := index2DTo1D 2 1
    let eM := index2DTo1D 4 4
    let eN := index2DTo1D 8 8
    let eV := index2DTo1D 2 1
    let eW := index2DTo1D 1 1
    let θGrid : Fin 2 → ℝ := ![0, Real.pi / 2]
    let φGrid : Fin 1 → ℝ := ![0]
    let θRisGrid : Fin 1 → ℝ := ![0]
    let φRisGrid : Fin 1 → ℝ := ![0]
    let cLoS : ℂ := losChannelCoeff true (mkPoint3D 0 0 0) (mkPoint3D 0 0 2) 2
    let aBS : ℝ → ℝ → (Fin 2 × Fin 1) × (Fin 4 × Fin 4) → ℂ := fun θ φ lm =>
      planarResponseVec Axis.x Axis.y 1 (1 / 2) (1 / 2) 8 4 θ φ (subarrayToFullGrid 2 1 4 4 lm)
    let aRIS : ℝ → ℝ → Fin 8 × Fin 8 → ℂ :=
      planarResponseVec Axis.x Axis.z 1 (1 / 2) (1 / 2) 8 8
    let hk0_2D : Fin 2 → (Fin 2 × Fin 1) × (Fin 4 × Fin 4) → ℂ := fun k =>
      if k = 0 then directChannelVec (Q := 0) aBS cLoS 0 0 Fin.elim0 Fin.elim0 Fin.elim0 else 0
    let hk_2D : Fin 2 → Fin 2 → Fin 8 × Fin 8 → ℂ := fun k j =>
      if k = 1 ∧ j = 0 then
        risUserChannelVec (Q := 0) Axis.x Axis.z 1 (1 / 2) (1 / 2) cLoS 0 0
          Fin.elim0 Fin.elim0 Fin.elim0
      else 0
    let Gj_2D : Fin 2 → Matrix (Fin 8 × Fin 8) ((Fin 2 × Fin 1) × (Fin 4 × Fin 4)) ℂ := fun j =>
      if j = 0 then
        bsRisChannelMatrix (Q := 0) aRIS aBS cLoS 0 0 (Real.pi / 2) 0
          Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0
      else 0
    let snrDirect : Fin 2 → Fin 2 → ℝ := fun k i =>
      bsBeamScanSNR 2 1 (hk0_2D k) Axis.x Axis.y 1 (1 / 2) (1 / 2) θGrid φGrid (0, 0) (eV.symm i)
    let snrRis : Fin 2 → Fin 2 → Fin 1 → ℝ := fun k j i =>
      risBeamScanSNR 2 1 (hk_2D k j) (Gj_2D j) Axis.x Axis.y Axis.x Axis.z
        1 (1 / 2) (1 / 2) (1 / 2) (1 / 2) (Real.pi / 2) 0 0 0 θRisGrid φRisGrid (0, 0) (eW.symm i)
    let uStar : UserAssignment 2 2 :=
      alg3Output (by norm_num : 0 < 2) (by norm_num : 0 < 1) snrDirect snrRis
    let bsCodebook : Fin 2 → Fin 16 → ℂ := fun i m =>
      bsCodeword (M₁ := 4) (M₂ := 4) Axis.x Axis.y 1 (1 / 2) (1 / 2) θGrid φGrid
        (eV.symm i) (eM.symm m)
    let risSteeringVec : Fin 2 → Fin 16 → ℂ := fun _ m =>
      bsAnalogSteeringVec Axis.x Axis.y 1 (1 / 2) (1 / 2) 4 4 (Real.pi / 2) 0 (eM.symm m)
    let risCodebook : Fin 2 → Fin 1 → Matrix (Fin 64) (Fin 64) ℂ := fun _ i =>
      Matrix.reindex eN eN
        (risCodeword (N₁ := 8) (N₂ := 8) Axis.x Axis.z 1 (1 / 2) (1 / 2) 0 0
          θRisGrid φRisGrid (eW.symm i))
    let FA := postAssignmentFA (L := 2) (by norm_num : 0 < 2) uStar snrDirect
      bsCodebook risSteeringVec
    let Sigma := postAssignmentSigma (by norm_num : 0 < 1) uStar snrRis risCodebook
    let hk0_1D : Fin 2 → Fin 2 × Fin 16 → ℂ := fun k lm => hk0_2D k (eL.symm lm.1, eM.symm lm.2)
    let hk_1D : Fin 2 → Fin 2 → Fin 64 → ℂ := fun k j n => hk_2D k j (eN.symm n)
    let Gj_1D : Fin 2 → Matrix (Fin 64) (Fin 2 × Fin 16) ℂ := fun j n lm =>
      Gj_2D j (eN.symm n) (eL.symm lm.1, eM.symm lm.2)
    let w : Fin 2 → Fin 2 → ℂ := fun k => effectiveChannelVec (hk0_1D k) (hk_1D k) Sigma Gj_1D FA
    (uStar 0 = none ∧ uStar 1 = some 0) ∧
      (satisfiesRisCapacityCondition uStar ∧ satisfiesUserCapacityCondition uStar) ∧
      (w 0 0 = 2 ∧ w 0 1 = 0 ∧ w 1 0 = 0 ∧ w 1 1 = 64) ∧
      IsUnit (effectiveChannelMatrix w * (effectiveChannelMatrix w)ᴴ).det ∧
      frobeniusNormSq (zfDigitalBeamformingMatrix w) = 2 ∧
      expectedTransmitPowerCov FA (zfDigitalBeamformingMatrix w)
        (1 : Matrix (Fin 2) (Fin 2) ℂ) ≤ 2 ∧
      0 < achievableSumRate 2 1 w (zfDigitalBeamformingMatrix w) := by
  intro eL eM eN eV eW θGrid φGrid θRisGrid φRisGrid cLoS aBS aRIS
    hk0_2D hk_2D Gj_2D snrDirect snrRis uStar bsCodebook risSteeringVec risCodebook
    FA Sigma hk0_1D hk_1D Gj_1D w
  have hcLoS : cLoS = (1 / 2 : ℂ) := table2_losChannelCoeff
  have hhk0_val : ∀ lm, hk0_2D 0 lm = (1 / 2 : ℂ) := fun lm => by
    simp [hk0_2D, directChannelVec_apply, hcLoS, aBS, planarResponseVec_apply,
      dirCosine_x, dirCosine_y]
  have hfBS1 : ∀ m : Fin 4 × Fin 4,
      bsAnalogSteeringVec Axis.x Axis.y 1 (1 / 2) (1 / 2) 4 4 (Real.pi / 2) 0 m =
        (1 / 4 : ℂ) * (-1 : ℂ) ^ m.1.val := fun m => by
    simpa [bsCodeword_apply, θGrid, φGrid] using table2_bsCodeword_one m
  -- 1. Evaluate Algorithm 2 direct and RIS SNRs.
  have hDirect00 : snrDirect 0 0 = 8 := by
    simp only [snrDirect, bsBeamScanSNR_def, eV, table2_index2DTo1D_2_1_zero,
      vecNormSq_rowMul_singleSubarrayAnalogMatrix, hhk0_val, θGrid, φGrid, table2_bsCodeword_zero]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    norm_num
  have hDirect01 : snrDirect 0 1 = 0 := by
    simp only [snrDirect, bsBeamScanSNR_def, eV, table2_index2DTo1D_2_1_one,
      vecNormSq_rowMul_singleSubarrayAnalogMatrix, hhk0_val, θGrid, φGrid, table2_bsCodeword_one]
    have hsum : (∑ m : Fin 4 × Fin 4, (1 / 2 : ℂ) * ((1 / 4 : ℂ) * (-1 : ℂ) ^ m.1.val)) = 0 := by
      rw [Fintype.sum_prod_type]
      have hfactor :
          (∑ a : Fin 4, ∑ _b : Fin 4, (1 / 2 : ℂ) * ((1 / 4 : ℂ) * (-1 : ℂ) ^ a.val)) =
            (1 / 2 : ℂ) * ∑ a : Fin 4, (-1 : ℂ) ^ a.val := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => by ring
      rw [hfactor, sum_neg_one_pow_fin4, mul_zero]
    rw [hsum]; norm_num
  have hDirect1 : ∀ i : Fin 2, snrDirect 1 i = 0 := fun i => by
    simp [snrDirect, bsBeamScanSNR_def, vecNormSq_rowMul_singleSubarrayAnalogMatrix, hk0_2D]
  have hRis100 : snrRis 1 0 0 = 8192 := by
    have heW0 : eW.symm 0 = ((0 : Fin 1), (0 : Fin 1)) := Subsingleton.elim _ _
    have hhk10 : hk_2D 1 0 = fun n => cLoS * planarResponseVec Axis.x Axis.z 1 (1 / 2) (1 / 2)
        8 8 0 0 n := by
      funext n; simp [hk_2D, risUserChannelVec_apply]
    have hG0 : Gj_2D 0 = fun n lm =>
        cLoS * planarResponseVec Axis.x Axis.z 1 (1 / 2) (1 / 2) 8 8 0 0 n *
          star (aBS (Real.pi / 2) 0 lm) := by
      funext n lm; simp [Gj_2D, bsRisChannelMatrix_apply, aRIS]
    have hcoh := risBeamScanSNR_coherent_los (L₁ := 2) (L₂ := 1) (M₁ := 4) (M₂ := 4)
      (N₁ := 8) (N₂ := 8) 2 1 Axis.x Axis.y Axis.x Axis.z 1 (1 / 2) (1 / 2) (1 / 2) (1 / 2)
      (Real.pi / 2) 0 0 0 0 0 cLoS cLoS (fun lm => star (aBS (Real.pi / 2) 0 lm))
      θRisGrid φRisGrid (0, 0) (0, 0) rfl rfl
    change risBeamScanSNR 2 1 (hk_2D 1 0) (Gj_2D 0) Axis.x Axis.y Axis.x Axis.z
      1 (1 / 2) (1 / 2) (1 / 2) (1 / 2) (Real.pi / 2) 0 0 0 θRisGrid φRisGrid (0, 0)
      (eW.symm 0) = 8192
    rw [heW0, hhk10, hG0, hcoh, hcLoS]
    have hm :
        (∑ m : Fin 4 × Fin 4, star (aBS (Real.pi / 2) 0 ((0, 0), m)) *
          bsAnalogSteeringVec Axis.x Axis.y 1 (1 / 2) (1 / 2) 4 4 (Real.pi / 2) 0 m) = (4 : ℂ) := by
      have hterm : ∀ m : Fin 4 × Fin 4,
          star (aBS (Real.pi / 2) 0 ((0, 0), m)) *
            bsAnalogSteeringVec Axis.x Axis.y 1 (1 / 2) (1 / 2) 4 4 (Real.pi / 2) 0 m =
            (1 / 4 : ℂ) := by
        intro m
        rw [hfBS1, show aBS (Real.pi / 2) 0 ((0, 0), m) = (-1 : ℂ) ^ m.1.val from
          table2_planar_xy_pi_div_two (0, 0) m, star_pow, star_neg, star_one]
        have hsq : ((-1 : ℂ) ^ m.1.val) * ((-1 : ℂ) ^ m.1.val) = 1 := by
          rw [← mul_pow]; norm_num
        calc (-1 : ℂ) ^ m.1.val * ((1 / 4 : ℂ) * (-1 : ℂ) ^ m.1.val)
          _ = (1 / 4 : ℂ) * (((-1 : ℂ) ^ m.1.val) * ((-1 : ℂ) ^ m.1.val)) := by ring
          _ = (1 / 4 : ℂ) := by rw [hsq, mul_one]
      simp_rw [hterm]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
      norm_num
    rw [hm]; norm_num
  have hRisOther : ∀ (k j : Fin 2) (i : Fin 1), ¬ (k = 1 ∧ j = 0) → snrRis k j i = 0 :=
    fun k j i hnot => by simp [snrRis, risBeamScanSNR_def, hk_2D, hnot]
  -- 2. Trace the genuine 2-iteration greedy Algorithm 3 loop.
  set hV : 0 < 2 := by norm_num
  set hW : 0 < 1 := by norm_num
  set step := alg3GreedyStep hV hW snrDirect snrRis
  set st0 := alg3InitState 2 2
  have hRem0 : st0.remainingUsers.Nonempty := ⟨0, Finset.mem_univ 0⟩
  have hAvail0 : st0.availableRis.Nonempty := ⟨0, Finset.mem_univ 0⟩
  have hMaxDirect0_le : alg3MaxDirectSNR hV snrDirect st0 hRem0 ≤ 8 := by
    rw [alg3MaxDirectSNR_def]
    generalize alg3BestDirectPair hV snrDirect st0 hRem0 = p
    rcases p with ⟨k, i⟩
    fin_cases k <;> fin_cases i <;> simp [hDirect00, hDirect01, hDirect1]
  have hMaxRis0_ge : 8192 ≤ alg3MaxRisSNR hW snrRis st0 hRem0 hAvail0 := by
    rw [← hRis100]
    exact le_alg3MaxRisSNR hW snrRis st0 hRem0 hAvail0 (Finset.mem_univ 1) (Finset.mem_univ 0) 0
  have hBestRis0 :
      (alg3BestRisTriple hW snrRis st0 hRem0 hAvail0).1 = 1 ∧
      (alg3BestRisTriple hW snrRis st0 hRem0 hAvail0).2.1 = 0 := by
    by_contra hnot
    have hzero : alg3MaxRisSNR hW snrRis st0 hRem0 hAvail0 = 0 := by
      rw [alg3MaxRisSNR_def]; exact hRisOther _ _ _ hnot
    linarith
  have hst1 : step st0 = alg3AssignRis st0 1 0 := by
    change alg3GreedyStep hV hW snrDirect snrRis st0 = _
    rw [alg3GreedyStep_def]
    split_ifs with hCmp
    · exfalso; linarith
    · simp [hBestRis0.1, hBestRis0.2]
  set st1 := alg3AssignRis st0 1 0
  have hRem1_eq : st1.remainingUsers = {0} := by ext k; fin_cases k <;> simp [st1, st0]
  have hAvail1_eq : st1.availableRis = {1} := by ext j; fin_cases j <;> simp [st1, st0]
  have hRem1 : st1.remainingUsers.Nonempty := by rw [hRem1_eq]; exact ⟨0, by simp⟩
  have hAvail1 : st1.availableRis.Nonempty := by rw [hAvail1_eq]; exact ⟨1, by simp⟩
  have hMaxDirect1_ge : 8 ≤ alg3MaxDirectSNR hV snrDirect st1 hRem1 := by
    rw [← hDirect00]
    exact le_alg3MaxDirectSNR hV snrDirect st1 hRem1 (by rw [hRem1_eq]; simp) 0
  have hMaxRis1_eq : alg3MaxRisSNR hW snrRis st1 hRem1 hAvail1 = 0 := by
    rw [alg3MaxRisSNR_def]
    have hj1 := alg3BestRisTriple_mem_availableRis hW snrRis st1 hRem1 hAvail1
    rw [hAvail1_eq, Finset.mem_singleton] at hj1
    exact hRisOther _ _ _ (fun h => by simp [hj1] at h)
  have hBestDirect1 : (alg3BestDirectPair hV snrDirect st1 hRem1).1 = 0 := by
    have hk := alg3BestDirectPair_mem_remainingUsers hV snrDirect st1 hRem1
    rwa [hRem1_eq, Finset.mem_singleton] at hk
  have hst2 : step st1 = alg3AssignDirect st1 0 := by
    change alg3GreedyStep hV hW snrDirect snrRis st1 = _
    rw [alg3GreedyStep_def]
    split_ifs with hCmp
    · rw [hBestDirect1]
    · exfalso; linarith
  have huStar_eq : uStar = (alg3AssignDirect st1 0).assignment := by
    change (alg3Run hV hW snrDirect snrRis).assignment = _
    rw [alg3Run_def]
    change (step (step st0)).assignment = _
    rw [hst1, hst2]
  have huStar0 : uStar 0 = none := by rw [huStar_eq]; simp [st1]
  have huStar1 : uStar 1 = some 0 := by rw [huStar_eq]; simp [st1]
  have hCap := alg3Output_satisfies_assign_conditions hV hW snrDirect snrRis
  -- 3. Identify post-assignment FA and Sigma.
  have hBestIdx0 : bestDirectCodewordIdx hV snrDirect 0 = 0 := by
    have hle := le_snrDirect_bestDirectCodewordIdx hV snrDirect 0 0
    rw [hDirect00] at hle
    generalize hidx : bestDirectCodewordIdx hV snrDirect 0 = idx at hle ⊢
    fin_cases idx
    · rfl
    · simp only [Fin.mk_one, hDirect01] at hle; linarith
  have hSub0 : defaultSubarrayToUser (K := 2) (0 : Fin 2) = some 0 := by
    rw [defaultSubarrayToUser_def]; simp
  have hSub1 : defaultSubarrayToUser (K := 2) (1 : Fin 2) = some 1 := by
    rw [defaultSubarrayToUser_def]; simp
  have hFA_col0 : ∀ m : Fin 16,
      postAssignmentSubarrayVec (L := 2) hV uStar snrDirect bsCodebook risSteeringVec 0 m =
        (1 / 4 : ℂ) := fun m => by
    rw [postAssignmentSubarrayVec_def, assignedSubarrayAnalogVec_def, hSub0]
    dsimp only
    rw [huStar0, hBestIdx0]
    simp only [bsCodebook, eV, table2_index2DTo1D_2_1_zero, θGrid, φGrid]
    exact table2_bsCodeword_zero (eM.symm m)
  have hFA_col1 : ∀ m : Fin 16,
      postAssignmentSubarrayVec (L := 2) hV uStar snrDirect bsCodebook risSteeringVec 1 m =
        (1 / 4 : ℂ) * (-1 : ℂ) ^ (eM.symm m).1.val := fun m => by
    rw [postAssignmentSubarrayVec_def, assignedSubarrayAnalogVec_def, hSub1]
    dsimp only
    rw [huStar1]
    exact hfBS1 (eM.symm m)
  have hSigma0 : Sigma 0 = 1 := by
    have hu : uniqueUserOfRis uStar 0 = some 1 :=
      (uniqueUserOfRis_eq_some_iff hCap.1 0 1).mpr huStar1
    change postAssignmentSigma hW uStar snrRis risCodebook 0 = 1
    rw [postAssignmentSigma_def, assignedRisReflectionMatrix_def, hu]
    dsimp only [risCodebook]
    have heW0 : eW.symm (bestRisCodewordIdx hW snrRis 1 0) = ((0 : Fin 1), (0 : Fin 1)) :=
      Subsingleton.elim _ _
    rw [heW0, show risCodeword (N₁ := 8) (N₂ := 8) Axis.x Axis.z 1 (1 / 2) (1 / 2) 0 0
      θRisGrid φRisGrid (0, 0) = 1 from table2_risCodeword_zero]
    ext n₁ n₂; simp [Matrix.one_apply]
  have hSigma1 : Sigma 1 = 0 := by
    have hu : uniqueUserOfRis uStar 1 = none := by
      rw [uniqueUserOfRis_eq_none_iff]
      intro k; fin_cases k <;> simp [huStar0, huStar1]
    change postAssignmentSigma hW uStar snrRis risCodebook 1 = 0
    rw [postAssignmentSigma_def, assignedRisReflectionMatrix_def, hu]
  -- 4. Compute effective channels w 0 = [2, 0] and w 1 = [0, 64].
  have heff : ∀ (k l : Fin 2),
      w k l = ∑ m : Fin 4 × Fin 4,
        combinedChannelVec (hk0_1D k) (hk_1D k) Sigma Gj_1D (l, eM m) *
          postAssignmentSubarrayVec (L := 2) hV uStar snrDirect bsCodebook risSteeringVec l
            (eM m) := by
    intro k l
    simp only [w, effectiveChannelVec_apply, FA, postAssignmentFA_def,
      analogBeamformingMatrix_apply]
    conv_lhs => rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single l]
    · simp only [↓reduceIte]; exact (Equiv.sum_comp eM _).symm
    · intro l' _ hl'; simp [hl']
    · intro hl; exact (hl (Finset.mem_univ l)).elim
  have hcomb0 : ∀ l m, combinedChannelVec (hk0_1D 0) (hk_1D 0) Sigma Gj_1D (l, eM m) =
      (1 / 2 : ℂ) := fun l m => by
    rw [combinedChannelVec_apply]
    have hris : (∑ j : Fin 2, ∑ n₁ : Fin 64, ∑ n₂ : Fin 64,
        hk_1D 0 j n₁ * Sigma j n₁ n₂ * Gj_1D j n₂ (l, eM m)) = 0 := by simp [hk_1D, hk_2D]
    rw [hris, add_zero]; exact hhk0_val _
  have hcomb1 : ∀ (l : Fin 2) (m : Fin 4 × Fin 4),
      combinedChannelVec (hk0_1D 1) (hk_1D 1) Sigma Gj_1D (l, eM m) =
        (16 : ℂ) * (-1 : ℂ) ^ m.1.val := by
    intro l m
    rw [combinedChannelVec_apply]
    have hdir0 : hk0_1D 1 (l, eM m) = 0 := by simp [hk0_1D, hk0_2D]
    rw [hdir0, zero_add, Fin.sum_univ_two, hSigma0, hSigma1]
    have hj1 : (∑ n₁ : Fin 64, ∑ n₂ : Fin 64,
        hk_1D 1 1 n₁ * (0 : Matrix (Fin 64) (Fin 64) ℂ) n₁ n₂ * Gj_1D 1 n₂ (l, eM m)) = 0 := by
      simp
    rw [hj1, add_zero, ← Equiv.sum_comp eN]
    have hinner : ∀ n₁ : Fin 8 × Fin 8,
        (∑ n₂ : Fin 64, hk_1D 1 0 (eN n₁) * (1 : Matrix (Fin 64) (Fin 64) ℂ) (eN n₁) n₂ *
          Gj_1D 0 n₂ (l, eM m)) = (1 / 4 : ℂ) * (-1 : ℂ) ^ m.1.val := by
      intro n₁
      rw [Finset.sum_eq_single (eN n₁)]
      · simp only [Matrix.one_apply_eq, hk_1D, Gj_1D, Equiv.symm_apply_apply, hk_2D, Gj_2D,
          and_self, ↓reduceIte, risUserChannelVec_apply, bsRisChannelMatrix_apply, hcLoS, aRIS,
          aBS, add_zero, mul_one, table2_planar_xz_zero, table2_planar_xy_pi_div_two, star_pow,
          star_neg, star_one]
        have h1 : ((-1 : ℂ) ^ n₁.2.val) * ((-1 : ℂ) ^ n₁.2.val) = 1 := by
          rw [← mul_pow]; norm_num
        calc (1 / 2 : ℂ) * (-1 : ℂ) ^ n₁.2.val *
              ((1 / 2 : ℂ) * (-1 : ℂ) ^ n₁.2.val * (-1 : ℂ) ^ m.1.val)
          _ = (1 / 4 : ℂ) * (((-1 : ℂ) ^ n₁.2.val) * ((-1 : ℂ) ^ n₁.2.val)) *
                (-1 : ℂ) ^ m.1.val := by ring
          _ = (1 / 4 : ℂ) * (-1 : ℂ) ^ m.1.val := by rw [h1, mul_one]
      · intro n₂ _ hn₂; simp [Matrix.one_apply_ne (Ne.symm hn₂)]
      · intro hn₁; exact (hn₁ (Finset.mem_univ (eN n₁))).elim
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
    norm_num; ring
  have hw00 : w 0 0 = 2 := by
    rw [heff]; simp_rw [hcomb0, hFA_col0]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]; norm_num
  have hw01 : w 0 1 = 0 := by
    rw [heff]; simp_rw [hcomb0, hFA_col1, Equiv.symm_apply_apply, Fintype.sum_prod_type]
    have hpull : (∑ a : Fin 4, ∑ _b : Fin 4, (1 / 2 : ℂ) * ((1 / 4 : ℂ) * (-1 : ℂ) ^ a.val)) =
        (1 / 2 : ℂ) * ∑ a : Fin 4, (-1 : ℂ) ^ a.val := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by ring
    rw [hpull, sum_neg_one_pow_fin4, mul_zero]
  have hw10 : w 1 0 = 0 := by
    rw [heff]; simp_rw [hcomb1, hFA_col0, Fintype.sum_prod_type]
    have hpull : (∑ a : Fin 4, ∑ _b : Fin 4, (16 : ℂ) * (-1 : ℂ) ^ a.val * (1 / 4 : ℂ)) =
        (16 : ℂ) * ∑ a : Fin 4, (-1 : ℂ) ^ a.val := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by ring
    rw [hpull, sum_neg_one_pow_fin4, mul_zero]
  have hw11 : w 1 1 = 64 := by
    rw [heff]
    have hterm : ∀ m : Fin 4 × Fin 4,
        combinedChannelVec (hk0_1D 1) (hk_1D 1) Sigma Gj_1D (1, eM m) *
          postAssignmentSubarrayVec (L := 2) hV uStar snrDirect bsCodebook risSteeringVec 1
            (eM m) = (4 : ℂ) := fun m => by
      rw [hcomb1, hFA_col1, Equiv.symm_apply_apply]
      have h1 : ((-1 : ℂ) ^ m.1.val) * ((-1 : ℂ) ^ m.1.val) = 1 := by
        rw [← mul_pow]; norm_num
      calc (16 : ℂ) * (-1 : ℂ) ^ m.1.val * ((1 / 4 : ℂ) * (-1 : ℂ) ^ m.1.val)
        _ = (4 : ℂ) * (((-1 : ℂ) ^ m.1.val) * ((-1 : ℂ) ^ m.1.val)) := by ring
        _ = (4 : ℂ) := by rw [h1, mul_one]
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]; norm_num
  -- 5. Verify invertibility, Frobenius norm, transmit power bound, and strictly positive sum rate.
  have hDet : (effectiveChannelMatrix w * (effectiveChannelMatrix w)ᴴ).det = (16384 : ℂ) := by
    rw [Matrix.det_fin_two]
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, hw00, hw01, hw10, hw11,
      map_ofNat]
    norm_num
  have hInv : IsUnit (effectiveChannelMatrix w * (effectiveChannelMatrix w)ᴴ).det := by
    rw [hDet]; exact isUnit_iff_ne_zero.mpr (by norm_num)
  have hBS_norm : ∀ i : Fin 2, vecNormSq (bsCodebook i) = 1 := fun i => by
    rw [vecNormSq_def, ← Equiv.sum_comp eM]
    simpa [bsCodebook, vecNormSq_def] using
      vecNormSq_bsCodeword Axis.x Axis.y 1 (1 / 2) (1 / 2)
        (by norm_num) (by norm_num) θGrid φGrid (eV.symm i)
  have hRIS_norm : ∀ j : Fin 2, vecNormSq (risSteeringVec j) = 1 := fun j => by
    rw [vecNormSq_def, ← Equiv.sum_comp eM]
    simpa [risSteeringVec, vecNormSq_def] using
      vecNormSq_bsAnalogSteeringVec Axis.x Axis.y 1 (1 / 2) (1 / 2)
        (by norm_num) (by norm_num) (Real.pi / 2) 0
  have hCov : (((2 / (2 : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
      (1 : Matrix (Fin 2) (Fin 2) ℂ)).PosSemidef := by
    have hz : (((2 / (2 : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 0 := by norm_num
    rw [hz]; exact Matrix.PosSemidef.zero
  have hPower := postAssignment_zf_expectedTransmitPowerCov_le (by norm_num) hV 2 (by norm_num)
    uStar snrDirect bsCodebook risSteeringVec hBS_norm hRIS_norm w hInv 1 hCov
  have hSumPos : 0 < achievableSumRate 2 1 w (zfDigitalBeamformingMatrix w) := by
    rw [achievableSumRate_zfDigitalBeamformingMatrix 2 1 w hInv]
    refine Finset.sum_pos (fun k _ => Real.log_pos ?_) Finset.univ_nonempty
    have hpos := vecNormSq_rightPseudoInverseCol_pos w hInv k
    have hdiv : 0 < (2 / (2 : ℝ)) /
        (vecNormSq (rightPseudoInverseCol (effectiveChannelMatrix w) k) * 1) := by positivity
    linarith
  refine ⟨⟨huStar0, huStar1⟩, hCap, ⟨hw00, hw01, hw10, hw11⟩, hInv, ?_, hPower, hSumPos⟩
  simpa using frobeniusNormSq_zfDigitalBeamformingMatrix w hInv

end Papers.arxiv_2303_11763
