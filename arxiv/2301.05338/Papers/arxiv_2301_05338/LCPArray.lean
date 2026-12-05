module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessio Conte, Nicola Cotumaccio, Travis
   Gagie, Giovanni Manzini, Nicola Prezza, Marinella Sciortino, "Computing matching statistics
   on Wheeler DFAs", arXiv:2301.05338, https://arxiv.org/abs/2301.05338. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_05338.Defs
public import Mathlib.Data.ENat.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Linarith

/-!
# Minimum/Maximum Incoming Strings, Wheeler LCP Array, and Fine–Wilf Bound

Formalizes Section 4 (`main.tex:287-306`) of *Computing matching statistics on Wheeler DFAs*
(`arXiv:2301.05338`):

- Extreme predecessors `minPred`, `maxPred` and extreme incoming strings `minStr` (`min_i`),
  `maxStr` (`max_i`), proving `IsLeast (I_u) (min_u)` and `IsGreatest (I_u) (max_u)`
  (`main.tex:292`) together with the monotone interleaved sequence
  `min_1 ≤ max_1 ≤ min_2 ≤ max_2 ≤ ... ≤ max_n` (`main.tex:295-297`).
- Longest common prefix functions `lcpInf` (in `ENat`) and `lcpPrefix` (in `ℕ`), with ultrametric
  and truncation identities.
- Definition 4 (`main.tex:301-303`): the Wheeler LCP array `wheelerLCP` of length `2n - 1` and its
  range-minimum characterization.
- Fine and Wilf's theorem for periodic sequences (`fine_wilf_periodic`) and the resulting bound
  `wheelerLCP t = ⊤ ∨ wheelerLCP t < 2 * n` (hence `< 3 * n`, `main.tex:305`).
-/

public section

namespace Papers.arxiv_2301_05338

universe u v

/-! ### Longest Common Prefix on Infinite and Finite Strings -/

section LCP

variable {α : Type u}

/-- Shift an infinite string left by one position. -/
def infTail (γ : WheelerDFA.InfString α) : WheelerDFA.InfString α :=
  toLex (fun k ↦ ofLex γ (k + 1))

/-- Indexing into `infTail`. -/
theorem ofLex_infTail (γ : WheelerDFA.InfString α) (k : ℕ) :
    ofLex (infTail γ) k = ofLex γ (k + 1) := by
  simp [infTail]

variable [LinearOrder α]

/-- Length of the longest common prefix of two infinite strings in `ENat` (`⊤` iff equal,
`main.tex:298`). -/
noncomputable def lcpInf (γ δ : WheelerDFA.InfString α) : ENat := by
  classical
  exact if h : ∃ k : ℕ, ofLex γ k ≠ ofLex δ k then (Nat.find h : ENat) else ⊤

/-- `lcpInf γ γ = ⊤`. -/
@[simp]
theorem lcpInf_self (γ : WheelerDFA.InfString α) : lcpInf γ γ = ⊤ := by
  classical
  simp only [lcpInf, ne_eq, not_true_eq_false, exists_false, ↓reduceDIte]

/-- `lcpInf γ δ = ⊤` iff `γ = δ`. -/
theorem lcpInf_eq_top_iff {γ δ : WheelerDFA.InfString α} : lcpInf γ δ = ⊤ ↔ γ = δ := by
  classical
  unfold lcpInf
  split_ifs with h
  · constructor
    · intro htop; exact (WithTop.coe_ne_top htop).elim
    · rintro rfl; obtain ⟨k, hk⟩ := h; exact (hk rfl).elim
  · push Not at h
    simp only [true_iff]
    exact ofLex.injective (funext h)

/-- `n ≤ lcpInf γ δ` iff `γ` and `δ` agree on all positions `< n`. -/
theorem natCast_le_lcpInf_iff {γ δ : WheelerDFA.InfString α} {n : ℕ} :
    (n : ENat) ≤ lcpInf γ δ ↔ ∀ k < n, ofLex γ k = ofLex δ k := by
  classical
  unfold lcpInf
  split_ifs with h
  · rw [Nat.cast_le]
    constructor
    · intro hle k hk
      by_contra hne
      exact not_lt_of_ge hle (lt_of_le_of_lt (Nat.find_min' h hne) hk)
    · intro hall
      by_contra hlt
      have hlt' : Nat.find h < n := Nat.lt_of_not_ge hlt
      exact Nat.find_spec h (hall (Nat.find h) hlt')
  · push Not at h
    simp only [le_top, true_iff]
    intro k _
    exact h k

/-- `lcpInf γ δ = n` iff `γ` and `δ` agree before `n` and differ at `n`. -/
theorem lcpInf_eq_natCast_iff {γ δ : WheelerDFA.InfString α} {n : ℕ} :
    lcpInf γ δ = (n : ENat) ↔ (∀ k < n, ofLex γ k = ofLex δ k) ∧ ofLex γ n ≠ ofLex δ n := by
  classical
  unfold lcpInf
  split_ifs with h
  · rw [Nat.cast_inj]
    constructor
    · rintro rfl
      exact ⟨fun k hk ↦ not_not.mp (Nat.find_min h hk), Nat.find_spec h⟩
    · rintro ⟨hpref, hne⟩
      exact le_antisymm (Nat.find_min' h hne) (by
        by_contra hlt
        exact Nat.find_spec h (hpref _ (Nat.lt_of_not_ge hlt)))
  · push Not at h
    constructor
    · intro htop; exact (WithTop.top_ne_coe htop).elim
    · rintro ⟨_, hne⟩; exact (hne (h n)).elim

/-- Extensionality in `ENat` via natural-number lower bounds. -/
private theorem enat_eq_of_natCast_le_iff {x y : ENat}
    (h : ∀ n : ℕ, (n : ENat) ≤ x ↔ (n : ENat) ≤ y) : x = y := by
  have hle : ∀ a b : ENat, (∀ n : ℕ, (n : ENat) ≤ a → (n : ENat) ≤ b) → a ≤ b := by
    intro a b hab
    cases a with
    | top =>
      cases b with
      | top => exact le_rfl
      | coe m =>
        have h1 := hab (m + 1) le_top
        rw [Nat.cast_le] at h1
        omega
    | coe n => exact hab n le_rfl
  exact le_antisymm (hle x y fun n hn ↦ (h n).mp hn) (hle y x fun n hn ↦ (h n).mpr hn)

/-- Symmetry of `lcpInf`. -/
theorem lcpInf_comm (γ δ : WheelerDFA.InfString α) : lcpInf γ δ = lcpInf δ γ := by
  apply enat_eq_of_natCast_le_iff
  intro n
  rw [natCast_le_lcpInf_iff, natCast_le_lcpInf_iff]
  constructor <;> (intro h k hk; exact (h k hk).symm)

/-- Ultrametric sandwich property for lexicographically ordered infinite strings:
if `γ ≤ δ ≤ η`, then `lcpInf γ η = min (lcpInf γ δ) (lcpInf δ η)`. -/
theorem lcpInf_eq_min_of_le {γ δ η : WheelerDFA.InfString α} (h₁ : γ ≤ δ) (h₂ : δ ≤ η) :
    lcpInf γ η = min (lcpInf γ δ) (lcpInf δ η) := by
  apply enat_eq_of_natCast_le_iff
  intro n
  rw [le_min_iff, natCast_le_lcpInf_iff, natCast_le_lcpInf_iff, natCast_le_lcpInf_iff]
  constructor
  · intro hγη
    have hagree : ∀ k < n, ofLex γ k = ofLex δ k ∧ ofLex δ k = ofLex η k := by
      intro k
      induction k using Nat.strongRecOn with
      | ind k ih =>
        intro hk
        have hprev : ∀ j < k, ofLex γ j = ofLex δ j := fun j hj ↦ (ih j hj (lt_trans hj hk)).1
        have hprev2 : ∀ j < k, ofLex δ j = ofLex η j := fun j hj ↦ (ih j hj (lt_trans hj hk)).2
        have hle1 : ofLex γ k ≤ ofLex δ k := Pi.apply_le_of_toLex h₁ hprev
        have hle2 : ofLex δ k ≤ ofLex η k := Pi.apply_le_of_toLex h₂ hprev2
        have heq : ofLex γ k = ofLex η k := hγη k hk
        have hγδ : ofLex γ k = ofLex δ k := le_antisymm hle1 (heq.symm ▸ hle2)
        exact ⟨hγδ, hγδ.symm.trans heq⟩
    exact ⟨fun k hk ↦ (hagree k hk).1, fun k hk ↦ (hagree k hk).2⟩
  · rintro ⟨hγδ, hδη⟩ k hk
    exact (hγδ k hk).trans (hδη k hk)

/-- Step identity for `lcpInf` when the leading characters agree. -/
theorem lcpInf_of_head_eq {γ δ : WheelerDFA.InfString α} (h0 : ofLex γ 0 = ofLex δ 0) :
    lcpInf γ δ = 1 + lcpInf (infTail γ) (infTail δ) := by
  apply enat_eq_of_natCast_le_iff
  intro n
  cases n with
  | zero => simp
  | succ n =>
    have hcast : ((n + 1 : ℕ) : ENat) = 1 + (n : ENat) := by
      push_cast
      exact add_comm (n : ENat) 1
    rw [hcast, ENat.add_le_add_iff_left (by decide : (1 : ENat) ≠ ⊤)]
    rw [← hcast, natCast_le_lcpInf_iff, natCast_le_lcpInf_iff]
    constructor
    · intro h k hk
      exact h (k + 1) (Nat.succ_lt_succ hk)
    · intro h k hk
      cases k with
      | zero => exact h0
      | succ k => exact h k (Nat.lt_of_succ_lt_succ hk)

/-- Auxiliary recursive definition of `lcpPrefix`. -/
noncomputable def lcpPrefixAux (f : ℕ → WithBot α) : List α → ℕ
  | [] => 0
  | a :: ws => by
    classical
    exact if f 0 = (a : WithBot α) then 1 + lcpPrefixAux (fun k ↦ f (k + 1)) ws else 0

/-- Length of the longest common prefix of an infinite string `γ` and a finite word `w : List α`
(`main.tex:298`). -/
noncomputable def lcpPrefix (γ : WheelerDFA.InfString α) (w : List α) : ℕ :=
  lcpPrefixAux (ofLex γ) w

/-- `lcpPrefix γ [] = 0`. -/
@[simp]
theorem lcpPrefix_nil (γ : WheelerDFA.InfString α) : lcpPrefix γ [] = 0 := by
  simp [lcpPrefix, lcpPrefixAux]

/-- Step equation for `lcpPrefix` on a non-empty word `a :: w`. -/
theorem lcpPrefix_cons (γ : WheelerDFA.InfString α) (a : α) (w : List α) :
    lcpPrefix γ (a :: w) = by
      classical
      exact if ofLex γ 0 = (a : WithBot α) then 1 + lcpPrefix (infTail γ) w else 0 := by
  simp [lcpPrefix, lcpPrefixAux, infTail]

/-- `lcpPrefix γ w ≤ w.length`. -/
theorem lcpPrefix_le_length (γ : WheelerDFA.InfString α) (w : List α) :
    lcpPrefix γ w ≤ w.length := by
  unfold lcpPrefix
  generalize ofLex γ = f
  induction w generalizing f with
  | nil => simp [lcpPrefixAux]
  | cons a ws ih =>
    classical
    simp only [lcpPrefixAux, List.length_cons]
    split_ifs
    · have := ih (fun k ↦ f (k + 1)); omega
    · omega

/-- `m ≤ lcpPrefix γ w` iff `m ≤ w.length` and `γ` agrees with `w` on positions `< m`. -/
theorem le_lcpPrefix_iff {γ : WheelerDFA.InfString α} {w : List α} {m : ℕ} :
    m ≤ lcpPrefix γ w ↔
      ∃ hm : m ≤ w.length,
        ∀ (k : ℕ) (hk : k < m), ofLex γ k = (w[k]'(lt_of_lt_of_le hk hm) : WithBot α) := by
  unfold lcpPrefix
  generalize ofLex γ = f
  induction w generalizing f m with
  | nil =>
    simp only [lcpPrefixAux, List.length_nil]
    constructor
    · intro hm
      exact ⟨hm, fun k hk ↦ (Nat.not_lt_zero k (lt_of_lt_of_le hk hm)).elim⟩
    · rintro ⟨hm, _⟩; exact hm
  | cons a ws ih =>
    classical
    simp only [lcpPrefixAux, List.length_cons]
    cases m with
    | zero =>
      constructor
      · intro _
        exact ⟨Nat.zero_le _, fun k hk ↦ (Nat.not_lt_zero k hk).elim⟩
      · intro _
        exact Nat.zero_le _
    | succ m =>
      split_ifs with h0
      · rw [Nat.add_comm 1, Nat.succ_le_succ_iff, ih]
        constructor
        · rintro ⟨hm, hall⟩
          refine ⟨Nat.succ_le_succ hm, ?_⟩
          intro k hk
          cases k with
          | zero => simpa using h0
          | succ k =>
            simpa only [List.getElem_cons_succ] using hall k (Nat.lt_of_succ_lt_succ hk)
        · rintro ⟨hm, hall⟩
          refine ⟨Nat.le_of_succ_le_succ hm, ?_⟩
          intro k hk
          simpa only [List.getElem_cons_succ] using hall (k + 1) (Nat.succ_lt_succ hk)
      · constructor
        · intro h; omega
        · rintro ⟨_, hall⟩
          have h1 := hall 0 (Nat.zero_lt_succ m)
          simp only [List.getElem_cons_zero] at h1
          exact (h0 h1).elim

/-- `lcpPrefix γ w = w.length` iff `γ` has prefix `w`. -/
theorem lcpPrefix_eq_length_iff {γ : WheelerDFA.InfString α} {w : List α} :
    lcpPrefix γ w = w.length ↔ WheelerDFA.HasPrefix γ w := by
  rw [WheelerDFA.hasPrefix_iff]
  constructor
  · intro h k hk
    have hle : w.length ≤ lcpPrefix γ w := le_of_eq h.symm
    exact (le_lcpPrefix_iff.mp hle).2 k hk
  · intro h
    exact le_antisymm (lcpPrefix_le_length γ w) (le_lcpPrefix_iff.mpr ⟨le_rfl, h⟩)

/-- Truncating `w` to its first `m` characters truncates `lcpPrefix` to `min (lcpPrefix γ w) m`. -/
theorem lcpPrefix_take (γ : WheelerDFA.InfString α) (w : List α) (m : ℕ) :
    lcpPrefix γ (w.take m) = min (lcpPrefix γ w) m := by
  apply le_antisymm
  · rw [le_min_iff]
    constructor
    · rw [le_lcpPrefix_iff]
      obtain ⟨hm1, h1⟩ := le_lcpPrefix_iff.mp (le_refl (lcpPrefix γ (w.take m)))
      refine ⟨hm1.trans (List.length_take_le' m w), ?_⟩
      intro k hk
      have htake := h1 k hk
      rwa [List.getElem_take] at htake
    · exact (lcpPrefix_le_length γ (w.take m)).trans (List.length_take_le m w)
  · rw [le_lcpPrefix_iff]
    have hle1 : min (lcpPrefix γ w) m ≤ lcpPrefix γ w := min_le_left _ _
    have hle2 : min (lcpPrefix γ w) m ≤ m := min_le_right _ _
    obtain ⟨hm1, h1⟩ := le_lcpPrefix_iff.mp hle1
    refine ⟨by rw [List.length_take]; exact le_min hle2 hm1, ?_⟩
    intro k hk
    rw [List.getElem_take]
    exact h1 k hk

/-- If an infinite string `η` has prefix `w`, then `lcpPrefix γ w = min (lcpInf γ η) |w|`. -/
theorem lcpPrefix_eq_min_lcpInf_of_hasPrefix {γ η : WheelerDFA.InfString α} {w : List α}
    (hη : WheelerDFA.HasPrefix η w) :
    (lcpPrefix γ w : ENat) = min (lcpInf γ η) (w.length : ENat) := by
  rw [WheelerDFA.hasPrefix_iff] at hη
  apply enat_eq_of_natCast_le_iff
  intro n
  rw [Nat.cast_le, le_lcpPrefix_iff, le_min_iff, natCast_le_lcpInf_iff, Nat.cast_le]
  constructor
  · rintro ⟨hn, hpref⟩
    exact ⟨fun k hk ↦ (hpref k hk).trans (hη k (lt_of_lt_of_le hk hn)).symm, hn⟩
  · rintro ⟨hinf, hn⟩
    exact ⟨hn, fun k hk ↦ (hinf k hk).trans (hη k (lt_of_lt_of_le hk hn))⟩

/-- Left ultrametric identity for `lcpPrefix`: if `γ ≤ δ ≤ η` and `η` has prefix `w`, then
`lcpPrefix γ w = min (lcpInf γ δ) (lcpPrefix δ w)`. -/
theorem lcpPrefix_eq_min_lcpInf_left {γ δ η : WheelerDFA.InfString α} {w : List α}
    (h₁ : γ ≤ δ) (h₂ : δ ≤ η) (hη : WheelerDFA.HasPrefix η w) :
    (lcpPrefix γ w : ENat) = min (lcpInf γ δ) (lcpPrefix δ w : ENat) := by
  rw [lcpPrefix_eq_min_lcpInf_of_hasPrefix hη, lcpPrefix_eq_min_lcpInf_of_hasPrefix hη,
    lcpInf_eq_min_of_le h₁ h₂, min_assoc]

/-- Right ultrametric identity for `lcpPrefix`: if `η ≤ δ ≤ γ` and `η` has prefix `w`, then
`lcpPrefix γ w = min (lcpPrefix δ w) (lcpInf δ γ)`. -/
theorem lcpPrefix_eq_min_lcpInf_right {γ δ η : WheelerDFA.InfString α} {w : List α}
    (h₁ : η ≤ δ) (h₂ : δ ≤ γ) (hη : WheelerDFA.HasPrefix η w) :
    (lcpPrefix γ w : ENat) = min (lcpPrefix δ w : ENat) (lcpInf δ γ) := by
  rw [lcpPrefix_eq_min_lcpInf_of_hasPrefix hη, lcpPrefix_eq_min_lcpInf_of_hasPrefix hη,
    lcpInf_comm γ η, lcpInf_eq_min_of_le h₁ h₂, lcpInf_comm η δ]
  ac_rfl

/-- Sandwich preservation of `HasPrefix`: if `γ ≤ δ ≤ η` and both `γ` and `η` have prefix `w`,
then `δ` has prefix `w`. -/
theorem hasPrefix_of_le_of_le {γ δ η : WheelerDFA.InfString α} {w : List α}
    (h₁ : γ ≤ δ) (h₂ : δ ≤ η) (hγ : WheelerDFA.HasPrefix γ w) (hη : WheelerDFA.HasPrefix η w) :
    WheelerDFA.HasPrefix δ w := by
  have hγ' := WheelerDFA.hasPrefix_iff.mp hγ
  have hη' := WheelerDFA.hasPrefix_iff.mp hη
  rw [← lcpPrefix_eq_length_iff]
  have h1 : (w.length : ENat) ≤ lcpInf γ η := by
    rw [natCast_le_lcpInf_iff]
    intro k hk
    exact (hγ' k hk).trans (hη' k hk).symm
  rw [lcpInf_eq_min_of_le h₁ h₂, le_min_iff] at h1
  have h2 : (lcpPrefix δ w : ENat) = (w.length : ENat) := by
    rw [lcpPrefix_eq_min_lcpInf_of_hasPrefix hη]
    exact min_eq_right h1.2
  exact Nat.cast_injective h2

end LCP

/-! ### Finite Wheeler DFAs: `min_i`, `max_i`, and Definition 4 (`wheelerLCP`) -/

namespace WheelerDFA

section FiniteWheeler

variable {α : Type u} {Q : Type v} [LinearOrder α] [LinearOrder Q] [Fintype Q]

/-- Every Wheeler DFA has at least one state (`start ∈ Q`). -/
theorem card_pos (A : WheelerDFA α Q) : 0 < Fintype.card Q :=
  Fintype.card_pos_iff.mpr ⟨A.start⟩

/-- Canonical order isomorphism enumerating `Q = {u₀ < u₁ < ... < u_{n-1}}` in the Wheeler order
(`main.tex:244`). -/
noncomputable def stateEquiv (_A : WheelerDFA α Q) : Fin (Fintype.card Q) ≃o Q :=
  Fintype.orderIsoFinOfCardEq Q rfl

variable (A : WheelerDFA α Q)

/-- The least state `u₀` in the Wheeler order is the initial state `s₀`. -/
theorem stateEquiv_zero : A.stateEquiv ⟨0, A.card_pos⟩ = A.start := by
  apply le_antisymm
  · have h := A.stateEquiv.monotone (show (⟨0, A.card_pos⟩ : Fin (Fintype.card Q)) ≤
      A.stateEquiv.symm A.start from Fin.mk_le_mk.mpr (Nat.zero_le _))
    simpa only [OrderIso.apply_symm_apply] using h
  · exact A.isWheeler.start_le _

/-- `stateEquiv.symm A.start = 0`. -/
theorem stateEquiv_symm_start : A.stateEquiv.symm A.start = ⟨0, A.card_pos⟩ := by
  rw [← A.stateEquiv_zero, OrderIso.symm_apply_apply]

/-- Finset of all extended-edge predecessors `{v ∈ Q | (v, u) ∈ E^#}` of state `u`. -/
noncomputable def predFinset (u : Q) : Finset Q := by
  classical
  exact Finset.univ.filter fun v ↦ A.extEdge v u

/-- Membership characterization of `predFinset`. -/
theorem mem_predFinset_iff {u v : Q} : v ∈ A.predFinset u ↔ A.extEdge v u := by
  classical
  simp [predFinset]

/-- Every state has a nonempty predecessor finset in `E^#`. -/
theorem predFinset_nonempty (u : Q) : (A.predFinset u).Nonempty := by
  obtain ⟨v, hv⟩ := A.exists_extEdge u
  exact ⟨v, A.mem_predFinset_iff.mpr hv⟩

/-- Smallest predecessor of `u` in `E^#` under the Wheeler order (`main.tex:292`). -/
noncomputable def minPred (u : Q) : Q :=
  (A.predFinset u).min' (A.predFinset_nonempty u)

/-- Largest predecessor of `u` in `E^#` under the Wheeler order (`main.tex:292`). -/
noncomputable def maxPred (u : Q) : Q :=
  (A.predFinset u).max' (A.predFinset_nonempty u)

/-- `(minPred u, u) ∈ E^#`. -/
theorem minPred_extEdge (u : Q) : A.extEdge (A.minPred u) u :=
  A.mem_predFinset_iff.mp (Finset.min'_mem _ _)

/-- `minPred u ≤ v` for every extended predecessor `v` of `u`. -/
theorem minPred_le {u v : Q} (hv : A.extEdge v u) : A.minPred u ≤ v :=
  Finset.min'_le _ _ (A.mem_predFinset_iff.mpr hv)

/-- `(maxPred u, u) ∈ E^#`. -/
theorem maxPred_extEdge (u : Q) : A.extEdge (A.maxPred u) u :=
  A.mem_predFinset_iff.mp (Finset.max'_mem _ _)

/-- `v ≤ maxPred u` for every extended predecessor `v` of `u`. -/
theorem le_maxPred {u v : Q} (hv : A.extEdge v u) : v ≤ A.maxPred u :=
  Finset.le_max' _ _ (A.mem_predFinset_iff.mpr hv)

/-- `minPred s₀ = s₀`. -/
@[simp]
theorem minPred_start : A.minPred A.start = A.start :=
  A.extEdge_start_iff.mp (A.minPred_extEdge A.start)

/-- `maxPred s₀ = s₀`. -/
@[simp]
theorem maxPred_start : A.maxPred A.start = A.start :=
  A.extEdge_start_iff.mp (A.maxPred_extEdge A.start)

/-- The minimum infinite incoming string `min_u ∈ I_u` (`main.tex:292-294`). -/
noncomputable def minStr (u : Q) : InfString α :=
  toLex (fun k ↦ A.label (A.minPred^[k] u))

/-- The maximum infinite incoming string `max_u ∈ I_u` (`main.tex:292-294`). -/
noncomputable def maxStr (u : Q) : InfString α :=
  toLex (fun k ↦ A.label (A.maxPred^[k] u))

/-- Leading symbol of `minStr u` is `λ(u)`. -/
theorem ofLex_minStr_zero (u : Q) : ofLex (A.minStr u) 0 = A.label u := by
  simp [minStr]

/-- Leading symbol of `maxStr u` is `λ(u)`. -/
theorem ofLex_maxStr_zero (u : Q) : ofLex (A.maxStr u) 0 = A.label u := by
  simp [maxStr]

/-- Tail recurrence `min_u = λ(u) · min_{minPred u}` (`main.tex:343`). -/
theorem infTail_minStr (u : Q) : infTail (A.minStr u) = A.minStr (A.minPred u) := by
  apply ofLex.injective
  funext k
  rw [ofLex_infTail]
  simp only [minStr, Pi.ofLex_apply, Pi.toLex_apply, Function.iterate_succ_apply]

/-- Tail recurrence `max_u = λ(u) · max_{maxPred u}` (`main.tex:343`). -/
theorem infTail_maxStr (u : Q) : infTail (A.maxStr u) = A.maxStr (A.maxPred u) := by
  apply ofLex.injective
  funext k
  rw [ofLex_infTail]
  simp only [maxStr, Pi.ofLex_apply, Pi.toLex_apply, Function.iterate_succ_apply]

/-- `minStr u ∈ I_u`. -/
theorem minStr_mem_incomingStrings (u : Q) : A.minStr u ∈ A.incomingStrings u := by
  rw [A.mem_incomingStrings_iff]
  refine ⟨fun k ↦ A.minPred^[k] u, rfl, ?_, fun _ ↦ rfl⟩
  intro k
  dsimp only
  rw [Function.iterate_succ_apply']
  exact A.minPred_extEdge _

/-- `maxStr u ∈ I_u`. -/
theorem maxStr_mem_incomingStrings (u : Q) : A.maxStr u ∈ A.incomingStrings u := by
  rw [A.mem_incomingStrings_iff]
  refine ⟨fun k ↦ A.maxPred^[k] u, rfl, ?_, fun _ ↦ rfl⟩
  intro k
  dsimp only
  rw [Function.iterate_succ_apply']
  exact A.maxPred_extEdge _

/-- `minStr u` is the minimum element of `I_u` (`main.tex:292`). -/
theorem isLeast_incomingStrings (u : Q) : IsLeast (A.incomingStrings u) (A.minStr u) := by
  classical
  refine ⟨A.minStr_mem_incomingStrings u, ?_⟩
  intro γ hγ
  by_cases heq : A.minStr u = γ
  · exact le_of_eq heq
  · apply le_of_lt
    obtain ⟨g, hg0, hgstep, hglab⟩ := A.mem_incomingStrings_iff.mp hγ
    have hex : ∃ k : ℕ, ofLex (A.minStr u) k ≠ ofLex γ k := by
      by_contra hall
      push Not at hall
      exact heq (ofLex.injective (funext hall))
    let p : ℕ := Nat.find hex
    have hp_ne : ofLex (A.minStr u) p ≠ ofLex γ p := Nat.find_spec hex
    have hp_min : ∀ k < p, ofLex (A.minStr u) k = ofLex γ k := fun k hk ↦
      not_not.mp (Nat.find_min hex hk)
    have hle_iter : ∀ k ≤ p, A.minPred^[k] u ≤ g k := by
      intro k
      induction k with
      | zero =>
        intro _; rw [hg0]; exact le_rfl
      | succ k ih =>
        intro hkp
        have hklt : k < p := Nat.lt_of_succ_le hkp
        have hk_le : A.minPred^[k] u ≤ g k := ih (le_of_lt hklt)
        rw [Function.iterate_succ_apply']
        rcases eq_or_lt_of_le hk_le with heqk | hltk
        · rw [heqk]
          exact A.minPred_le (hgstep k)
        · have hlab : A.label (A.minPred^[k] u) = A.label (g k) := by
            rw [← hglab k]
            exact hp_min k hklt
          exact le_of_lt (A.extEdge_axiom2 (A.minPred_extEdge _) (hgstep k) hlab hltk)
    have hlab_le : A.label (A.minPred^[p] u) ≤ A.label (g p) := by
      rcases eq_or_lt_of_le (hle_iter p le_rfl) with heqp | hltp
      · rw [heqp]
      · exact A.isWheeler.axiom1 _ _ hltp
    have hlab_lt : ofLex (A.minStr u) p < ofLex γ p := by
      rw [hglab p]
      exact lt_of_le_of_ne hlab_le (by rwa [← hglab p])
    exact ⟨p, hp_min, hlab_lt⟩

/-- `maxStr u` is the maximum element of `I_u` (`main.tex:292`). -/
theorem isGreatest_incomingStrings (u : Q) : IsGreatest (A.incomingStrings u) (A.maxStr u) := by
  classical
  refine ⟨A.maxStr_mem_incomingStrings u, ?_⟩
  intro γ hγ
  by_cases heq : γ = A.maxStr u
  · exact le_of_eq heq
  · apply le_of_lt
    obtain ⟨g, hg0, hgstep, hglab⟩ := A.mem_incomingStrings_iff.mp hγ
    have hex : ∃ k : ℕ, ofLex γ k ≠ ofLex (A.maxStr u) k := by
      by_contra hall
      push Not at hall
      exact heq (ofLex.injective (funext hall))
    let p : ℕ := Nat.find hex
    have hp_ne : ofLex γ p ≠ ofLex (A.maxStr u) p := Nat.find_spec hex
    have hp_min : ∀ k < p, ofLex γ k = ofLex (A.maxStr u) k := fun k hk ↦
      not_not.mp (Nat.find_min hex hk)
    have hle_iter : ∀ k ≤ p, g k ≤ A.maxPred^[k] u := by
      intro k
      induction k with
      | zero =>
        intro _; rw [hg0]; exact le_rfl
      | succ k ih =>
        intro hkp
        have hklt : k < p := Nat.lt_of_succ_le hkp
        have hk_le : g k ≤ A.maxPred^[k] u := ih (le_of_lt hklt)
        rw [Function.iterate_succ_apply']
        rcases eq_or_lt_of_le hk_le with heqk | hltk
        · rw [← heqk]
          exact A.le_maxPred (hgstep k)
        · have hlab : A.label (g k) = A.label (A.maxPred^[k] u) := by
            rw [← hglab k]
            exact hp_min k hklt
          exact le_of_lt (A.extEdge_axiom2 (hgstep k) (A.maxPred_extEdge _) hlab hltk)
    have hlab_le : A.label (g p) ≤ A.label (A.maxPred^[p] u) := by
      rcases eq_or_lt_of_le (hle_iter p le_rfl) with heqp | hltp
      · rw [heqp]
      · exact A.isWheeler.axiom1 _ _ hltp
    have hlab_lt : ofLex γ p < ofLex (A.maxStr u) p := by
      rw [hglab p]
      exact lt_of_le_of_ne hlab_le (by rwa [← hglab p])
    exact ⟨p, hp_min, hlab_lt⟩

/-- `min_u ≤ max_u`. -/
theorem minStr_le_maxStr (u : Q) : A.minStr u ≤ A.maxStr u :=
  (A.isLeast_incomingStrings u).2 (A.maxStr_mem_incomingStrings u)

/-- `max_u ≤ min_v` whenever `u < v`. -/
theorem maxStr_le_minStr {u v : Q} (huv : u < v) : A.maxStr u ≤ A.minStr v :=
  A.lemma_suffixInterval huv (A.maxStr_mem_incomingStrings u) (A.minStr_mem_incomingStrings v)

/-- The interleaved sequence of `2n` extreme incoming strings:
`min_0, max_0, min_1, max_1, ..., min_{n-1}, max_{n-1}` (`main.tex:295-297`). -/
noncomputable def interleavedStr (i : Fin (2 * Fintype.card Q)) : InfString α :=
  if i.val % 2 = 0 then
    A.minStr (A.stateEquiv ⟨i.val / 2, by omega⟩)
  else
    A.maxStr (A.stateEquiv ⟨i.val / 2, by omega⟩)

/-- Even positions of `interleavedStr` give `minStr`. -/
theorem interleavedStr_two_mul (k : Fin (Fintype.card Q)) :
    A.interleavedStr ⟨2 * k.val, by omega⟩ = A.minStr (A.stateEquiv k) := by
  simp only [interleavedStr, Nat.mul_mod_right, ↓reduceIte]
  congr 2
  ext
  dsimp only
  omega

/-- Odd positions of `interleavedStr` give `maxStr`. -/
theorem interleavedStr_two_mul_add_one (k : Fin (Fintype.card Q)) :
    A.interleavedStr ⟨2 * k.val + 1, by omega⟩ = A.maxStr (A.stateEquiv k) := by
  have hmod : (2 * k.val + 1) % 2 ≠ 0 := by omega
  simp only [interleavedStr, hmod, ↓reduceIte]
  congr 2
  ext
  dsimp only
  omega

/-- Monotonicity of the interleaved sequence `min_1 ≤ max_1 ≤ ... ≤ min_n ≤ max_n`
(`main.tex:295-297`). -/
theorem monotone_interleavedStr : Monotone A.interleavedStr := by
  intro i j hij
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · have hdiv : i.val / 2 ≤ j.val / 2 := Nat.div_le_div_right hij
    rcases eq_or_lt_of_le hdiv with hsame | hstrict
    · have hi0 : i.val % 2 = 0 := by omega
      have hj1 : j.val % 2 ≠ 0 := by omega
      simp only [interleavedStr, hi0, hj1, ↓reduceIte]
      have hfin : (⟨i.val / 2, by omega⟩ : Fin (Fintype.card Q)) = ⟨j.val / 2, by omega⟩ :=
        Fin.ext hsame
      rw [hfin]
      exact A.minStr_le_maxStr _
    · have hst : A.stateEquiv ⟨i.val / 2, by omega⟩ < A.stateEquiv ⟨j.val / 2, by omega⟩ :=
        A.stateEquiv.strictMono (Fin.mk_lt_mk.mpr hstrict)
      have hmax_min := A.maxStr_le_minStr hst
      unfold interleavedStr
      split_ifs
      · exact (A.minStr_le_maxStr _).trans hmax_min
      · exact (A.minStr_le_maxStr _).trans (hmax_min.trans (A.minStr_le_maxStr _))
      · exact hmax_min
      · exact hmax_min.trans (A.minStr_le_maxStr _)

/-- Definition 4 (`main.tex:301-303`): the Wheeler LCP array `LCP_𝒜` of length `2n - 1` containing
`lcp(min_0, max_0), lcp(max_0, min_1), ..., lcp(min_{n-1}, max_{n-1})`. -/
noncomputable def wheelerLCP (t : Fin (2 * Fintype.card Q - 1)) : ENat :=
  lcpInf (A.interleavedStr ⟨t.val, by have := A.card_pos; omega⟩)
    (A.interleavedStr ⟨t.val + 1, by have := A.card_pos; omega⟩)

/-- Even entries of `wheelerLCP` equal `lcp(min_k, max_k)`. -/
theorem wheelerLCP_two_mul (k : Fin (Fintype.card Q)) :
    A.wheelerLCP ⟨2 * k.val, by omega⟩ =
      lcpInf (A.minStr (A.stateEquiv k)) (A.maxStr (A.stateEquiv k)) := by
  unfold wheelerLCP
  rw [A.interleavedStr_two_mul k, A.interleavedStr_two_mul_add_one k]

/-- Odd entries of `wheelerLCP` equal `lcp(max_k, min_{k+1})`. -/
theorem wheelerLCP_two_mul_add_one (k : ℕ) (hk : k + 1 < Fintype.card Q) :
    A.wheelerLCP ⟨2 * k + 1, by omega⟩ =
      lcpInf (A.maxStr (A.stateEquiv ⟨k, by omega⟩))
        (A.minStr (A.stateEquiv ⟨k + 1, hk⟩)) := by
  unfold wheelerLCP
  have h1 := A.interleavedStr_two_mul_add_one ⟨k, by omega⟩
  have h2 := A.interleavedStr_two_mul ⟨k + 1, hk⟩
  have hidx2 : (⟨2 * k + 1 + 1, by omega⟩ : Fin (2 * Fintype.card Q)) =
      ⟨2 * (k + 1), by omega⟩ := Fin.ext (by dsimp only; omega)
  rw [hidx2, h1, h2]

/-- Range-minimum characterization of `lcpInf` between any two positions of `interleavedStr` in
terms of `wheelerLCP`. -/
theorem le_lcpInf_interleavedStr_iff {a b : Fin (2 * Fintype.card Q)} (hab : a ≤ b) (m : ENat) :
    m ≤ lcpInf (A.interleavedStr a) (A.interleavedStr b) ↔
      ∀ (t : Fin (2 * Fintype.card Q - 1)), a.val ≤ t.val → t.val < b.val → m ≤ A.wheelerLCP t := by
  obtain ⟨a, ha⟩ := a
  obtain ⟨b, hb⟩ := b
  have hab' : a ≤ b := hab
  obtain ⟨d, rfl⟩ : ∃ d, b = a + d := ⟨b - a, by omega⟩
  induction d with
  | zero =>
    simp only [Nat.add_zero, lcpInf_self, le_top, true_iff]
    intro t ht1 ht2
    omega
  | succ d ih =>
    have hmid_lt : a + d < 2 * Fintype.card Q := by omega
    have hmid_le : (⟨a, ha⟩ : Fin (2 * Fintype.card Q)) ≤ ⟨a + d, hmid_lt⟩ :=
      Fin.mk_le_mk.mpr (by omega)
    have hstep_le : (⟨a + d, hmid_lt⟩ : Fin (2 * Fintype.card Q)) ≤ ⟨a + (d + 1), hb⟩ :=
      Fin.mk_le_mk.mpr (by omega)
    rw [lcpInf_eq_min_of_le (A.monotone_interleavedStr hmid_le)
      (A.monotone_interleavedStr hstep_le), le_min_iff]
    have hstep_eq : lcpInf (A.interleavedStr ⟨a + d, hmid_lt⟩)
        (A.interleavedStr ⟨a + (d + 1), hb⟩) = A.wheelerLCP ⟨a + d, by omega⟩ := rfl
    have hih := ih hmid_lt (Fin.mk_le_mk.mpr (by omega)) (by omega)
    rw [hstep_eq]
    constructor
    · rintro ⟨hprev, hlast⟩ t ht1 ht2
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ht2) with hlt | heq
      · exact hih.mp hprev t ht1 hlt
      · have : t = ⟨a + d, by omega⟩ := Fin.ext heq
        rwa [this]
    · intro hall
      exact ⟨hih.mpr fun t ht1 ht2 ↦ hall t ht1 (by dsimp only at ht2 ⊢; omega),
        hall ⟨a + d, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)⟩

/-- Exact range-minimum formula for `lcpInf (interleavedStr a) (interleavedStr b)` when `a < b`. -/
theorem lcpInf_interleavedStr_eq_inf' {a b : Fin (2 * Fintype.card Q)} (hab : a < b) :
    lcpInf (A.interleavedStr a) (A.interleavedStr b) =
      (Finset.Ico a.val b.val).attach.inf'
        (Finset.attach_nonempty_iff.mpr (Finset.nonempty_Ico.mpr hab))
        (fun x ↦ A.wheelerLCP ⟨x.val, by
          have := (Finset.mem_Ico.mp x.property).2
          have := b.isLt
          omega⟩) := by
  apply le_antisymm
  · rw [Finset.le_inf'_iff]
    rintro ⟨t, ht⟩ _
    obtain ⟨ht1, ht2⟩ := Finset.mem_Ico.mp ht
    exact (A.le_lcpInf_interleavedStr_iff (le_of_lt hab) _).mp le_rfl
      ⟨t, by have := b.isLt; omega⟩ ht1 ht2
  · rw [A.le_lcpInf_interleavedStr_iff (le_of_lt hab)]
    intro t ht1 ht2
    exact Finset.inf'_le (f := fun x : {x // x ∈ Finset.Ico a.val b.val} ↦
        A.wheelerLCP ⟨x.val, by have := (Finset.mem_Ico.mp x.property).2; have := b.isLt; omega⟩)
      (Finset.mem_attach _ ⟨t.val, Finset.mem_Ico.mpr ⟨ht1, ht2⟩⟩)

/-- `wheelerLCP 1 = 0` whenever `n ≥ 2` (since `max_0 = #^ω` and `λ(u₁) ∈ α`). -/
theorem wheelerLCP_one_eq_zero (hn : 2 ≤ Fintype.card Q) :
    A.wheelerLCP ⟨1, by omega⟩ = 0 := by
  have h := A.wheelerLCP_two_mul_add_one 0 (by omega)
  simp only [Nat.mul_zero, zero_add] at h
  rw [h]
  change lcpInf _ _ = ((0 : ℕ) : ENat)
  rw [lcpInf_eq_natCast_iff]
  refine ⟨fun k hk ↦ (Nat.not_lt_zero k hk).elim, ?_⟩
  rw [ofLex_maxStr_zero, ofLex_minStr_zero, A.stateEquiv_zero, A.label_start]
  intro heq
  have h1 : A.stateEquiv ⟨1, by omega⟩ = A.start := A.label_eq_bot_iff.mp heq.symm
  have h0 : A.stateEquiv ⟨0, A.card_pos⟩ = A.start := A.stateEquiv_zero
  have hinj := A.stateEquiv.injective (h1.trans h0.symm)
  have hval := congrArg Fin.val hinj
  dsimp only at hval
  omega

end FiniteWheeler

end WheelerDFA

/-! ### Fine and Wilf's Theorem and Upper Bound on Finite Entries of `wheelerLCP` -/

section FineWilf

/-- Every function `step : Q → Q` on a finite type `Q` yields an eventually periodic orbit with
preperiod `μ` and period `p > 0` satisfying `μ + p ≤ Fintype.card Q`. -/
theorem eventually_periodic_iterate {Q : Type v} [Fintype Q] (step : Q → Q) (u : Q) :
    ∃ μ p : ℕ, 0 < p ∧ μ + p ≤ Fintype.card Q ∧
      ∀ k : ℕ, μ ≤ k → step^[k + p] u = step^[k] u := by
  let f : Fin (Fintype.card Q + 1) → Q := fun i ↦ step^[i.val] u
  have hcard : Fintype.card Q < Fintype.card (Fin (Fintype.card Q + 1)) := by simp
  obtain ⟨i, j, hij, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have hlt_or : i.val < j.val ∨ j.val < i.val := lt_or_gt_of_ne (fun h ↦ hij (Fin.ext h))
  have hpair : ∃ a b : ℕ, a < b ∧ b ≤ Fintype.card Q ∧ step^[a] u = step^[b] u := by
    rcases hlt_or with h | h
    · exact ⟨i.val, j.val, h, Nat.le_of_lt_succ j.isLt, hfeq⟩
    · exact ⟨j.val, i.val, h, Nat.le_of_lt_succ i.isLt, hfeq.symm⟩
  obtain ⟨μ, b, hμb, hb, heq⟩ := hpair
  refine ⟨μ, b - μ, by omega, by omega, ?_⟩
  intro k hk
  obtain ⟨r, rfl⟩ : ∃ r, k = r + μ := ⟨k - μ, by omega⟩
  have hadd : r + μ + (b - μ) = r + b := by omega
  rw [hadd, Function.iterate_add_apply, Function.iterate_add_apply, ← heq]

/-- Auxiliary strong-induction form of Fine and Wilf's theorem for a single sequence with two
periods on an initial segment `[0, N)`. -/
private theorem fine_wilf_finite {β : Type*} :
    ∀ s : ℕ, ∀ (p q N : ℕ) (w : ℕ → β), p + q = s → 0 < p → 0 < q →
      p + q - Nat.gcd p q ≤ N →
      (∀ k, k + p < N → w (k + p) = w k) →
      (∀ k, k + q < N → w (k + q) = w k) →
      ∀ k, k + Nat.gcd p q < N → w (k + Nat.gcd p q) = w k := by
  intro s
  induction s using Nat.strongRecOn with
  | ind s ih =>
    have hlt_case : ∀ (p q N : ℕ) (w : ℕ → β), p + q = s → 0 < p → 0 < q → p < q →
        p + q - Nat.gcd p q ≤ N →
        (∀ k, k + p < N → w (k + p) = w k) →
        (∀ k, k + q < N → w (k + q) = w k) →
        ∀ k, k + Nat.gcd p q < N → w (k + Nat.gcd p q) = w k := by
      intro p q N w hsum hp hq hpq hN hper_p hper_q
      let q' := q - p
      have hq'_pos : 0 < q' := by omega
      have hgcd : Nat.gcd p q = Nat.gcd p q' := by
        have h1 : q = q' + p := by omega
        conv_lhs => rw [h1]
        rw [Nat.gcd_add_self_right]
      rw [hgcd]
      have hd_pos : 0 < Nat.gcd p q' := Nat.gcd_pos_of_pos_left q' hp
      have hd_le_q' : Nat.gcd p q' ≤ q' := Nat.gcd_le_right p hq'_pos
      have hp_le_sub : p ≤ N - p := by omega
      have hper_q'_sub : ∀ k, k + q' < N - p → w (k + q') = w k := by
        intro k hk
        have h1 : k + q < N := by omega
        have h2 : (k + q') + p < N := by omega
        calc
          w (k + q') = w ((k + q') + p) := (hper_p (k + q') h2).symm
          _ = w (k + q) := by congr 1; omega
          _ = w k := hper_q k h1
      have hper_d_sub : ∀ k, k + Nat.gcd p q' < N - p → w (k + Nat.gcd p q') = w k :=
        ih (p + q') (by omega) p q' (N - p) w rfl hp hq'_pos (by omega)
          (fun k hk ↦ hper_p k (by omega)) hper_q'_sub
      have hw_mod_p : ∀ t < N, w t = w (t % p) := by
        intro t
        induction t using Nat.strongRecOn with
        | ind t iht =>
          intro htN
          by_cases hlt : t < p
          · rw [Nat.mod_eq_of_lt hlt]
          · have hsub : t - p + p = t := by omega
            have hstep : w t = w (t - p) := by
              conv_lhs => rw [← hsub]
              exact hper_p (t - p) (by omega)
            rw [hstep, iht (t - p) (by omega) (by omega)]
            congr 1
            conv_rhs => rw [← hsub]
            exact (Nat.add_mod_right _ _).symm
      have hw_mod_d : ∀ r < p, w r = w (r % Nat.gcd p q') := by
        intro r
        induction r using Nat.strongRecOn with
        | ind r ihr =>
          intro hrp
          by_cases hlt : r < Nat.gcd p q'
          · rw [Nat.mod_eq_of_lt hlt]
          · have hsub : r - Nat.gcd p q' + Nat.gcd p q' = r := by omega
            have hstep : w r = w (r - Nat.gcd p q') := by
              conv_lhs => rw [← hsub]
              exact hper_d_sub (r - Nat.gcd p q') (by omega)
            rw [hstep, ihr (r - Nat.gcd p q') (by omega) (by omega)]
            congr 1
            conv_rhs => rw [← hsub]
            exact (Nat.add_mod_right _ _).symm
      have hw_all : ∀ t < N, w t = w (t % Nat.gcd p q') := by
        intro t htN
        rw [hw_mod_p t htN, hw_mod_d (t % p) (Nat.mod_lt t hp)]
        congr 1
        exact Nat.mod_mod_of_dvd t (Nat.gcd_dvd_left p q')
      intro k hk
      rw [hw_all (k + Nat.gcd p q') hk, hw_all k (by omega), Nat.add_mod_right]
    intro p q N w hsum hp hq hN hper_p hper_q
    rcases lt_trichotomy p q with hpq | rfl | hqp
    · exact hlt_case p q N w hsum hp hq hpq hN hper_p hper_q
    · simp only [Nat.gcd_self]
      exact hper_p
    · have hN' : q + p - Nat.gcd q p ≤ N := by
        rw [Nat.gcd_comm, Nat.add_comm]
        exact hN
      rw [Nat.gcd_comm]
      exact hlt_case q p N w (by omega) hq hp hqp hN' hper_q hper_p

/-- Fine and Wilf's theorem (`main.tex:305`, citing Fine & Wilf 1965): two purely periodic sequences
with periods `p > 0` and `q > 0` that agree on the first `p + q - gcd(p, q)` positions are equal
everywhere. -/
theorem fine_wilf_periodic {β : Type*} {f g : ℕ → β} {p q : ℕ}
    (hp : 0 < p) (hq : 0 < q)
    (hf : ∀ k, f (k + p) = f k) (hg : ∀ k, g (k + q) = g k)
    (hagree : ∀ k < p + q - Nat.gcd p q, f k = g k) : f = g := by
  let N := p + q - Nat.gcd p q
  have hd_pos : 0 < Nat.gcd p q := Nat.gcd_pos_of_pos_left q hp
  have hd_le_p : Nat.gcd p q ≤ p := Nat.gcd_le_left q hp
  have hd_le_q : Nat.gcd p q ≤ q := Nat.gcd_le_right p hq
  have hp_le_N : p ≤ N := by omega
  have hq_le_N : q ≤ N := by omega
  have hper_f : ∀ k, k + Nat.gcd p q < N → f (k + Nat.gcd p q) = f k :=
    fine_wilf_finite (p + q) p q N f rfl hp hq le_rfl (fun k _ ↦ hf k)
      (fun k hk ↦ by
        have hq' : k < N := by omega
        rw [hagree (k + q) hk, hg k, ← hagree k hq'])
  have hf_mod_d : ∀ k < p, f k = f (k % Nat.gcd p q) := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hkp
      by_cases hlt : k < Nat.gcd p q
      · rw [Nat.mod_eq_of_lt hlt]
      · have hsub : k - Nat.gcd p q + Nat.gcd p q = k := by omega
        have hstep : f k = f (k - Nat.gcd p q) := by
          conv_lhs => rw [← hsub]
          exact hper_f (k - Nat.gcd p q) (by omega)
        rw [hstep, ih (k - Nat.gcd p q) (by omega) (by omega)]
        congr 1
        conv_rhs => rw [← hsub]
        exact (Nat.add_mod_right _ _).symm
  have hg_mod_d : ∀ k < q, g k = g (k % Nat.gcd p q) := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hkq
      by_cases hlt : k < Nat.gcd p q
      · rw [Nat.mod_eq_of_lt hlt]
      · have hsub : k - Nat.gcd p q + Nat.gcd p q = k := by omega
        have hstep : g k = g (k - Nat.gcd p q) := by
          rw [← hagree k (by omega), ← hagree (k - Nat.gcd p q) (by omega)]
          conv_lhs => rw [← hsub]
          exact hper_f (k - Nat.gcd p q) (by omega)
        rw [hstep, ih (k - Nat.gcd p q) (by omega) (by omega)]
        congr 1
        conv_rhs => rw [← hsub]
        exact (Nat.add_mod_right _ _).symm
  have hf_all : ∀ k, f k = f (k % p) := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      by_cases hlt : k < p
      · rw [Nat.mod_eq_of_lt hlt]
      · have hsub : k - p + p = k := by omega
        have hstep : f k = f (k - p) := by
          conv_lhs => rw [← hsub]; exact hf (k - p)
        rw [hstep, ih (k - p) (by omega)]
        congr 1
        conv_rhs => rw [← hsub]
        exact (Nat.add_mod_right _ _).symm
  have hg_all : ∀ k, g k = g (k % q) := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      by_cases hlt : k < q
      · rw [Nat.mod_eq_of_lt hlt]
      · have hsub : k - q + q = k := by omega
        have hstep : g k = g (k - q) := by
          conv_lhs => rw [← hsub]; exact hg (k - q)
        rw [hstep, ih (k - q) (by omega)]
        congr 1
        conv_rhs => rw [← hsub]
        exact (Nat.add_mod_right _ _).symm
  funext k
  have h1 : f k = f (k % Nat.gcd p q) := by
    rw [hf_all k, hf_mod_d (k % p) (Nat.mod_lt k hp)]
    congr 1
    exact Nat.mod_mod_of_dvd k (Nat.gcd_dvd_left p q)
  have h2 : g k = g (k % Nat.gcd p q) := by
    rw [hg_all k, hg_mod_d (k % q) (Nat.mod_lt k hq)]
    congr 1
    exact Nat.mod_mod_of_dvd k (Nat.gcd_dvd_right p q)
  rw [h1, h2]
  exact hagree (k % Nat.gcd p q) (lt_of_lt_of_le (Nat.mod_lt k hd_pos) (by omega))

/-- Every entry of `wheelerLCP` is either `∞` (`⊤`) or strictly less than `2n` (`main.tex:305`). -/
theorem wheelerLCP_eq_top_or_lt_two_mul {α : Type u} {Q : Type v}
    [LinearOrder α] [LinearOrder Q] [Fintype Q] (A : WheelerDFA α Q)
    (t : Fin (2 * Fintype.card Q - 1)) :
    A.wheelerLCP t = ⊤ ∨ A.wheelerLCP t < ((2 * Fintype.card Q : ℕ) : ENat) := by
  by_cases hle : ((2 * Fintype.card Q : ℕ) : ENat) ≤ A.wheelerLCP t
  · left
    rw [WheelerDFA.wheelerLCP, lcpInf_eq_top_iff]
    have hiter : ∀ i : Fin (2 * Fintype.card Q),
        ∃ (step : Q → Q) (u : Q), A.interleavedStr i = toLex (fun k ↦ A.label (step^[k] u)) := by
      intro i
      unfold WheelerDFA.interleavedStr
      split_ifs
      · exact ⟨A.minPred, A.stateEquiv ⟨i.val / 2, by omega⟩, rfl⟩
      · exact ⟨A.maxPred, A.stateEquiv ⟨i.val / 2, by omega⟩, rfl⟩
    obtain ⟨s₁, u₁, h₁⟩ := hiter ⟨t.val, by have := A.card_pos; omega⟩
    obtain ⟨s₂, u₂, h₂⟩ := hiter ⟨t.val + 1, by have := A.card_pos; omega⟩
    obtain ⟨μ₁, p₁, hp₁, hμp₁, hper₁⟩ := eventually_periodic_iterate s₁ u₁
    obtain ⟨μ₂, p₂, hp₂, hμp₂, hper₂⟩ := eventually_periodic_iterate s₂ u₂
    let μ := max μ₁ μ₂
    have hagree2n : ∀ k < 2 * Fintype.card Q,
        A.label (s₁^[k] u₁) = A.label (s₂^[k] u₂) := by
      intro k hk
      have h := (natCast_le_lcpInf_iff.mp hle) k hk
      rwa [h₁, h₂] at h
    have hbound : μ + (p₁ + p₂ - Nat.gcd p₁ p₂) ≤ 2 * Fintype.card Q := by
      have hd : 1 ≤ Nat.gcd p₁ p₂ := Nat.gcd_pos_of_pos_left p₂ hp₁
      rcases max_cases μ₁ μ₂ with ⟨hμ, _⟩ | ⟨hμ, _⟩ <;> omega
    have hshift : (fun k ↦ A.label (s₁^[μ + k] u₁)) = (fun k ↦ A.label (s₂^[μ + k] u₂)) := by
      apply fine_wilf_periodic hp₁ hp₂
      · intro k
        have : μ + (k + p₁) = (μ + k) + p₁ := by omega
        rw [this, hper₁ (μ + k) (le_trans (le_max_left _ _) (Nat.le_add_right _ _))]
      · intro k
        have : μ + (k + p₂) = (μ + k) + p₂ := by omega
        rw [this, hper₂ (μ + k) (le_trans (le_max_right _ _) (Nat.le_add_right _ _))]
      · intro k hk
        exact hagree2n (μ + k) (by omega)
    rw [h₁, h₂]
    apply ofLex.injective
    funext k
    by_cases hk : k < μ
    · exact hagree2n k (by omega)
    · have hk' : k = μ + (k - μ) := by omega
      rw [hk']
      exact congrFun hshift (k - μ)
  · right
    exact lt_of_not_ge hle

/-- Verbatim Fine–Wilf bound stated at `main.tex:305`: every entry of `LCP_𝒜` is either `∞` or
strictly less than `3n`. -/
theorem wheelerLCP_eq_top_or_lt_three_mul {α : Type u} {Q : Type v}
    [LinearOrder α] [LinearOrder Q] [Fintype Q] (A : WheelerDFA α Q)
    (t : Fin (2 * Fintype.card Q - 1)) :
    A.wheelerLCP t = ⊤ ∨ A.wheelerLCP t < ((3 * Fintype.card Q : ℕ) : ENat) := by
  rcases wheelerLCP_eq_top_or_lt_two_mul A t with htop | hlt
  · exact Or.inl htop
  · right
    have h23 : ((2 * Fintype.card Q : ℕ) : ENat) ≤ ((3 * Fintype.card Q : ℕ) : ENat) := by
      exact_mod_cast (show 2 * Fintype.card Q ≤ 3 * Fintype.card Q by omega)
    exact lt_of_lt_of_le hlt h23

end FineWilf

end Papers.arxiv_2301_05338
