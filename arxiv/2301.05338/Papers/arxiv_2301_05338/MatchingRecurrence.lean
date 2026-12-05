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

public import Papers.arxiv_2301_05338.LCPArray
import Mathlib.Data.ENat.Lattice
import Mathlib.Tactic.Linarith

/-!
# Matching-Statistics Recurrences on Wheeler DFAs (Equation 1 and Cases 1–2)

Formalizes the mathematical core of Section 4 (`main.tex:309-369`) of *Computing matching
statistics on Wheeler DFAs* (`arXiv:2301.05338`):

- `IsReachInterval A π r s`: exact representation of `T(π)` as a nonempty Wheeler-order interval
  `[r, s]` in `Fin (Fintype.card Q)`.
- Equation (1) (`\label{eq:pi'}`, `main.tex:312-316`): `nextSuffixLen`, `nextSuffixLen_lt`,
  `reachSet_ssubset_nextSuffix`, and `reachSet_suffixOf_eq_of_gt`, proving that `|π'|` is the
  exact maximum length of a suffix of `π` strictly enlarging `T(π)`.
- Case 1 (`main.tex:343-351`): exact updates for `lcp(min_{r'}, c π^R)` and `lcp(c π^R, max_{s'})`
  in Subcases 1(a) and 1(b) via `minPred`/`maxPred` and range minima on `wheelerLCP`.
- Case 2 (`main.tex:356-368`): exact characterization of the enlarged endpoints `r''` and `s''` via
  PSV/NSV queries on `wheelerLCP` (`r'' = (k* + 1) / 2`, `s'' = k** / 2`), and exact updates for
  `lcp(min_{r''}, (π')^R)` and `lcp((π')^R, max_{s''})` in Subcases 2(a) and 2(b).
-/

public section

namespace Papers.arxiv_2301_05338

universe u v

namespace WheelerDFA

section Suffix

variable {α : Type u}

/-- The suffix of `π` of length `L` (for `L ≤ π.length`). -/
def suffixOf (π : List α) (L : ℕ) : List α :=
  π.drop (π.length - L)

/-- Length of `suffixOf π L` when `L ≤ π.length`. -/
theorem length_suffixOf {π : List α} {L : ℕ} (hL : L ≤ π.length) :
    (suffixOf π L).length = L := by
  simp only [suffixOf, List.length_drop]
  omega

/-- Reversing `suffixOf π L` gives the `L`-prefix of `π.reverse`. -/
theorem reverse_suffixOf {π : List α} {L : ℕ} (hL : L ≤ π.length) :
    (suffixOf π L).reverse = π.reverse.take L := by
  apply List.ext_getElem
  · simp only [List.length_reverse, length_suffixOf hL, List.length_take]
    omega
  · intro k hk1 hk2
    have hkL : k < L := by
      simp only [List.length_reverse, length_suffixOf hL] at hk1
      exact hk1
    simp only [suffixOf, List.getElem_reverse, List.getElem_drop, List.getElem_take]
    congr 1
    simp only [List.length_drop]
    omega

/-- `suffixOf π L` is a suffix of `π`. -/
theorem suffixOf_isSuffix (π : List α) (L : ℕ) : suffixOf π L <:+ π :=
  List.drop_suffix (π.length - L) π

/-- `suffixOf π 0 = []`. -/
@[simp]
theorem suffixOf_zero (π : List α) : suffixOf π 0 = [] := by
  simp [suffixOf]

/-- `suffixOf π π.length = π`. -/
@[simp]
theorem suffixOf_length (π : List α) : suffixOf π π.length = π := by
  simp [suffixOf]

end Suffix

section GeneralReach

variable {α : Type u} {Q : Type v} [LinearOrder α] [LinearOrder Q] (A : WheelerDFA α Q)

/-- Membership in `T(suffixOf π L)` is equivalent to `L ≤ lcpPrefix γ π.reverse` for some
`γ ∈ I_u`. -/
theorem mem_reachSet_suffixOf_iff {π : List α} {L : ℕ} (hL : L ≤ π.length) (u : Q) :
    u ∈ A.reachSet (suffixOf π L) ↔ ∃ γ ∈ A.incomingStrings u, L ≤ lcpPrefix γ π.reverse := by
  rw [A.mem_reachSet_iff_incoming, reverse_suffixOf hL]
  constructor
  · rintro ⟨γ, hγ, hpref⟩
    refine ⟨γ, hγ, ?_⟩
    have h1 := lcpPrefix_eq_length_iff.mpr hpref
    rw [lcpPrefix_take, List.length_take, List.length_reverse, min_eq_left hL] at h1
    exact le_trans (le_of_eq h1.symm) (min_le_left _ _)
  · rintro ⟨γ, hγ, hle⟩
    refine ⟨γ, hγ, ?_⟩
    rw [← lcpPrefix_eq_length_iff, lcpPrefix_take, List.length_take, List.length_reverse,
      min_eq_left hL, min_eq_right hle]

end GeneralReach

section FiniteRecurrence

variable {α : Type u} {Q : Type v} [LinearOrder α] [LinearOrder Q] [Fintype Q]
variable (A : WheelerDFA α Q)

/-- Exact representation of `T(π)` as a nonempty closed interval `[r, s]` in the Wheeler order. -/
structure IsReachInterval (π : List α) (r s : Fin (Fintype.card Q)) : Prop where
  /-- Left endpoint is at most right endpoint. -/
  r_le_s : r ≤ s
  /-- Membership characterization of `T(π)` by `[r, s]`. -/
  mem_iff : ∀ k : Fin (Fintype.card Q), A.stateEquiv k ∈ A.reachSet π ↔ r ≤ k ∧ k ≤ s

/-- `T(ε)` is the full interval `[0, n - 1]`. -/
theorem isReachInterval_nil :
    A.IsReachInterval [] ⟨0, A.card_pos⟩ ⟨Fintype.card Q - 1, by have := A.card_pos; omega⟩ := by
  refine ⟨Fin.mk_le_mk.mpr (Nat.zero_le _), fun k ↦ ?_⟩
  simp only [reachSet_nil, Set.mem_univ, true_iff]
  exact ⟨Fin.mk_le_mk.mpr (Nat.zero_le _), Fin.mk_le_mk.mpr (by omega)⟩

/-- Every nonempty `T(π)` is represented by unique endpoints `r ≤ s`. -/
theorem exists_isReachInterval_of_nonempty {π : List α} (hne : (A.reachSet π).Nonempty) :
    ∃ r s : Fin (Fintype.card Q), A.IsReachInterval π r s := by
  classical
  let S : Finset (Fin (Fintype.card Q)) :=
    Finset.univ.filter fun k ↦ A.stateEquiv k ∈ A.reachSet π
  have hSne : S.Nonempty := by
    obtain ⟨u, hu⟩ := hne
    exact ⟨A.stateEquiv.symm u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hu⟩⟩
  refine ⟨S.min' hSne, S.max' hSne, Finset.min'_le_max' S hSne, fun k ↦ ?_⟩
  constructor
  · intro hk
    have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩
    exact ⟨Finset.min'_le S k hkS, Finset.le_max' S k hkS⟩
  · rintro ⟨h1, h2⟩
    have hmin : A.stateEquiv (S.min' hSne) ∈ A.reachSet π :=
      (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2
    have hmax : A.stateEquiv (S.max' hSne) ∈ A.reachSet π :=
      (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
    exact (A.reachSet_isOrdConnected π).out hmin hmax
      ⟨A.stateEquiv.monotone h1, A.stateEquiv.monotone h2⟩

/-- If `T(π) = [r, s]` and `π ≠ []`, then `0 < r` (since `s₀ ∉ T(π)`). -/
theorem pos_r_of_isReachInterval_ne_nil {π : List α} {r s : Fin (Fintype.card Q)}
    (h : A.IsReachInterval π r s) (hπ : π ≠ []) : 0 < r.val := by
  by_contra h0
  have hr0 : r = ⟨0, A.card_pos⟩ := Fin.ext (by dsimp only; omega)
  have hmem : A.stateEquiv ⟨0, A.card_pos⟩ ∈ A.reachSet π :=
    (h.mem_iff ⟨0, A.card_pos⟩).mpr ⟨le_of_eq hr0, hr0 ▸ h.r_le_s⟩
  rw [A.stateEquiv_zero, A.start_mem_reachSet_iff] at hmem
  exact hπ hmem

/-- If `T(π) = [r, s]` is a proper subset of `Q`, then `π ≠ []` and `0 < r`. -/
theorem ne_nil_of_isReachInterval_proper {π : List α} {r s : Fin (Fintype.card Q)}
    (h : A.IsReachInterval π r s) (hprop : 0 < r.val ∨ s.val + 1 < Fintype.card Q) :
    π ≠ [] ∧ 0 < r.val := by
  have hπ : π ≠ [] := by
    rintro rfl
    rcases hprop with hr | hs
    · have h0 : A.stateEquiv ⟨0, A.card_pos⟩ ∈ A.reachSet [] := by simp
      have := ((h.mem_iff ⟨0, A.card_pos⟩).mp h0).1
      have : r.val ≤ 0 := this
      omega
    · have hn : A.stateEquiv ⟨Fintype.card Q - 1, by have := A.card_pos; omega⟩ ∈
          A.reachSet [] := by simp
      have := ((h.mem_iff ⟨Fintype.card Q - 1, by have := A.card_pos; omega⟩).mp hn).2
      have : Fintype.card Q - 1 ≤ s.val := this
      omega
  exact ⟨hπ, A.pos_r_of_isReachInterval_ne_nil h hπ⟩

/-- For a state `q < r` strictly left of `T(π) = [r, s]`, membership in `T(suffixOf π L)` is
determined by `maxStr (stateEquiv q)`. -/
theorem mem_reachSet_suffixOf_of_lt {π : List α} {r s q : Fin (Fintype.card Q)}
    (h : A.IsReachInterval π r s) (hqr : q < r) {L : ℕ} (hL : L ≤ π.length) :
    A.stateEquiv q ∈ A.reachSet (suffixOf π L) ↔
      L ≤ lcpPrefix (A.maxStr (A.stateEquiv q)) π.reverse := by
  have hr_mem : A.stateEquiv r ∈ A.reachSet π := (h.mem_iff r).mpr ⟨le_rfl, h.r_le_s⟩
  obtain ⟨γ_r, hγ_r_in, hγ_r_pref⟩ := (A.mem_reachSet_iff_incoming π (A.stateEquiv r)).mp hr_mem
  rw [A.mem_reachSet_suffixOf_iff hL]
  constructor
  · rintro ⟨γ, hγ, hle⟩
    have h1 : γ ≤ A.maxStr (A.stateEquiv q) := (A.isGreatest_incomingStrings _).2 hγ
    have h2 : A.maxStr (A.stateEquiv q) ≤ γ_r :=
      A.lemma_suffixInterval (A.stateEquiv.strictMono hqr) (A.maxStr_mem_incomingStrings _) hγ_r_in
    have h3 := lcpPrefix_eq_min_lcpInf_left h1 h2 hγ_r_pref
    have hle_e : (L : ENat) ≤ (lcpPrefix γ π.reverse : ENat) := Nat.cast_le.mpr hle
    rw [h3, le_min_iff] at hle_e
    exact Nat.cast_le.mp hle_e.2
  · intro hle
    exact ⟨A.maxStr (A.stateEquiv q), A.maxStr_mem_incomingStrings _, hle⟩

/-- For a state `q > s` strictly right of `T(π) = [r, s]`, membership in `T(suffixOf π L)` is
determined by `minStr (stateEquiv q)`. -/
theorem mem_reachSet_suffixOf_of_gt {π : List α} {r s q : Fin (Fintype.card Q)}
    (h : A.IsReachInterval π r s) (hsq : s < q) {L : ℕ} (hL : L ≤ π.length) :
    A.stateEquiv q ∈ A.reachSet (suffixOf π L) ↔
      L ≤ lcpPrefix (A.minStr (A.stateEquiv q)) π.reverse := by
  have hs_mem : A.stateEquiv s ∈ A.reachSet π := (h.mem_iff s).mpr ⟨h.r_le_s, le_rfl⟩
  obtain ⟨γ_s, hγ_s_in, hγ_s_pref⟩ := (A.mem_reachSet_iff_incoming π (A.stateEquiv s)).mp hs_mem
  rw [A.mem_reachSet_suffixOf_iff hL]
  constructor
  · rintro ⟨γ, hγ, hle⟩
    have h1 : γ_s ≤ A.minStr (A.stateEquiv q) :=
      A.lemma_suffixInterval (A.stateEquiv.strictMono hsq) hγ_s_in (A.minStr_mem_incomingStrings _)
    have h2 : A.minStr (A.stateEquiv q) ≤ γ := (A.isLeast_incomingStrings _).2 hγ
    have h3 := lcpPrefix_eq_min_lcpInf_right h1 h2 hγ_s_pref
    have hle_e : (L : ENat) ≤ (lcpPrefix γ π.reverse : ENat) := Nat.cast_le.mpr hle
    rw [h3, le_min_iff] at hle_e
    exact Nat.cast_le.mp hle_e.1
  · intro hle
    exact ⟨A.minStr (A.stateEquiv q), A.minStr_mem_incomingStrings _, hle⟩

/-- Left LCP identity for `q < r`:
`lcp(max_q, π^R) = min(lcp(max_q, min_r), lcp(min_r, π^R))`. -/
theorem lcpPrefix_maxStr_eq_min_of_lt {π : List α} {r s q : Fin (Fintype.card Q)}
    (h : A.IsReachInterval π r s) (hqr : q < r) :
    (lcpPrefix (A.maxStr (A.stateEquiv q)) π.reverse : ENat) =
      min (lcpInf (A.interleavedStr ⟨2 * q.val + 1, by omega⟩)
            (A.interleavedStr ⟨2 * r.val, by omega⟩))
          (lcpPrefix (A.minStr (A.stateEquiv r)) π.reverse : ENat) := by
  have hr_mem : A.stateEquiv r ∈ A.reachSet π := (h.mem_iff r).mpr ⟨le_rfl, h.r_le_s⟩
  obtain ⟨γ_r, hγ_r_in, hγ_r_pref⟩ := (A.mem_reachSet_iff_incoming π (A.stateEquiv r)).mp hr_mem
  rw [A.interleavedStr_two_mul_add_one q, A.interleavedStr_two_mul r]
  exact lcpPrefix_eq_min_lcpInf_left
    (A.maxStr_le_minStr (A.stateEquiv.strictMono hqr))
    ((A.isLeast_incomingStrings _).2 hγ_r_in) hγ_r_pref

/-- Right LCP identity for `s < q`:
`lcp(min_q, π^R) = min(lcp(max_s, π^R), lcp(max_s, min_q))`. -/
theorem lcpPrefix_minStr_eq_min_of_gt {π : List α} {r s q : Fin (Fintype.card Q)}
    (h : A.IsReachInterval π r s) (hsq : s < q) :
    (lcpPrefix (A.minStr (A.stateEquiv q)) π.reverse : ENat) =
      min (lcpPrefix (A.maxStr (A.stateEquiv s)) π.reverse : ENat)
          (lcpInf (A.interleavedStr ⟨2 * s.val + 1, by omega⟩)
            (A.interleavedStr ⟨2 * q.val, by omega⟩)) := by
  have hs_mem : A.stateEquiv s ∈ A.reachSet π := (h.mem_iff s).mpr ⟨h.r_le_s, le_rfl⟩
  obtain ⟨γ_s, hγ_s_in, hγ_s_pref⟩ := (A.mem_reachSet_iff_incoming π (A.stateEquiv s)).mp hs_mem
  rw [A.interleavedStr_two_mul_add_one s, A.interleavedStr_two_mul q]
  exact lcpPrefix_eq_min_lcpInf_right
    ((A.isGreatest_incomingStrings _).2 hγ_s_in)
    (A.maxStr_le_minStr (A.stateEquiv.strictMono hsq)) hγ_s_pref

/-! ### Equation (1): Maximum Suffix Strictly Enlarging `T(π)` -/

/-- Left branch of Equation (1) (`main.tex:314`):
`min { lcp(max_{r-1}, min_r), lcp(min_r, π^R) }`. -/
noncomputable def leftExpandLen (π : List α) (r : Fin (Fintype.card Q)) (hr : 0 < r.val) : ℕ :=
  (min (A.wheelerLCP ⟨2 * r.val - 1, by omega⟩)
    (lcpPrefix (A.minStr (A.stateEquiv r)) π.reverse : ENat)).toNat

/-- Cast identity for `leftExpandLen`. -/
theorem coe_leftExpandLen (π : List α) (r : Fin (Fintype.card Q)) (hr : 0 < r.val) :
    (A.leftExpandLen π r hr : ENat) =
      min (A.wheelerLCP ⟨2 * r.val - 1, by omega⟩)
        (lcpPrefix (A.minStr (A.stateEquiv r)) π.reverse : ENat) := by
  unfold leftExpandLen
  exact ENat.natCast_toNat (ne_top_of_le_ne_top (WithTop.coe_ne_top) (min_le_right _ _))

/-- `leftExpandLen` equals `lcp(max_{r-1}, π^R)`. -/
theorem leftExpandLen_eq_lcpPrefix {π : List α} {r s : Fin (Fintype.card Q)}
    (h : A.IsReachInterval π r s) (hr : 0 < r.val) :
    A.leftExpandLen π r hr =
      lcpPrefix (A.maxStr (A.stateEquiv ⟨r.val - 1, by omega⟩)) π.reverse := by
  apply Nat.cast_injective (R := ENat)
  rw [A.coe_leftExpandLen π r hr,
    A.lcpPrefix_maxStr_eq_min_of_lt h (Fin.mk_lt_mk.mpr (by omega))]
  congr 1
  have h1 : A.wheelerLCP ⟨2 * r.val - 1, by omega⟩ =
      lcpInf (A.maxStr (A.stateEquiv ⟨r.val - 1, by omega⟩)) (A.minStr (A.stateEquiv r)) := by
    have := A.wheelerLCP_two_mul_add_one (r.val - 1) (by omega)
    have hidx : (⟨2 * (r.val - 1) + 1, by omega⟩ : Fin (2 * Fintype.card Q - 1)) =
        ⟨2 * r.val - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
    have hr' : (⟨r.val - 1 + 1, by omega⟩ : Fin (Fintype.card Q)) = r :=
      Fin.ext (by dsimp only; omega)
    rw [hidx, hr'] at this
    exact this
  rw [h1, A.interleavedStr_two_mul_add_one ⟨r.val - 1, by omega⟩, A.interleavedStr_two_mul r]

/-- Right branch of Equation (1) (`main.tex:315`):
`min { lcp(π^R, max_s), lcp(max_s, min_{s+1}) }` when `s + 1 < n`, and `0` when `s + 1 = n`. -/
noncomputable def rightExpandLen (π : List α) (s : Fin (Fintype.card Q)) : ℕ :=
  if hs : s.val + 1 < Fintype.card Q then
    (min (lcpPrefix (A.maxStr (A.stateEquiv s)) π.reverse : ENat)
      (A.wheelerLCP ⟨2 * s.val + 1, by omega⟩)).toNat
  else
    0

/-- Cast identity for `rightExpandLen` when `s + 1 < n`. -/
theorem coe_rightExpandLen (π : List α) {s : Fin (Fintype.card Q)}
    (hs : s.val + 1 < Fintype.card Q) :
    (A.rightExpandLen π s : ENat) =
      min (lcpPrefix (A.maxStr (A.stateEquiv s)) π.reverse : ENat)
        (A.wheelerLCP ⟨2 * s.val + 1, by omega⟩) := by
  simp only [rightExpandLen, hs, ↓reduceDIte]
  exact ENat.natCast_toNat (ne_top_of_le_ne_top (WithTop.coe_ne_top) (min_le_left _ _))

/-- `rightExpandLen` equals `lcp(min_{s+1}, π^R)` when `s + 1 < n`. -/
theorem rightExpandLen_eq_lcpPrefix {π : List α} {r s : Fin (Fintype.card Q)}
    (h : A.IsReachInterval π r s) (hs : s.val + 1 < Fintype.card Q) :
    A.rightExpandLen π s =
      lcpPrefix (A.minStr (A.stateEquiv ⟨s.val + 1, hs⟩)) π.reverse := by
  apply Nat.cast_injective (R := ENat)
  rw [A.coe_rightExpandLen π hs,
    A.lcpPrefix_minStr_eq_min_of_gt h (Fin.mk_lt_mk.mpr (by omega))]
  congr 1
  rw [A.wheelerLCP_two_mul_add_one s.val hs, A.interleavedStr_two_mul_add_one s,
    A.interleavedStr_two_mul ⟨s.val + 1, hs⟩]

/-- `rightExpandLen` is `0` at the maximum state `s = n - 1`. -/
theorem rightExpandLen_of_not_lt (π : List α) {s : Fin (Fintype.card Q)}
    (hs : ¬ s.val + 1 < Fintype.card Q) : A.rightExpandLen π s = 0 := by
  simp [rightExpandLen, hs]

/-- Equation (1) (`\label{eq:pi'}`, `main.tex:312-316`):
`|π'| = max { min(lcp(max_{r-1}, min_r), lcp(min_r, π^R)),
              min(lcp(π^R, max_s), lcp(max_s, min_{s+1})) }`. -/
noncomputable def nextSuffixLen (π : List α) (r s : Fin (Fintype.card Q)) (hr : 0 < r.val) : ℕ :=
  max (A.leftExpandLen π r hr) (A.rightExpandLen π s)

/-- Expansion of `nextSuffixLen` as `max (leftExpandLen ...) (rightExpandLen ...)`. -/
theorem nextSuffixLen_eq (π : List α) (r s : Fin (Fintype.card Q)) (hr : 0 < r.val) :
    A.nextSuffixLen π r s hr = max (A.leftExpandLen π r hr) (A.rightExpandLen π s) := by
  simp [nextSuffixLen]

/-- `nextSuffixLen < π.length`: the strictly enlarging suffix is strictly shorter than `π`. -/
theorem nextSuffixLen_lt {π : List α} {r s : Fin (Fintype.card Q)}
    (h : A.IsReachInterval π r s) (hr : 0 < r.val) :
    A.nextSuffixLen π r s hr < π.length := by
  unfold nextSuffixLen
  rw [max_lt_iff]
  constructor
  · rw [A.leftExpandLen_eq_lcpPrefix h hr]
    have hle : lcpPrefix (A.maxStr (A.stateEquiv ⟨r.val - 1, by omega⟩)) π.reverse ≤ π.length := by
      simpa only [List.length_reverse] using lcpPrefix_le_length _ π.reverse
    refine lt_of_le_of_ne hle ?_
    intro heq
    have hmem : A.stateEquiv ⟨r.val - 1, by omega⟩ ∈ A.reachSet π := by
      rw [← suffixOf_length π]
      exact (A.mem_reachSet_suffixOf_of_lt h (Fin.mk_lt_mk.mpr (by omega)) le_rfl).mpr
        (le_of_eq heq.symm)
    have hge := ((h.mem_iff ⟨r.val - 1, by omega⟩).mp hmem).1
    have : r.val ≤ r.val - 1 := hge
    omega
  · by_cases hs : s.val + 1 < Fintype.card Q
    · rw [A.rightExpandLen_eq_lcpPrefix h hs]
      have hle : lcpPrefix (A.minStr (A.stateEquiv ⟨s.val + 1, hs⟩)) π.reverse ≤ π.length := by
        simpa only [List.length_reverse] using lcpPrefix_le_length _ π.reverse
      refine lt_of_le_of_ne hle ?_
      intro heq
      have hmem : A.stateEquiv ⟨s.val + 1, hs⟩ ∈ A.reachSet π := by
        rw [← suffixOf_length π]
        exact (A.mem_reachSet_suffixOf_of_gt h (Fin.mk_lt_mk.mpr (by omega)) le_rfl).mpr
          (le_of_eq heq.symm)
      have hle' := ((h.mem_iff ⟨s.val + 1, hs⟩).mp hmem).2
      have : s.val + 1 ≤ s.val := hle'
      omega
    · simp only [rightExpandLen, hs, ↓reduceDIte]
      have hne := (A.ne_nil_of_isReachInterval_proper h (Or.inl hr)).1
      exact List.length_pos_iff.mpr hne

/-- Equation (1) (`main.tex:312-316`), part 1: the suffix `π'` of length `nextSuffixLen` strictly
enlarges `T(π)`. -/
theorem reachSet_ssubset_nextSuffix {π : List α} {r s : Fin (Fintype.card Q)}
    (h : A.IsReachInterval π r s) (hr : 0 < r.val) :
    A.reachSet π ⊂ A.reachSet (suffixOf π (A.nextSuffixLen π r s hr)) := by
  have hlt := A.nextSuffixLen_lt h hr
  have hsub : A.reachSet π ⊆ A.reachSet (suffixOf π (A.nextSuffixLen π r s hr)) :=
    A.reachSet_subset_of_suffix (suffixOf_isSuffix π _)
  rw [Set.ssubset_iff_subset_ne]
  refine ⟨hsub, ?_⟩
  intro heq
  unfold nextSuffixLen at heq hlt
  rcases max_cases (A.leftExpandLen π r hr) (A.rightExpandLen π s) with ⟨hmax, hge⟩ | ⟨hmax, hgt⟩
  · have hmem : A.stateEquiv ⟨r.val - 1, by omega⟩ ∈
        A.reachSet (suffixOf π (max (A.leftExpandLen π r hr) (A.rightExpandLen π s))) := by
      rw [A.mem_reachSet_suffixOf_of_lt h (Fin.mk_lt_mk.mpr (by omega)) (le_of_lt hlt),
        hmax, ← A.leftExpandLen_eq_lcpPrefix h hr]
    rw [← heq] at hmem
    have := ((h.mem_iff ⟨r.val - 1, by omega⟩).mp hmem).1
    have : r.val ≤ r.val - 1 := this
    omega
  · by_cases hs : s.val + 1 < Fintype.card Q
    · have hmem : A.stateEquiv ⟨s.val + 1, hs⟩ ∈
          A.reachSet (suffixOf π (max (A.leftExpandLen π r hr) (A.rightExpandLen π s))) := by
        rw [A.mem_reachSet_suffixOf_of_gt h (Fin.mk_lt_mk.mpr (by omega)) (le_of_lt hlt),
          hmax, ← A.rightExpandLen_eq_lcpPrefix h hs]
      rw [← heq] at hmem
      have := ((h.mem_iff ⟨s.val + 1, hs⟩).mp hmem).2
      have : s.val + 1 ≤ s.val := this
      omega
    · simp only [rightExpandLen, hs, ↓reduceDIte] at hgt
      omega

/-- Equation (1) (`main.tex:312-316`), part 2: every suffix of `π` strictly longer than
`nextSuffixLen` has the exact same reachable state interval `T(π)`. -/
theorem reachSet_suffixOf_eq_of_gt {π : List α} {r s : Fin (Fintype.card Q)}
    (h : A.IsReachInterval π r s) (hr : 0 < r.val) {L : ℕ}
    (hgt : A.nextSuffixLen π r s hr < L) (hL : L ≤ π.length) :
    A.reachSet (suffixOf π L) = A.reachSet π := by
  apply Set.Subset.antisymm
  · intro u hu
    obtain ⟨k, rfl⟩ : ∃ k, A.stateEquiv k = u :=
      ⟨A.stateEquiv.symm u, A.stateEquiv.apply_symm_apply u⟩
    rw [h.mem_iff]
    constructor
    · by_contra hlt_k
      have hkr : k < r := lt_of_not_ge hlt_k
      have hkr_val : k.val < r.val := hkr
      have hrm1 : k ≤ ⟨r.val - 1, by omega⟩ := Fin.mk_le_mk.mpr (by omega)
      have hmem_rm1 : A.stateEquiv ⟨r.val - 1, by omega⟩ ∈ A.reachSet (suffixOf π L) := by
        have hr_mem : A.stateEquiv r ∈ A.reachSet (suffixOf π L) :=
          A.reachSet_subset_of_suffix (suffixOf_isSuffix π L) ((h.mem_iff r).mpr ⟨le_rfl, h.r_le_s⟩)
        exact (A.reachSet_isOrdConnected (suffixOf π L)).out hu hr_mem
          ⟨A.stateEquiv.monotone hrm1, A.stateEquiv.monotone (Fin.mk_le_mk.mpr (by omega))⟩
      rw [A.mem_reachSet_suffixOf_of_lt h (Fin.mk_lt_mk.mpr (by omega)) hL,
        ← A.leftExpandLen_eq_lcpPrefix h hr] at hmem_rm1
      have : A.leftExpandLen π r hr ≤ A.nextSuffixLen π r s hr := le_max_left _ _
      omega
    · by_contra hgt_k
      have hsk : s < k := lt_of_not_ge hgt_k
      have hsk_val : s.val < k.val := hsk
      have hs_lt : s.val + 1 < Fintype.card Q := by
        have := k.isLt
        omega
      have hsp1 : (⟨s.val + 1, hs_lt⟩ : Fin (Fintype.card Q)) ≤ k := Fin.mk_le_mk.mpr (by omega)
      have hmem_sp1 : A.stateEquiv ⟨s.val + 1, hs_lt⟩ ∈ A.reachSet (suffixOf π L) := by
        have hs_mem : A.stateEquiv s ∈ A.reachSet (suffixOf π L) :=
          A.reachSet_subset_of_suffix (suffixOf_isSuffix π L) ((h.mem_iff s).mpr ⟨h.r_le_s, le_rfl⟩)
        exact (A.reachSet_isOrdConnected (suffixOf π L)).out hs_mem hu
          ⟨A.stateEquiv.monotone (Fin.mk_le_mk.mpr (by omega)), A.stateEquiv.monotone hsp1⟩
      rw [A.mem_reachSet_suffixOf_of_gt h (Fin.mk_lt_mk.mpr (by omega)) hL,
        ← A.rightExpandLen_eq_lcpPrefix h hs_lt] at hmem_sp1
      have : A.rightExpandLen π s ≤ A.nextSuffixLen π r s hr := le_max_right _ _
      omega
  · exact A.reachSet_subset_of_suffix (suffixOf_isSuffix π L)

/-! ### Case 1 (`main.tex:343-351`): Updating `lcp(min_{r'}, c π^R)` and `lcp(c π^R, max_{s'})` -/

/-- In Case 1 (`T(π c) = [r', s']`), the minimum predecessor `k = minPred(u_{r'})` satisfies `k ≤ s`
and `lcp(min_{r'}, (π c)^R) = 1 + lcp(min_k, π^R)` (`main.tex:343`). -/
theorem case1_left_step {π : List α} {c : α} {r s r' s' : Fin (Fintype.card Q)}
    (h : A.IsReachInterval π r s) (hc : A.IsReachInterval (π ++ [c]) r' s') :
    let k := A.stateEquiv.symm (A.minPred (A.stateEquiv r'))
    k ≤ s ∧
      lcpPrefix (A.minStr (A.stateEquiv r')) (π ++ [c]).reverse =
        1 + lcpPrefix (A.minStr (A.stateEquiv k)) π.reverse := by
  intro k
  have hr'_mem : A.stateEquiv r' ∈ A.reachSet (π ++ [c]) :=
    (hc.mem_iff r').mpr ⟨le_rfl, hc.r_le_s⟩
  rw [reachSet_append_singleton, mem_forwardStep_iff] at hr'_mem
  obtain ⟨u, hu_mem, htr⟩ := hr'_mem
  have hu_le_s : A.stateEquiv.symm u ≤ s :=
    ((h.mem_iff (A.stateEquiv.symm u)).mp (by simpa using hu_mem)).2
  have hk_le_u : k ≤ A.stateEquiv.symm u := by
    rw [OrderIso.le_iff_le]
    simpa only [k, OrderIso.apply_symm_apply] using A.minPred_le (A.extEdge_of_tr htr)
  refine ⟨hk_le_u.trans hu_le_s, ?_⟩
  rw [List.reverse_append, List.reverse_singleton, List.singleton_append, lcpPrefix_cons]
  have hlab : ofLex (A.minStr (A.stateEquiv r')) 0 = (c : WithBot α) := by
    rw [ofLex_minStr_zero]
    exact A.input_consistent u c (A.stateEquiv r') htr
  classical
  simp only [hlab, ↓reduceIte, A.infTail_minStr, k, OrderIso.apply_symm_apply]

/-- Case 1(a) left (`main.tex:345`): if `r < k ≤ s`, then `lcp(min_k, π^R) = |π|`. -/
theorem case1a_left {π : List α} {r s k : Fin (Fintype.card Q)}
    (h : A.IsReachInterval π r s) (hrk : r < k) (hks : k ≤ s) :
    lcpPrefix (A.minStr (A.stateEquiv k)) π.reverse = π.length := by
  have hr_mem : A.stateEquiv r ∈ A.reachSet π := (h.mem_iff r).mpr ⟨le_rfl, h.r_le_s⟩
  have hs_mem : A.stateEquiv s ∈ A.reachSet π := (h.mem_iff s).mpr ⟨h.r_le_s, le_rfl⟩
  obtain ⟨γ_r, hγ_r_in, hγ_r_pref⟩ := (A.mem_reachSet_iff_incoming π (A.stateEquiv r)).mp hr_mem
  obtain ⟨γ_s, hγ_s_in, hγ_s_pref⟩ := (A.mem_reachSet_iff_incoming π (A.stateEquiv s)).mp hs_mem
  have h1 : γ_r ≤ A.minStr (A.stateEquiv k) :=
    A.lemma_suffixInterval (A.stateEquiv.strictMono hrk) hγ_r_in (A.minStr_mem_incomingStrings _)
  have h2 : A.minStr (A.stateEquiv k) ≤ γ_s := by
    rcases eq_or_lt_of_le hks with rfl | hlt
    · exact (A.isLeast_incomingStrings _).2 hγ_s_in
    · exact A.lemma_suffixInterval (A.stateEquiv.strictMono hlt)
        (A.minStr_mem_incomingStrings _) hγ_s_in
  have hpref := hasPrefix_of_le_of_le h1 h2 hγ_r_pref hγ_s_pref
  simpa only [List.length_reverse] using lcpPrefix_eq_length_iff.mpr hpref

/-- Case 1(b) left (`main.tex:346-350`): if `k ≤ r`, then
`lcp(min_k, π^R) = min(lcp(min_k, min_r), lcp(min_r, π^R))`. -/
theorem case1b_left {π : List α} {r s k : Fin (Fintype.card Q)}
    (h : A.IsReachInterval π r s) (hkr : k ≤ r) :
    (lcpPrefix (A.minStr (A.stateEquiv k)) π.reverse : ENat) =
      min (lcpInf (A.interleavedStr ⟨2 * k.val, by omega⟩)
            (A.interleavedStr ⟨2 * r.val, by omega⟩))
          (lcpPrefix (A.minStr (A.stateEquiv r)) π.reverse : ENat) := by
  have hr_mem : A.stateEquiv r ∈ A.reachSet π := (h.mem_iff r).mpr ⟨le_rfl, h.r_le_s⟩
  obtain ⟨γ_r, hγ_r_in, hγ_r_pref⟩ := (A.mem_reachSet_iff_incoming π (A.stateEquiv r)).mp hr_mem
  have hle : A.minStr (A.stateEquiv k) ≤ A.minStr (A.stateEquiv r) := by
    rw [← A.interleavedStr_two_mul k, ← A.interleavedStr_two_mul r]
    exact A.monotone_interleavedStr (Fin.mk_le_mk.mpr (by have : k.val ≤ r.val := hkr; omega))
  rw [A.interleavedStr_two_mul k, A.interleavedStr_two_mul r]
  exact lcpPrefix_eq_min_lcpInf_left hle ((A.isLeast_incomingStrings _).2 hγ_r_in) hγ_r_pref

/-- In Case 1 (`T(π c) = [r', s']`), the maximum predecessor `k' = maxPred(u_{s'})` satisfies
`r ≤ k'` and `lcp(max_{s'}, (π c)^R) = 1 + lcp(max_{k'}, π^R)` (`main.tex:343`). -/
theorem case1_right_step {π : List α} {c : α} {r s r' s' : Fin (Fintype.card Q)}
    (h : A.IsReachInterval π r s) (hc : A.IsReachInterval (π ++ [c]) r' s') :
    let k' := A.stateEquiv.symm (A.maxPred (A.stateEquiv s'))
    r ≤ k' ∧
      lcpPrefix (A.maxStr (A.stateEquiv s')) (π ++ [c]).reverse =
        1 + lcpPrefix (A.maxStr (A.stateEquiv k')) π.reverse := by
  intro k'
  have hs'_mem : A.stateEquiv s' ∈ A.reachSet (π ++ [c]) :=
    (hc.mem_iff s').mpr ⟨hc.r_le_s, le_rfl⟩
  rw [reachSet_append_singleton, mem_forwardStep_iff] at hs'_mem
  obtain ⟨u, hu_mem, htr⟩ := hs'_mem
  have hr_le_u : r ≤ A.stateEquiv.symm u :=
    ((h.mem_iff (A.stateEquiv.symm u)).mp (by simpa using hu_mem)).1
  have hu_le_k' : A.stateEquiv.symm u ≤ k' := by
    rw [OrderIso.le_iff_le]
    simpa only [k', OrderIso.apply_symm_apply] using A.le_maxPred (A.extEdge_of_tr htr)
  refine ⟨hr_le_u.trans hu_le_k', ?_⟩
  rw [List.reverse_append, List.reverse_singleton, List.singleton_append, lcpPrefix_cons]
  have hlab : ofLex (A.maxStr (A.stateEquiv s')) 0 = (c : WithBot α) := by
    rw [ofLex_maxStr_zero]
    exact A.input_consistent u c (A.stateEquiv s') htr
  classical
  simp only [hlab, ↓reduceIte, A.infTail_maxStr, k', OrderIso.apply_symm_apply]

/-- Case 1(a) right (`main.tex:345`, symmetric): if `r ≤ k' < s`, then
`lcp(max_{k'}, π^R) = |π|`. -/
theorem case1a_right {π : List α} {r s k' : Fin (Fintype.card Q)}
    (h : A.IsReachInterval π r s) (hrk' : r ≤ k') (hk's : k' < s) :
    lcpPrefix (A.maxStr (A.stateEquiv k')) π.reverse = π.length := by
  have hr_mem : A.stateEquiv r ∈ A.reachSet π := (h.mem_iff r).mpr ⟨le_rfl, h.r_le_s⟩
  have hs_mem : A.stateEquiv s ∈ A.reachSet π := (h.mem_iff s).mpr ⟨h.r_le_s, le_rfl⟩
  obtain ⟨γ_r, hγ_r_in, hγ_r_pref⟩ := (A.mem_reachSet_iff_incoming π (A.stateEquiv r)).mp hr_mem
  obtain ⟨γ_s, hγ_s_in, hγ_s_pref⟩ := (A.mem_reachSet_iff_incoming π (A.stateEquiv s)).mp hs_mem
  have h1 : γ_r ≤ A.maxStr (A.stateEquiv k') := by
    rcases eq_or_lt_of_le hrk' with rfl | hlt
    · exact (A.isGreatest_incomingStrings _).2 hγ_r_in
    · exact A.lemma_suffixInterval (A.stateEquiv.strictMono hlt)
        hγ_r_in (A.maxStr_mem_incomingStrings _)
  have h2 : A.maxStr (A.stateEquiv k') ≤ γ_s :=
    A.lemma_suffixInterval (A.stateEquiv.strictMono hk's) (A.maxStr_mem_incomingStrings _) hγ_s_in
  have hpref := hasPrefix_of_le_of_le h1 h2 hγ_r_pref hγ_s_pref
  simpa only [List.length_reverse] using lcpPrefix_eq_length_iff.mpr hpref

/-- Case 1(b) right (`main.tex:346-350`, symmetric): if `s ≤ k'`, then
`lcp(max_{k'}, π^R) = min(lcp(max_s, π^R), lcp(max_s, max_{k'}))`. -/
theorem case1b_right {π : List α} {r s k' : Fin (Fintype.card Q)}
    (h : A.IsReachInterval π r s) (hsk' : s ≤ k') :
    (lcpPrefix (A.maxStr (A.stateEquiv k')) π.reverse : ENat) =
      min (lcpPrefix (A.maxStr (A.stateEquiv s)) π.reverse : ENat)
          (lcpInf (A.interleavedStr ⟨2 * s.val + 1, by omega⟩)
            (A.interleavedStr ⟨2 * k'.val + 1, by omega⟩)) := by
  have hs_mem : A.stateEquiv s ∈ A.reachSet π := (h.mem_iff s).mpr ⟨h.r_le_s, le_rfl⟩
  obtain ⟨γ_s, hγ_s_in, hγ_s_pref⟩ := (A.mem_reachSet_iff_incoming π (A.stateEquiv s)).mp hs_mem
  have hle : A.maxStr (A.stateEquiv s) ≤ A.maxStr (A.stateEquiv k') := by
    rw [← A.interleavedStr_two_mul_add_one s, ← A.interleavedStr_two_mul_add_one k']
    exact A.monotone_interleavedStr (Fin.mk_le_mk.mpr (by have : s.val ≤ k'.val := hsk'; omega))
  rw [A.interleavedStr_two_mul_add_one s, A.interleavedStr_two_mul_add_one k']
  exact lcpPrefix_eq_min_lcpInf_right ((A.isGreatest_incomingStrings _).2 hγ_s_in) hle hγ_s_pref

/-! ### Case 2 (`main.tex:356-368`): Enlarged Endpoints via PSV/NSV and LCP Updates -/

/-- Exact left-endpoint specification in Case 2 (`main.tex:356`):
- if `lcp(min_r, π^R) < L`, then `q < r` is never in `T(suffixOf π L)` (so `r'' = r`);
- if `L ≤ lcp(min_r, π^R)`, then for `q < r`, `u_q ∈ T(suffixOf π L)` iff every entry of
  `wheelerLCP` on `[2q + 1, 2r - 1]` is `≥ L`. -/
theorem case2_left_mem_iff {π : List α} {r s q : Fin (Fintype.card Q)}
    (h : A.IsReachInterval π r s) (hqr : q < r) {L : ℕ} (hL : L ≤ π.length) :
    A.stateEquiv q ∈ A.reachSet (suffixOf π L) ↔
      L ≤ lcpPrefix (A.minStr (A.stateEquiv r)) π.reverse ∧
      ∀ t : Fin (2 * Fintype.card Q - 1),
        2 * q.val + 1 ≤ t.val → t.val < 2 * r.val → (L : ENat) ≤ A.wheelerLCP t := by
  rw [A.mem_reachSet_suffixOf_of_lt h hqr hL, ← Nat.cast_le (α := ENat),
    A.lcpPrefix_maxStr_eq_min_of_lt h hqr, le_min_iff, Nat.cast_le,
    A.le_lcpInf_interleavedStr_iff (Fin.mk_le_mk.mpr (by have : q.val < r.val := hqr; omega)),
    and_comm]

/-- PSV-to-state-index conversion in Case 2 (`main.tex:356`): if `L ≤ lcp(min_r, π^R)` and `k*` is
the largest index `< 2r` with `wheelerLCP k* < L`, then `r'' = (k* + 1) / 2` satisfies `r'' ≤ r`
and `u_q ∈ T(suffixOf π L) ↔ r'' ≤ q` for all `q ≤ r`. -/
theorem case2_left_endpoint_of_psv {π : List α} {r s : Fin (Fintype.card Q)}
    (h : A.IsReachInterval π r s) {L : ℕ} (hL : L ≤ π.length)
    (hL_le : L ≤ lcpPrefix (A.minStr (A.stateEquiv r)) π.reverse)
    {kstar : ℕ} (hk_lt : kstar < 2 * r.val)
    (hk_small : A.wheelerLCP ⟨kstar, by omega⟩ < (L : ENat))
    (hk_max : ∀ t : Fin (2 * Fintype.card Q - 1),
      kstar < t.val → t.val < 2 * r.val → (L : ENat) ≤ A.wheelerLCP t) :
    let r'' : Fin (Fintype.card Q) := ⟨(kstar + 1) / 2, by omega⟩
    r'' ≤ r ∧
      ∀ q : Fin (Fintype.card Q), q ≤ r →
        (A.stateEquiv q ∈ A.reachSet (suffixOf π L) ↔ r'' ≤ q) := by
  intro r''
  have hr''_le : r'' ≤ r := Fin.mk_le_mk.mpr (by omega)
  refine ⟨hr''_le, fun q hqr_le ↦ ?_⟩
  rcases eq_or_lt_of_le hqr_le with hqeq | hqr
  · subst hqeq
    have hmem : A.stateEquiv q ∈ A.reachSet (suffixOf π L) :=
      A.reachSet_subset_of_suffix (suffixOf_isSuffix π L) ((h.mem_iff q).mpr ⟨le_rfl, h.r_le_s⟩)
    exact ⟨fun _ ↦ hr''_le, fun _ ↦ hmem⟩
  · rw [A.case2_left_mem_iff h hqr hL]
    constructor
    · rintro ⟨_, hall⟩
      by_contra hnot
      have hqlt : q.val < (kstar + 1) / 2 := Nat.lt_of_not_ge hnot
      have hle_kstar : 2 * q.val + 1 ≤ kstar := by omega
      have hcontra := hall ⟨kstar, by omega⟩ hle_kstar hk_lt
      exact not_lt_of_ge hcontra hk_small
    · intro hge
      refine ⟨hL_le, fun t ht1 ht2 ↦ hk_max t ?_ ht2⟩
      have : (kstar + 1) / 2 ≤ q.val := hge
      omega

/-- Exact right-endpoint specification in Case 2 (`main.tex:356-357`, symmetric):
for `s < q`, `u_q ∈ T(suffixOf π L)` iff `L ≤ lcp(max_s, π^R)` and every entry of `wheelerLCP` on
`[2s + 1, 2q - 1]` is `≥ L`. -/
theorem case2_right_mem_iff {π : List α} {r s q : Fin (Fintype.card Q)}
    (h : A.IsReachInterval π r s) (hsq : s < q) {L : ℕ} (hL : L ≤ π.length) :
    A.stateEquiv q ∈ A.reachSet (suffixOf π L) ↔
      L ≤ lcpPrefix (A.maxStr (A.stateEquiv s)) π.reverse ∧
      ∀ t : Fin (2 * Fintype.card Q - 1),
        2 * s.val + 1 ≤ t.val → t.val < 2 * q.val → (L : ENat) ≤ A.wheelerLCP t := by
  rw [A.mem_reachSet_suffixOf_of_gt h hsq hL, ← Nat.cast_le (α := ENat),
    A.lcpPrefix_minStr_eq_min_of_gt h hsq, le_min_iff, Nat.cast_le,
    A.le_lcpInf_interleavedStr_iff (Fin.mk_le_mk.mpr (by have : s.val < q.val := hsq; omega))]

/-- NSV-to-state-index conversion in Case 2 (`main.tex:356-357`): if `L ≤ lcp(max_s, π^R)` and
`k**` is the smallest index `> 2s` with `wheelerLCP k** < L`, then `s'' = k** / 2` satisfies
`s ≤ s''` and `u_q ∈ T(suffixOf π L) ↔ q ≤ s''` for all `q ≥ s`. -/
theorem case2_right_endpoint_of_nsv {π : List α} {r s : Fin (Fintype.card Q)}
    (h : A.IsReachInterval π r s) {L : ℕ} (hL : L ≤ π.length)
    (hL_le : L ≤ lcpPrefix (A.maxStr (A.stateEquiv s)) π.reverse)
    {kstar : ℕ} (hk_gt : 2 * s.val < kstar) (hk_lt : kstar < 2 * Fintype.card Q - 1)
    (hk_small : A.wheelerLCP ⟨kstar, hk_lt⟩ < (L : ENat))
    (hk_min : ∀ t : Fin (2 * Fintype.card Q - 1),
      2 * s.val < t.val → t.val < kstar → (L : ENat) ≤ A.wheelerLCP t) :
    let s'' : Fin (Fintype.card Q) := ⟨kstar / 2, by omega⟩
    s ≤ s'' ∧
      ∀ q : Fin (Fintype.card Q), s ≤ q →
        (A.stateEquiv q ∈ A.reachSet (suffixOf π L) ↔ q ≤ s'') := by
  intro s''
  have hs_le : s ≤ s'' := Fin.mk_le_mk.mpr (by omega)
  refine ⟨hs_le, fun q hsq_le ↦ ?_⟩
  rcases eq_or_lt_of_le hsq_le with hqeq | hsq
  · subst hqeq
    have hmem : A.stateEquiv s ∈ A.reachSet (suffixOf π L) :=
      A.reachSet_subset_of_suffix (suffixOf_isSuffix π L) ((h.mem_iff s).mpr ⟨h.r_le_s, le_rfl⟩)
    exact ⟨fun _ ↦ hs_le, fun _ ↦ hmem⟩
  · rw [A.case2_right_mem_iff h hsq hL]
    constructor
    · rintro ⟨_, hall⟩
      by_contra hnot
      have hqgt : kstar / 2 < q.val := Nat.lt_of_not_ge hnot
      have hk_lt_2q : kstar < 2 * q.val := by omega
      have hcontra := hall ⟨kstar, hk_lt⟩ (by dsimp only; omega) (by dsimp only; omega)
      exact not_lt_of_ge hcontra hk_small
    · intro hle
      refine ⟨hL_le, fun t ht1 ht2 ↦ hk_min t (by omega) ?_⟩
      have : q.val ≤ kstar / 2 := hle
      omega

/-- Case 2(a) left (`main.tex:366`): when `r'' = r`,
`lcp(min_r, (π')^R) = min(lcp(min_r, π^R), |π'|)`. -/
theorem case2a_left {π : List α} (r : Fin (Fintype.card Q)) {L : ℕ} (hL : L ≤ π.length) :
    lcpPrefix (A.minStr (A.stateEquiv r)) (suffixOf π L).reverse =
      min (lcpPrefix (A.minStr (A.stateEquiv r)) π.reverse) L := by
  rw [reverse_suffixOf hL, lcpPrefix_take]

/-- Case 2(b) left (`main.tex:367`): when `r'' < r` and `u_{r''}, u_r ∈ T(π')`, `max_{r''}` is
prefixed by `(π')^R`, so `lcp(min_{r''}, (π')^R) = min(lcp(min_{r''}, max_{r''}), |π'|)`. -/
theorem case2b_left {π : List α} {r s r'' : Fin (Fintype.card Q)}
    (h : A.IsReachInterval π r s) {L : ℕ} (hL : L ≤ π.length)
    (hr''_lt : r'' < r) (hr''_mem : A.stateEquiv r'' ∈ A.reachSet (suffixOf π L)) :
    (lcpPrefix (A.minStr (A.stateEquiv r'')) (suffixOf π L).reverse : ENat) =
      min (A.wheelerLCP ⟨2 * r''.val, by omega⟩) (L : ENat) := by
  have hr_mem : A.stateEquiv r ∈ A.reachSet (suffixOf π L) :=
    A.reachSet_subset_of_suffix (suffixOf_isSuffix π L) ((h.mem_iff r).mpr ⟨le_rfl, h.r_le_s⟩)
  obtain ⟨γ_1, hγ_1_in, hγ_1_pref⟩ :=
    (A.mem_reachSet_iff_incoming (suffixOf π L) (A.stateEquiv r'')).mp hr''_mem
  obtain ⟨γ_2, hγ_2_in, hγ_2_pref⟩ :=
    (A.mem_reachSet_iff_incoming (suffixOf π L) (A.stateEquiv r)).mp hr_mem
  have h1 : γ_1 ≤ A.maxStr (A.stateEquiv r'') := (A.isGreatest_incomingStrings _).2 hγ_1_in
  have h2 : A.maxStr (A.stateEquiv r'') ≤ γ_2 :=
    A.lemma_suffixInterval (A.stateEquiv.strictMono hr''_lt)
      (A.maxStr_mem_incomingStrings _) hγ_2_in
  have hmax_pref : HasPrefix (A.maxStr (A.stateEquiv r'')) (suffixOf π L).reverse :=
    hasPrefix_of_le_of_le h1 h2 hγ_1_pref hγ_2_pref
  rw [lcpPrefix_eq_min_lcpInf_of_hasPrefix hmax_pref, A.wheelerLCP_two_mul r'',
    List.length_reverse, length_suffixOf hL]

/-- Case 2(a) right (`main.tex:366`, symmetric): when `s'' = s`,
`lcp(max_s, (π')^R) = min(lcp(max_s, π^R), |π'|)`. -/
theorem case2a_right {π : List α} (s : Fin (Fintype.card Q)) {L : ℕ} (hL : L ≤ π.length) :
    lcpPrefix (A.maxStr (A.stateEquiv s)) (suffixOf π L).reverse =
      min (lcpPrefix (A.maxStr (A.stateEquiv s)) π.reverse) L := by
  rw [reverse_suffixOf hL, lcpPrefix_take]

/-- Case 2(b) right (`main.tex:367`, symmetric): when `s < s''` and `u_s, u_{s''} ∈ T(π')`,
`min_{s''}` is prefixed by `(π')^R`, so
`lcp(max_{s''}, (π')^R) = min(lcp(min_{s''}, max_{s''}), |π'|)`. -/
theorem case2b_right {π : List α} {r s s'' : Fin (Fintype.card Q)}
    (h : A.IsReachInterval π r s) {L : ℕ} (hL : L ≤ π.length)
    (hs_lt : s < s'') (hs''_mem : A.stateEquiv s'' ∈ A.reachSet (suffixOf π L)) :
    (lcpPrefix (A.maxStr (A.stateEquiv s'')) (suffixOf π L).reverse : ENat) =
      min (A.wheelerLCP ⟨2 * s''.val, by omega⟩) (L : ENat) := by
  have hs_mem : A.stateEquiv s ∈ A.reachSet (suffixOf π L) :=
    A.reachSet_subset_of_suffix (suffixOf_isSuffix π L) ((h.mem_iff s).mpr ⟨h.r_le_s, le_rfl⟩)
  obtain ⟨γ_1, hγ_1_in, hγ_1_pref⟩ :=
    (A.mem_reachSet_iff_incoming (suffixOf π L) (A.stateEquiv s)).mp hs_mem
  obtain ⟨γ_2, hγ_2_in, hγ_2_pref⟩ :=
    (A.mem_reachSet_iff_incoming (suffixOf π L) (A.stateEquiv s'')).mp hs''_mem
  have h1 : γ_1 ≤ A.minStr (A.stateEquiv s'') :=
    A.lemma_suffixInterval (A.stateEquiv.strictMono hs_lt)
      hγ_1_in (A.minStr_mem_incomingStrings _)
  have h2 : A.minStr (A.stateEquiv s'') ≤ γ_2 := (A.isLeast_incomingStrings _).2 hγ_2_in
  have hmin_pref : HasPrefix (A.minStr (A.stateEquiv s'')) (suffixOf π L).reverse :=
    hasPrefix_of_le_of_le h1 h2 hγ_1_pref hγ_2_pref
  rw [lcpPrefix_eq_min_lcpInf_of_hasPrefix hmin_pref, lcpInf_comm, A.wheelerLCP_two_mul s'',
    List.length_reverse, length_suffixOf hL]

end FiniteRecurrence

end WheelerDFA

end Papers.arxiv_2301_05338
