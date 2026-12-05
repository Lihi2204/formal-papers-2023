module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hunter Waldron, "A combinatorial proof of a
   partition perimeter inequality", arXiv:2302.00645, https://arxiv.org/abs/2302.00645. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_00645.Defs
public import Papers.arxiv_2302_00645.PhiInjection

/-!
# Main Partition Perimeter Inequality, Disproof, and Closing Remarks for Waldron (2023)

This module formalizes the main theorem, literal disproof, and Closing
Remarks refinements from Hunter Waldron's *A Combinatorial Proof of a Partition Perimeter
Inequality* (`arXiv:2302.00645`) under standard Lean axioms:

- **Main theorem and literal disproof (, `draft.tex:34-36, 94-97`)**:
  proves `main_result_literal_false_3_4` refuting `h_m(n) - g_m(n) ≥ 0` at `(m, n) = (3, 4)`
  (`5 < 6`), and proves the repaired inequality `main_result_repaired` (`h_m(n) ≤ g_m(n)`,
  equivalently `0 ≤ (g_m(n) : ℤ) - h_m(n)`) for all `m ≥ 2` and `n ≥ 1`.
- **Closing Remarks (`draft.tex:637-649`)**: strict inequality `h_m(n) < g_m(n)` for
  `n > m > 2` via `(m - 1, 2, 1, ..., 1) ∉ Set.range φ`, exact equality `h_m(n) = g_m(n)`
  for `n ≤ m` (Finset equality for `n < m`, common cardinality `2 ^ (m - 1) - 1` and distinct
  Finsets for `n = m ≥ 2`), and `φ = id` at `m = 2` yielding a second proof of Straub's theorem.

## Main declarations

- `main_result_repaired`, `main_result_sub_nonneg`: repaired inequality `h_m(n) ≤ g_m(n)`.
- `main_result_literal_false_3_4`, `main_result_literal_false`: `(m, n) = (3, 4)` counterexample
  and universal refutation of `h_m(n) - g_m(n) ≥ 0`.
- `nonImageComp`, `nonImageComp_not_mem_range_phi`, `main_result_strict_of_gt`: strict inequality
  `h_m(n) < g_m(n)` for `n > m > 2`.
- `perimRestrictedParts_eq_perimCountRestricted_of_lt`, `card_perimRestrictedParts_diag`,
  `card_perimCountRestricted_diag`, `main_result_eq_of_le`,
  `perimRestrictedParts_ne_perimCountRestricted_diag`: equality for `n ≤ m` and `n = m` set
  distinctness.
- `compMRegular_two_eq_compNotDvd`, `phi_two_eq_id`, `straub_perimeter_theorem_via_phi`: `m = 2`
  specialization recovering Straub's perimeter theorem.

## Source correspondence

- `draft.tex:34-36, 94-97`:
  `main_result_literal_false_3_4`, `main_result_literal_false`, `main_result_repaired`,
  `main_result_sub_nonneg`.
- `draft.tex:637-649` (Closing Remarks): `nonImageComp`,
  `nonImageComp_not_mem_range_phi`, `main_result_strict_of_gt`,
  `perimRestrictedParts_eq_perimCountRestricted_of_lt`, `card_perimRestrictedParts_diag`,
  `card_perimCountRestricted_diag`, `main_result_eq_of_le`,
  `perimRestrictedParts_ne_perimCountRestricted_diag`, `compMRegular_two_eq_compNotDvd`,
  `phi_two_eq_id`, `straub_perimeter_theorem_via_phi`.

## Formalization Notes

- `draft.tex:34-36, 94-97`: literal statement writes `h_m(n) - g_m(n) ≥ 0`, which fails at
  `m = 3, n = 4` (`5 < 6`); Section 3's injection `φ` proves `h_m(n) ≤ g_m(n)`.
- `draft.tex:646-647`: prose states that both families coincide for `n ≤ m`; as sets they
  coincide for `n < m`, whereas at `n = m ≥ 2` they have equal cardinality `2 ^ (m - 1) - 1`
  but are distinct sets (`⟨m, indiscrete m⟩ ∈ g_m(m) \ h_m(m)`).
-/

public section

namespace Papers.arxiv_2302_00645

open scoped Finset

/-! ### Main Theorem and Literal Disproof -/

/-- Repaired **Theorem (, `draft.tex:94-97`)**: for all `m ≥ 2` and `n ≥ 1`,
`h_m(n) ≤ g_m(n)`. -/
theorem main_result_repaired (m n : ℕ) (hm : 2 ≤ m) (hn : 1 ≤ n) :
    (perimRestrictedParts n m).card ≤ (perimCountRestricted n m).card := by
  rw [← Fintype.card_coe (perimRestrictedParts n m),
    ← Fintype.card_coe (perimCountRestricted n m),
    Fintype.card_congr (perimRestrictedPartsEquivMRegular n m),
    ← Fintype.card_congr (compNotDvdEquivCountRestricted n m hm hn)]
  exact Fintype.card_le_of_injective (phi hm) (phi_injective hm)

/-- Integer difference form of `main_result_repaired`: `0 ≤ g_m(n) - h_m(n)` for `m ≥ 2`, `n ≥ 1`.
-/
theorem main_result_sub_nonneg (m n : ℕ) (hm : 2 ≤ m) (hn : 1 ≤ n) :
    (0 : ℤ) ≤ ((perimCountRestricted n m).card : ℤ) - (perimRestrictedParts n m).card := by
  have h := main_result_repaired m n hm hn
  omega

private lemma composition_four_cases (c : Composition 4) :
    c.blocks = [4] ∨ c.blocks = [3, 1] ∨ c.blocks = [2, 2] ∨ c.blocks = [1, 3] ∨
      c.blocks = [2, 1, 1] ∨ c.blocks = [1, 2, 1] ∨ c.blocks = [1, 1, 2] ∨
      c.blocks = [1, 1, 1, 1] := by
  have hpos : ∀ x ∈ c.blocks, 1 ≤ x := fun _ hx ↦ c.one_le_blocks hx
  have hsum := c.blocks_sum
  rcases h : c.blocks with - | ⟨a, - | ⟨b, - | ⟨d, - | ⟨e, - | ⟨f, fs⟩⟩⟩⟩⟩
  · simp [h] at hsum
  · have ha := hpos a (by simp [h])
    simp only [h, List.sum_cons, List.sum_nil, add_zero] at hsum; subst hsum; exact Or.inl rfl
  · have ha := hpos a (by simp [h]); have hb := hpos b (by simp [h])
    simp only [h, List.sum_cons, List.sum_nil, add_zero] at hsum
    rcases (by omega : a = 3 ∧ b = 1 ∨ a = 2 ∧ b = 2 ∨ a = 1 ∧ b = 3) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  · have ha := hpos a (by simp [h]); have hb := hpos b (by simp [h])
    have hd := hpos d (by simp [h])
    simp only [h, List.sum_cons, List.sum_nil, add_zero] at hsum
    rcases (by omega :
        a = 2 ∧ b = 1 ∧ d = 1 ∨ a = 1 ∧ b = 2 ∧ d = 1 ∨ a = 1 ∧ b = 1 ∧ d = 2) with
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp
  · have ha := hpos a (by simp [h]); have hb := hpos b (by simp [h])
    have hd := hpos d (by simp [h]); have he := hpos e (by simp [h])
    simp only [h, List.sum_cons, List.sum_nil, add_zero] at hsum
    have : a = 1 ∧ b = 1 ∧ d = 1 ∧ e = 1 := by omega
    rcases this with ⟨rfl, rfl, rfl, rfl⟩; simp
  · have ha := hpos a (by simp [h]); have hb := hpos b (by simp [h])
    have hd := hpos d (by simp [h]); have he := hpos e (by simp [h])
    have hf := hpos f (by simp [h])
    simp only [h, List.sum_cons] at hsum
    omega

private lemma mem_compMRegular_four_three_iff (c : Composition 4) :
    c ∈ compMRegular 4 3 ↔
      c.blocks = [4] ∨ c.blocks = [2, 1, 1] ∨ c.blocks = [1, 2, 1] ∨ c.blocks = [1, 1, 2] ∨
        c.blocks = [1, 1, 1, 1] := by
  rw [mem_compMRegular, isMRegular_iff_suffixRegular]
  rcases composition_four_cases c with h | h | h | h | h | h | h | h <;> rw [h] <;>
    simp [suffixRegular_cons, suffixRegular_nil, phiAux_cons, phiAux_nil, phiStep_def]

private lemma mem_compNotDvd_four_three_iff (c : Composition 4) :
    c ∈ compNotDvd 4 3 ↔
      c.blocks = [4] ∨ c.blocks = [2, 2] ∨ c.blocks = [2, 1, 1] ∨ c.blocks = [1, 2, 1] ∨
        c.blocks = [1, 1, 2] ∨ c.blocks = [1, 1, 1, 1] := by
  rw [mem_compNotDvd]
  rcases composition_four_cases c with h | h | h | h | h | h | h | h <;> rw [h] <;> decide

private lemma card_finset_of_blocks_mem {S : Finset (Composition 4)} {L : List (List ℕ)}
    (hnd : L.Nodup) (hvalid : ∀ b ∈ L, (∀ x ∈ b, 0 < x) ∧ b.sum = 4)
    (hiff : ∀ c : Composition 4, c ∈ S ↔ c.blocks ∈ L) : S.card = L.length := by
  let cs : List (Composition 4) := L.attach.map fun b ↦
    ⟨b.1, fun {x} hx ↦ (hvalid b.1 b.2).1 x hx, (hvalid b.1 b.2).2⟩
  have hcs_nd : cs.Nodup := by
    refine List.Nodup.map (fun ⟨b₁, _⟩ ⟨b₂, _⟩ h ↦ ?_) (List.nodup_attach.mpr hnd)
    exact Subtype.ext (congrArg Composition.blocks h)
  have hset : S = cs.toFinset := by
    ext c; rw [hiff, List.mem_toFinset]
    constructor
    · intro hc
      exact List.mem_map.mpr ⟨⟨c.blocks, hc⟩, List.mem_attach _ _, Composition.ext rfl⟩
    · intro hc
      rcases List.mem_map.mp hc with ⟨⟨b, hb⟩, _, rfl⟩
      exact hb
  rw [hset, List.toFinset_card_of_nodup hcs_nd, List.length_map, List.length_attach]

/-- Counterexample refuting the literal statement of Theorem  (`draft.tex:96`)
at `m = 3, n = 4`: `h_3(4) = 5` whereas `g_3(4) = 6`, so `h_3(4) - g_3(4) = -1 < 0`. -/
theorem main_result_literal_false_3_4 :
    (perimRestrictedParts 4 3).card = 5 ∧ (perimCountRestricted 4 3).card = 6 ∧
      ¬ ((0 : ℤ) ≤ ((perimRestrictedParts 4 3).card : ℤ) - (perimCountRestricted 4 3).card) := by
  have hh : (perimRestrictedParts 4 3).card = 5 := by
    rw [← Fintype.card_coe, Fintype.card_congr (perimRestrictedPartsEquivMRegular 4 3),
      Fintype.card_coe]
    exact card_finset_of_blocks_mem
      (L := [[4], [2, 1, 1], [1, 2, 1], [1, 1, 2], [1, 1, 1, 1]])
      (by decide) (by decide) fun c ↦ by simpa using mem_compMRegular_four_three_iff c
  have hg : (perimCountRestricted 4 3).card = 6 := by
    rw [← Fintype.card_coe,
      ← Fintype.card_congr (compNotDvdEquivCountRestricted 4 3 (by omega) (by omega)),
      Fintype.card_coe]
    exact card_finset_of_blocks_mem
      (L := [[4], [2, 2], [2, 1, 1], [1, 2, 1], [1, 1, 2], [1, 1, 1, 1]])
      (by decide) (by decide) fun c ↦ by simpa using mem_compNotDvd_four_three_iff c
  exact ⟨hh, hg, by omega⟩

/-- Refutation of the universal literal inequality `h_m(n) - g_m(n) ≥ 0` (`draft.tex:34-36, 96`).
-/
theorem main_result_literal_false :
    ¬ (∀ m n : ℕ, 2 ≤ m → 1 ≤ n →
      (0 : ℤ) ≤ ((perimRestrictedParts n m).card : ℤ) - (perimCountRestricted n m).card) := by
  intro h
  exact main_result_literal_false_3_4.2.2 (h 3 4 (by omega) (by omega))

/-! ### Closing Remarks (`draft.tex:637-649`) -/

/-- Explicit witness composition `(m - 1, 2, 1, ..., 1)` in `compNotDvd n m` for `n > m > 2`
(`draft.tex:640-644`). -/
def nonImageComp (n m : ℕ) (hm : 2 < m) (hn : m < n) : compNotDvd n m :=
  ⟨⟨[m - 1, 2] ++ List.replicate (n - m - 1) 1,
    fun {x} hx ↦ by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_replicate] at hx
      rcases hx with (rfl | rfl) | ⟨_, rfl⟩ <;> omega,
    by
      simp only [List.sum_append, List.sum_cons, List.sum_nil, add_zero, List.sum_replicate,
        smul_eq_mul, mul_one]
      omega⟩,
   mem_compNotDvd.mpr fun x hx ↦ by
     simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
       List.mem_replicate] at hx
     rcases hx with (rfl | rfl) | ⟨_, rfl⟩
     · exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
     · exact Nat.not_dvd_of_pos_of_lt (by omega) hm
     · exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)⟩

private lemma phiInvAux_replicate_one {m : ℕ} (hm : 2 < m) (k : ℕ) :
    phiInvAux m (List.replicate k 1) = (1, none, List.replicate k 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hnd : ¬ m ∣ 1 := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    rw [List.replicate_succ, phiInvAux_cons, ih, phiInvStep_none]
    rw [Nat.add_sub_cancel]
    split_ifs
    rfl

/-- The witness `(m - 1, 2, 1, ..., 1)` cannot lie in the image of `φ` for `n > m > 2`
(`draft.tex:638-645`). -/
theorem nonImageComp_not_mem_range_phi {n m : ℕ} (hm : 2 < m) (hn : m < n) :
    nonImageComp n m hm hn ∉ Set.range (phi (n := n) (by omega : 2 ≤ m)) := by
  rintro ⟨c, hc⟩
  have hb : (phiAux m c.1.blocks).2 = [m - 1, 2] ++ List.replicate (n - m - 1) 1 := by
    simpa [phi_blocks, nonImageComp] using congrArg (fun u : compNotDvd n m ↦ u.1.blocks) hc
  have hinv := phiInvAux_phiAux (by omega : 2 ≤ m) (fun _ hx ↦ c.1.one_le_blocks hx)
    ((isMRegular_iff_suffixRegular c.1).mp (mem_compMRegular.mp c.2))
  rw [hb] at hinv
  have hnd2 : ¬ m ∣ 2 := Nat.not_dvd_of_pos_of_lt (by omega) hm
  have hm_eq : 2 + (m - 1) - 1 = m := by omega
  have hstep1 :
      phiInvAux m (2 :: List.replicate (n - m - 1) 1) =
        (2, none, 2 :: List.replicate (n - m - 1) 1) := by
    rw [phiInvAux_cons, phiInvAux_replicate_one hm, phiInvStep_none, show 1 + 2 - 1 = 2 by rfl]
    split_ifs
    rfl
  have hstep2 :
      phiInvAux m ([m - 1, 2] ++ List.replicate (n - m - 1) 1) =
        (m, some (m - 1), 2 :: List.replicate (n - m - 1) 1) := by
    rw [List.cons_append, List.singleton_append, phiInvAux_cons, hstep1, phiInvStep_none, hm_eq]
    split_ifs with hcond
    · rfl
    · exact absurd dvd_rfl hcond
  rw [hstep2] at hinv
  have hopt := congrArg (fun p : ℕ × Option ℕ × List ℕ ↦ p.2.1) hinv
  simp at hopt

/-- Strict inequality (`draft.tex:638-645`): `h_m(n) < g_m(n)` whenever `n > m > 2`. -/
theorem main_result_strict_of_gt (m n : ℕ) (hm : 2 < m) (hn : m < n) :
    (perimRestrictedParts n m).card < (perimCountRestricted n m).card := by
  have hm2 : 2 ≤ m := by omega
  have hn1 : 1 ≤ n := by omega
  rw [← Fintype.card_coe (perimRestrictedParts n m),
    ← Fintype.card_coe (perimCountRestricted n m),
    Fintype.card_congr (perimRestrictedPartsEquivMRegular n m),
    ← Fintype.card_congr (compNotDvdEquivCountRestricted n m hm2 hn1)]
  exact Fintype.card_lt_of_injective_of_notMem (phi hm2) (phi_injective hm2)
    (nonImageComp_not_mem_range_phi hm hn)

/-- For `n < m`, `h_m(n)` and `g_m(n)` coincide as sets (`Finset` equality). -/
theorem perimRestrictedParts_eq_perimCountRestricted_of_lt {m n : ℕ} (hnm : n < m) :
    perimRestrictedParts n m = perimCountRestricted n m := by
  ext ⟨k, p⟩
  simp only [mem_perimRestrictedParts, mem_perimCountRestricted]
  refine and_congr_right fun hperim ↦ ?_
  have hle_perim : p.largestPart ≤ n := hperim ▸ p.largestPart_le_perimeter
  have hcard_le : p.parts.card ≤ n := hperim ▸ p.card_parts_le_perimeter
  refine ⟨fun _ x hx ↦ ?_, fun _ x hx ↦ ?_⟩
  · exact lt_of_le_of_lt (Multiset.count_le_card x p.parts) (hcard_le.trans_lt hnm)
  · have hx_pos : 0 < x := p.parts_pos hx
    have hx_le : x ≤ n := (p.le_largestPart_of_mem hx).trans hle_perim
    exact Nat.not_dvd_of_pos_of_lt hx_pos (hx_le.trans_lt hnm)

private lemma mem_perimeterFinset_not_mem_restricted_diag {m : ℕ} (hm : 1 ≤ m)
    {p : Σ k : ℕ, Nat.Partition k} :
    p ∈ Nat.Partition.perimeterFinset m ∧ p ∉ perimRestrictedParts m m ↔
      p = ⟨m, Nat.Partition.indiscrete m⟩ := by
  have hmne : m ≠ 0 := by omega
  simp only [Nat.Partition.mem_perimeterFinset, mem_perimRestrictedParts]
  constructor
  · rintro ⟨hp, hnot⟩
    have hnot' : ∃ x ∈ p.2.parts, m ∣ x := by
      by_contra hall; push Not at hall; exact hnot ⟨hp, hall⟩
    rcases hnot' with ⟨x, hx, hdx⟩
    have hx_pos := p.2.parts_pos hx
    have hx_le_largest : x ≤ p.2.largestPart := p.2.le_largestPart_of_mem hx
    have hlargest_le : p.2.largestPart ≤ m := hp ▸ p.2.largestPart_le_perimeter
    have hxm_le : m ≤ x := Nat.le_of_dvd hx_pos hdx
    have hxm : x = m := by omega
    have hlargest : p.2.largestPart = m := by omega
    have hpos_fst : 0 < p.1 := Nat.Partition.perimeter_pos_iff.mp (by rw [hp]; exact hm)
    have hperim_eq := Nat.Partition.perimeter_add_one hpos_fst p.2
    rw [hp, hlargest] at hperim_eq
    have hcard1 : p.2.parts.card = 1 := by omega
    rcases Multiset.card_eq_one.mp hcard1 with ⟨y, hy⟩
    have hym : y = m := by
      have hx' : x ∈ ({y} : Multiset ℕ) := hy ▸ hx
      rw [Multiset.mem_singleton] at hx'; exact hxm ▸ hx'.symm
    subst y
    have hsum : p.1 = m := by simpa [hy] using p.2.parts_sum.symm
    rcases p with ⟨k, q⟩; dsimp only at hsum hy; subst hsum
    exact Sigma.ext rfl (heq_of_eq (Nat.Partition.ext (by
      rw [hy, Nat.Partition.indiscrete_parts hmne])))
  · rintro rfl
    refine ⟨by simp [Nat.Partition.perimeter_eq_largestPart_add_card_sub_one,
      Nat.Partition.indiscrete_parts hmne], fun ⟨_, h⟩ ↦ ?_⟩
    exact h m (by simp [Nat.Partition.indiscrete_parts hmne]) dvd_rfl

private lemma mem_perimeterFinset_not_mem_countRestricted_diag {m : ℕ} (hm : 1 ≤ m)
    {p : Σ k : ℕ, Nat.Partition k} :
    p ∈ Nat.Partition.perimeterFinset m ∧ p ∉ perimCountRestricted m m ↔
      p = ⟨m, TauCeti.Nat.Partition.ones m⟩ := by
  have hmne : m ≠ 0 := by omega
  simp only [Nat.Partition.mem_perimeterFinset, mem_perimCountRestricted]
  constructor
  · rintro ⟨hp, hnot⟩
    have hnot' : ∃ x ∈ p.2.parts, m ≤ p.2.parts.count x := by
      by_contra hall; push Not at hall; exact hnot ⟨hp, hall⟩
    rcases hnot' with ⟨x, hx, hcnt⟩
    have hcnt_le : p.2.parts.count x ≤ p.2.parts.card := Multiset.count_le_card x p.2.parts
    have hcard_le : p.2.parts.card ≤ m := hp ▸ p.2.card_parts_le_perimeter
    have hcnt_eq : p.2.parts.count x = m := by omega
    have hcard_eq : p.2.parts.card = m := by omega
    have hparts_eq : p.2.parts = Multiset.replicate m x := by
      have hsub : Multiset.replicate m x ≤ p.2.parts := by
        rw [Multiset.le_iff_count]; intro y
        rw [Multiset.count_replicate]
        split_ifs with hy
        · exact hy ▸ hcnt_eq.ge
        · exact Nat.zero_le _
      exact (Multiset.eq_of_le_of_card_le hsub (by simp [hcard_eq])).symm
    have hpos_fst : 0 < p.1 := Nat.Partition.perimeter_pos_iff.mp (by rw [hp]; exact hm)
    have hperim_eq := Nat.Partition.perimeter_add_one hpos_fst p.2
    rw [hp, hcard_eq] at hperim_eq
    have hlargest : p.2.largestPart = 1 := by
      have := p.2.largestPart_pos hpos_fst; omega
    have hx_le : x ≤ p.2.largestPart := p.2.le_largestPart_of_mem hx
    have hx_pos := p.2.parts_pos hx
    have hx1 : x = 1 := by omega
    subst hx1
    have hsum : p.1 = m := by simpa [hparts_eq] using p.2.parts_sum.symm
    rcases p with ⟨k, q⟩; dsimp only at hsum hparts_eq; subst hsum
    exact Sigma.ext rfl (heq_of_eq (Nat.Partition.ext (by
      rw [hparts_eq, TauCeti.Nat.Partition.ones_parts])))
  · rintro rfl
    refine ⟨by simp [Nat.Partition.perimeter_eq_largestPart_add_card_sub_one,
      Nat.Partition.largestPart_ones hm, TauCeti.Nat.Partition.ones_parts], fun ⟨_, h⟩ ↦ ?_⟩
    have h1 := h 1 (by
      rw [TauCeti.Nat.Partition.ones_parts]
      exact Multiset.mem_replicate.mpr ⟨hmne, rfl⟩)
    rw [TauCeti.Nat.Partition.ones_parts, Multiset.count_replicate_self] at h1
    exact Nat.lt_irrefl m h1

/-- At `n = m ≥ 1`, `(perimRestrictedParts m m).card = 2 ^ (m - 1) - 1`. -/
theorem card_perimRestrictedParts_diag {m : ℕ} (hm : 1 ≤ m) :
    (perimRestrictedParts m m).card = 2 ^ (m - 1) - 1 := by
  have hsub : perimRestrictedParts m m ⊆ Nat.Partition.perimeterFinset m := fun p hp ↦
    Nat.Partition.mem_perimeterFinset.mpr (mem_perimRestrictedParts.mp hp).1
  have hsdiff : Nat.Partition.perimeterFinset m \ perimRestrictedParts m m =
      {⟨m, Nat.Partition.indiscrete m⟩} := by
    ext p; rw [Finset.mem_sdiff, Finset.mem_singleton]
    exact mem_perimeterFinset_not_mem_restricted_diag hm
  have h1 := Finset.card_sdiff_add_card_eq_card hsub
  rw [hsdiff, Finset.card_singleton, Nat.Partition.card_perimeterFinset] at h1
  omega

/-- At `n = m ≥ 1`, `(perimCountRestricted m m).card = 2 ^ (m - 1) - 1`. -/
theorem card_perimCountRestricted_diag {m : ℕ} (hm : 1 ≤ m) :
    (perimCountRestricted m m).card = 2 ^ (m - 1) - 1 := by
  have hsub : perimCountRestricted m m ⊆ Nat.Partition.perimeterFinset m := fun p hp ↦
    Nat.Partition.mem_perimeterFinset.mpr (mem_perimCountRestricted.mp hp).1
  have hsdiff : Nat.Partition.perimeterFinset m \ perimCountRestricted m m =
      {⟨m, TauCeti.Nat.Partition.ones m⟩} := by
    ext p; rw [Finset.mem_sdiff, Finset.mem_singleton]
    exact mem_perimeterFinset_not_mem_countRestricted_diag hm
  have h1 := Finset.card_sdiff_add_card_eq_card hsub
  rw [hsdiff, Finset.card_singleton, Nat.Partition.card_perimeterFinset] at h1
  omega

/-- Equality case `n ≤ m` (`draft.tex:646-647`): `(perimRestrictedParts n m).card =
(perimCountRestricted n m).card`. -/
theorem main_result_eq_of_le (m n : ℕ) (hnm : n ≤ m) :
    (perimRestrictedParts n m).card = (perimCountRestricted n m).card := by
  rcases lt_or_eq_of_le hnm with hlt | rfl
  · rw [perimRestrictedParts_eq_perimCountRestricted_of_lt hlt]
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · have h1 : perimRestrictedParts 0 0 = Nat.Partition.perimeterFinset 0 := by
        ext ⟨k, p⟩
        simp only [mem_perimRestrictedParts, Nat.Partition.mem_perimeterFinset,
          and_iff_left_iff_imp]
        intro hk; obtain rfl := Nat.Partition.perimeter_eq_zero_iff.mp hk
        intro x hx; simp at hx
      have h2 : perimCountRestricted 0 0 = Nat.Partition.perimeterFinset 0 := by
        ext ⟨k, p⟩
        simp only [mem_perimCountRestricted, Nat.Partition.mem_perimeterFinset,
          and_iff_left_iff_imp]
        intro hk; obtain rfl := Nat.Partition.perimeter_eq_zero_iff.mp hk
        intro x hx; simp at hx
      rw [h1, h2]
    · rw [card_perimRestrictedParts_diag hn, card_perimCountRestricted_diag hn]

/-- At `n = m ≥ 2`, `h_m(m)` and `g_m(m)` have equal cardinality but are distinct `Finset`s:
`⟨m, Nat.Partition.indiscrete m⟩ ∈ g_m(m) \ h_m(m)`. -/
theorem perimRestrictedParts_ne_perimCountRestricted_diag {m : ℕ} (hm : 2 ≤ m) :
    perimRestrictedParts m m ≠ perimCountRestricted m m := by
  have hm1 : 1 ≤ m := by omega
  have hmne : m ≠ 0 := by omega
  have hp_in : (⟨m, Nat.Partition.indiscrete m⟩ : Σ k : ℕ, Nat.Partition k) ∈
      perimCountRestricted m m := by
    rw [mem_perimCountRestricted]
    refine ⟨by simp [Nat.Partition.perimeter_eq_largestPart_add_card_sub_one,
      Nat.Partition.indiscrete_parts hmne], fun x hx ↦ ?_⟩
    rw [Nat.Partition.indiscrete_parts hmne, Multiset.mem_singleton] at hx
    subst hx
    rw [Nat.Partition.indiscrete_parts hmne, Multiset.count_singleton_self]
    exact hm
  have hp_out : (⟨m, Nat.Partition.indiscrete m⟩ : Σ k : ℕ, Nat.Partition k) ∉
      perimRestrictedParts m m :=
    ((mem_perimeterFinset_not_mem_restricted_diag hm1).mpr rfl).2
  intro heq; exact hp_out (heq ▸ hp_in)

private lemma suffixRegular_two_iff :
    ∀ {l : List ℕ}, (∀ x ∈ l, 1 ≤ x) → (SuffixRegular 2 l ↔ ∀ x ∈ l, ¬ 2 ∣ x)
  | [], _ => by simp
  | x :: xs, hl => by
    have hxs : ∀ z ∈ xs, 1 ≤ z := fun z hz ↦ hl z (List.mem_cons_of_mem x hz)
    have ih := suffixRegular_two_iff hxs
    have hj_pos : 1 ≤ (phiAux 2 xs).1 := phiAux_fst_pos hxs
    have hx := hl x List.mem_cons_self
    have hfst : (phiAux 2 (x :: xs)).1 = (phiAux 2 xs).1 + x - 1 := by
      simp only [phiAux_cons, phiStep_def]; split_ifs <;> rfl
    rw [suffixRegular_cons, ih, List.forall_mem_cons, hfst]
    constructor
    · rintro ⟨hxj, hall⟩
      refine ⟨fun h2x ↦ ?_, hall⟩
      have hj_odd : ¬ 2 ∣ (phiAux 2 xs).1 := by
        rcases xs with - | ⟨y, ys⟩
        · simp
        · exact ((suffixRegular_cons 2 y ys).mp (ih.mpr hall)).1
      omega
    · rintro ⟨h2x, hall⟩
      refine ⟨?_, hall⟩
      have hj_odd : ¬ 2 ∣ (phiAux 2 xs).1 := by
        rcases xs with - | ⟨y, ys⟩
        · simp
        · exact ((suffixRegular_cons 2 y ys).mp (ih.mpr hall)).1
      omega

/-- At `m = 2`, `compMRegular n 2 = compNotDvd n 2` (`draft.tex:647-648`). -/
theorem compMRegular_two_eq_compNotDvd (n : ℕ) :
    compMRegular n 2 = compNotDvd n 2 := by
  ext c
  rw [mem_compMRegular, mem_compNotDvd, isMRegular_iff_suffixRegular,
    suffixRegular_two_iff (fun _ hx ↦ c.one_le_blocks hx)]

/-- At `m = 2`, `φ` is the identity map (`draft.tex:647-648`). -/
theorem phi_two_eq_id {n : ℕ} (c : compMRegular n 2) :
    (phi (n := n) (m := 2) (by omega) c).1 = c.1 := by
  have hall : ∀ x ∈ c.1.blocks, ¬ 2 ∣ x := by
    have hc := mem_compMRegular.mp c.2
    rwa [isMRegular_iff_suffixRegular,
      suffixRegular_two_iff (fun _ hx ↦ c.1.one_le_blocks hx)] at hc
  have haux : ∀ l : List ℕ, (∀ x ∈ l, ¬ 2 ∣ x) → (phiAux 2 l).2 = l := by
    intro l hl; induction l with
    | nil => simp
    | cons x xs ih =>
      have hx := hl x List.mem_cons_self
      rw [phiAux_cons, phiStep_def]
      split_ifs
      exact congrArg (x :: ·) (ih fun y hy ↦ hl y (List.mem_cons_of_mem x hy))
  exact Composition.ext (by rw [phi_blocks]; exact haux c.1.blocks hall)

/-- Second proof of Straub's perimeter theorem via `φ = id` at `m = 2` (`draft.tex:647-648`). -/
theorem straub_perimeter_theorem_via_phi (n : ℕ) (hn : 1 ≤ n) :
    (perimOddParts n).card = (perimDistinctParts n).card := by
  rw [← perimRestrictedParts_two_eq_perimOddParts,
    ← perimCountRestricted_two_eq_perimDistinctParts]
  have ePhi : compMRegular n 2 ≃ compNotDvd n 2 :=
    Equiv.subtypeEquivRight fun c ↦ by rw [compMRegular_two_eq_compNotDvd]
  rw [← Fintype.card_coe, ← Fintype.card_coe,
    Fintype.card_congr (perimRestrictedPartsEquivMRegular n 2),
    Fintype.card_congr ePhi,
    Fintype.card_congr (compNotDvdEquivCountRestricted n 2 (by omega) hn)]

end Papers.arxiv_2302_00645
