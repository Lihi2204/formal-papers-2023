module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steven Brown, "Distance between consecutive
   elements of the multiplicative group of integers modulo $n$", arXiv:2311.06873,
   https://arxiv.org/abs/2311.06873v3. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_06873.Defs
public import Papers.arxiv_2311_06873.PrimorialGaps
public import Papers.arxiv_2311_06873.CircleGapSum
public import Papers.arxiv_2311_06873.TableChecks
public import Papers.arxiv_2311_06873.ExtendedChecksBase
public import Papers.arxiv_2311_06873.ExtendedChecksValues
import Papers.arxiv_2311_06873.ExtendedChecksSimd
import Papers.arxiv_2311_06873.ExtendedChecksTrieStep
import Papers.arxiv_2311_06873.ExtendedChecksHist
import Papers.arxiv_2311_06873.ExtendedChecksProj
import Papers.arxiv_2311_06873.ExtendedChecksCrt
import PaperLib.NumberTheory.Jacobsthal.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Full `D = 2..50` Primorial Gap Formulas, Table 1, Appendix A, and Appendix B Verification

Completes the exact verification of all remaining tabulated formulas and values in Steven Brown,
*Distance between consecutive elements of the multiplicative group of integers modulo $n$*
(`arXiv:2311.06873`):

* Soundness of the bit-packed SIMD/trie dynamic programming algorithm:
  `dpEvenGapCoeff a j = evenGapCoeff a j` for all `1 ≤ a` and `j : ℕ`.
* Exact closed-form formulas `gapCountK_22_primorial` through `gapCountK_50_primorial` for all
  primes `p ≥ p★`.
* Full Appendix A verification (`appendixAListings_match_formulas`) for all 23 entries
  `D = 6, 8, ..., 50`, together with vanishing of the coefficient sum for all `3 ≤ a ≤ 25`.
* Exact Table 1 verification for all 15 remaining rows `D = 22, 24, ..., 50` across all 10 prime
  columns `p ∈ {2, 3, 5, 7, 11, 13, 17, 19, 23, 29}` (`table1_rows_22_to_50` and
  `table1_gapCountK_rows_22_to_50`).
* Exact Appendix B `U(41#)` verification for all 25 entries `D = 2, 4, ..., 50`
  (`u41GapCounts_take_25_match_formulas`).

All theorems are verified under standard Lean axioms.
-/

namespace Papers.arxiv_2311_06873

public section

/-! ### 1. Exact equivalence `dpEvenGapCoeff a j = evenGapCoeff a j` -/

private theorem validSplitMasks_lt {a K L q : ℕ} (hKL : K + L = a - 1) :
    ∀ cm ∈ validSplitMasks a (2 ^ K) q, cm.1 < 2 ^ K ∧ cm.2 < 2 ^ L := by
  intro cm hcm
  rw [validSplitMasks_def, List.mem_map] at hcm
  rcases hcm with ⟨r, _, rfl⟩
  have hlt : clearedMask a q r < 2 ^ K * 2 ^ L := by
    rw [← Nat.pow_add, hKL]
    exact clearedMask_lt a q r
  exact ⟨Nat.mod_lt _ (Nat.two_pow_pos K), Nat.div_lt_of_lt_mul hlt⟩

private theorem foldStep_spec {a : ℕ} (qs : List ℕ) (hpref : qs <+: oddPrimesLE a) :
    let L := min (a - 1) 14
    let K := (a - 1) - L
    let W := bucketWidth a
    let t := qs.foldl
      (fun st q ↦
        HTrie.step (buildHPlanTree (getBitSpecs L W) K (validSplitMasks a (2 ^ K) q)) 0 st)
      (initHTrie K (1 <<< (W * (2 ^ L - 1))))
    TrieWF L W K t ∧
      trieMass L W K t = totalValidCount a qs ∧
      ∀ hi < 2 ^ K, ∀ lo < 2 ^ L,
        trieGet W K t hi lo = survivingMaskCount a K qs hi lo := by
  let L := min (a - 1) 14
  let K := (a - 1) - L
  let W := bucketWidth a
  have hKL : K + L = a - 1 := by omega
  have hW : 0 < W := by have := twelve_le_bucketWidth a; omega
  induction qs using List.reverseRecOn with
  | nil =>
    dsimp only [List.foldl_nil]
    rcases initHTrie_spec (L := L) (W := W) (K := K) hW with ⟨ht, hmass, hget⟩
    refine ⟨ht, by rw [hmass, totalValidCount_nil], fun hi hhi lo hlo ↦ ?_⟩
    rw [hget hi hhi lo hlo, survivingMaskCount_nil hKL]
    simp only [beq_iff_eq]
  | append_singleton qs q ih =>
    rcases hpref with ⟨tail, htail⟩
    have hpref_qs : qs <+: oddPrimesLE a := ⟨q :: tail, by simpa [List.append_assoc] using htail⟩
    have hpref_app : qs ++ [q] <+: oddPrimesLE a := ⟨tail, htail⟩
    have hnd_all : ((qs ++ [q]) ++ tail).Nodup := htail ▸ oddPrimesLE_nodup a
    have hnd_app : (qs ++ [q]).Nodup := (List.nodup_append.mp hnd_all).1
    have hnd_split := List.nodup_append.mp hnd_app
    have hall : ∀ p ∈ qs ++ [q], 3 ≤ p ∧ p.Prime := fun p hp ↦
      (oddPrimesLE_spec a).2 p (htail ▸ List.mem_append_left tail hp)
    have hqs_p : ∀ p ∈ qs, 3 ≤ p ∧ p.Prime := fun p hp ↦ hall p (List.mem_append_left [q] hp)
    have hqspec : 3 ≤ q ∧ q.Prime := hall q (by simp)
    have hqnot : q ∉ qs := fun hm ↦ hnd_split.2.2 q hm q (by simp) rfl
    rcases ih hpref_qs with ⟨ht, hmass, hget⟩
    have hbound :
        (0 + (validSplitMasks a (2 ^ K) q).length) *
          trieMass L W K (qs.foldl (fun st r ↦ HTrie.step
            (buildHPlanTree (getBitSpecs L W) K (validSplitMasks a (2 ^ K) r)) 0 st)
            (initHTrie K (1 <<< (W * (2 ^ L - 1))))) < 2 ^ W := by
      rw [Nat.zero_add, hmass,
        ← totalValidCount_append_singleton ⟨hnd_split.1, hqs_p⟩ hqspec.1 hqspec.2 hqnot]
      exact totalValidCount_prefix_lt_two_pow_bucketWidth hpref_app
    have hstep := HTrie.step_buildHPlanTree_spec hW ht (validSplitMasks a (2 ^ K) q)
      (validSplitMasks_lt hKL) 0 hbound
    dsimp only at hstep ⊢
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    refine ⟨hstep.1, ?_, fun hi hhi lo hlo ↦ ?_⟩
    · rw [hstep.2.1, Nat.zero_add, hmass,
        ← totalValidCount_append_singleton ⟨hnd_split.1, hqs_p⟩ hqspec.1 hqspec.2 hqnot]
    · rw [hstep.2.2 hi hhi lo hlo, Nat.zero_mul, Nat.zero_add,
        survivingMaskCount_append_singleton hKL ⟨hnd_split.1, hqs_p⟩ hqspec.1 hqspec.2 hqnot]
      refine congrArg List.sum (List.map_congr_left fun cm _ ↦ ?_)
      refine Finset.sum_congr rfl fun hi' hhi' ↦ Finset.sum_congr rfl fun lo' hlo' ↦ ?_
      rw [hget hi' (Finset.mem_range.mp hhi') lo' (Finset.mem_range.mp hlo')]

private theorem list_nat_sum_cast (l : List ℕ) : ((l.sum : ℕ) : ℤ) = (l.map Nat.cast).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih]

private theorem sum_finset_list_map {α ι : Type*} (s : Finset ι) (l : List α)
    (f : ι → α → ℤ) :
    ∑ i ∈ s, (l.map fun x ↦ f i x).sum = (l.map fun x ↦ ∑ i ∈ s, f i x).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]

private theorem sum_ldiff_collapse (K L j cm1 cm2 : ℕ) (f : ℕ → ℕ → ℕ) :
    ∑ hi ∈ Finset.range (2 ^ K), ∑ lo ∈ Finset.range (2 ^ L),
      ((∑ hi' ∈ Finset.range (2 ^ K), ∑ lo' ∈ Finset.range (2 ^ L),
        if Nat.ldiff hi' cm1 == hi ∧ Nat.ldiff lo' cm2 == lo then f hi' lo' else 0 : ℕ) : ℤ) *
        (-1 : ℤ) ^ j * ((popcountNat hi + popcountNat lo).choose j : ℤ) =
    ∑ hi' ∈ Finset.range (2 ^ K), ∑ lo' ∈ Finset.range (2 ^ L),
      (f hi' lo' : ℤ) * (-1 : ℤ) ^ j *
        ((popcountNat (2 ^ L * Nat.ldiff hi' cm1 + Nat.ldiff lo' cm2)).choose j : ℤ) := by
  let g (hi lo hi' lo' : ℕ) : ℤ :=
    if Nat.ldiff hi' cm1 == hi ∧ Nat.ldiff lo' cm2 == lo then
      (f hi' lo' : ℤ) * (-1 : ℤ) ^ j * ((popcountNat hi + popcountNat lo).choose j : ℤ)
    else 0
  have hpush :
      ∑ hi ∈ Finset.range (2 ^ K), ∑ lo ∈ Finset.range (2 ^ L),
        ((∑ hi' ∈ Finset.range (2 ^ K), ∑ lo' ∈ Finset.range (2 ^ L),
          if Nat.ldiff hi' cm1 == hi ∧ Nat.ldiff lo' cm2 == lo then f hi' lo' else 0 : ℕ) : ℤ) *
          (-1 : ℤ) ^ j * ((popcountNat hi + popcountNat lo).choose j : ℤ) =
      ∑ hi ∈ Finset.range (2 ^ K), ∑ lo ∈ Finset.range (2 ^ L),
        ∑ hi' ∈ Finset.range (2 ^ K), ∑ lo' ∈ Finset.range (2 ^ L), g hi lo hi' lo' := by
    refine Finset.sum_congr rfl fun hi _ ↦ Finset.sum_congr rfl fun lo _ ↦ ?_
    simp only [Nat.cast_sum, Finset.sum_mul, g]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
  have hswap :
      ∑ hi ∈ Finset.range (2 ^ K), ∑ lo ∈ Finset.range (2 ^ L),
        ∑ hi' ∈ Finset.range (2 ^ K), ∑ lo' ∈ Finset.range (2 ^ L), g hi lo hi' lo' =
      ∑ hi' ∈ Finset.range (2 ^ K), ∑ lo' ∈ Finset.range (2 ^ L),
        ∑ hi ∈ Finset.range (2 ^ K), ∑ lo ∈ Finset.range (2 ^ L), g hi lo hi' lo' := by
    calc
      _ = ∑ hi ∈ Finset.range (2 ^ K), ∑ hi' ∈ Finset.range (2 ^ K),
            ∑ lo ∈ Finset.range (2 ^ L), ∑ lo' ∈ Finset.range (2 ^ L), g hi lo hi' lo' :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ hi' ∈ Finset.range (2 ^ K), ∑ hi ∈ Finset.range (2 ^ K),
            ∑ lo ∈ Finset.range (2 ^ L), ∑ lo' ∈ Finset.range (2 ^ L), g hi lo hi' lo' :=
          Finset.sum_comm
      _ = ∑ hi' ∈ Finset.range (2 ^ K), ∑ hi ∈ Finset.range (2 ^ K),
            ∑ lo' ∈ Finset.range (2 ^ L), ∑ lo ∈ Finset.range (2 ^ L), g hi lo hi' lo' :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [hpush, hswap]
  refine Finset.sum_congr rfl fun hi' hhi' ↦ Finset.sum_congr rfl fun lo' hlo' ↦ ?_
  have hhi_lt : Nat.ldiff hi' cm1 < 2 ^ K := ldiff_lt_two_pow (Finset.mem_range.mp hhi')
  have hlo_lt : Nat.ldiff lo' cm2 < 2 ^ L := ldiff_lt_two_pow (Finset.mem_range.mp hlo')
  rw [Finset.sum_eq_single (Nat.ldiff hi' cm1)]
  · rw [Finset.sum_eq_single (Nat.ldiff lo' cm2)]
    · simp [g, popcountNat_two_pow_mul_add L _ _ hlo_lt]
    · intro lo _ hne; simp [g, Ne.symm hne]
    · intro hn; exact absurd (Finset.mem_range.mpr hlo_lt) hn
  · intro hi _ hne; exact Finset.sum_eq_zero fun lo _ ↦ by simp [g, Ne.symm hne]
  · intro hn; exact absurd (Finset.mem_range.mpr hhi_lt) hn

/-- Exact correctness of the bit-packed SIMD/trie dynamic programming algorithm:
`dpEvenGapCoeff a j = evenGapCoeff a j` for every `a ≥ 1` and `j : ℕ`. -/
theorem dpEvenGapCoeff_eq_evenGapCoeff {a : ℕ} (ha : 1 ≤ a) (j : ℕ) :
    dpEvenGapCoeff a j = evenGapCoeff a j := by
  by_cases ha1 : a = 1
  · subst ha1; exact dpEvenGapCoeff_one_eq_evenGapCoeff j
  · have ha2 : 2 ≤ a := by omega
    let L := min (a - 1) 14
    let K := (a - 1) - L
    let W := bucketWidth a
    have hKL : K + L = a - 1 := by omega
    cases hrev : (oddPrimesLE a).reverse with
    | nil =>
      have hodd : oddPrimesLE a = [] := List.reverse_eq_nil_iff.mp hrev
      have hpref : ([] : List ℕ) <+: oddPrimesLE a := hodd ▸ List.prefix_rfl
      rcases foldStep_spec (a := a) [] hpref with ⟨ht, hmass, hget⟩
      dsimp only [List.foldl_nil] at ht hmass hget
      have hmass_lt :
          trieMass L W K (initHTrie K (1 <<< (W * (2 ^ L - 1)))) < 2 ^ W := by
        rw [hmass]
        exact totalValidCount_prefix_lt_two_pow_bucketWidth hpref
      rw [dpEvenGapCoeff_of_nil ha hrev rfl ht hmass_lt j,
        evenGapCoeff_eq_sum_survivingMaskCount ha2 hKL, hodd]
      refine Finset.sum_congr rfl fun hi hhi ↦ Finset.sum_congr rfl fun lo hlo ↦ ?_
      rw [hget hi (Finset.mem_range.mp hhi) lo (Finset.mem_range.mp hlo),
        popcountNat_two_pow_mul_add L hi lo (Finset.mem_range.mp hlo)]
    | cons qLast revInit =>
      obtain ⟨happ, hpref, hnd, hpqs, hq3, hqp, hqnot⟩ := oddPrimesLE_reverse_cons_spec hrev
      rcases foldStep_spec (a := a) revInit.reverse hpref with ⟨ht, hmass, hget⟩
      set midT := revInit.reverse.foldl
        (fun st q ↦
          HTrie.step (buildHPlanTree (getBitSpecs L W) K (validSplitMasks a (2 ^ K) q)) 0 st)
        (initHTrie K (1 <<< (W * (2 ^ L - 1))))
      have hmass_lt :
          (validSplitMasks a (2 ^ K) qLast).length * trieMass L W K midT < 2 ^ W := by
        rw [hmass, ← totalValidCount_append_singleton ⟨hnd, hpqs⟩ hq3 hqp hqnot, happ]
        exact totalValidCount_oddPrimesLE_lt_two_pow_bucketWidth a
      rw [dpEvenGapCoeff_of_cons ha hrev rfl ht (validSplitMasks_lt hKL) hmass_lt j,
        evenGapCoeff_eq_sum_survivingMaskCount ha2 hKL, ← happ]
      let splits := validSplitMasks a (2 ^ K) qLast
      let term (hi lo : ℕ) (cm : ℕ × ℕ) : ℤ :=
        ((∑ hi' ∈ Finset.range (2 ^ K), ∑ lo' ∈ Finset.range (2 ^ L),
          if Nat.ldiff hi' cm.1 == hi ∧ Nat.ldiff lo' cm.2 == lo then
            survivingMaskCount a K revInit.reverse hi' lo' else 0 : ℕ) : ℤ) *
          (-1 : ℤ) ^ j * ((popcountNat hi + popcountNat lo).choose j : ℤ)
      symm
      calc
        ∑ hi ∈ Finset.range (2 ^ K), ∑ lo ∈ Finset.range (2 ^ L),
          (survivingMaskCount a K (revInit.reverse ++ [qLast]) hi lo : ℤ) * (-1 : ℤ) ^ j *
            ((popcountNat hi + popcountNat lo).choose j : ℤ)
          = ∑ hi ∈ Finset.range (2 ^ K), ∑ lo ∈ Finset.range (2 ^ L),
              (splits.map (term hi lo)).sum := by
            refine Finset.sum_congr rfl fun hi _ ↦ Finset.sum_congr rfl fun lo _ ↦ ?_
            rw [survivingMaskCount_append_singleton hKL ⟨hnd, hpqs⟩ hq3 hqp hqnot,
              list_nat_sum_cast, List.map_map, List.sum_map_mul_right, List.sum_map_mul_right]
            rfl
        _ = (splits.map fun cm ↦
              ∑ hi ∈ Finset.range (2 ^ K), ∑ lo ∈ Finset.range (2 ^ L), term hi lo cm).sum := by
            rw [Finset.sum_congr rfl fun hi _ ↦ sum_finset_list_map _ splits _,
              sum_finset_list_map _ splits _]
        _ = (splits.map fun cm ↦
              ∑ hi' ∈ Finset.range (2 ^ K), ∑ lo' ∈ Finset.range (2 ^ L),
                (trieGet W K midT hi' lo' : ℤ) * (-1 : ℤ) ^ j *
                  ((popcountNat (2 ^ L * Nat.ldiff hi' cm.1 +
                    Nat.ldiff lo' cm.2)).choose j : ℤ)).sum := by
            refine congrArg List.sum (List.map_congr_left fun cm _ ↦ ?_)
            rw [sum_ldiff_collapse K L j cm.1 cm.2 (survivingMaskCount a K revInit.reverse)]
            refine Finset.sum_congr rfl fun hi' hhi' ↦ Finset.sum_congr rfl fun lo' hlo' ↦ ?_
            rw [hget hi' (Finset.mem_range.mp hhi') lo' (Finset.mem_range.mp hlo')]

/-- Coefficient lookup bridge from any verified `dpEvenGapCoeffs a = cs` list to `evenGapCoeff`. -/
theorem evenGapCoeff_eq_list_of_dp {a : ℕ} {cs : List ℤ} (ha : 1 ≤ a)
    (hdp : dpEvenGapCoeffs a = cs) (j : ℕ) :
    evenGapCoeff a j = cs.getD j 0 := by
  rw [← dpEvenGapCoeff_eq_evenGapCoeff ha j, dpEvenGapCoeff_def, hdp]

/-! ### 2. Explicit closed-form formulas for `D = 22, 24, ..., 50` -/

private theorem filter_prime_Ioc_eq_Icc {a pStar p : ℕ} (hap : a < pStar)
    (hcomp : ∀ r, a < r → r < pStar → ¬ r.Prime) :
    (Finset.Ioc a p).filter Nat.Prime = (Finset.Icc pStar p).filter Nat.Prime := by
  ext q
  simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc]
  exact ⟨fun ⟨⟨haq, hqp⟩, hq⟩ ↦ ⟨⟨by by_contra hlt; exact hcomp q haq (by omega) hq, hqp⟩, hq⟩,
    fun ⟨⟨_, hqp⟩, hq⟩ ↦ ⟨⟨by omega, hqp⟩, hq⟩⟩

private theorem sum_Icc_two_add_one (a : ℕ) (f : ℕ → ℤ) :
    ∑ k ∈ Finset.Icc 2 (a + 1), f k = ∑ j ∈ Finset.range a, f (j + 2) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [show a + 1 + 1 = (a + 1) + 1 from rfl, Finset.sum_Icc_succ_top (by omega), ih,
      Finset.sum_range_succ]

private theorem list_map_sum_eq_sum_range_getD {α : Type*} (d : α) (l : List α) (f : α → ℤ) :
    (l.map f).sum = ∑ j ∈ Finset.range l.length, f (l.getD j d) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, ih, List.length_cons, Finset.sum_range_succ', add_comm]
    simp

private theorem not_prime_of_Ioo {a b : ℕ} (h : ∀ r ∈ Finset.Ioo a b, ¬ r.Prime) :
    ∀ r, a < r → r < b → ¬ r.Prime :=
  fun r h1 h2 ↦ h r (Finset.mem_Ioo.mpr ⟨h1, h2⟩)

private theorem gapCountK_primorial_of_dp {p a pStar : ℕ} (hp : p.Prime)
    (ha : 2 ≤ a) (hap : a < p) (hap' : a < pStar)
    (hcomp : ∀ r ∈ Finset.Ioo a pStar, ¬ r.Prime)
    (csFull : List ℤ) (hdp : dpEvenGapCoeffs a = csFull)
    (pairs : List (ℤ × ℕ)) (hlen : pairs.length ≤ a)
    (hmatch : ∀ j ∈ Finset.range a, csFull.getD j 0 = (pairs.getD j (0, 0)).1)
    (hidx : ∀ j ∈ Finset.range pairs.length, (pairs.getD j (0, 0)).2 = j + 2) :
    (gapCountK (2 * a) (primorial p) : ℤ) =
      (pairs.map fun cb ↦
        cb.1 * ∏ q ∈ (Finset.Icc pStar p).filter Nat.Prime, ((q : ℤ) - cb.2)).sum := by
  rw [gapCountK_primorial_eq_sum hp rfl ha hap,
    filter_prime_Ioc_eq_Icc hap' (not_prime_of_Ioo hcomp),
    sum_Icc_two_add_one, list_map_sum_eq_sum_range_getD (0, 0)]
  have hrew :
      ∑ j ∈ Finset.range a,
          primorialGapCoeff a (j + 2 - 2) (primorial p)
              ({0, ((2 * a : ℕ) : ZMod (primorial p))} : Finset (ZMod (primorial p))) *
            ∏ q ∈ (Finset.Icc pStar p).filter Nat.Prime, ((q : ℤ) - ((j + 2 : ℕ) : ℤ)) =
        ∑ j ∈ Finset.range a,
          (pairs.getD j (0, 0)).1 *
            ∏ q ∈ (Finset.Icc pStar p).filter Nat.Prime, ((q : ℤ) - ((j + 2 : ℕ) : ℤ)) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Nat.add_sub_cancel, primorialGapCoeff_primorial_eq_evenGapCoeff hp rfl ha hap,
      evenGapCoeff_eq_list_of_dp (by omega) hdp j, hmatch j hj]
  rw [hrew]
  symm
  refine Finset.sum_subset_zero_on_sdiff (Finset.range_mono hlen) ?_ fun j hj ↦ by rw [hidx j hj]
  intro j hj
  have hge : pairs.length ≤ j := by
    have := (Finset.mem_sdiff.mp hj).2; rw [Finset.mem_range] at this; omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge, Option.getD_none, zero_mul]

/-- Explicit closed-form formula for `gapCountK 22 (primorial p)` (`p ≥ 13`, Appendix A). -/
theorem gapCountK_22_primorial {p : ℕ} (hp : p.Prime) (hp13 : 13 ≤ p) :
    (gapCountK 22 (primorial p) : ℤ) =
      ([(150, 2), (-504, 3), (632, 4), (-350, 5), (72, 6)].map fun (cb : ℤ × ℕ) ↦
        cb.1 * ∏ q ∈ (Finset.Icc 13 p).filter Nat.Prime, ((q : ℤ) - cb.2)).sum :=
  gapCountK_primorial_of_dp (a := 11) (pStar := 13) hp (by omega) (by omega) (by omega)
    (by decide) _ dpEvenGapCoeffs_11 _ (by decide) (by decide) (by decide)

/-- Explicit closed-form formula for `gapCountK 24 (primorial p)` (`p ≥ 13`, Appendix A). -/
theorem gapCountK_24_primorial {p : ℕ} (hp : p.Prime) (hp13 : 13 ≤ p) :
    (gapCountK 24 (primorial p) : ℤ) =
      ([(270, 2), (-1088, 3), (1738, 4), (-1376, 5), (540, 6), (-84, 7)].map fun (cb : ℤ × ℕ) ↦
        cb.1 * ∏ q ∈ (Finset.Icc 13 p).filter Nat.Prime, ((q : ℤ) - cb.2)).sum :=
  gapCountK_primorial_of_dp (a := 12) (pStar := 13) hp (by omega) (by omega) (by omega)
    (by decide) _ dpEvenGapCoeffs_12 _ (by decide) (by decide) (by decide)

/-- Explicit closed-form formula for `gapCountK 26 (primorial p)` (`p ≥ 17`, Appendix A). -/
theorem gapCountK_26_primorial {p : ℕ} (hp : p.Prime) (hp17 : 17 ≤ p) :
    (gapCountK 26 (primorial p) : ℤ) =
      ([(1620, 2), (-6688, 3), (11090, 4), (-9378, 5), (4224, 6), (-952, 7), (84, 8)].map
        fun (cb : ℤ × ℕ) ↦
          cb.1 * ∏ q ∈ (Finset.Icc 17 p).filter Nat.Prime, ((q : ℤ) - cb.2)).sum :=
  gapCountK_primorial_of_dp (a := 13) (pStar := 17) hp (by omega) (by omega) (by omega)
    (by decide) _ dpEvenGapCoeffs_13 _ (by decide) (by decide) (by decide)

/-- Explicit closed-form formula for `gapCountK 28 (primorial p)` (`p ≥ 17`, Appendix A). -/
theorem gapCountK_28_primorial {p : ℕ} (hp : p.Prime) (hp17 : 17 ≤ p) :
    (gapCountK 28 (primorial p) : ℤ) =
      ([(1782, 2), (-7400, 3), (12312, 4), (-10400, 5), (4634, 6), (-1008, 7), (80, 8)].map
        fun (cb : ℤ × ℕ) ↦
          cb.1 * ∏ q ∈ (Finset.Icc 17 p).filter Nat.Prime, ((q : ℤ) - cb.2)).sum :=
  gapCountK_primorial_of_dp (a := 14) (pStar := 17) hp (by omega) (by omega) (by omega)
    (by decide) _ dpEvenGapCoeffs_14 _ (by decide) (by decide) (by decide)

/-- Explicit closed-form formula for `gapCountK 30 (primorial p)` (`p ≥ 17`, Appendix A). -/
theorem gapCountK_30_primorial {p : ℕ} (hp : p.Prime) (hp17 : 17 ≤ p) :
    (gapCountK 30 (primorial p) : ℤ) =
      ([(3960, 2), (-19312, 3), (38958, 4), (-41768, 5), (25376, 6), (-8570, 7), (1446, 8),
        (-90, 9)].map fun (cb : ℤ × ℕ) ↦
        cb.1 * ∏ q ∈ (Finset.Icc 17 p).filter Nat.Prime, ((q : ℤ) - cb.2)).sum :=
  gapCountK_primorial_of_dp (a := 15) (pStar := 17) hp (by omega) (by omega) (by omega)
    (by decide) _ dpEvenGapCoeffs_15 _ (by decide) (by decide) (by decide)

/-- Explicit closed-form formula for `gapCountK 32 (primorial p)` (`p ≥ 17`, Appendix A). -/
theorem gapCountK_32_primorial {p : ℕ} (hp : p.Prime) (hp17 : 17 ≤ p) :
    (gapCountK 32 (primorial p) : ℤ) =
      ([(1485, 2), (-8128, 3), (18833, 4), (-23992, 5), (18255, 6), (-8428, 7), (2287, 8),
        (-332, 9), (20, 10)].map fun (cb : ℤ × ℕ) ↦
        cb.1 * ∏ q ∈ (Finset.Icc 17 p).filter Nat.Prime, ((q : ℤ) - cb.2)).sum :=
  gapCountK_primorial_of_dp (a := 16) (pStar := 17) hp (by omega) (by omega) (by omega)
    (by decide) _ dpEvenGapCoeffs_16 _ (by decide) (by decide) (by decide)

/-- Explicit closed-form formula for `gapCountK 34 (primorial p)` (`p ≥ 19`, Appendix A). -/
theorem gapCountK_34_primorial {p : ℕ} (hp : p.Prime) (hp19 : 19 ≤ p) :
    (gapCountK 34 (primorial p) : ℤ) =
      ([(23760, 2), (-122400, 3), (265734, 4), (-315120, 5), (220944, 6), (-92466, 7),
        (22120, 8), (-2700, 9), (128, 10)].map fun (cb : ℤ × ℕ) ↦
        cb.1 * ∏ q ∈ (Finset.Icc 19 p).filter Nat.Prime, ((q : ℤ) - cb.2)).sum :=
  gapCountK_primorial_of_dp (a := 17) (pStar := 19) hp (by omega) (by omega) (by omega)
    (by decide) _ dpEvenGapCoeffs_17 _ (by decide) (by decide) (by decide)

/-- Explicit closed-form formula for `gapCountK 36 (primorial p)` (`p ≥ 19`, Appendix A). -/
theorem gapCountK_36_primorial {p : ℕ} (hp : p.Prime) (hp19 : 19 ≤ p) :
    (gapCountK 36 (primorial p) : ℤ) =
      ([(44550, 2), (-248688, 3), (592204, 4), (-783298, 5), (627720, 6), (-311962, 7),
        (94618, 8), (-16604, 9), (1516, 10), (-56, 11)].map fun (cb : ℤ × ℕ) ↦
        cb.1 * ∏ q ∈ (Finset.Icc 19 p).filter Nat.Prime, ((q : ℤ) - cb.2)).sum :=
  gapCountK_primorial_of_dp (a := 18) (pStar := 19) hp (by omega) (by omega) (by omega)
    (by decide) _ dpEvenGapCoeffs_18 _ (by decide) (by decide) (by decide)

/-- Explicit closed-form formula for `gapCountK 38 (primorial p)` (`p ≥ 23`, Appendix A). -/
theorem gapCountK_38_primorial {p : ℕ} (hp : p.Prime) (hp23 : 23 ≤ p) :
    (gapCountK 38 (primorial p) : ℤ) =
      ([(400950, 2), (-2239104, 3), (5333232, 4), (-7045200, 5), (5612012, 6), (-2737436, 7),
        (788592, 8), (-120186, 9), (7140, 10)].map fun (cb : ℤ × ℕ) ↦
        cb.1 * ∏ q ∈ (Finset.Icc 23 p).filter Nat.Prime, ((q : ℤ) - cb.2)).sum :=
  gapCountK_primorial_of_dp (a := 19) (pStar := 23) hp (by omega) (by omega) (by omega)
    (by decide) _ dpEvenGapCoeffs_19 _ (by decide) (by decide) (by decide)

/-- Explicit closed-form formula for `gapCountK 40 (primorial p)` (`p ≥ 23`, Appendix A). -/
theorem gapCountK_40_primorial {p : ℕ} (hp : p.Prime) (hp23 : 23 ≤ p) :
    (gapCountK 40 (primorial p) : ℤ) =
      ([(504900, 2), (-2915840, 3), (7236810, 4), (-10062640, 5), (8559382, 6), (-4558512, 7),
        (1490236, 8), (-279200, 9), (25632, 10), (-768, 11)].map fun (cb : ℤ × ℕ) ↦
        cb.1 * ∏ q ∈ (Finset.Icc 23 p).filter Nat.Prime, ((q : ℤ) - cb.2)).sum :=
  gapCountK_primorial_of_dp (a := 20) (pStar := 23) hp (by omega) (by omega) (by omega)
    (by decide) _ dpEvenGapCoeffs_20 _ (by decide) (by decide) (by decide)

/-- Explicit closed-form formula for `gapCountK 42 (primorial p)` (`p ≥ 23`, Appendix A). -/
theorem gapCountK_42_primorial {p : ℕ} (hp : p.Prime) (hp23 : 23 ≤ p) :
    (gapCountK 42 (primorial p) : ℤ) =
      ([(908820, 2), (-5777920, 3), (16006998, 4), (-25293628, 5), (25040302, 6), (-16042408, 7),
        (6621546, 8), (-1691666, 9), (243872, 10), (-16210, 11), (294, 12)].map
        fun (cb : ℤ × ℕ) ↦
          cb.1 * ∏ q ∈ (Finset.Icc 23 p).filter Nat.Prime, ((q : ℤ) - cb.2)).sum :=
  gapCountK_primorial_of_dp (a := 21) (pStar := 23) hp (by omega) (by omega) (by omega)
    (by decide) _ dpEvenGapCoeffs_21 _ (by decide) (by decide) (by decide)

/-- Explicit closed-form formula for `gapCountK 44 (primorial p)` (`p ≥ 23`, Appendix A). -/
theorem gapCountK_44_primorial {p : ℕ} (hp : p.Prime) (hp23 : 23 ≤ p) :
    (gapCountK 44 (primorial p) : ℤ) =
      ([(420750, 2), (-2834496, 3), (8400816, 4), (-14384852, 5), (15706264, 6), (-11377586, 7),
        (5507072, 8), (-1745434, 9), (342926, 10), (-37092, 11), (1632, 12)].map
        fun (cb : ℤ × ℕ) ↦
          cb.1 * ∏ q ∈ (Finset.Icc 23 p).filter Nat.Prime, ((q : ℤ) - cb.2)).sum :=
  gapCountK_primorial_of_dp (a := 22) (pStar := 23) hp (by omega) (by omega) (by omega)
    (by decide) _ dpEvenGapCoeffs_22 _ (by decide) (by decide) (by decide)

/-- Explicit closed-form formula for `gapCountK 46 (primorial p)` (`p ≥ 29`, Appendix A). -/
theorem gapCountK_46_primorial {p : ℕ} (hp : p.Prime) (hp29 : 29 ≤ p) :
    (gapCountK 46 (primorial p) : ℤ) =
      ([(8330850, 2), (-55372800, 3), (161805900, 4), (-272787560, 5), (292530312, 6),
        (-207276852, 7), (97483328, 8), (-29693850, 9), (5502392, 10), (-541736, 11),
        (20016, 12)].map fun (cb : ℤ × ℕ) ↦
        cb.1 * ∏ q ∈ (Finset.Icc 29 p).filter Nat.Prime, ((q : ℤ) - cb.2)).sum :=
  gapCountK_primorial_of_dp (a := 23) (pStar := 29) hp (by omega) (by omega) (by omega)
    (by decide) _ dpEvenGapCoeffs_23 _ (by decide) (by decide) (by decide)

/-- Explicit closed-form formula for `gapCountK 48 (primorial p)` (`p ≥ 29`, Appendix A). -/
theorem gapCountK_48_primorial {p : ℕ} (hp : p.Prime) (hp29 : 29 ≤ p) :
    (gapCountK 48 (primorial p) : ℤ) =
      ([(15904350, 2), (-110218240, 3), (337714368, 4), (-601500212, 5), (688462352, 6),
        (-528267460, 7), (274911048, 8), (-95882496, 9), (21589178, 10), (-2909644, 11),
        (201728, 12), (-4972, 13)].map fun (cb : ℤ × ℕ) ↦
        cb.1 * ∏ q ∈ (Finset.Icc 29 p).filter Nat.Prime, ((q : ℤ) - cb.2)).sum :=
  gapCountK_primorial_of_dp (a := 24) (pStar := 29) hp (by omega) (by omega) (by omega)
    (by decide) _ dpEvenGapCoeffs_24 _ (by decide) (by decide) (by decide)

/-- Explicit closed-form formula for `gapCountK 50 (primorial p)` (`p ≥ 29`, Appendix A). -/
theorem gapCountK_50_primorial {p : ℕ} (hp : p.Prime) (hp29 : 29 ≤ p) :
    (gapCountK 50 (primorial p) : ℤ) =
      ([(10602900, 2), (-78453760, 3), (259208326, 4), (-503845272, 5), (638819850, 6),
        (-553348174, 7), (333200948, 8), (-139061136, 9), (39323050, 10), (-7178822, 11),
        (771934, 12), (-40444, 13), (600, 14)].map fun (cb : ℤ × ℕ) ↦
        cb.1 * ∏ q ∈ (Finset.Icc 29 p).filter Nat.Prime, ((q : ℤ) - cb.2)).sum :=
  gapCountK_primorial_of_dp (a := 25) (pStar := 29) hp (by omega) (by omega) (by omega)
    (by decide) _ dpEvenGapCoeffs_25 _ (by decide) (by decide) (by decide)

/-! ### 3. Full Appendix A matching and coefficient-sum vanishing (`D = 6..50`) -/

/-- Full Appendix A verification: every one of the 23 entries (`D = 6, 8, ..., 50`) in
`appendixAListings` has the least prime `p★ > D / 2` and matches the exact closed-form
`gapCountK D (primorial p)` formula for every prime `p ≥ p★`. -/
theorem appendixAListings_match_formulas :
    ∀ entry ∈ appendixAListings,
      entry.2.1.Prime ∧ (∀ r, entry.1 / 2 < r → r < entry.2.1 → ¬ r.Prime) ∧
        ∀ p, p.Prime → entry.2.1 ≤ p →
          (gapCountK entry.1 (primorial p) : ℤ) =
            (entry.2.2.map fun cb ↦
              cb.1 * ∏ q ∈ (Finset.Icc entry.2.1 p).filter Nat.Prime, ((q : ℤ) - cb.2)).sum := by
  intro entry hentry
  rw [← List.take_append_drop 8 appendixAListings, List.mem_append] at hentry
  rcases hentry with h8 | hrest
  · exact appendixAListings_take_eight_match_formulas entry h8
  · rw [appendixAListings_def] at hrest
    simp only [List.drop, List.mem_cons, List.not_mem_nil, or_false] at hrest
    rcases hrest with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl <;> dsimp only
    · exact ⟨by decide, not_prime_of_Ioo (by decide), fun _ hp h ↦ gapCountK_22_primorial hp h⟩
    · exact ⟨by decide, not_prime_of_Ioo (by decide), fun _ hp h ↦ gapCountK_24_primorial hp h⟩
    · exact ⟨by decide, not_prime_of_Ioo (by decide), fun _ hp h ↦ gapCountK_26_primorial hp h⟩
    · exact ⟨by decide, not_prime_of_Ioo (by decide), fun _ hp h ↦ gapCountK_28_primorial hp h⟩
    · exact ⟨by decide, not_prime_of_Ioo (by decide), fun _ hp h ↦ gapCountK_30_primorial hp h⟩
    · exact ⟨by decide, not_prime_of_Ioo (by decide), fun _ hp h ↦ gapCountK_32_primorial hp h⟩
    · exact ⟨by decide, not_prime_of_Ioo (by decide), fun _ hp h ↦ gapCountK_34_primorial hp h⟩
    · exact ⟨by decide, not_prime_of_Ioo (by decide), fun _ hp h ↦ gapCountK_36_primorial hp h⟩
    · exact ⟨by decide, not_prime_of_Ioo (by decide), fun _ hp h ↦ gapCountK_38_primorial hp h⟩
    · exact ⟨by decide, not_prime_of_Ioo (by decide), fun _ hp h ↦ gapCountK_40_primorial hp h⟩
    · exact ⟨by decide, not_prime_of_Ioo (by decide), fun _ hp h ↦ gapCountK_42_primorial hp h⟩
    · exact ⟨by decide, not_prime_of_Ioo (by decide), fun _ hp h ↦ gapCountK_44_primorial hp h⟩
    · exact ⟨by decide, not_prime_of_Ioo (by decide), fun _ hp h ↦ gapCountK_46_primorial hp h⟩
    · exact ⟨by decide, not_prime_of_Ioo (by decide), fun _ hp h ↦ gapCountK_48_primorial hp h⟩
    · exact ⟨by decide, not_prime_of_Ioo (by decide), fun _ hp h ↦ gapCountK_50_primorial hp h⟩

/-- Vanishing of the true coefficient sum `∑ k ∈ [2, a + 1], evenGapCoeff a (k - 2)` for all
`3 ≤ a ≤ 25` (`D = 6, 8, ..., 50`). -/
theorem sum_evenGapCoeff_zero_of_three_le_le_twenty_five {a : ℕ} (ha3 : 3 ≤ a) (ha25 : a ≤ 25) :
    ∑ k ∈ Finset.Icc 2 (a + 1), evenGapCoeff a (k - 2) = 0 := by
  by_cases ha16 : a ≤ 16
  · exact sum_evenGapCoeff_zero_of_three_le_le_sixteen ha3 ha16
  · rw [sum_Icc_two_add_one]
    simp_rw [Nat.add_sub_cancel, ← dpEvenGapCoeff_eq_evenGapCoeff (by omega : 1 ≤ a)]
    exact sum_dpEvenGapCoeff_zero_11_to_25 (by omega) ha25

/-- Vanishing of `∑ k ∈ [2, a + 1], primorialGapCoeff a (k - 2) (primorial p) {0, 2 * a}` for all
`3 ≤ a ≤ 25` (`D = 6..50`) and every prime `p > a`. -/
theorem sum_primorialGapCoeff_eq_zero_of_le_fifty {p a : ℕ} (hp : p.Prime)
    (ha3 : 3 ≤ a) (ha25 : a ≤ 25) (hap : a < p) :
    ∑ k ∈ Finset.Icc 2 (a + 1),
      primorialGapCoeff a (k - 2) (primorial p)
        ({0, ((2 * a : ℕ) : ZMod (primorial p))} : Finset (ZMod (primorial p))) = 0 := by
  rw [Finset.sum_congr rfl fun _ _ ↦ primorialGapCoeff_primorial_eq_evenGapCoeff hp rfl
      (by omega) hap,
    sum_evenGapCoeff_zero_of_three_le_le_twenty_five ha3 ha25]

/-- For every `3 ≤ a ≤ 25`, the sub-primorial gap count `arithGapCount (2 * a) (subPrimorial a)`
vanishes. -/
theorem arithGapCount_subPrimorial_eq_zero_of_three_le_le_twenty_five {a : ℕ}
    (ha3 : 3 ≤ a) (ha25 : a ≤ 25) :
    arithGapCount (2 * a) (subPrimorial a) = 0 := by
  apply Nat.cast_injective (R := ℤ)
  rw [← sum_evenGapCoeff_eq_arithGapCount (by omega),
    sum_evenGapCoeff_zero_of_three_le_le_twenty_five ha3 ha25, Nat.cast_zero]

/-! ### 4. Full Table 1 verification for `D = 22, 24, ..., 50` -/

private theorem primes_list_verify :
    Nat.Prime 13 ∧ Nat.Prime 17 ∧ Nat.Prime 19 ∧ Nat.Prime 23 ∧ Nat.Prime 29 ∧ Nat.Prime 41 := by
  decide

private theorem gapCountK_eq_arith_of_ge_seven {p D : ℕ} (hp7 : 7 ≤ p) (hD : D ≤ 50) :
    gapCountK D (primorial p) = arithGapCount D (primorial p) := by
  refine gapCountK_eq_arithGapCount_of_le_half_primorial (by omega) rfl ?_
  have hdvd : 210 ∣ primorial p := (by decide : primorial 7 = 210) ▸ primorial_dvd_primorial hp7
  have hle : 210 ≤ primorial p := Nat.le_of_dvd (primorial_pos p) hdvd
  omega

private theorem arith_of_form {D p pStar val : ℕ} {pairs : List (ℤ × ℕ)}
    (hp7 : 7 ≤ p) (hD : D ≤ 50)
    (hform : (gapCountK D (primorial p) : ℤ) =
      (pairs.map fun cb ↦
        cb.1 * ∏ q ∈ (Finset.Icc pStar p).filter Nat.Prime, ((q : ℤ) - cb.2)).sum)
    (heval : (pairs.map fun cb ↦
      cb.1 * ∏ q ∈ (Finset.Icc pStar p).filter Nat.Prime, ((q : ℤ) - cb.2)).sum = (val : ℤ)) :
    arithGapCount D (primorial p) = val := by
  apply Nat.cast_injective (R := ℤ)
  rw [← gapCountK_eq_arith_of_ge_seven hp7 hD, hform, heval]

private theorem gapK_of_form {D p pStar val : ℕ} {pairs : List (ℤ × ℕ)}
    (hform : (gapCountK D (primorial p) : ℤ) =
      (pairs.map fun cb ↦
        cb.1 * ∏ q ∈ (Finset.Icc pStar p).filter Nat.Prime, ((q : ℤ) - cb.2)).sum)
    (heval : (pairs.map fun cb ↦
      cb.1 * ∏ q ∈ (Finset.Icc pStar p).filter Nat.Prime, ((q : ℤ) - cb.2)).sum = (val : ℤ)) :
    gapCountK D (primorial p) = val := by
  apply Nat.cast_injective (R := ℤ)
  rw [hform, heval]

private theorem totient_prod_primes (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    (∏ p ∈ S, p).totient = ∏ p ∈ S, (p - 1) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert p S hpS ih =>
    have hp : p.Prime := hS p (Finset.mem_insert_self p S)
    have hS' : ∀ q ∈ S, q.Prime := fun q hq ↦ hS q (Finset.mem_insert_of_mem hq)
    have hndvd : ¬ p ∣ ∏ q ∈ S, q := by
      intro hdvd
      obtain ⟨q, hqS, hpq⟩ := hp.prime.dvd_finsetProd_iff id |>.mp hdvd
      exact hpS ((Nat.prime_dvd_prime_iff_eq hp (hS' q hqS)).mp hpq ▸ hqS)
    rw [Finset.prod_insert hpS, Finset.prod_insert hpS,
      Nat.totient_mul (hp.coprime_iff_not_dvd.mpr hndvd), Nat.totient_prime hp, ih hS']

private theorem primorial_seventeen : primorial 17 = 510510 := by
  rw [primorial_eq_prod_primesLE,
    show Nat.primesLE 17 = (Finset.Iic 17).filter Nat.Prime by ext q; simp [Nat.mem_primesLE]]
  decide

private theorem primorial_nineteen : primorial 19 = 9699690 := by
  rw [primorial_eq_prod_primesLE,
    show Nat.primesLE 19 = (Finset.Iic 19).filter Nat.Prime by ext q; simp [Nat.mem_primesLE]]
  decide

private theorem totient_primorial_seventeen : (primorial 17).totient = 92160 := by
  have hprod : primorial 17 = ∏ p ∈ (Finset.Iic 17).filter Nat.Prime, p := by
    rw [← primeFactors_primorial_eq 17, primeFactors_primorial, ← primorial_eq_prod_primesLE]
  rw [hprod, totient_prod_primes _ fun _ hp ↦ (Finset.mem_filter.mp hp).2]
  decide

private theorem totient_primorial_nineteen : (primorial 19).totient = 1658880 := by
  have hprod : primorial 19 = ∏ p ∈ (Finset.Iic 19).filter Nat.Prime, p := by
    rw [← primeFactors_primorial_eq 19, primeFactors_primorial, ← primorial_eq_prod_primesLE]
  rw [hprod, totient_prod_primes _ fun _ hp ↦ (Finset.mem_filter.mp hp).2]
  decide

private theorem arithGapCount_eq_of_eq {D P Q : ℕ} [NeZero P] [NeZero Q] (h : P = Q) :
    arithGapCount D P = arithGapCount D Q := by subst h; congr 1

private theorem arithGapCount_eq_zero_of_totient_saturated {P : ℕ} [NeZero P]
    (hP : 3 ≤ P) (hP2 : 2 ∣ P) (ds : List ℕ) (hnd : ds.Nodup)
    (hS : ∀ d ∈ ds, d ∈ (Finset.Ioo 0 P).filter Even)
    (hsum : (ds.map fun d ↦ arithGapCount d P).sum = P.totient)
    {D : ℕ} (hD : D ∈ (Finset.Ioo 0 P).filter Even) (hDnot : D ∉ ds) :
    arithGapCount D P = 0 := by
  have hsub : ds.toFinset ⊆ (Finset.Ioo 0 P).filter Even :=
    fun d hd ↦ hS d (List.mem_toFinset.mp hd)
  have hsum' : ∑ d ∈ ds.toFinset, arithGapCount d P = P.totient := by
    rw [List.sum_toFinset _ hnd, hsum]
  have hsplit :
      (∑ d ∈ ds.toFinset, arithGapCount d P) +
        ∑ d ∈ ((Finset.Ioo 0 P).filter Even) \ ds.toFinset, arithGapCount d P = P.totient := by
    rw [add_comm, Finset.sum_sdiff hsub, sum_even_arithGapCount_eq_totient hP hP2]
  have hsdiff0 :
      ∑ d ∈ ((Finset.Ioo 0 P).filter Even) \ ds.toFinset, arithGapCount d P = 0 := by omega
  exact Finset.sum_eq_zero_iff.mp hsdiff0 D
    (Finset.mem_sdiff.mpr ⟨hD, fun hm ↦ hDnot (List.mem_toFinset.mp hm)⟩)

private theorem table1_col_sum_le_20 {p idx : ℕ} (hp7 : 7 ≤ p)
    (hp_el : [2, 3, 5, 7, 11, 13, 17, 19, 23, 29][idx]? = some p) :
    ([2, 4, 6, 8, 10, 12, 14, 16, 18, 20].map fun d ↦ arithGapCount d (primorial p)).sum =
      ([1, 1, 3, 15, 135, 1485, 22275, 378675, 7952175, 214708725].getD idx 0) +
      ([0, 1, 3, 15, 135, 1485, 22275, 378675, 7952175, 214708725].getD idx 0) +
      ([0, 0, 2, 14, 142, 1690, 26630, 470630, 10169950, 280323050].getD idx 0) +
      ([0, 0, 0, 2, 28, 394, 6812, 128810, 2918020, 83120450].getD idx 0) +
      ([0, 0, 0, 2, 30, 438, 7734, 148530, 3401790, 97648950].getD idx 0) +
      ([0, 0, 0, 0, 8, 188, 4096, 90124, 2255792, 68713708].getD idx 0) +
      ([0, 0, 0, 0, 2, 58, 1406, 33206, 871318, 27403082].getD idx 0) +
      ([0, 0, 0, 0, 0, 12, 432, 12372, 362376, 12199404].getD idx 0) +
      ([0, 0, 0, 0, 0, 8, 376, 12424, 396872, 14123368].getD idx 0) +
      ([0, 0, 0, 0, 0, 0, 24, 1440, 61560, 2594160].getD idx 0) := by
  have hget (f : ℕ → ℕ) : ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29].map f).getD idx 0 = f p := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, hp_el]; rfl
  rcases table1_rows_2_to_10 with ⟨r2, r4, r6, r8, r10⟩
  rcases table1_rows_12_to_20 with ⟨r12, r14, r16, r18, r20⟩
  have h2 : arithGapCount 2 (primorial p) =
      [1, 1, 3, 15, 135, 1485, 22275, 378675, 7952175, 214708725].getD idx 0 := by
    rw [← gapCountK_eq_arith_of_ge_seven hp7 (by omega),
      ← hget (fun q ↦ gapCountK 2 (primorial q)), r2]
  have ext {D : ℕ} {l : List ℕ}
      (hr : ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29].map fun q ↦ arithGapCount D (primorial q)) = l) :
      arithGapCount D (primorial p) = l.getD idx 0 :=
    (hget (fun q ↦ arithGapCount D (primorial q))).symm.trans (congrArg (·.getD idx 0) hr)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, h2,
    ext r4, ext r6, ext r8, ext r10, ext r12, ext r14, ext r16, ext r18, ext r20]
  omega

private theorem arith_primorial_17_zero {D : ℕ} (hDeven : Even D) (hD28 : 28 ≤ D)
    (hDlt : D < primorial 17) : arithGapCount D (primorial 17) = 0 := by
  have ⟨_, hp17, _, _, _, _⟩ := primes_list_verify
  let ds : List ℕ := [2, 4, 6, 8, 10, 12, 14, 16, 18, 20] ++ [22, 24, 26]
  have hsum : (ds.map fun d ↦ arithGapCount d (primorial 17)).sum = (primorial 17).totient := by
    rw [List.map_append, List.sum_append, table1_col_sum_le_20 (idx := 6) (by omega) rfl,
      totient_primorial_seventeen]
    let f {D pStar pairs val} (hD : D ≤ 50) := arith_of_form (D := D) (p := 17) (pStar := pStar)
      (pairs := pairs) (val := val) (by omega) hD
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      f (val := 78) (by omega) (gapCountK_22_primorial hp17 (by omega)) (by decide),
      f (val := 20) (by omega) (gapCountK_24_primorial hp17 (by omega)) (by decide),
      f (val := 2) (by omega) (gapCountK_26_primorial hp17 (by omega)) (by decide)]; decide
  refine arithGapCount_eq_zero_of_totient_saturated (by rw [primorial_seventeen]; omega)
    (by rw [primorial_seventeen]; decide) ds (by decide) ?_ hsum
    (Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨by omega, hDlt⟩, hDeven⟩) ?_
  · intro d hd; rw [primorial_seventeen, Finset.mem_filter, Finset.mem_Ioo]
    exact (by decide : ∀ d ∈ ds, (0 < d ∧ d < 510510) ∧ Even d) d hd
  · intro hmem; have := (by decide : ∀ d ∈ ds, d ≤ 26) D hmem; omega

private theorem arith_primorial_19_zero {D : ℕ} (hDeven : Even D) (hD36 : 36 ≤ D)
    (hDlt : D < primorial 19) : arithGapCount D (primorial 19) = 0 := by
  have ⟨_, _, hp19, _, _, _⟩ := primes_list_verify
  let ds : List ℕ := [2, 4, 6, 8, 10, 12, 14, 16, 18, 20] ++ [22, 24, 26, 28, 30, 32, 34]
  have hsum : (ds.map fun d ↦ arithGapCount d (primorial 19)).sum = (primorial 19).totient := by
    rw [List.map_append, List.sum_append, table1_col_sum_le_20 (idx := 7) (by omega) rfl,
      totient_primorial_nineteen]
    let f {D pStar pairs val} (hD : D ≤ 50) := arith_of_form (D := D) (p := 19) (pStar := pStar)
      (pairs := pairs) (val := val) (by omega) hD
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      f (val := 2622) (by omega) (gapCountK_22_primorial hp19 (by omega)) (by decide),
      f (val := 1136) (by omega) (gapCountK_24_primorial hp19 (by omega)) (by decide),
      f (val := 142) (by omega) (gapCountK_26_primorial hp19 (by omega)) (by decide),
      f (val := 72) (by omega) (gapCountK_28_primorial hp19 (by omega)) (by decide),
      f (val := 20) (by omega) (gapCountK_30_primorial hp19 (by omega)) (by decide),
      f (val := 0) (by omega) (gapCountK_32_primorial hp19 (by omega)) (by decide),
      f (val := 2) (by omega) (gapCountK_34_primorial hp19 (by omega)) (by decide)]; decide
  refine arithGapCount_eq_zero_of_totient_saturated (by rw [primorial_nineteen]; omega)
    (by rw [primorial_nineteen]; decide) ds (by decide) ?_ hsum
    (Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨by omega, hDlt⟩, hDeven⟩) ?_
  · intro d hd; rw [primorial_nineteen, Finset.mem_filter, Finset.mem_Ioo]
    exact (by decide : ∀ d ∈ ds, (0 < d ∧ d < 9699690) ∧ Even d) d hd
  · intro hmem; have := (by decide : ∀ d ∈ ds, d ≤ 34) D hmem; omega

private theorem arith_primorial_23_zero_of_46_to_50 {a : ℕ} (ha23 : 23 ≤ a) (ha25 : a ≤ 25) :
    arithGapCount (2 * a) (primorial 23) = 0 := by
  have hsub : subPrimorial a = primorial 23 :=
    subPrimorial_eq_primorial_of_greatest_prime ha23 fun r hr hra ↦ by
      by_contra hgt
      rcases show r = 24 ∨ r = 25 by omega with rfl | rfl <;> exact absurd hr (by decide)
  rw [arithGapCount_eq_of_eq hsub.symm]
  exact arithGapCount_subPrimorial_eq_zero_of_three_le_le_twenty_five (by omega) ha25

private theorem table1_row_ge17 {D v17 v19 v23 v29 : ℕ} (hD24 : 24 ≤ D)
    (h17 : arithGapCount D (primorial 17) = v17) (h19 : arithGapCount D (primorial 19) = v19)
    (h23 : arithGapCount D (primorial 23) = v23) (h29 : arithGapCount D (primorial 29) = v29) :
    ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29].map fun p ↦ arithGapCount D (primorial p)) =
      [0, 0, 0, 0, 0, 0, v17, v19, v23, v29] := by
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
  exact ⟨table1_jacobsthal_zero_entries (by omega), table1_jacobsthal_zero_entries (by omega),
    table1_jacobsthal_zero_entries (by omega), table1_jacobsthal_zero_entries (by omega),
    table1_jacobsthal_zero_entries (by omega), table1_jacobsthal_zero_entries (by omega),
    h17, h19, h23, h29⟩

private theorem table1_row_four {D pStar v17 v19 v23 v29 : ℕ} {pairs : List (ℤ × ℕ)}
    (hD24 : 24 ≤ D) (hD50 : D ≤ 50) (hpS : pStar ≤ 17)
    (hform : ∀ {p : ℕ}, p.Prime → pStar ≤ p → (gapCountK D (primorial p) : ℤ) =
      (pairs.map fun cb ↦
        cb.1 * ∏ q ∈ (Finset.Icc pStar p).filter Nat.Prime, ((q : ℤ) - cb.2)).sum)
    (heval : ([17, 19, 23, 29].map fun p ↦ (pairs.map fun cb ↦
      cb.1 * ∏ q ∈ (Finset.Icc pStar p).filter Nat.Prime, ((q : ℤ) - cb.2)).sum) =
      [(v17 : ℤ), v19, v23, v29]) :
    ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29].map fun p ↦ arithGapCount D (primorial p)) =
      [0, 0, 0, 0, 0, 0, v17, v19, v23, v29] := by
  have ⟨_, hp17, hp19, hp23, hp29, _⟩ := primes_list_verify
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at heval
  exact table1_row_ge17 hD24
    (arith_of_form (by omega) hD50 (hform hp17 (by omega)) heval.1)
    (arith_of_form (by omega) hD50 (hform hp19 (by omega)) heval.2.1)
    (arith_of_form (by omega) hD50 (hform hp23 (by omega)) heval.2.2.1)
    (arith_of_form (by omega) hD50 (hform hp29 (by omega)) heval.2.2.2)

private theorem table1_row_two {D pStar v23 v29 : ℕ} {pairs : List (ℤ × ℕ)}
    (hDeven : Even D) (hD36 : 36 ≤ D) (hD50 : D ≤ 50) (hpS : pStar ≤ 23)
    (hform : ∀ {p : ℕ}, p.Prime → pStar ≤ p → (gapCountK D (primorial p) : ℤ) =
      (pairs.map fun cb ↦
        cb.1 * ∏ q ∈ (Finset.Icc pStar p).filter Nat.Prime, ((q : ℤ) - cb.2)).sum)
    (heval : ([23, 29].map fun p ↦ (pairs.map fun cb ↦
      cb.1 * ∏ q ∈ (Finset.Icc pStar p).filter Nat.Prime, ((q : ℤ) - cb.2)).sum) =
      [(v23 : ℤ), v29]) :
    ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29].map fun p ↦ arithGapCount D (primorial p)) =
      [0, 0, 0, 0, 0, 0, 0, 0, v23, v29] := by
  have ⟨_, _, _, hp23, hp29, _⟩ := primes_list_verify
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at heval
  exact table1_row_ge17 (by omega)
    (arith_primorial_17_zero hDeven (by omega) (by rw [primorial_seventeen]; omega))
    (arith_primorial_19_zero hDeven hD36 (by rw [primorial_nineteen]; omega))
    (arith_of_form (by omega) hD50 (hform hp23 (by omega)) heval.1)
    (arith_of_form (by omega) hD50 (hform hp29 (by omega)) heval.2)

private theorem table1_row_one {a v29 : ℕ} (ha23 : 23 ≤ a) (ha25 : a ≤ 25)
    (h29 : arithGapCount (2 * a) (primorial 29) = v29) :
    ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29].map fun p ↦ arithGapCount (2 * a) (primorial p)) =
      [0, 0, 0, 0, 0, 0, 0, 0, 0, v29] :=
  table1_row_ge17 (by omega)
    (arith_primorial_17_zero ⟨a, by omega⟩ (by omega) (by rw [primorial_seventeen]; omega))
    (arith_primorial_19_zero ⟨a, by omega⟩ (by omega) (by rw [primorial_nineteen]; omega))
    (arith_primorial_23_zero_of_46_to_50 ha23 ha25) h29

/-- Exact `Table 1` verification for all 15 remaining rows `D = 22, 24, ..., 50` across all 10
prime columns `p ∈ {2, 3, 5, 7, 11, 13, 17, 19, 23, 29}`. -/
theorem table1_rows_22_to_50 :
    ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29].map fun p ↦ arithGapCount 22 (primorial p)) =
      [0, 0, 0, 0, 0, 2, 78, 2622, 88614, 3324402] ∧
    ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29].map fun p ↦ arithGapCount 24 (primorial p)) =
      [0, 0, 0, 0, 0, 0, 20, 1136, 48868, 2100872] ∧
    ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29].map fun p ↦ arithGapCount 26 (primorial p)) =
      [0, 0, 0, 0, 0, 0, 2, 142, 7682, 386554] ∧
    ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29].map fun p ↦ arithGapCount 28 (primorial p)) =
      [0, 0, 0, 0, 0, 0, 0, 72, 5664, 324792] ∧
    ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29].map fun p ↦ arithGapCount 30 (primorial p)) =
      [0, 0, 0, 0, 0, 0, 0, 20, 2164, 154220] ∧
    ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29].map fun p ↦ arithGapCount 32 (primorial p)) =
      [0, 0, 0, 0, 0, 0, 0, 0, 72, 10128] ∧
    ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29].map fun p ↦ arithGapCount 34 (primorial p)) =
      [0, 0, 0, 0, 0, 0, 0, 2, 198, 15942] ∧
    ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29].map fun p ↦ arithGapCount 36 (primorial p)) =
      [0, 0, 0, 0, 0, 0, 0, 0, 56, 7228] ∧
    ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29].map fun p ↦ arithGapCount 38 (primorial p)) =
      [0, 0, 0, 0, 0, 0, 0, 0, 2, 570] ∧
    ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29].map fun p ↦ arithGapCount 40 (primorial p)) =
      [0, 0, 0, 0, 0, 0, 0, 0, 12, 1464] ∧
    ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29].map fun p ↦ arithGapCount 42 (primorial p)) =
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 272] ∧
    ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29].map fun p ↦ arithGapCount 44 (primorial p)) =
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 12] ∧
    ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29].map fun p ↦ arithGapCount 46 (primorial p)) =
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 2] ∧
    ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29].map fun p ↦ arithGapCount 48 (primorial p)) =
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0] ∧
    ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29].map fun p ↦ arithGapCount 50 (primorial p)) =
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  have ⟨hp13, hp17, hp19, hp23, hp29, _⟩ := primes_list_verify
  refine ⟨?_, table1_row_four (by omega) (by omega) (by omega) gapCountK_24_primorial (by decide),
    table1_row_four (by omega) (by omega) (by omega) gapCountK_26_primorial (by decide),
    table1_row_four (by omega) (by omega) (by omega) gapCountK_28_primorial (by decide),
    table1_row_four (by omega) (by omega) (by omega) gapCountK_30_primorial (by decide),
    table1_row_four (by omega) (by omega) (by omega) gapCountK_32_primorial (by decide), ?_,
    table1_row_two (by decide) (by omega) (by omega) (by omega) gapCountK_36_primorial (by decide),
    table1_row_two (by decide) (by omega) (by omega) (by omega) gapCountK_38_primorial (by decide),
    table1_row_two (by decide) (by omega) (by omega) (by omega) gapCountK_40_primorial (by decide),
    table1_row_two (by decide) (by omega) (by omega) (by omega) gapCountK_42_primorial (by decide),
    table1_row_two (by decide) (by omega) (by omega) (by omega) gapCountK_44_primorial (by decide),
    table1_row_one (a := 23) (by omega) (by omega)
      (arith_of_form (by omega) (by omega) (gapCountK_46_primorial hp29 (by omega)) (by decide)),
    table1_row_one (a := 24) (by omega) (by omega)
      (arith_of_form (by omega) (by omega) (gapCountK_48_primorial hp29 (by omega)) (by decide)),
    table1_row_one (a := 25) (by omega) (by omega)
      (arith_of_form (by omega) (by omega) (gapCountK_50_primorial hp29 (by omega)) (by decide))⟩
  · simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
    exact ⟨table1_jacobsthal_zero_entries (by omega), table1_jacobsthal_zero_entries (by omega),
      table1_jacobsthal_zero_entries (by omega), table1_jacobsthal_zero_entries (by omega),
      table1_jacobsthal_zero_entries (by omega),
      arith_of_form (by omega) (by omega) (gapCountK_22_primorial hp13 (by omega)) (by decide),
      arith_of_form (by omega) (by omega) (gapCountK_22_primorial hp17 (by omega)) (by decide),
      arith_of_form (by omega) (by omega) (gapCountK_22_primorial hp19 (by omega)) (by decide),
      arith_of_form (by omega) (by omega) (gapCountK_22_primorial hp23 (by omega)) (by decide),
      arith_of_form (by omega) (by omega) (gapCountK_22_primorial hp29 (by omega)) (by decide)⟩
  · exact table1_row_ge17 (by omega)
      (arith_primorial_17_zero (by decide) (by omega) (by rw [primorial_seventeen]; omega))
      (arith_of_form (by omega) (by omega) (gapCountK_34_primorial hp19 (by omega)) (by decide))
      (arith_of_form (by omega) (by omega) (gapCountK_34_primorial hp23 (by omega)) (by decide))
      (arith_of_form (by omega) (by omega) (gapCountK_34_primorial hp29 (by omega)) (by decide))

private theorem gapCountK_row_eq_of_arith_row {D : ℕ} (hD : D ≤ 50) {row : List ℕ}
    (h : ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29].map fun p ↦ arithGapCount D (primorial p)) = row) :
    ([7, 11, 13, 17, 19, 23, 29].map fun p ↦ gapCountK D (primorial p)) = row.drop 3 := by
  have hdrop := congrArg (List.drop 3) h
  simp only [List.map_cons, List.drop] at hdrop
  rw [← hdrop]
  exact List.map_congr_left fun p hp ↦
    gapCountK_eq_arith_of_ge_seven ((by decide : ∀ q ∈ [7, 11, 13, 17, 19, 23, 29], 7 ≤ q) p hp) hD

/-- Exact `gapCountK D (primorial p)` Table 1 verification for `D = 22, 24, ..., 50` across all
prime columns `p ∈ {7, 11, 13, 17, 19, 23, 29}` (where `D ≤ primorial p / 2`). -/
theorem table1_gapCountK_rows_22_to_50 :
    ([22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50].map fun D ↦
      [7, 11, 13, 17, 19, 23, 29].map fun p ↦ gapCountK D (primorial p)) =
    [ [0, 0, 2, 78, 2622, 88614, 3324402], [0, 0, 0, 20, 1136, 48868, 2100872],
      [0, 0, 0, 2, 142, 7682, 386554], [0, 0, 0, 0, 72, 5664, 324792],
      [0, 0, 0, 0, 20, 2164, 154220], [0, 0, 0, 0, 0, 72, 10128],
      [0, 0, 0, 0, 2, 198, 15942], [0, 0, 0, 0, 0, 56, 7228],
      [0, 0, 0, 0, 0, 2, 570], [0, 0, 0, 0, 0, 12, 1464],
      [0, 0, 0, 0, 0, 0, 272], [0, 0, 0, 0, 0, 0, 12],
      [0, 0, 0, 0, 0, 0, 2], [0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0] ] := by
  rcases table1_rows_22_to_50 with
    ⟨r22, r24, r26, r28, r30, r32, r34, r36, r38, r40, r42, r44, r46, r48, r50⟩
  let g (D : ℕ) := [7, 11, 13, 17, 19, 23, 29].map fun p ↦ gapCountK D (primorial p)
  change [g 22, g 24, g 26, g 28, g 30, g 32, g 34, g 36, g 38, g 40, g 42, g 44, g 46, g 48,
    g 50] = _
  simp only [List.cons.injEq, and_true]
  exact ⟨gapCountK_row_eq_of_arith_row (by omega) r22, gapCountK_row_eq_of_arith_row (by omega) r24,
    gapCountK_row_eq_of_arith_row (by omega) r26, gapCountK_row_eq_of_arith_row (by omega) r28,
    gapCountK_row_eq_of_arith_row (by omega) r30, gapCountK_row_eq_of_arith_row (by omega) r32,
    gapCountK_row_eq_of_arith_row (by omega) r34, gapCountK_row_eq_of_arith_row (by omega) r36,
    gapCountK_row_eq_of_arith_row (by omega) r38, gapCountK_row_eq_of_arith_row (by omega) r40,
    gapCountK_row_eq_of_arith_row (by omega) r42, gapCountK_row_eq_of_arith_row (by omega) r44,
    gapCountK_row_eq_of_arith_row (by omega) r46, gapCountK_row_eq_of_arith_row (by omega) r48,
    gapCountK_row_eq_of_arith_row (by omega) r50⟩

/-! ### 5. Appendix B `U(41#)` verification for all `D = 2, 4, ..., 50` -/

/-- Exact verification that all 25 entries (`D = 2, 4, ..., 50`) of `u41GapCounts` match
`gapCountK D (primorial 41)`. -/
theorem u41GapCounts_take_25_match_formulas :
    (u41GapCounts.take 25).map Prod.snd =
      ((List.range 25).map fun i ↦ 2 * (i + 1)).map fun D ↦ gapCountK D (primorial 41) := by
  have hp41 : Nat.Prime 41 := primes_list_verify.2.2.2.2.2
  have h15 : ((u41GapCounts.drop 10).take 15).map Prod.snd =
      ([22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50].map
        fun D ↦ gapCountK D (primorial 41)) := by
    rw [u41GapCounts_def]
    simp only [List.drop, List.take, List.map_cons, List.map_nil, List.cons.injEq, and_true]
    exact ⟨(gapK_of_form (gapCountK_22_primorial hp41 (by omega)) (by decide)).symm,
      (gapK_of_form (gapCountK_24_primorial hp41 (by omega)) (by decide)).symm,
      (gapK_of_form (gapCountK_26_primorial hp41 (by omega)) (by decide)).symm,
      (gapK_of_form (gapCountK_28_primorial hp41 (by omega)) (by decide)).symm,
      (gapK_of_form (gapCountK_30_primorial hp41 (by omega)) (by decide)).symm,
      (gapK_of_form (gapCountK_32_primorial hp41 (by omega)) (by decide)).symm,
      (gapK_of_form (gapCountK_34_primorial hp41 (by omega)) (by decide)).symm,
      (gapK_of_form (gapCountK_36_primorial hp41 (by omega)) (by decide)).symm,
      (gapK_of_form (gapCountK_38_primorial hp41 (by omega)) (by decide)).symm,
      (gapK_of_form (gapCountK_40_primorial hp41 (by omega)) (by decide)).symm,
      (gapK_of_form (gapCountK_42_primorial hp41 (by omega)) (by decide)).symm,
      (gapK_of_form (gapCountK_44_primorial hp41 (by omega)) (by decide)).symm,
      (gapK_of_form (gapCountK_46_primorial hp41 (by omega)) (by decide)).symm,
      (gapK_of_form (gapCountK_48_primorial hp41 (by omega)) (by decide)).symm,
      (gapK_of_form (gapCountK_50_primorial hp41 (by omega)) (by decide)).symm⟩
  rw [show u41GapCounts.take 25 = u41GapCounts.take 10 ++ (u41GapCounts.drop 10).take 15 by
        rw [u41GapCounts_def]; rfl,
      show ((List.range 25).map fun i ↦ 2 * (i + 1)) = [2, 4, 6, 8, 10, 12, 14, 16, 18, 20] ++
        [22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50] by decide,
      List.map_append, List.map_append, u41GapCounts_match_formulas, h15]

end

end Papers.arxiv_2311_06873
