module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Aram Berendsohn, László Kozma,
   Michal Opler, "Optimization with pattern-avoiding input", arXiv:2310.04236 (v1),
   https://arxiv.org/abs/2310.04236. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_04236.KServer231Lower
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Offline $k$-Server Lower Bounds, Canonical Grid Twin-Width, and $231$-Avoiding Construction

Formalization of the remaining lower-bound and grid-twin-width results of Berendsohn, Kozma,
and Opler (`arXiv:2310.04236v1`), under standard Lean axioms:

- **Theorem `p:k-server-tww-lb`** (`exists_twinWidth_kServerOpt_ge`): for $1 \le d$, $1 \le k$,
  $t = \lfloor \log_{2d} k \rfloor + 1$, and $(2d^2)^t \le n$, there is a general-position input
  $X \in [0, 1]^n$ of exact twin-width $d$ with
  $\mathrm{OPT}_k(X) \ge \frac{1}{64 d^2 k^3} n^{1/t}$.
- **Lemma 2 (`lem:canonical-grid-tww`)** (`permTwinWidth_canonicalGridPerm_le_left`,
  `permTwinWidth_canonicalGridPerm_eq`): the canonical $k \times \ell$ grid permutation has
  exact twin-width $\min(k, \ell)$.
- **Corollary `p:k-server-tww-conseq`** (`exists_pattern_kServerOpt_ge_loglog`): for $2 \le d$,
  $2(d - 1) \le k$, and sufficiently large $n$, there is a permutation $\pi$ of size $d^2$ and a
  $\pi$-avoiding input $X \in [0, 1]^n$ with
  $\mathrm{OPT}_k(X) \ge \frac{1}{64 d^2 k^3} n^{\log \log c_\pi / (16 \log k)}$.
- **Section 6.2.2 (`sec:k-server-231-lb`)**: the $231$-avoiding recursive construction
  `kServer231Step`, `kServer231Seq`, **Lemma `p:k-server-231-constr`**
  (`kServerOpt_kServer231Seq_ge`), and **Theorem `p:k-server-312-lb`**
  (`exists_avoids231_kServerOpt_ge`, `exists_avoids213_kServerOpt_ge`,
  `exists_avoids132_kServerOpt_ge`, `exists_avoids312_kServerOpt_ge`).
-/

public section

namespace Papers.arxiv_2310_04236

/-! ### 1. Theorem `p:k-server-tww-lb` -/

private theorem scheduleCost_prefix_le {k L n : ℕ} (hLn : L ≤ n)
    {X₀ : Fin L → ℝ} {X : Fin n → ℝ}
    (hpref : ∀ r : Fin L, X ⟨r.val, lt_of_lt_of_le r.isLt hLn⟩ = X₀ r)
    {init : Fin k → ℝ} {p : Fin (n + 1) → Fin k → ℝ}
    (hp : ValidKServerScheduleOn k n 0 1 init X p) :
    ∃ q : Fin (L + 1) → Fin k → ℝ,
      ValidKServerScheduleOn k L 0 1 init X₀ q ∧
      kServerScheduleCost k L q ≤ kServerScheduleCost k n p := by
  let q : Fin (L + 1) → Fin k → ℝ := fun i ↦ p ⟨i.val, by omega⟩
  refine ⟨q, ⟨hp.1, fun i j ↦ hp.2.1 ⟨i.val, by omega⟩ j, fun r ↦ ?_⟩, ?_⟩
  · rcases hp.2.2 ⟨r.val, lt_of_lt_of_le r.isLt hLn⟩ with ⟨srv, hsrv⟩
    have hidx : (⟨r.succ.val, by omega⟩ : Fin (n + 1)) =
        (⟨r.val, lt_of_lt_of_le r.isLt hLn⟩ : Fin n).succ := rfl
    exact ⟨srv, by simpa only [q, hidx, hpref r] using hsrv⟩
  · rw [kServerScheduleCost_def, kServerScheduleCost_def]
    let emb : Fin L → Fin n := fun r ↦ ⟨r.val, lt_of_lt_of_le r.isLt hLn⟩
    have hemb_inj : Function.Injective emb := fun a b h ↦ Fin.ext (congrArg (Fin.val (n := n)) h)
    calc ∑ r : Fin L, ∑ j : Fin k, |q r.succ j - q r.castSucc j|
      _ = ∑ i ∈ Finset.univ.image emb, ∑ j : Fin k, |p i.succ j - p i.castSucc j| := by
          rw [Finset.sum_image (fun _ _ _ _ h ↦ hemb_inj h)]
          exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun j _ ↦ rfl
      _ ≤ ∑ i : Fin n, ∑ j : Fin k, |p i.succ j - p i.castSucc j| :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

/-- **Theorem (`p:k-server-tww-lb`)**: for `1 ≤ d`, `1 ≤ k`,
`t = ⌊log_{2d} k⌋ + 1`, and `(2 * d ^ 2) ^ t ≤ n`, there exists a general-position input
`X : Fin n → ℝ` inside `[0, 1]` of exact twin-width `d` such that
`kServerOpt k n X ≥ (1 / (64 * d ^ 2 * k ^ 3)) * n ^ (1 / t)`. -/
theorem exists_twinWidth_kServerOpt_ge {d k n : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k)
    (hn : (2 * d ^ 2) ^ (Nat.floor (Real.log (k : ℝ) / Real.log (2 * (d : ℝ))) + 1) ≤ n) :
    let t := Nat.floor (Real.log (k : ℝ) / Real.log (2 * (d : ℝ))) + 1
    ∃ X : Fin n → ℝ,
      (∀ i : Fin n, X i ∈ Set.Icc (0 : ℝ) 1) ∧
      InGeneralPositionSeq X ∧
      pointSetTwinWidth (seqToPointSet X) = d ∧
      (1 / (64 * (d : ℝ) ^ 2 * (k : ℝ) ^ 3)) * (n : ℝ) ^ (1 / (t : ℝ)) ≤
        kServerOpt k n X := by
  intro t
  have ht : 1 ≤ t := Nat.succ_le_succ (Nat.zero_le _)
  have h2d_ge2 : (2 : ℝ) ≤ 2 * (d : ℝ) := by
    have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hlog2d_pos : 0 < Real.log (2 * (d : ℝ)) := Real.log_pos (by linarith)
  have hlogk_nonneg : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast hk)
  have hquot_nonneg : 0 ≤ Real.log (k : ℝ) / Real.log (2 * (d : ℝ)) :=
    div_nonneg hlogk_nonneg (le_of_lt hlog2d_pos)
  have hkt : k < (2 * d) ^ t := by
    have hlt_t : Real.log (k : ℝ) / Real.log (2 * (d : ℝ)) < (t : ℝ) := by
      dsimp [t]; push_cast; exact Nat.lt_floor_add_one _
    have hlog_lt : Real.log (k : ℝ) < Real.log (((2 * d : ℕ) ^ t : ℕ) : ℝ) := by
      have h1 : Real.log (k : ℝ) < (t : ℝ) * Real.log (2 * (d : ℝ)) :=
        (div_lt_iff₀ hlog2d_pos).mp hlt_t
      rw [Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, Real.log_pow]
      exact h1
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hpow_pos : (0 : ℝ) < (((2 * d : ℕ) ^ t : ℕ) : ℝ) := by positivity
    exact_mod_cast (Real.log_lt_log_iff hk_pos hpow_pos).mp hlog_lt
  have hpow_le_k : (2 * d) ^ (t - 1) ≤ k := by
    have hfl_le : ((t - 1 : ℕ) : ℝ) ≤ Real.log (k : ℝ) / Real.log (2 * (d : ℝ)) := by
      have hsub : t - 1 = Nat.floor (Real.log (k : ℝ) / Real.log (2 * (d : ℝ))) :=
        Nat.add_sub_cancel _ 1
      rw [hsub]; exact Nat.floor_le hquot_nonneg
    have hlog_le : Real.log (((2 * d : ℕ) ^ (t - 1) : ℕ) : ℝ) ≤ Real.log (k : ℝ) := by
      have h1 : ((t - 1 : ℕ) : ℝ) * Real.log (2 * (d : ℝ)) ≤ Real.log (k : ℝ) :=
        (le_div_iff₀ hlog2d_pos).mp hfl_le
      rw [Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, Real.log_pow]
      exact h1
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hpow_pos : (0 : ℝ) < (((2 * d : ℕ) ^ (t - 1) : ℕ) : ℝ) := by positivity
    exact_mod_cast (Real.log_le_log_iff hpow_pos hk_pos).mp hlog_le
  let F := Nat.floor ((n : ℝ) ^ (1 / (t : ℝ)))
  rcases rpow_one_div_floor_bound (n := n) ht with ⟨hFt_le, hn_lt_F1⟩
  change F ^ t ≤ n at hFt_le
  change (n : ℝ) ^ (1 / (t : ℝ)) < (F : ℝ) + 1 at hn_lt_F1
  have h2d2_le_F : 2 * d ^ 2 ≤ F := by
    have hpow_real : ((2 * d ^ 2 : ℕ) : ℝ) ≤ (n : ℝ) ^ (1 / (t : ℝ)) := by
      have h1 : (((2 * d ^ 2 : ℕ) ^ t : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      have h2 : (((2 * d ^ 2 : ℕ) : ℝ) ^ t) ^ (1 / (t : ℝ)) ≤ (n : ℝ) ^ (1 / (t : ℝ)) :=
        Real.rpow_le_rpow (by positivity) (by simpa [Nat.cast_pow] using h1) (by positivity)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        mul_one_div_cancel (by exact_mod_cast (by omega : t ≠ 0)), Real.rpow_one] at h2
      exact h2
    exact Nat.le_floor hpow_real
  let m := F / (2 * d)
  have hdm : d ≤ m := by
    refine (Nat.le_div_iff_mul_le (by omega : 0 < 2 * d)).mpr ?_
    have : d * (2 * d) = 2 * d ^ 2 := by ring
    omega
  have hm : 1 ≤ m := le_trans hd hdm
  have h2dm_le_F : 2 * d * m ≤ F := Nat.mul_div_le F (2 * d)
  have hLn : (2 * d * m) ^ t ≤ n :=
    le_trans (Nat.pow_le_pow_left h2dm_le_F t) hFt_le
  have hn_pos : 1 ≤ n := le_trans (Nat.one_le_pow t (2 * d * m) (by nlinarith)) hLn
  have hlo_lt : 1 - 1 / (4 * (d : ℝ)) < 1 := by
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    linarith [show (0 : ℝ) < 1 / (4 * (d : ℝ)) by positivity]
  let X₀ := kServerTwwSeq d t m
  let X := padSeqIncreasing X₀ n hLn (1 - 1 / (4 * (d : ℝ))) 1
  refine ⟨X, ?_, ?_, ?_, ?_⟩
  · intro i
    by_cases hi : i.val < (2 * d * m) ^ t
    · have hmem := kServerTwwSeq_mem_Ioo hd hm (t := t) ⟨i.val, hi⟩
      have hval : X i = X₀ ⟨i.val, hi⟩ := padSeqIncreasing_lt X₀ n hLn _ _ ⟨i.val, hi⟩
      rw [hval]; exact ⟨le_of_lt hmem.1, le_of_lt hmem.2⟩
    · have hmem := padSeqIncreasing_tail_mem_Ioo X₀ n hLn hlo_lt hi
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
      have hlo_nonneg : (0 : ℝ) ≤ 1 - 1 / (4 * (d : ℝ)) := by
        have : (1 : ℝ) ≤ 4 * (d : ℝ) := by
          have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
          linarith
        have : 1 / (4 * (d : ℝ)) ≤ 1 := (div_le_one (by positivity)).mpr this
        linarith
      exact ⟨le_trans hlo_nonneg (le_of_lt hmem.1), le_of_lt hmem.2⟩
  · exact padSeqIncreasing_inGeneralPosition n hLn hlo_lt
      (kServerTwwSeq_inGeneralPosition hd hm) (kServerTwwSeq_le_bound hd ht hm)
  · apply le_antisymm
    · exact pointSetTwinWidth_padSeqIncreasing_le n hLn hlo_lt
        (kServerTwwSeq_le_bound hd ht hm) hd hn_pos
        (le_of_eq (pointSetTwinWidth_kServerTwwSeq hd ht hm hdm))
    · rw [← pointSetTwinWidth_kServerTwwSeq hd ht hm hdm]
      exact pointSetTwinWidth_seq_le_of_strictMono_emb
        (Nat.one_le_pow t (2 * d * m) (by nlinarith))
        (padSeqIncreasing_inGeneralPosition n hLn hlo_lt
          (kServerTwwSeq_inGeneralPosition hd hm) (kServerTwwSeq_le_bound hd ht hm))
        (fun r ↦ ⟨r.val, lt_of_lt_of_le r.isLt hLn⟩)
        (fun a b hab ↦ hab)
        (fun r ↦ padSeqIncreasing_lt X₀ n hLn _ _ r)
  · refine le_kServerOpt hk (fun i ↦ ?_) fun p hp ↦ ?_
    · by_cases hi : i.val < (2 * d * m) ^ t
      · have hmem := kServerTwwSeq_mem_Ioo hd hm (t := t) ⟨i.val, hi⟩
        have hval : X i = X₀ ⟨i.val, hi⟩ := padSeqIncreasing_lt X₀ n hLn _ _ ⟨i.val, hi⟩
        rw [hval]; exact ⟨le_of_lt hmem.1, le_of_lt hmem.2⟩
      · have hmem := padSeqIncreasing_tail_mem_Ioo X₀ n hLn hlo_lt hi
        have : (1 : ℝ) ≤ 4 * (d : ℝ) := by
          have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
          linarith
        have : 1 / (4 * (d : ℝ)) ≤ 1 := (div_le_one (by positivity)).mpr this
        exact ⟨by linarith [hmem.1], le_of_lt hmem.2⟩
    · rcases scheduleCost_prefix_le hLn (fun r ↦ padSeqIncreasing_lt X₀ n hLn _ _ r)
        ⟨funext hp.1, hp.2.1, hp.2.2⟩ with ⟨q, hq_valid, hq_le⟩
      have hlb := kServerScheduleCost_kServerTwwSeq_ge hd ht hm hk hkt hq_valid
      have h8d_le : (((8 * d : ℕ) ^ t : ℕ) : ℝ) ≤ 8 * (d : ℝ) * (k : ℝ) ^ 3 := by
        have hnat : (8 * d) ^ t ≤ 8 * d * k ^ 3 := by
          have h4_le : 4 ^ (t - 1) ≤ ((2 * d) ^ (t - 1)) ^ 2 := by
            rw [← pow_mul, Nat.mul_comm (t - 1) 2, pow_mul]
            exact Nat.pow_le_pow_left (by nlinarith : 4 ≤ (2 * d) ^ 2) (t - 1)
          have h4k2 : 4 ^ (t - 1) ≤ k ^ 2 :=
            le_trans h4_le (Nat.pow_le_pow_left hpow_le_k 2)
          have hpow_split : (8 * d) ^ t = 8 * d * (4 ^ (t - 1) * (2 * d) ^ (t - 1)) := by
            have ht1 : t = (t - 1) + 1 := (Nat.sub_add_cancel ht).symm
            conv_lhs => rw [ht1, pow_succ, Nat.mul_comm]
            rw [← mul_pow, show 4 * (2 * d) = 8 * d by ring]
          rw [hpow_split]
          have hmul : 4 ^ (t - 1) * (2 * d) ^ (t - 1) ≤ k ^ 3 := by
            calc 4 ^ (t - 1) * (2 * d) ^ (t - 1) ≤ k ^ 2 * k :=
                  Nat.mul_le_mul h4k2 hpow_le_k
              _ = k ^ 3 := by ring
          exact Nat.mul_le_mul_left (8 * d) hmul
        exact_mod_cast hnat
      have hF_le_4dm : (F : ℝ) ≤ 4 * (d : ℝ) * (m : ℝ) := by
        have hnat : F ≤ 4 * d * m := by
          have hdiv := Nat.div_add_mod F (2 * d)
          have hmod : F % (2 * d) < 2 * d := Nat.mod_lt F (by omega)
          have hm1 : 2 * d * 1 ≤ 2 * d * m := Nat.mul_le_mul_left (2 * d) hm
          dsimp [m] at hm1 ⊢; nlinarith
        exact_mod_cast hnat
      have hrpow_le_2F : (n : ℝ) ^ (1 / (t : ℝ)) ≤ 2 * (F : ℝ) := by
        have hF1 : (1 : ℝ) ≤ (F : ℝ) := by exact_mod_cast (by nlinarith : 1 ≤ F)
        linarith
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
      have hstep1 : (m : ℝ) / (8 * (d : ℝ) * (k : ℝ) ^ 3) ≤
          (m : ℝ) / (((8 * d : ℕ) ^ t : ℕ) : ℝ) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg m) (by positivity) h8d_le
      have hstep2 : (1 / (64 * (d : ℝ) ^ 2 * (k : ℝ) ^ 3)) * (n : ℝ) ^ (1 / (t : ℝ)) ≤
          (m : ℝ) / (8 * (d : ℝ) * (k : ℝ) ^ 3) := by
        have hden : (0 : ℝ) < 64 * (d : ℝ) ^ 2 * (k : ℝ) ^ 3 := by positivity
        rw [one_div_mul_eq_div, div_le_div_iff₀ hden (by positivity)]
        have hrpow_le_8dm : (n : ℝ) ^ (1 / (t : ℝ)) ≤ 8 * (d : ℝ) * (m : ℝ) := by linarith
        have hpos_fac : (0 : ℝ) < 8 * (d : ℝ) * (k : ℝ) ^ 3 := by positivity
        nlinarith
      exact le_trans hstep2 (le_trans hstep1 (le_trans hlb hq_le))

/-! ### 2. Lemma 2 (`lem:canonical-grid-tww`): Exact Twin-Width of Canonical Grid Permutations -/

/-- Upper bound of **Lemma 2 (`lem:canonical-grid-tww`)**: for `1 ≤ k` and `1 ≤ ℓ`, the
canonical `k × ℓ` grid permutation has twin-width at most `k`. -/
theorem permTwinWidth_canonicalGridPerm_le_left {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) :
    permTwinWidth (canonicalGridPerm k ℓ) ≤ k := by
  classical
  set P := permPointSet (canonicalGridPerm k ℓ)
  have hPne : P.Nonempty := by
    rw [← Finset.card_pos, card_permPointSet]; exact Nat.mul_pos hk hℓ
  have hPeq : P = (Finset.univ : Finset (Fin k × Fin ℓ)).image
      fun p ↦ canonicalGridPoint p.1 p.2 := permPointSet_canonicalGridPerm_eq k ℓ
  let colPts : ℕ → Fin k → Finset Point2 := fun s i ↦
    (Finset.univ.filter fun j : Fin ℓ ↦ j.val * k + i.val < s).image (canonicalGridPoint i)
  have hcol_ne : ∀ {s : ℕ}, k ≤ s → ∀ i : Fin k, (colPts s i).Nonempty := fun hs i ↦
    ⟨canonicalGridPoint i ⟨0, hℓ⟩, Finset.mem_image_of_mem _
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := i.isLt; simp; omega⟩)⟩
  let colRect : (s : ℕ) → k ≤ s → Fin k → AxisRect := fun s hs i ↦
    AxisRect.bbox (colPts s i) (hcol_ne hs i)
  have hcol_xBounds : ∀ (s : ℕ) (hs : k ≤ s) (i : Fin k),
      ((i.val * ℓ : ℕ) : ℝ) + 1 ≤ (colRect s hs i).xMin ∧
        (colRect s hs i).xMax ≤ ((i.val * ℓ + (ℓ - 1) : ℕ) : ℝ) + 1 := by
    intro s hs i
    refine ⟨?_, ?_⟩
    · rw [AxisRect.bbox_xMin, Finset.le_inf'_iff (hcol_ne hs i)]
      intro p hp; rcases Finset.mem_image.mp hp with ⟨j, _, rfl⟩
      simp only [canonicalGridPoint_xCoord]; norm_cast; omega
    · rw [AxisRect.bbox_xMax, Finset.sup'_le_iff (hcol_ne hs i)]
      intro p hp; rcases Finset.mem_image.mp hp with ⟨j, _, rfl⟩
      simp only [canonicalGridPoint_xCoord]; norm_cast; omega
  have hcol_xDisj : ∀ (s : ℕ) (hs : k ≤ s) {i₁ i₂ : Fin k},
      i₁ < i₂ → (colRect s hs i₁).xMax < (colRect s hs i₂).xMin := by
    intro s hs i₁ i₂ hlt
    have h1 := (hcol_xBounds s hs i₁).2
    have h2 := (hcol_xBounds s hs i₂).1
    have hstep : i₁.val * ℓ + (ℓ - 1) < i₂.val * ℓ := by
      have hm1 : (i₁.val + 1) * ℓ ≤ i₂.val * ℓ := Nat.mul_le_mul_right ℓ hlt
      have hm2 : (i₁.val + 1) * ℓ = i₁.val * ℓ + ℓ := by ring
      omega
    have hreal : ((i₁.val * ℓ + (ℓ - 1) : ℕ) : ℝ) < ((i₂.val * ℓ : ℕ) : ℝ) := by
      exact_mod_cast hstep
    linarith
  have hcol_inj : ∀ (s : ℕ) (hs : k ≤ s), Function.Injective (colRect s hs) := fun s hs a b h ↦ by
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · have := hcol_xDisj s hs hlt; rw [h] at this; linarith [(colRect s hs b).hx]
    · rfl
    · have := hcol_xDisj s hs hgt; rw [← h] at this; linarith [(colRect s hs a).hx]
  have hcol_hom_sing : ∀ (s : ℕ) (hs : k ≤ s) (i i' : Fin k) (j' : Fin ℓ),
      s ≤ j'.val * k + i'.val →
      (colRect s hs i).IsHomogeneous (AxisRect.singleton (canonicalGridPoint i' j')) := by
    intro s hs i i' j' hge
    rw [AxisRect.IsHomogeneous_def]
    refine ⟨?_, Or.inl ?_⟩
    · by_cases hii : i = i'
      · subst hii; right
        rw [AxisRect.singleton_xMax, AxisRect.bbox_xMin, Finset.lt_inf'_iff (hcol_ne hs i)]
        intro p hp; rcases Finset.mem_image.mp hp with ⟨j, hj, rfl⟩
        have hjlt : j.val * k + i.val < s := (Finset.mem_filter.mp hj).2
        have hjj : j.val < j'.val := by nlinarith
        simp only [canonicalGridPoint_xCoord]; norm_cast
        have := j.isLt; have := j'.isLt; omega
      · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hii) with hlt | hgt
        · left
          refine lt_of_le_of_lt (hcol_xBounds s hs i).2 ?_
          simp only [AxisRect.singleton_xMin, canonicalGridPoint_xCoord]
          have hstep : i.val * ℓ + (ℓ - 1) < i'.val * ℓ + (ℓ - 1 - j'.val) := by
            have hm1 : (i.val + 1) * ℓ ≤ i'.val * ℓ := Nat.mul_le_mul_right ℓ hlt
            have hm2 : (i.val + 1) * ℓ = i.val * ℓ + ℓ := by ring
            omega
          have hreal : ((i.val * ℓ + (ℓ - 1) : ℕ) : ℝ) <
              ((i'.val * ℓ + (ℓ - 1 - j'.val) : ℕ) : ℝ) := by exact_mod_cast hstep
          linarith
        · right
          refine lt_of_lt_of_le ?_ (hcol_xBounds s hs i).1
          simp only [AxisRect.singleton_xMax, canonicalGridPoint_xCoord]
          have hstep : i'.val * ℓ + (ℓ - 1 - j'.val) < i.val * ℓ := by
            have hm1 : (i'.val + 1) * ℓ ≤ i.val * ℓ := Nat.mul_le_mul_right ℓ hgt
            have hm2 : (i'.val + 1) * ℓ = i'.val * ℓ + ℓ := by ring
            have := j'.isLt; omega
          have hreal : ((i'.val * ℓ + (ℓ - 1 - j'.val) : ℕ) : ℝ) <
              ((i.val * ℓ : ℕ) : ℝ) := by exact_mod_cast hstep
          linarith
    · rw [AxisRect.singleton_yMin, AxisRect.bbox_yMax, Finset.sup'_lt_iff (hcol_ne hs i)]
      intro p hp; rcases Finset.mem_image.mp hp with ⟨j, hj, rfl⟩
      have hjlt : j.val * k + i.val < s := (Finset.mem_filter.mp hj).2
      simp only [canonicalGridPoint_yCoord]; norm_cast; omega
  have hsing_hom : ∀ {p₁ p₂ : Fin k × Fin ℓ}, p₁ ≠ p₂ →
      (AxisRect.singleton (canonicalGridPoint p₁.1 p₁.2)).IsHomogeneous
        (AxisRect.singleton (canonicalGridPoint p₂.1 p₂.2)) := by
    intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hne
    have hpt_ne : canonicalGridPoint i₁ j₁ ≠ canonicalGridPoint i₂ j₂ :=
      fun h ↦ hne (canonicalGridPoint_injective h)
    have hgp := inGeneralPosition_permPointSet (canonicalGridPerm k ℓ)
      _ (canonicalGridPoint_mem_permPointSet i₁ j₁)
      _ (canonicalGridPoint_mem_permPointSet i₂ j₂) hpt_ne
    rw [AxisRect.IsHomogeneous_def]
    simp only [AxisRect.singleton_xMin, AxisRect.singleton_xMax,
      AxisRect.singleton_yMin, AxisRect.singleton_yMax]
    exact ⟨lt_or_gt_of_ne hgp.1, lt_or_gt_of_ne hgp.2⟩
  let fam : (s : ℕ) → k ≤ s → Finset AxisRect := fun s hs ↦
    (Finset.univ.image (colRect s hs)) ∪
      ((Finset.univ.filter fun p : Fin k × Fin ℓ ↦ s ≤ p.2.val * k + p.1.val).image
        fun p ↦ AxisRect.singleton (canonicalGridPoint p.1 p.2))
  have hdeg_fam : ∀ (s : ℕ) (hs : k ≤ s) (T : AxisRect) (hT : T ∈ fam s hs),
      (redGraph (fam s hs)).degree ⟨T, hT⟩ < k := by
    intro s hs T hT; rw [redGraph_degree_eq]
    rcases Finset.mem_union.mp hT with hT1 | hT2
    · rcases Finset.mem_image.mp hT1 with ⟨i, _, rfl⟩
      have hsub : ((fam s hs).filter fun U ↦ U ≠ colRect s hs i ∧
            ¬ (colRect s hs i).IsHomogeneous U) ⊆
          (Finset.univ.erase i).image (colRect s hs) := by
        intro U hU; rcases Finset.mem_filter.mp hU with ⟨hUm, hUne, hUnh⟩
        rcases Finset.mem_union.mp hUm with hU1 | hU2
        · rcases Finset.mem_image.mp hU1 with ⟨i', _, rfl⟩
          exact Finset.mem_image_of_mem _ (Finset.mem_erase.mpr
            ⟨fun h ↦ hUne (congrArg (colRect s hs) h), Finset.mem_univ _⟩)
        · rcases Finset.mem_image.mp hU2 with ⟨p, hp, rfl⟩
          exact absurd (hcol_hom_sing s hs i p.1 p.2 (Finset.mem_filter.mp hp).2) hUnh
      have hle := Finset.card_le_card hsub
      have hcard : ((Finset.univ.erase i).image (colRect s hs)).card ≤ k - 1 :=
        le_trans Finset.card_image_le (by
          rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin])
      omega
    · rcases Finset.mem_image.mp hT2 with ⟨p, hp, rfl⟩
      have hpge : s ≤ p.2.val * k + p.1.val := (Finset.mem_filter.mp hp).2
      have hemp : ((fam s hs).filter fun U ↦
          U ≠ AxisRect.singleton (canonicalGridPoint p.1 p.2) ∧
          ¬ (AxisRect.singleton (canonicalGridPoint p.1 p.2)).IsHomogeneous U) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro U hUm ⟨hUne, hUnh⟩
        rcases Finset.mem_union.mp hUm with hU1 | hU2
        · rcases Finset.mem_image.mp hU1 with ⟨i, _, rfl⟩
          exact hUnh (AxisRect.isHomogeneous_symm (hcol_hom_sing s hs i p.1 p.2 hpge))
        · rcases Finset.mem_image.mp hU2 with ⟨q, _, rfl⟩
          exact hUnh (hsing_hom fun h ↦ hUne (by rw [h]))
      rw [hemp, Finset.card_empty]; omega
  have hcol_k_eq : ∀ i : Fin k,
      colRect k le_rfl i = AxisRect.singleton (canonicalGridPoint i ⟨0, hℓ⟩) := fun i ↦ by
    have hpts : colPts k i = {canonicalGridPoint i ⟨0, hℓ⟩} := by
      ext q; simp only [colPts, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_singleton]
      exact ⟨fun ⟨j', hj', hq⟩ ↦ by
          have : j' = ⟨0, hℓ⟩ := Fin.ext (by nlinarith [i.isLt])
          rw [← hq, this],
        fun hq ↦ ⟨⟨0, hℓ⟩, by simp [i.isLt], hq.symm⟩⟩
    exact (AxisRect.bbox_congr hpts (hcol_ne le_rfl i)
      (Finset.singleton_nonempty _)).trans (AxisRect.bbox_singleton _)
  have hinit : P.image AxisRect.singleton = fam k le_rfl := by
    rw [hPeq, Finset.image_image]; ext R
    simp only [fam, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_filter, Function.comp_apply]
    constructor
    · rintro ⟨⟨i, j⟩, rfl⟩
      by_cases hj0 : j.val = 0
      · exact Or.inl ⟨i, by rw [hcol_k_eq i, show (⟨0, hℓ⟩ : Fin ℓ) = j from Fin.ext hj0.symm]⟩
      · have hj1 : 1 ≤ j.val := Nat.pos_of_ne_zero hj0
        exact Or.inr ⟨(i, j), by dsimp only; nlinarith, rfl⟩
    · rintro (⟨i, rfl⟩ | ⟨p, _, rfl⟩)
      · exact ⟨(i, ⟨0, hℓ⟩), (hcol_k_eq i).symm⟩
      · exact ⟨p, rfl⟩
  have hchain : ∀ (t : ℕ) (ht : k + t ≤ k * ℓ),
      MergeChain k (fam k le_rfl) (fam (k + t) (Nat.le_add_right k t)) := by
    intro t; induction t with
    | zero => intro _; exact MergeChain.refl (hdeg_fam k le_rfl)
    | succ t iht =>
      intro ht
      let s := k + t
      have hs : k ≤ s := Nat.le_add_right k t
      have hs1 : k ≤ s + 1 := Nat.le_add_right k (t + 1)
      have hslt : s < k * ℓ := by omega
      let i_s : Fin k := ⟨s % k, Nat.mod_lt s hk⟩
      let j_s : Fin ℓ := ⟨s / k, Nat.div_lt_of_lt_mul (Nat.mul_comm k ℓ ▸ hslt)⟩
      have hs_eq : j_s.val * k + i_s.val = s := by
        dsimp [i_s, j_s]; rw [Nat.mul_comm]; exact Nat.div_add_mod s k
      have hcol_step : ∀ i : Fin k,
          colRect (s + 1) hs1 i = if i = i_s then
            (colRect s hs i_s).merge (AxisRect.singleton (canonicalGridPoint i_s j_s))
          else colRect s hs i := by
        intro i; split_ifs with hii
        · subst hii
          have hpts_u : colPts (s + 1) i_s = colPts s i_s ∪ {canonicalGridPoint i_s j_s} := by
            ext q; simp only [colPts, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
              Finset.mem_univ, true_and, Finset.mem_singleton]
            refine ⟨fun ⟨j, hj, hq⟩ ↦ ?_, ?_⟩
            · by_cases hjeq : j.val * k + i_s.val = s
              · exact Or.inr (by rw [← hq, show j = j_s from Fin.ext (by nlinarith [hs_eq])])
              · exact Or.inl ⟨j, by omega, hq⟩
            · rintro (⟨j, hj, rfl⟩ | rfl)
              · exact ⟨j, by omega, rfl⟩
              · exact ⟨j_s, by omega, rfl⟩
          have hne_u : (colPts s i_s ∪ {canonicalGridPoint i_s j_s}).Nonempty :=
            (hcol_ne hs i_s).mono Finset.subset_union_left
          have h1 := AxisRect.bbox_congr hpts_u (hcol_ne hs1 i_s) hne_u
          rw [AxisRect.bbox_union (hcol_ne hs i_s) (Finset.singleton_nonempty _),
            AxisRect.bbox_singleton] at h1
          exact h1
        · refine AxisRect.bbox_congr ?_ (hcol_ne hs1 i) (hcol_ne hs i)
          ext q; simp only [colPts, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨fun ⟨j, hj, hq⟩ ↦ ⟨j, ?_, hq⟩, fun ⟨j, hj, hq⟩ ↦ ⟨j, by omega, hq⟩⟩
          have hne_s : j.val * k + i.val ≠ s := fun h ↦ by
            have hmod := congrArg (· % k) h
            rw [Nat.mul_comm j.val k, Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt] at hmod
            exact hii (Fin.ext hmod)
          omega
      let A := colRect s hs i_s
      let B := AxisRect.singleton (canonicalGridPoint i_s j_s)
      have hAB : A ≠ B := fun h ↦ by
        have hhom : A.IsHomogeneous B := hcol_hom_sing s hs i_s i_s j_s (le_of_eq hs_eq.symm)
        rw [h] at hhom; exact AxisRect.not_isHomogeneous_self _ hhom
      have hA_mem : A ∈ fam s hs :=
        Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i_s, Finset.mem_univ _, rfl⟩)
      have hB_mem : B ∈ fam s hs :=
        Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨(i_s, j_s), Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_eq hs_eq.symm⟩, rfl⟩)
      have hnext_eq : fam (s + 1) hs1 = insert (A.merge B) ((fam s hs \ {A}) \ {B}) := by
        ext R; simp only [fam, hcol_step, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
          true_and, Finset.mem_filter, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton]
        constructor
        · rintro (⟨i, rfl⟩ | ⟨p, hp, rfl⟩)
          · by_cases hii : i = i_s
            · simp only [hii, ↓reduceIte]; exact Or.inl rfl
            · simp only [hii, ↓reduceIte]; right
              refine ⟨⟨Or.inl ⟨i, rfl⟩, fun h ↦ hii (hcol_inj s hs h)⟩, fun h ↦
                AxisRect.not_isHomogeneous_self _
                  (h ▸ hcol_hom_sing s hs i i_s j_s (le_of_eq hs_eq.symm))⟩
          · right
            refine ⟨⟨Or.inr ⟨p, by omega, rfl⟩, fun h ↦
              AxisRect.not_isHomogeneous_self _
                (h ▸ hcol_hom_sing s hs i_s p.1 p.2 (by omega))⟩, fun h ↦ ?_⟩
            have hp_eq : p = (i_s, j_s) :=
              canonicalGridPoint_injective (AxisRect.singleton_inj.mp h)
            rw [hp_eq] at hp; dsimp only at hp; omega
        · rintro (rfl | ⟨⟨⟨i, rfl⟩ | ⟨p, hp, rfl⟩, hneA⟩, hneB⟩)
          · exact Or.inl ⟨i_s, by simp [A, B]⟩
          · exact Or.inl ⟨i, by simp [show i ≠ i_s from fun h ↦ hneA (congrArg (colRect s hs) h)]⟩
          · have hp_ne : p ≠ (i_s, j_s) := fun h ↦ hneB (by rw [h])
            refine Or.inr ⟨p, ?_, rfl⟩
            by_contra hlt
            have heq : p.2.val * k + p.1.val = s := by omega
            have hmod : p.1.val = i_s.val := by
              have := congrArg (· % k) heq
              rw [Nat.mul_comm p.2.val k, Nat.mul_add_mod, Nat.mod_eq_of_lt p.1.isLt] at this
              exact this
            exact hp_ne (Prod.ext (Fin.ext hmod) (Fin.ext (by nlinarith [hs_eq])))
      have hnot_mem : A.merge B ∉ (fam s hs \ {A}) \ {B} := by
        simp only [fam, Finset.mem_sdiff, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
          true_and, Finset.mem_filter, Finset.mem_singleton]
        rintro ⟨⟨⟨i, heq⟩ | ⟨p, _, heq⟩, hneA⟩, _⟩
        · by_cases hii : i = i_s
          · subst hii; exact hneA heq.symm
          · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hii) with hlt | hgt
            · have := hcol_xDisj s hs hlt; rw [heq, AxisRect.merge_xMax] at this
              linarith [le_max_left A.xMax B.xMax, A.hx]
            · have := hcol_xDisj s hs hgt; rw [heq, AxisRect.merge_xMin] at this
              linarith [min_le_left A.xMin B.xMin, A.hx]
        · have hy : A.yMax < B.yMin := by
            rw [AxisRect.singleton_yMin, AxisRect.bbox_yMax, Finset.sup'_lt_iff (hcol_ne hs i_s)]
            intro q hq; rcases Finset.mem_image.mp hq with ⟨j, hj, rfl⟩
            have hjlt : j.val * k + i_s.val < s := (Finset.mem_filter.mp hj).2
            simp only [canonicalGridPoint_yCoord]; norm_cast; omega
          have h1 : (A.merge B).yMin ≤ A.yMin := min_le_left _ _
          have h2 : B.yMax ≤ (A.merge B).yMax := le_max_right _ _
          have h3 : (AxisRect.singleton (canonicalGridPoint p.1 p.2)).yMin =
              (AxisRect.singleton (canonicalGridPoint p.1 p.2)).yMax := by simp
          rw [heq] at h3; linarith [A.hy, B.hy]
      have hcard_ins : (insert (A.merge B) ((fam s hs \ {A}) \ {B})).card =
          (fam s hs).card - 1 := by
        rw [Finset.card_insert_of_notMem hnot_mem,
          Finset.card_sdiff_of_subset (by simp [hB_mem, hAB.symm]),
          Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hA_mem),
          Finset.card_singleton, Finset.card_singleton]
        have h2 : 2 ≤ (fam s hs).card := Finset.one_lt_card.mpr ⟨_, hA_mem, _, hB_mem, hAB⟩
        omega
      have hstep : MergeChain k (fam s hs) (insert (A.merge B) ((fam s hs \ {A}) \ {B})) :=
        MergeChain.single hA_mem hB_mem hAB hcard_ins
          (hdeg_fam s hs) (hnext_eq ▸ hdeg_fam (s + 1) hs1)
      exact (iht (by omega)).trans (hnext_eq.symm ▸ hstep)
  have hkle : k ≤ k * ℓ := Nat.le_mul_of_pos_right k hℓ
  have h1 := hchain (k * ℓ - k) (by omega)
  have hkl_eq : k + (k * ℓ - k) = k * ℓ := Nat.add_sub_cancel' hkle
  have hfam_end : fam (k + (k * ℓ - k)) (Nat.le_add_right k (k * ℓ - k)) =
      Finset.univ.image (colRect (k + (k * ℓ - k)) (Nat.le_add_right k (k * ℓ - k))) := by
    ext R; simp only [fam, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_filter, or_iff_left_iff_imp]
    rintro ⟨p, hp, _⟩
    have hlt : p.2.val * k + p.1.val < k * ℓ := by nlinarith [p.1.isLt, p.2.isLt]
    omega
  let Rfin : Fin (k - 1 + 1) → AxisRect := fun i ↦
    colRect (k + (k * ℓ - k)) (Nat.le_add_right k (k * ℓ - k)) (i.cast (Nat.sub_add_cancel hk))
  have hRfin_img : Finset.univ.image Rfin =
      Finset.univ.image (colRect (k + (k * ℓ - k)) (Nat.le_add_right k (k * ℓ - k))) := by
    ext R; simp only [Rfin, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨i.cast (Nat.sub_add_cancel hk), hi⟩,
      fun ⟨i, hi⟩ ↦ ⟨i.cast (Nat.sub_add_cancel hk).symm, by simpa using hi⟩⟩
  rcases MergeChain.fold_ordered hk AxisRect.xMin AxisRect.xMax (fun R ↦ R.hx)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (k - 1) Rfin (by omega)
    (fun a b hab ↦ hcol_xDisj _ (Nat.le_add_right k (k * ℓ - k)) hab) with ⟨Rlast, h2⟩
  rw [hRfin_img, ← hfam_end] at h2
  rw [permTwinWidth_def]
  exact ((hinit ▸ h1).trans h2).to_pointSetTwinWidth hPne

private theorem permTwinWidth_canonicalGridPerm_comm {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) :
    permTwinWidth (canonicalGridPerm k ℓ) = permTwinWidth (canonicalGridPerm ℓ k) := by
  classical
  let sw : Point2 → Point2 := fun p ↦ mkPoint2 (yCoord p) (xCoord p)
  let nx : Point2 → Point2 := fun p ↦ mkPoint2 (- xCoord p) (yCoord p)
  let tr : Point2 → Point2 := fun p ↦ mkPoint2 (xCoord p + ((k * ℓ : ℕ) : ℝ) + 1) (yCoord p)
  let Q := ((permPointSet (canonicalGridPerm k ℓ)).image sw).image nx
  have hQne : Q.Nonempty := by
    refine ((?_ : (permPointSet (canonicalGridPerm k ℓ)).Nonempty).image sw).image nx
    rw [← Finset.card_pos, card_permPointSet]; exact Nat.mul_pos hk hℓ
  have himg : Q.image tr = permPointSet (canonicalGridPerm ℓ k) := by
    rw [permPointSet_canonicalGridPerm_eq ℓ k]
    dsimp only [Q]
    rw [permPointSet_canonicalGridPerm_eq k ℓ, Finset.image_image, Finset.image_image,
      Finset.image_image]
    ext q; simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
    constructor
    · rintro ⟨⟨i, j⟩, rfl⟩
      refine ⟨(j.rev, i), ?_⟩
      apply point2_ext
      · simp only [tr, nx, sw, xCoord_mkPoint2, yCoord_mkPoint2, canonicalGridPoint_xCoord,
          canonicalGridPoint_yCoord, Fin.val_rev]
        have hi : i.val < k := i.isLt; have hj : j.val < ℓ := j.isLt
        have hnat : (ℓ - (j.val + 1)) * k + (k - 1 - i.val) + (j.val * k + i.val) + 1 = k * ℓ := by
          have h1 : (ℓ - (j.val + 1)) * k + (j.val + 1) * k = ℓ * k := by
            rw [← Nat.add_mul, Nat.sub_add_cancel hj]
          have h2 : (j.val + 1) * k = j.val * k + k := by ring
          have h3 : k * ℓ = ℓ * k := Nat.mul_comm k ℓ
          omega
        have hreal : (((ℓ - (j.val + 1)) * k + (k - 1 - i.val) : ℕ) : ℝ) +
            ((j.val * k + i.val : ℕ) : ℝ) + 1 = ((k * ℓ : ℕ) : ℝ) := by exact_mod_cast hnat
        linarith
      · simp only [tr, nx, sw, xCoord_mkPoint2, yCoord_mkPoint2, canonicalGridPoint_xCoord,
          canonicalGridPoint_yCoord, Fin.val_rev]
        have hj : j.val < ℓ := j.isLt
        have : ℓ - 1 - j.val = ℓ - (j.val + 1) := by omega
        rw [this]
    · rintro ⟨⟨a, b⟩, rfl⟩
      refine ⟨(b, a.rev), ?_⟩
      apply point2_ext
      · simp only [tr, nx, sw, xCoord_mkPoint2, yCoord_mkPoint2, canonicalGridPoint_xCoord,
          canonicalGridPoint_yCoord, Fin.val_rev]
        have ha : a.val < ℓ := a.isLt; have hb : b.val < k := b.isLt
        have hnat : (a.val * k + (k - 1 - b.val)) +
            ((ℓ - (a.val + 1)) * k + b.val) + 1 = k * ℓ := by
          have h1 : (ℓ - (a.val + 1)) * k + (a.val + 1) * k = ℓ * k := by
            rw [← Nat.add_mul, Nat.sub_add_cancel ha]
          have h2 : (a.val + 1) * k = a.val * k + k := by ring
          have h3 : k * ℓ = ℓ * k := Nat.mul_comm k ℓ
          omega
        have hreal : ((a.val * k + (k - 1 - b.val) : ℕ) : ℝ) +
            (((ℓ - (a.val + 1)) * k + b.val : ℕ) : ℝ) + 1 = ((k * ℓ : ℕ) : ℝ) := by
          exact_mod_cast hnat
        linarith
      · simp only [tr, nx, sw, xCoord_mkPoint2, yCoord_mkPoint2, canonicalGridPoint_xCoord,
          canonicalGridPoint_yCoord, Fin.val_rev]
        have ha : a.val < ℓ := a.isLt
        have : ℓ - 1 - (ℓ - (a.val + 1)) = a.val := by omega
        rw [this]
  rw [permTwinWidth_def, permTwinWidth_def, ← himg]
  rw [pointSetTwinWidth_image_eq_of_coordMono hQne
    (fun p _ q _ ↦ by simp only [tr, xCoord_mkPoint2]; constructor <;> intro h <;> linarith)
    (fun p _ q _ ↦ by simp only [tr, yCoord_mkPoint2])]
  dsimp only [Q]
  rw [pointSetTwinWidth_image_negX, pointSetTwinWidth_image_swap]

/-- **Lemma 2 (`lem:canonical-grid-tww`)**: for `1 ≤ k` and `1 ≤ ℓ`, the canonical `k × ℓ` grid
permutation has exact twin-width `min k ℓ`. -/
theorem permTwinWidth_canonicalGridPerm_eq {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) :
    permTwinWidth (canonicalGridPerm k ℓ) = min k ℓ := by
  refine le_antisymm ?_ (min_le_permTwinWidth_canonicalGridPerm hk hℓ)
  exact le_min (permTwinWidth_canonicalGridPerm_le_left hk hℓ) (by
    rw [permTwinWidth_canonicalGridPerm_comm hk hℓ]
    exact permTwinWidth_canonicalGridPerm_le_left hℓ hk)

/-! ### 3. Corollary `p:k-server-tww-conseq` -/

private theorem permTwinWidth_le_of_seqContainsPattern {n m : ℕ} (hm : 1 ≤ m)
    {X : Fin n → ℝ} (hX_gp : InGeneralPositionSeq X) {π : Equiv.Perm (Fin m)}
    (hcont : SeqContainsPattern X π) :
    permTwinWidth π ≤ pointSetTwinWidth (seqToPointSet X) := by
  classical
  rcases hcont with ⟨ι, hι⟩
  let ptP : Fin m → Point2 := fun r ↦ mkPoint2 ((r : ℝ) + 1) ((π r : ℝ) + 1)
  let ptX : Fin n → Point2 := fun i ↦
    mkPoint2 (((i.val + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) (X i)
  let f : Point2 → Point2 := fun q ↦
    if h : ∃ r : Fin m, ptP r = q then ptX (ι h.choose) else q
  have hf_apply : ∀ r : Fin m, f (ptP r) = ptX (ι r) := fun r ↦ by
    have hex : ∃ u : Fin m, ptP u = ptP r := ⟨r, rfl⟩
    simp only [f, hex, ↓reduceDIte]
    have hx := congrArg xCoord hex.choose_spec
    simp only [ptP, xCoord_mkPoint2, add_left_inj, Nat.cast_inj] at hx
    rw [Fin.ext hx]
  have hPne : (permPointSet π).Nonempty := by
    rw [← Finset.card_pos, card_permPointSet]; exact hm
  have hsub : (permPointSet π).image f ⊆ seqToPointSet X := by
    intro q hq; rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
    rw [permPointSet_def] at hp; rcases Finset.mem_image.mp hp with ⟨r, _, rfl⟩
    change f (ptP r) ∈ seqToPointSet X; rw [hf_apply r, seqToPointSet_def]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hn1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hmono : pointSetTwinWidth ((permPointSet π).image f) = permTwinWidth π := by
    rw [permTwinWidth_def]
    refine pointSetTwinWidth_image_eq_of_coordMono hPne ?_ ?_
    · intro p hp q hq
      rw [permPointSet_def] at hp hq
      rcases Finset.mem_image.mp hp with ⟨r₁, _, rfl⟩
      rcases Finset.mem_image.mp hq with ⟨r₂, _, rfl⟩
      change xCoord (ptP r₁) < xCoord (ptP r₂) ↔ xCoord (f (ptP r₁)) < xCoord (f (ptP r₂))
      rw [hf_apply r₁, hf_apply r₂]
      simp only [ptP, ptX, xCoord_mkPoint2, add_lt_add_iff_right,
        div_lt_div_iff_of_pos_right hn1, Nat.cast_lt]
      exact ⟨fun h ↦ Fin.lt_def.mp (ι.lt_iff_lt.mpr (Fin.lt_def.mpr h)),
        fun h ↦ Fin.lt_def.mp (ι.lt_iff_lt.mp (Fin.lt_def.mpr h))⟩
    · intro p hp q hq
      rw [permPointSet_def] at hp hq
      rcases Finset.mem_image.mp hp with ⟨r₁, _, rfl⟩
      rcases Finset.mem_image.mp hq with ⟨r₂, _, rfl⟩
      change yCoord (ptP r₁) < yCoord (ptP r₂) ↔ yCoord (f (ptP r₁)) < yCoord (f (ptP r₂))
      rw [hf_apply r₁, hf_apply r₂]
      simp only [ptP, ptX, yCoord_mkPoint2, add_lt_add_iff_right, Nat.cast_lt]
      exact (hι r₁ r₂).symm
  rw [← hmono]
  exact pointSetTwinWidth_le_of_subset (inGeneralPosition_seqToPointSet hX_gp) hsub (hPne.image f)

/-- **Corollary (`p:k-server-tww-conseq`)**: for `2 ≤ d`, `2 * (d - 1) ≤ k`, and
`(2 * (d - 1) ^ 2) ^ (⌊log_{2(d-1)} k⌋ + 1) ≤ n`, there exist a permutation `π` of size `d ^ 2`
and a general-position `π`-avoiding input `X : Fin n → ℝ` inside `[0, 1]` such that
`kServerOpt k n X ≥ (1 / (64 * d ^ 2 * k ^ 3)) * n ^ (log (log c_π) / (16 * log k))`. -/
theorem exists_pattern_kServerOpt_ge_loglog {d k n : ℕ} (hd : 2 ≤ d) (hdk : 2 * (d - 1) ≤ k)
    (hn : (2 * (d - 1) ^ 2) ^
      (Nat.floor (Real.log (k : ℝ) / Real.log (2 * ((d - 1 : ℕ) : ℝ))) + 1) ≤ n) :
    ∃ (π : Equiv.Perm (Fin (d * d))) (X : Fin n → ℝ),
      (∀ i : Fin n, X i ∈ Set.Icc (0 : ℝ) 1) ∧
      InGeneralPositionSeq X ∧
      SeqAvoidsPattern X π ∧
      (1 / (64 * (d : ℝ) ^ 2 * (k : ℝ) ^ 3)) *
          (n : ℝ) ^ (Real.log (Real.log π.furediHajnalLimit) / (16 * Real.log (k : ℝ))) ≤
        kServerOpt k n X := by
  have hd1 : 1 ≤ d - 1 := by omega
  have hk2 : 2 ≤ k := by omega
  have hk1 : 1 ≤ k := by omega
  let π : Equiv.Perm (Fin (d * d)) := canonicalGridPerm d d
  let t := Nat.floor (Real.log (k : ℝ) / Real.log (2 * ((d - 1 : ℕ) : ℝ))) + 1
  rcases exists_twinWidth_kServerOpt_ge hd1 hk1 hn with ⟨X, hX01, hX_gp, hXtww, hopt⟩
  refine ⟨π, X, hX01, hX_gp, ?_, ?_⟩
  · intro hcont
    have hle := permTwinWidth_le_of_seqContainsPattern (Nat.mul_pos (by omega) (by omega))
      hX_gp hcont
    rw [permTwinWidth_canonicalGridPerm_eq (by omega) (by omega), min_self, hXtww] at hle
    omega
  · have hdd2 : 2 ≤ d * d := by nlinarith
    have hfh_ge1 : 1 ≤ π.furediHajnalLimit := π.one_le_furediHajnalLimit hdd2
    have hfh_mt : π.furediHajnalLimit ≤
        (2 * ((d * d : ℕ) : ℝ) ^ 4 * (Nat.choose ((d * d) ^ 2) (d * d) : ℝ)) :=
      π.furediHajnalLimit_le_marcus_tardos (by omega)
    have hchoose_le : Nat.choose ((d * d) ^ 2) (d * d) ≤ 2 ^ ((d * d) ^ 2) := by
      rw [← Nat.sum_range_choose]
      exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_range.mpr (by nlinarith : d * d < (d * d) ^ 2 + 1))
    have hd_le_2d : d ≤ 2 ^ d := Nat.le_of_lt Nat.lt_two_pow_self
    have hpow_nat : 2 * (d * d) ^ 4 * Nat.choose ((d * d) ^ 2) (d * d) ≤
        2 ^ (1 + 8 * d + d ^ 4) := by
      have hd8 : (d * d) ^ 4 ≤ 2 ^ (8 * d) := by
        calc (d * d) ^ 4 = d ^ 8 := by ring
          _ ≤ (2 ^ d) ^ 8 := Nat.pow_le_pow_left hd_le_2d 8
          _ = 2 ^ (8 * d) := by rw [← pow_mul, Nat.mul_comm]
      have hdd4 : (d * d) ^ 2 = d ^ 4 := by ring
      calc 2 * (d * d) ^ 4 * Nat.choose ((d * d) ^ 2) (d * d)
        _ ≤ 2 ^ 1 * 2 ^ (8 * d) * 2 ^ (d ^ 4) := by
            rw [pow_one, ← hdd4]; exact Nat.mul_le_mul (Nat.mul_le_mul_left 2 hd8) hchoose_le
        _ = 2 ^ (1 + 8 * d + d ^ 4) := by rw [← pow_add, ← pow_add]
    have hfh_le_pow : π.furediHajnalLimit ≤ (2 : ℝ) ^ (1 + 8 * d + d ^ 4) := by
      refine le_trans hfh_mt ?_; exact_mod_cast hpow_nat
    have hlog2_le1 : Real.log (2 : ℝ) ≤ 1 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have := Real.add_one_le_exp (1 : ℝ); linarith
    have hlog_fh_nonneg : 0 ≤ Real.log π.furediHajnalLimit := Real.log_nonneg hfh_ge1
    have hlog_fh_le : Real.log π.furediHajnalLimit ≤ (2 * ((d - 1 : ℕ) : ℝ)) ^ 8 := by
      have h1 : Real.log π.furediHajnalLimit ≤ ((1 + 8 * d + d ^ 4 : ℕ) : ℝ) * Real.log 2 := by
        have h := Real.log_le_log (lt_of_lt_of_le zero_lt_one hfh_ge1) hfh_le_pow
        rwa [Real.log_pow] at h
      have h2 : ((1 + 8 * d + d ^ 4 : ℕ) : ℝ) * Real.log 2 ≤ ((1 + 8 * d + d ^ 4 : ℕ) : ℝ) :=
        mul_le_of_le_one_right (Nat.cast_nonneg _) hlog2_le1
      have h3_nat : 1 + 8 * d + d ^ 4 ≤ (2 * (d - 1)) ^ 8 := by
        have hd_le_2d1 : d ≤ 2 * (d - 1) := by omega
        have h2d1_ge2 : 2 ≤ 2 * (d - 1) := by omega
        have h4a : d ^ 4 ≤ (2 * (d - 1)) ^ 4 := Nat.pow_le_pow_left hd_le_2d1 4
        have h4b : 16 ≤ (2 * (d - 1)) ^ 4 := by
          calc 16 = 2 ^ 4 := by norm_num
            _ ≤ (2 * (d - 1)) ^ 4 := Nat.pow_le_pow_left h2d1_ge2 4
        have h8 : (2 * (d - 1)) ^ 8 = (2 * (d - 1)) ^ 4 * (2 * (d - 1)) ^ 4 := by ring
        have hd_le_d4 : d ≤ d ^ 4 := by
          have : d * 1 ≤ d * d ^ 3 := Nat.mul_le_mul_left d (Nat.one_le_pow 3 d (by omega))
          linarith [show d * d ^ 3 = d ^ 4 by ring]
        rw [h8]; nlinarith
      have h3 : ((1 + 8 * d + d ^ 4 : ℕ) : ℝ) ≤ (2 * ((d - 1 : ℕ) : ℝ)) ^ 8 := by
        exact_mod_cast h3_nat
      exact le_trans h1 (le_trans h2 h3)
    have h2d1_ge2 : (2 : ℝ) ≤ 2 * ((d - 1 : ℕ) : ℝ) := by
      have : (1 : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := by exact_mod_cast hd1
      linarith
    have hlog2d1_pos : 0 < Real.log (2 * ((d - 1 : ℕ) : ℝ)) := Real.log_pos (by linarith)
    have hlogk_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
    have hloglog_le : Real.log (Real.log π.furediHajnalLimit) ≤
        8 * Real.log (2 * ((d - 1 : ℕ) : ℝ)) := by
      by_cases h0 : Real.log π.furediHajnalLimit = 0
      · rw [h0, Real.log_zero]; linarith
      · have hpos : 0 < Real.log π.furediHajnalLimit :=
          lt_of_le_of_ne hlog_fh_nonneg (Ne.symm h0)
        have h := Real.log_le_log hpos hlog_fh_le
        rwa [Real.log_pow] at h
    have hquot_ge1 : 1 ≤ Real.log (k : ℝ) / Real.log (2 * ((d - 1 : ℕ) : ℝ)) :=
      (one_le_div hlog2d1_pos).mpr (Real.log_le_log (by linarith) (by exact_mod_cast hdk))
    have ht_le : (t : ℝ) ≤ 2 * (Real.log (k : ℝ) / Real.log (2 * ((d - 1 : ℕ) : ℝ))) := by
      have hfl : ((Nat.floor (Real.log (k : ℝ) / Real.log (2 * ((d - 1 : ℕ) : ℝ))) : ℕ) : ℝ) ≤
          Real.log (k : ℝ) / Real.log (2 * ((d - 1 : ℕ) : ℝ)) :=
        Nat.floor_le (by linarith)
      dsimp [t]; push_cast; linarith
    have hexp_le : Real.log (Real.log π.furediHajnalLimit) / (16 * Real.log (k : ℝ)) ≤
        1 / (t : ℝ) := by
      have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
      have h1 : Real.log (Real.log π.furediHajnalLimit) / (16 * Real.log (k : ℝ)) ≤
          Real.log (2 * ((d - 1 : ℕ) : ℝ)) / (2 * Real.log (k : ℝ)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      have h2 : Real.log (2 * ((d - 1 : ℕ) : ℝ)) / (2 * Real.log (k : ℝ)) ≤ 1 / (t : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) ht_pos, one_mul]
        have hmul := mul_le_mul_of_nonneg_left ht_le (le_of_lt hlog2d1_pos)
        have hsimp : Real.log (2 * ((d - 1 : ℕ) : ℝ)) *
            (2 * (Real.log (k : ℝ) / Real.log (2 * ((d - 1 : ℕ) : ℝ)))) = 2 * Real.log (k : ℝ) := by
          field_simp [ne_of_gt hlog2d1_pos]
        linarith
      exact le_trans h1 h2
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
      have h1 : 1 ≤ n := le_trans (Nat.one_le_pow _ _ (by nlinarith)) hn
      exact_mod_cast h1
    have hrpow_le : (n : ℝ) ^ (Real.log (Real.log π.furediHajnalLimit) / (16 * Real.log (k : ℝ))) ≤
        (n : ℝ) ^ (1 / (t : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hn1 hexp_le
    have hcoeff_le : 1 / (64 * (d : ℝ) ^ 2 * (k : ℝ) ^ 3) ≤
        1 / (64 * ((d - 1 : ℕ) : ℝ) ^ 2 * (k : ℝ) ^ 3) := by
      have hd1_pos : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by exact_mod_cast hd1
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
      have hle_d : ((d - 1 : ℕ) : ℝ) ^ 2 ≤ (d : ℝ) ^ 2 :=
        pow_le_pow_left₀ (le_of_lt hd1_pos) (by exact_mod_cast Nat.sub_le d 1) 2
      have hk3_pos : (0 : ℝ) < (k : ℝ) ^ 3 := by positivity
      exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith)
    refine le_trans ?_ hopt
    exact mul_le_mul hcoeff_le hrpow_le (Real.rpow_nonneg (Nat.cast_nonneg n) _) (by positivity)

/-! ### 4. Section 6.2.2 (`sec:k-server-231-lb`): $231$-Avoiding Construction and Lower Bound -/

/-- One recursive inflation step `S'(X, m) = Y_0 ∘ (z_0) ∘ ... ∘ Y_{m-1} ∘ (z_{m-1})` of
Section 6.2.2, with `α = 1 / (4m)`, `Y_i = α i + α X`, and `z_i = 1 - α (i + 1/2)`. -/
noncomputable def kServer231Step (m : ℕ) {L : ℕ} (X : Fin L → ℝ) :
    Fin (m * (L + 1)) → ℝ :=
  fun idx ↦
    let i := idx.val / (L + 1)
    let r := idx.val % (L + 1)
    let α : ℝ := 1 / (4 * (m : ℝ))
    if hr : r < L then α * (i : ℝ) + α * X ⟨r, hr⟩
    else 1 - α * ((i : ℝ) + 1 / 2)

theorem kServer231Step_def (m : ℕ) {L : ℕ} (X : Fin L → ℝ) :
    kServer231Step m X = fun idx ↦
      let i := idx.val / (L + 1)
      let r := idx.val % (L + 1)
      let α : ℝ := 1 / (4 * (m : ℝ))
      if hr : r < L then α * (i : ℝ) + α * X ⟨r, hr⟩
      else 1 - α * ((i : ℝ) + 1 / 2) := by rfl

@[simp]
theorem kServer231Step_apply_block (m : ℕ) {L : ℕ} (X : Fin L → ℝ) (i : Fin m) (r : Fin L) :
    kServer231Step m X ⟨i.val * (L + 1) + r.val, by
      have hi := i.isLt; have hr := r.isLt; nlinarith⟩ =
      (1 / (4 * (m : ℝ))) * (i : ℝ) + (1 / (4 * (m : ℝ))) * X r := by
  have hdiv : (i.val * (L + 1) + r.val) / (L + 1) = i.val := by
    rw [Nat.mul_comm i.val (L + 1), Nat.mul_add_div (Nat.succ_pos L),
      Nat.div_eq_of_lt (Nat.lt_succ_of_lt r.isLt), add_zero]
  have hmod : (i.val * (L + 1) + r.val) % (L + 1) = r.val := by
    rw [Nat.mul_comm i.val (L + 1), Nat.mul_add_mod,
      Nat.mod_eq_of_lt (Nat.lt_succ_of_lt r.isLt)]
  rw [kServer231Step_def]; dsimp only
  simp only [hdiv, hmod, r.isLt, ↓reduceDIte]

@[simp]
theorem kServer231Step_apply_sep (m : ℕ) {L : ℕ} (X : Fin L → ℝ) (i : Fin m) :
    kServer231Step m X ⟨i.val * (L + 1) + L, by have hi := i.isLt; nlinarith⟩ =
      1 - (1 / (4 * (m : ℝ))) * ((i : ℝ) + 1 / 2) := by
  have hdiv : (i.val * (L + 1) + L) / (L + 1) = i.val := by
    rw [Nat.mul_comm i.val (L + 1), Nat.mul_add_div (Nat.succ_pos L),
      Nat.div_eq_of_lt (Nat.lt_succ_self L), add_zero]
  have hmod : (i.val * (L + 1) + L) % (L + 1) = L := by
    rw [Nat.mul_comm i.val (L + 1), Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.lt_succ_self L)]
  rw [kServer231Step_def]; dsimp only
  simp only [hdiv, hmod, lt_irrefl, ↓reduceDIte]

private theorem kServer231Step_bounds {m L : ℕ} (hm : 1 ≤ m) {X : Fin L → ℝ}
    (hX : ∀ r : Fin L, X r ∈ Set.Ioo (0 : ℝ) 1) (idx : Fin (m * (L + 1))) :
    let i := idx.val / (L + 1)
    let r := idx.val % (L + 1)
    let α : ℝ := 1 / (4 * (m : ℝ))
    (r < L → α * (i : ℝ) < kServer231Step m X idx ∧
      kServer231Step m X idx < α * ((i : ℝ) + 1) ∧ kServer231Step m X idx < 1 / 4) ∧
    (¬ r < L → 3 / 4 < kServer231Step m X idx ∧
      kServer231Step m X idx ≤ 1 - 1 / (8 * (m : ℝ))) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hα_pos : (0 : ℝ) < 1 / (4 * (m : ℝ)) := by positivity
  have hi_lt : idx.val / (L + 1) < m :=
    Nat.div_lt_of_lt_mul (by have := idx.isLt; nlinarith)
  have hi_le : ((idx.val / (L + 1) : ℕ) : ℝ) + 1 ≤ (m : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt hi_lt
  have hαm : (1 / (4 * (m : ℝ))) * (m : ℝ) = 1 / 4 := by field_simp [ne_of_gt hm_pos]
  refine ⟨fun hr ↦ ?_, fun hr ↦ ?_⟩
  · rw [kServer231Step_def]; dsimp only; rw [dite_eq_left hr]
    rcases hX ⟨idx.val % (L + 1), hr⟩ with ⟨h0, h1⟩
    have hlt1 : (1 / (4 * (m : ℝ))) * ((idx.val / (L + 1) : ℕ) : ℝ) +
        (1 / (4 * (m : ℝ))) * X ⟨idx.val % (L + 1), hr⟩ <
        (1 / (4 * (m : ℝ))) * (((idx.val / (L + 1) : ℕ) : ℝ) + 1) := by nlinarith
    exact ⟨by nlinarith, hlt1, lt_of_lt_of_le hlt1 (by nlinarith)⟩
  · rw [kServer231Step_def]; dsimp only; rw [dite_eq_right hr]
    have h0 : (0 : ℝ) ≤ ((idx.val / (L + 1) : ℕ) : ℝ) := Nat.cast_nonneg _
    have h8 : (1 / (4 * (m : ℝ))) * (1 / 2) = 1 / (8 * (m : ℝ)) := by ring
    exact ⟨by nlinarith, by nlinarith⟩

private theorem kServer231Step_mem_Ioo_and_le {m L : ℕ} (hm : 1 ≤ m) {X : Fin L → ℝ}
    (hX : ∀ r : Fin L, X r ∈ Set.Ioo (0 : ℝ) 1) (idx : Fin (m * (L + 1))) :
    kServer231Step m X idx ∈ Set.Ioo (0 : ℝ) 1 ∧
      kServer231Step m X idx ≤ 1 - 1 / (8 * (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have h18_lt : 1 / (8 * (m : ℝ)) ≤ 1 / 8 := by
    have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    exact div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
  rcases kServer231Step_bounds hm hX idx with ⟨h1, h2⟩
  by_cases hr : idx.val % (L + 1) < L
  · rcases h1 hr with ⟨ha, _, hc⟩
    have hα0 : (0 : ℝ) ≤ 1 / (4 * (m : ℝ)) * ((idx.val / (L + 1) : ℕ) : ℝ) := by positivity
    exact ⟨⟨lt_of_le_of_lt hα0 ha, by linarith⟩, by linarith⟩
  · rcases h2 hr with ⟨ha, hb⟩
    have hpos : (0 : ℝ) < 1 / (8 * (m : ℝ)) := by positivity
    exact ⟨⟨by linarith, by linarith⟩, hb⟩

private theorem kServer231Step_inGeneralPosition {m L : ℕ} (hm : 1 ≤ m) {X : Fin L → ℝ}
    (hX_gp : InGeneralPositionSeq X) (hX : ∀ r : Fin L, X r ∈ Set.Ioo (0 : ℝ) 1) :
    InGeneralPositionSeq (kServer231Step m X) := by
  intro a b heq
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hα_pos : (0 : ℝ) < 1 / (4 * (m : ℝ)) := by positivity
  rcases kServer231Step_bounds hm hX a with ⟨ha1, ha2⟩
  rcases kServer231Step_bounds hm hX b with ⟨hb1, hb2⟩
  by_cases hra : a.val % (L + 1) < L <;> by_cases hrb : b.val % (L + 1) < L
  · rcases ha1 hra with ⟨ha_lo, ha_hi, _⟩
    rcases hb1 hrb with ⟨hb_lo, hb_hi, _⟩
    have hi_eq : a.val / (L + 1) = b.val / (L + 1) := by
      by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hstep : ((a.val / (L + 1) : ℕ) : ℝ) + 1 ≤ ((b.val / (L + 1) : ℕ) : ℝ) := by
          exact_mod_cast Nat.succ_le_of_lt hlt
        nlinarith
      · have hstep : ((b.val / (L + 1) : ℕ) : ℝ) + 1 ≤ ((a.val / (L + 1) : ℕ) : ℝ) := by
          exact_mod_cast Nat.succ_le_of_lt hgt
        nlinarith
    rw [kServer231Step_def] at heq; dsimp only at heq
    rw [dite_eq_left hra, dite_eq_left hrb, hi_eq] at heq
    have hXeq : X ⟨a.val % (L + 1), hra⟩ = X ⟨b.val % (L + 1), hrb⟩ :=
      mul_left_cancel₀ (ne_of_gt hα_pos) (add_left_cancel heq)
    have hreq : a.val % (L + 1) = b.val % (L + 1) := congrArg Fin.val (hX_gp hXeq)
    have h1 := Nat.div_add_mod a.val (L + 1); have h2 := Nat.div_add_mod b.val (L + 1)
    rw [hi_eq, hreq] at h1; exact Fin.ext (by omega)
  · linarith [(ha1 hra).2.2, (hb2 hrb).1]
  · linarith [(ha2 hra).1, (hb1 hrb).2.2]
  · rw [kServer231Step_def] at heq; dsimp only at heq
    rw [dite_eq_right hra, dite_eq_right hrb] at heq
    have hi_real : ((a.val / (L + 1) : ℕ) : ℝ) = ((b.val / (L + 1) : ℕ) : ℝ) := by
      have := mul_left_cancel₀ (ne_of_gt hα_pos) (by linarith :
        (1 / (4 * (m : ℝ))) * (((a.val / (L + 1) : ℕ) : ℝ) + 1 / 2) =
          (1 / (4 * (m : ℝ))) * (((b.val / (L + 1) : ℕ) : ℝ) + 1 / 2))
      linarith
    have hi_eq : a.val / (L + 1) = b.val / (L + 1) := Nat.cast_injective hi_real
    have ha_mod : a.val % (L + 1) = L := by have := Nat.mod_lt a.val (by omega : 0 < L + 1); omega
    have hb_mod : b.val % (L + 1) = L := by have := Nat.mod_lt b.val (by omega : 0 < L + 1); omega
    have h1 := Nat.div_add_mod a.val (L + 1); have h2 := Nat.div_add_mod b.val (L + 1)
    rw [hi_eq, ha_mod] at h1; rw [hb_mod] at h2; exact Fin.ext (by omega)

private theorem seqAvoidsPattern_kServer231Step {m L : ℕ} (hm : 1 ≤ m) {X : Fin L → ℝ}
    (hX : ∀ r : Fin L, X r ∈ Set.Ioo (0 : ℝ) 1) (hav : SeqAvoidsPattern X pattern231) :
    SeqAvoidsPattern (kServer231Step m X) pattern231 := by
  rintro ⟨ι, hι⟩
  have h01_idx : (ι 0).val < (ι 1).val := ι.lt_iff_lt.mpr (by decide : (0 : Fin 3) < 1)
  have h12_idx : (ι 1).val < (ι 2).val := ι.lt_iff_lt.mpr (by decide : (1 : Fin 3) < 2)
  have hca : kServer231Step m X (ι 2) < kServer231Step m X (ι 0) :=
    (hι 2 0).mpr (by simp)
  have hab : kServer231Step m X (ι 0) < kServer231Step m X (ι 1) :=
    (hι 0 1).mpr (by simp)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hα_pos : (0 : ℝ) < 1 / (4 * (m : ℝ)) := by positivity
  have hno_sep01 : ¬ (¬ (ι 0).val % (L + 1) < L ∧ ¬ (ι 1).val % (L + 1) < L) := by
    rintro ⟨hr0, hr1⟩
    have hm0 : (ι 0).val % (L + 1) = L := by
      have := Nat.mod_lt (ι 0).val (by omega : 0 < L + 1); omega
    have hm1 : (ι 1).val % (L + 1) = L := by
      have := Nat.mod_lt (ι 1).val (by omega : 0 < L + 1); omega
    have hi_lt : (ι 0).val / (L + 1) < (ι 1).val / (L + 1) := by
      have h1 := Nat.div_add_mod (ι 0).val (L + 1); have h2 := Nat.div_add_mod (ι 1).val (L + 1)
      nlinarith
    have hi_real : (((ι 0).val / (L + 1) : ℕ) : ℝ) < (((ι 1).val / (L + 1) : ℕ) : ℝ) := by
      exact_mod_cast hi_lt
    rw [kServer231Step_def] at hab; dsimp only at hab
    rw [dite_eq_right hr0, dite_eq_right hr1] at hab
    nlinarith
  have hr0 : (ι 0).val % (L + 1) < L := by
    by_contra hnot
    have ha34 := (kServer231Step_bounds hm hX (ι 0)).2 hnot
    have hr1 : ¬ (ι 1).val % (L + 1) < L := fun h ↦ by
      linarith [ha34.1, ((kServer231Step_bounds hm hX (ι 1)).1 h).2.2]
    exact hno_sep01 ⟨hnot, hr1⟩
  have hr2 : (ι 2).val % (L + 1) < L := by
    by_contra hnot
    linarith [((kServer231Step_bounds hm hX (ι 2)).2 hnot).1,
      ((kServer231Step_bounds hm hX (ι 0)).1 hr0).2.2]
  have hi02_le : (ι 0).val / (L + 1) ≤ (ι 2).val / (L + 1) :=
    Nat.div_le_div_right (le_of_lt (lt_trans h01_idx h12_idx))
  have hi02_eq : (ι 0).val / (L + 1) = (ι 2).val / (L + 1) := by
    by_contra hne
    have hlt : (ι 0).val / (L + 1) < (ι 2).val / (L + 1) := lt_of_le_of_ne hi02_le hne
    have hstep : (((ι 0).val / (L + 1) : ℕ) : ℝ) + 1 ≤ (((ι 2).val / (L + 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt hlt
    nlinarith [((kServer231Step_bounds hm hX (ι 0)).1 hr0).2.1,
      ((kServer231Step_bounds hm hX (ι 2)).1 hr2).1]
  have hi01_eq : (ι 0).val / (L + 1) = (ι 1).val / (L + 1) := by
    have h1 := Nat.div_le_div_right (c := L + 1) (le_of_lt h01_idx)
    have h2 := Nat.div_le_div_right (c := L + 1) (le_of_lt h12_idx)
    omega
  have hr1 : (ι 1).val % (L + 1) < L := by
    by_contra hnot
    have hm1 : (ι 1).val % (L + 1) = L := by
      have := Nat.mod_lt (ι 1).val (by omega : 0 < L + 1); omega
    have h1 := Nat.div_add_mod (ι 1).val (L + 1); have h2 := Nat.div_add_mod (ι 2).val (L + 1)
    rw [← hi01_eq, hi02_eq] at h1; omega
  have hmod_lt : ∀ a b : Fin 3, a < b → (ι a).val % (L + 1) < (ι b).val % (L + 1) := by
    intro a b hab'
    have hdiv_eq : (ι a).val / (L + 1) = (ι b).val / (L + 1) := by
      fin_cases a <;> fin_cases b <;> simp_all
    have hlt_v : (ι a).val < (ι b).val := ι.lt_iff_lt.mpr hab'
    have h1 := Nat.div_add_mod (ι a).val (L + 1); have h2 := Nat.div_add_mod (ι b).val (L + 1)
    rw [hdiv_eq] at h1; omega
  have hrmem : ∀ a : Fin 3, (ι a).val % (L + 1) < L := fun a ↦ by
    fin_cases a <;> assumption
  refine hav ⟨OrderEmbedding.ofStrictMono (fun a : Fin 3 ↦ ⟨(ι a).val % (L + 1), hrmem a⟩)
    (fun a b hab' ↦ hmod_lt a b hab'), fun a b ↦ ?_⟩
  have hdiv_eq : (ι a).val / (L + 1) = (ι b).val / (L + 1) := by
    fin_cases a <;> fin_cases b <;> simp_all
  have hstep := hι a b
  rw [kServer231Step_def] at hstep; dsimp only at hstep
  rw [dite_eq_left (hrmem a), dite_eq_left (hrmem b), hdiv_eq, add_lt_add_iff_left,
    mul_lt_mul_iff_right₀ hα_pos] at hstep
  exact hstep

/-- Length of the recursive $231$-avoiding sequence `kServer231Seq m k`. -/
@[expose] def kServer231Len (m : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => m * (kServer231Len m k + 1)

@[simp]
theorem kServer231Len_zero (m : ℕ) : kServer231Len m 0 = 1 := rfl

@[simp]
theorem kServer231Len_succ (m k : ℕ) :
    kServer231Len m (k + 1) = m * (kServer231Len m k + 1) := rfl

theorem one_le_kServer231Len {m : ℕ} (hm : 1 ≤ m) (k : ℕ) : 1 ≤ kServer231Len m k := by
  induction k with
  | zero => simp
  | succ k _ => rw [kServer231Len_succ]; nlinarith

theorem kServer231Len_le_pow {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    kServer231Len m k ≤ (2 * m) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [kServer231Len_succ, pow_succ, Nat.mul_comm]
    have h1 := one_le_kServer231Len hm k
    nlinarith

/-- Recursive $231$-avoiding sequence `X'_k(m)` of Section 6.2.2: `X'_0(m) = (1/2)` and
`X'_{k+1}(m) = S'(X'_k(m), m)`. -/
noncomputable def kServer231Seq (m : ℕ) : (k : ℕ) → Fin (kServer231Len m k) → ℝ
  | 0, _ => 1 / 2
  | k + 1, idx => kServer231Step m (kServer231Seq m k) idx

theorem kServer231Seq_zero_def (m : ℕ) : kServer231Seq m 0 = fun _ ↦ 1 / 2 := by rfl

theorem kServer231Seq_succ_def (m k : ℕ) :
    kServer231Seq m (k + 1) = kServer231Step m (kServer231Seq m k) := by rfl

theorem kServer231Seq_mem_Ioo {m : ℕ} (hm : 1 ≤ m) (k : ℕ) (idx : Fin (kServer231Len m k)) :
    kServer231Seq m k idx ∈ Set.Ioo (0 : ℝ) 1 := by
  induction k with
  | zero => rw [kServer231Seq_zero_def]; constructor <;> norm_num
  | succ k ih => rw [kServer231Seq_succ_def]; exact (kServer231Step_mem_Ioo_and_le hm ih idx).1

theorem kServer231Seq_le_bound {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    (idx : Fin (kServer231Len m k)) :
    kServer231Seq m k idx ≤ 1 - 1 / (8 * (m : ℝ)) := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨s, rfl⟩
  rw [kServer231Seq_succ_def]
  exact (kServer231Step_mem_Ioo_and_le hm (kServer231Seq_mem_Ioo hm s) idx).2

theorem kServer231Seq_inGeneralPosition {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    InGeneralPositionSeq (kServer231Seq m k) := by
  induction k with
  | zero => intro i j _; exact Fin.ext (by have := i.isLt; have := j.isLt; simp at *; omega)
  | succ k ih =>
    rw [kServer231Seq_succ_def]
    exact kServer231Step_inGeneralPosition hm ih (kServer231Seq_mem_Ioo hm k)

theorem seqAvoidsPattern_kServer231Seq {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    SeqAvoidsPattern (kServer231Seq m k) pattern231 := by
  induction k with
  | zero =>
    rintro ⟨ι, _⟩
    have h01 : (ι 0).val < (ι 1).val := ι.lt_iff_lt.mpr (by decide : (0 : Fin 3) < 1)
    have h1 : (ι 1).val < 1 := (ι 1).isLt; omega
  | succ k ih =>
    rw [kServer231Seq_succ_def]
    exact seqAvoidsPattern_kServer231Step hm (kServer231Seq_mem_Ioo hm k) ih

/-- Stronger form of **Lemma (`p:k-server-231-constr`)** for arbitrary initial server positions
and any `1 ≤ s ≤ k` servers: every valid `s`-server schedule on `[0, 1]` for `kServer231Seq m k`
has movement cost at least `m / 4 ^ k`. -/
theorem kServerScheduleCost_kServer231Seq_ge {m k s : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    (hs1 : 1 ≤ s) (hsk : s ≤ k) {init : Fin s → ℝ}
    {p : Fin (kServer231Len m k + 1) → Fin s → ℝ}
    (hp : ValidKServerScheduleOn s (kServer231Len m k) 0 1 init (kServer231Seq m k) p) :
    (m : ℝ) / ((4 : ℝ) ^ k) ≤ kServerScheduleCost s (kServer231Len m k) p := by
  classical
  induction k, hk using Nat.le_induction generalizing s init with
  | base =>
    have hs_eq : s = 1 := by omega
    subst hs_eq
    have hlen : kServer231Len m 1 = m * 2 := rfl
    let pNat : ℕ → ℝ := fun r ↦ if hr : r < kServer231Len m 1 + 1 then p ⟨r, hr⟩ 0 else 0
    have hpNat : ∀ (r : ℕ) (hr : r < kServer231Len m 1 + 1), pNat r = p ⟨r, hr⟩ 0 :=
      fun r hr ↦ dite_eq_left hr
    have hepoch : ∀ i : Fin m,
        (1 : ℝ) / 2 ≤ ∑ r ∈ Finset.Ico (i.val * 2) ((i.val + 1) * 2), |pNat (r + 1) - pNat r| := by
      intro i
      let idx0 : Fin (kServer231Len m 1) := ⟨i.val * 2, by rw [hlen]; have := i.isLt; omega⟩
      let idx1 : Fin (kServer231Len m 1) := ⟨i.val * 2 + 1, by rw [hlen]; have := i.isLt; omega⟩
      have hs0 : p idx0.succ 0 = kServer231Seq m 1 idx0 := by
        rcases hp.2.2 idx0 with ⟨j, hj⟩; rwa [Fin.eq_zero j] at hj
      have hs1' : p idx1.succ 0 = kServer231Seq m 1 idx1 := by
        rcases hp.2.2 idx1 with ⟨j, hj⟩; rwa [Fin.eq_zero j] at hj
      have hlt14 : kServer231Seq m 1 idx0 < 1 / 4 := by
        rw [kServer231Seq_succ_def]
        exact ((kServer231Step_bounds hm (kServer231Seq_mem_Ioo hm 0) idx0).1
          (by dsimp [idx0]; omega)).2.2
      have hgt34 : 3 / 4 < kServer231Seq m 1 idx1 := by
        rw [kServer231Seq_succ_def]
        exact ((kServer231Step_bounds hm (kServer231Seq_mem_Ioo hm 0) idx1).2
          (by dsimp [idx1]; omega)).1
      have hterm : (1 : ℝ) / 2 ≤ |pNat (i.val * 2 + 1 + 1) - pNat (i.val * 2 + 1)| := by
        rw [hpNat _ (by rw [hlen]; have := i.isLt; omega),
          hpNat _ (by rw [hlen]; have := i.isLt; omega)]
        change (1 : ℝ) / 2 ≤ |p idx1.succ 0 - p idx0.succ 0|
        rw [hs1', hs0]; exact le_trans (by linarith) (le_abs_self _)
      exact le_trans hterm (Finset.single_le_sum (f := fun r ↦ |pNat (r + 1) - pNat r|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩))
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin m))) fun i _ ↦ hepoch i
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    rw [sum_Ico_epochs] at hsum
    have hcost_eq : ∑ r ∈ Finset.range (m * 2), |pNat (r + 1) - pNat r| =
        kServerScheduleCost 1 (kServer231Len m 1) p := by
      rw [kServerScheduleCost_def]
      refine Finset.sum_bij (fun r hr ↦ ⟨r, by rw [hlen]; exact Finset.mem_range.mp hr⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Fin.val h)
        (fun b _ ↦ ⟨b.val, Finset.mem_range.mpr (by rw [← hlen]; exact b.isLt), Fin.ext rfl⟩)
        (fun r hr ↦ ?_)
      have hlt : r < kServer231Len m 1 := by rw [hlen]; exact Finset.mem_range.mp hr
      rw [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        hpNat _ (Nat.succ_lt_succ hlt), hpNat _ (Nat.lt_succ_of_lt hlt)]; rfl
    rw [hcost_eq] at hsum; rw [pow_one]
    linarith [show (0 : ℝ) ≤ (m : ℝ) from Nat.cast_nonneg m]
  | succ k hk ih =>
    let L := kServer231Len m k
    have hL_pos : 1 ≤ L := one_le_kServer231Len hm k
    have hlen : kServer231Len m (k + 1) = m * (L + 1) := rfl
    let pNat : ℕ → Fin s → ℝ := fun r srv ↦
      if hr : r < kServer231Len m (k + 1) + 1 then p ⟨r, hr⟩ srv else 0
    have hpNat : ∀ (r : ℕ) (hr : r < kServer231Len m (k + 1) + 1) (srv : Fin s),
        pNat r srv = p ⟨r, hr⟩ srv := fun r hr srv ↦ dite_eq_left hr
    let act : Fin m → Finset (Fin s) := fun i ↦
      Finset.univ.filter fun srv : Fin s ↦
        ∃ r : Fin L,
          p ⟨i.val * (L + 1) + r.val + 1, by
              rw [hlen]; have := i.isLt; have := r.isLt; nlinarith⟩ srv =
            kServer231Seq m (k + 1)
              ⟨i.val * (L + 1) + r.val, by rw [hlen]; have := i.isLt; have := r.isLt; nlinarith⟩
    have hepoch : ∀ i : Fin m,
        1 / ((4 : ℝ) ^ (k + 1)) ≤
          ∑ r ∈ Finset.Ico (i.val * (L + 1)) ((i.val + 1) * (L + 1)),
            ∑ srv : Fin s, |pNat (r + 1) srv - pNat r srv| := by
      intro i
      by_cases hfull : k + 1 ≤ (act i).card
      · have hact_univ : act i = Finset.univ :=
          Finset.eq_univ_of_card (act i) (by
            have hle : (act i).card ≤ s := by simpa using Finset.card_le_univ (act i)
            rw [Fintype.card_fin]; omega)
        let idx_z : Fin (kServer231Len m (k + 1)) :=
          ⟨i.val * (L + 1) + L, by rw [hlen]; have := i.isLt; nlinarith⟩
        rcases hp.2.2 idx_z with ⟨srv, hsrv_z⟩
        rcases (Finset.mem_filter.mp (hact_univ ▸ Finset.mem_univ srv)).2 with ⟨r, hr⟩
        have hlt14 : kServer231Seq m (k + 1)
            ⟨i.val * (L + 1) + r.val, by rw [hlen]; have := i.isLt; have := r.isLt; nlinarith⟩ <
            1 / 4 := by
          rw [kServer231Seq_succ_def]
          have hmod : (i.val * (L + 1) + r.val) % (L + 1) = r.val := by
            rw [Nat.mul_comm i.val (L + 1), Nat.mul_add_mod,
              Nat.mod_eq_of_lt (Nat.lt_succ_of_lt r.isLt)]
          exact ((kServer231Step_bounds hm (kServer231Seq_mem_Ioo hm k) _).1
            (by rw [hmod]; exact r.isLt)).2.2
        have hgt34 : 3 / 4 < kServer231Seq m (k + 1) idx_z := by
          rw [kServer231Seq_succ_def]
          have hmod : idx_z.val % (L + 1) = L := by
            dsimp [idx_z]; rw [Nat.mul_comm i.val (L + 1), Nat.mul_add_mod,
              Nat.mod_eq_of_lt (Nat.lt_succ_self L)]
          exact ((kServer231Step_bounds hm (kServer231Seq_mem_Ioo hm k) idx_z).2
            (by rw [hmod]; exact lt_irrefl L)).1
        have hvar := path_variation_le_nat (fun t ↦ pNat t srv)
          (show i.val * (L + 1) + r.val + 1 ≤ i.val * (L + 1) + L + 1 by have := r.isLt; omega)
        rw [hpNat (i.val * (L + 1) + r.val + 1)
              (by rw [hlen]; have := i.isLt; have := r.isLt; nlinarith) srv, hr,
            hpNat (i.val * (L + 1) + L + 1) (by rw [hlen]; have := i.isLt; nlinarith) srv] at hvar
        change |p idx_z.succ srv - _| ≤ _ at hvar
        rw [hsrv_z] at hvar
        have h12_le : (1 : ℝ) / 2 ≤
            ∑ t ∈ Finset.Ico (i.val * (L + 1)) ((i.val + 1) * (L + 1)),
              ∑ u : Fin s, |pNat (t + 1) u - pNat t u| :=
          le_trans (le_trans (by linarith) (le_abs_self _))
            (le_trans hvar (le_trans (Finset.sum_le_sum fun t _ ↦
              Finset.single_le_sum (f := fun u : Fin s ↦ |pNat (t + 1) u - pNat t u|)
                (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ srv))
              (Finset.sum_le_sum_of_subset_of_nonneg (fun t ht ↦ by
                rcases Finset.mem_Ico.mp ht with ⟨h1, h2⟩
                exact Finset.mem_Ico.mpr ⟨by omega, by nlinarith⟩)
                (fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))))
        have hpow_ge2 : (2 : ℝ) ≤ (4 : ℝ) ^ (k + 1) := by
          exact_mod_cast le_trans (by norm_num : 2 ≤ 4 ^ 1)
            (Nat.pow_le_pow_right (by norm_num) (by omega : 1 ≤ k + 1))
        exact le_trans (div_le_div_of_nonneg_left zero_le_one (by norm_num) hpow_ge2) h12_le
      · have hact_le : (act i).card ≤ k := by omega
        have hact_pos : 1 ≤ (act i).card := by
          rcases hp.2.2 ⟨i.val * (L + 1) + 0, by rw [hlen]; have := i.isLt; nlinarith⟩ with
            ⟨srv0, hsrv0⟩
          exact Finset.card_pos.mpr ⟨srv0, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, ⟨0, hL_pos⟩, hsrv0⟩⟩
        let offset := i.val * (L + 1)
        have hoff_le : offset + L ≤ kServer231Len m (k + 1) := by
          rw [hlen]; have := i.isLt; dsimp [offset]; nlinarith
        have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
        have hsub := subsegment_rescaled_cost_ge hoff_le (act i)
          (fun r ↦ by
            let idx : Fin (kServer231Len m (k + 1)) := ⟨offset + r.val, by omega⟩
            rcases hp.2.2 idx with ⟨srv, hsrv⟩
            exact ⟨srv, Finset.mem_filter.mpr ⟨Finset.mem_univ _, r, hsrv⟩, hsrv⟩)
          (fun r ↦ ⟨le_of_lt (kServer231Seq_mem_Ioo hm k r).1,
            le_of_lt (kServer231Seq_mem_Ioo hm k r).2⟩)
          (-(i : ℝ)) (4 * (m : ℝ))
          (fun r ↦ by
            rw [kServer231Seq_succ_def]
            have heq := kServer231Step_apply_block m (kServer231Seq m k) i r
            change -(i : ℝ) + (4 * (m : ℝ)) * kServer231Step m (kServer231Seq m k)
              ⟨i.val * (L + 1) + r.val, _⟩ = _
            rw [heq]; field_simp [ne_of_gt hm_pos]; ring)
          (fun init' q hq ↦ ih hact_pos hact_le hq)
        rw [abs_of_pos (by positivity : (0 : ℝ) < 4 * (m : ℝ))] at hsub
        have hsum_eq : ∑ r : Fin L, ∑ srv : Fin s,
              |p ⟨offset + r.val + 1, by omega⟩ srv - p ⟨offset + r.val, by omega⟩ srv| =
            ∑ r ∈ Finset.Ico offset (offset + L),
              ∑ srv : Fin s, |pNat (r + 1) srv - pNat r srv| := by
          refine Finset.sum_bij (fun r _ ↦ offset + r.val)
            (fun r _ ↦ Finset.mem_Ico.mpr ⟨Nat.le_add_right _ _, by have := r.isLt; omega⟩)
            (fun _ _ _ _ h ↦ Fin.ext (by omega))
            (fun r hr ↦ ⟨⟨r - offset, by rcases Finset.mem_Ico.mp hr with ⟨h1, h2⟩; omega⟩,
              Finset.mem_univ _, by rcases Finset.mem_Ico.mp hr with ⟨h1, _⟩; dsimp only; omega⟩)
            (fun r _ ↦ Finset.sum_congr rfl fun srv _ ↦ ?_)
          have hrlt : offset + r.val < kServer231Len m (k + 1) := by have := r.isLt; omega
          rw [hpNat _ (Nat.succ_lt_succ hrlt) srv, hpNat _ (Nat.lt_succ_of_lt hrlt) srv]
        rw [hsum_eq] at hsub
        have hdiv : 1 / ((4 : ℝ) ^ (k + 1)) ≤
            ∑ r ∈ Finset.Ico offset (offset + L),
              ∑ srv : Fin s, |pNat (r + 1) srv - pNat r srv| := by
          have h1 : (4 * (m : ℝ)) * (1 / ((4 : ℝ) ^ (k + 1))) = (m : ℝ) / ((4 : ℝ) ^ k) := by
            rw [pow_succ]; field_simp [ne_of_gt hm_pos]
          rw [← h1] at hsub; exact le_of_mul_le_mul_left hsub (by positivity)
        refine le_trans hdiv (Finset.sum_le_sum_of_subset_of_nonneg (fun r hr ↦ ?_)
          (fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
        rcases Finset.mem_Ico.mp hr with ⟨h1, h2⟩
        exact Finset.mem_Ico.mpr ⟨by dsimp [offset] at h1; omega,
          by dsimp [offset] at h2; nlinarith⟩
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin m))) fun i _ ↦ hepoch i
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    rw [sum_Ico_epochs] at hsum
    have hcost_eq : ∑ r ∈ Finset.range (m * (L + 1)),
          ∑ srv : Fin s, |pNat (r + 1) srv - pNat r srv| =
        kServerScheduleCost s (kServer231Len m (k + 1)) p := by
      rw [kServerScheduleCost_def]
      refine Finset.sum_bij (fun r hr ↦ ⟨r, by rw [hlen]; exact Finset.mem_range.mp hr⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Fin.val h)
        (fun b _ ↦ ⟨b.val, Finset.mem_range.mpr (by rw [← hlen]; exact b.isLt), Fin.ext rfl⟩)
        (fun r hr ↦ Finset.sum_congr rfl fun srv _ ↦ ?_)
      have hlt : r < kServer231Len m (k + 1) := by rw [hlen]; exact Finset.mem_range.mp hr
      dsimp only [pNat]
      rw [dite_eq_left (Nat.succ_lt_succ hlt), dite_eq_left (Nat.lt_succ_of_lt hlt)]; rfl
    rw [hcost_eq, mul_one_div] at hsum; exact hsum

/-- **Lemma (`p:k-server-231-constr`)**: serving `X'_k(m)` with `k` servers has cost at least
`m / 4 ^ k`. -/
theorem kServerOpt_kServer231Seq_ge {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    (m : ℝ) / ((4 : ℝ) ^ k) ≤ kServerOpt k (kServer231Len m k) (kServer231Seq m k) := by
  refine le_kServerOpt hk (fun idx ↦ ⟨le_of_lt (kServer231Seq_mem_Ioo hm k idx).1,
    le_of_lt (kServer231Seq_mem_Ioo hm k idx).2⟩) fun p hp ↦ ?_
  exact kServerScheduleCost_kServer231Seq_ge hm hk hk le_rfl ⟨funext hp.1, hp.2.1, hp.2.2⟩

private theorem seqAvoidsPattern_padSeqIncreasing_231 {L n : ℕ} {X₀ : Fin L → ℝ} (hLn : L ≤ n)
    {lo hi : ℝ} (hlohi : lo < hi) (hX₀_le : ∀ r : Fin L, X₀ r ≤ lo)
    (hav : SeqAvoidsPattern X₀ pattern231) :
    SeqAvoidsPattern (padSeqIncreasing X₀ n hLn lo hi) pattern231 := by
  rintro ⟨ι, hι⟩
  have h01 : (ι 0).val < (ι 1).val := ι.lt_iff_lt.mpr (by decide : (0 : Fin 3) < 1)
  have h12 : (ι 1).val < (ι 2).val := ι.lt_iff_lt.mpr (by decide : (1 : Fin 3) < 2)
  have hca : padSeqIncreasing X₀ n hLn lo hi (ι 2) < padSeqIncreasing X₀ n hLn lo hi (ι 0) :=
    (hι 2 0).mpr (by simp)
  by_cases h2L : (ι 2).val < L
  · have hltL : ∀ a : Fin 3, (ι a).val < L := fun a ↦
      lt_of_le_of_lt (Fin.le_iff_val_le_val.mp (ι.monotone (Fin.le_last a))) h2L
    refine hav ⟨OrderEmbedding.ofStrictMono (fun a : Fin 3 ↦ ⟨(ι a).val, hltL a⟩)
      (fun a b hab ↦ ι.lt_iff_lt.mpr hab), fun a b ↦ ?_⟩
    have ha : padSeqIncreasing X₀ n hLn lo hi (ι a) = X₀ ⟨(ι a).val, hltL a⟩ :=
      padSeqIncreasing_lt X₀ n hLn lo hi ⟨(ι a).val, hltL a⟩
    have hb : padSeqIncreasing X₀ n hLn lo hi (ι b) = X₀ ⟨(ι b).val, hltL b⟩ :=
      padSeqIncreasing_lt X₀ n hLn lo hi ⟨(ι b).val, hltL b⟩
    change X₀ ⟨(ι a).val, hltL a⟩ < X₀ ⟨(ι b).val, hltL b⟩ ↔ pattern231 a < pattern231 b
    rw [← ha, ← hb]; exact hι a b
  · by_cases h0L : (ι 0).val < L
    · have h0_le : padSeqIncreasing X₀ n hLn lo hi (ι 0) ≤ lo := by
        rw [padSeqIncreasing_lt X₀ n hLn lo hi ⟨(ι 0).val, h0L⟩]; exact hX₀_le _
      linarith [(padSeqIncreasing_tail_mem_Ioo X₀ n hLn hlohi h2L).1]
    · rw [padSeqIncreasing_def] at hca; dsimp only at hca
      rw [dite_eq_right h2L, dite_eq_right h0L] at hca
      have hden : (0 : ℝ) < ((n - L + 1 : ℕ) : ℝ) := by positivity
      have hfrac : (((ι 0).val - L + 1 : ℕ) : ℝ) / ((n - L + 1 : ℕ) : ℝ) <
          (((ι 2).val - L + 1 : ℕ) : ℝ) / ((n - L + 1 : ℕ) : ℝ) := by
        rw [div_lt_div_iff_of_pos_right hden, Nat.cast_lt]; omega
      nlinarith [sub_pos.mpr hlohi]

private theorem exists_avoids231_scheduleCost_ge {k n : ℕ} (hk : 1 ≤ k) (hn : 2 ^ k ≤ n) :
    ∃ X : Fin n → ℝ,
      (∀ i : Fin n, X i ∈ Set.Icc (0 : ℝ) 1) ∧
      InGeneralPositionSeq X ∧
      SeqAvoidsPattern X pattern231 ∧
      ∀ (init : Fin k → ℝ) (p : Fin (n + 1) → Fin k → ℝ),
        ValidKServerScheduleOn k n 0 1 init X p →
        (1 / (4 * (4 : ℝ) ^ k)) * (n : ℝ) ^ (1 / (k : ℝ)) ≤ kServerScheduleCost k n p := by
  let F := Nat.floor ((n : ℝ) ^ (1 / (k : ℝ)))
  rcases rpow_one_div_floor_bound (n := n) hk with ⟨hFk_le, hn_lt_F1⟩
  change F ^ k ≤ n at hFk_le
  change (n : ℝ) ^ (1 / (k : ℝ)) < (F : ℝ) + 1 at hn_lt_F1
  have h2_le_F : 2 ≤ F := by
    have hpow : (2 : ℝ) ≤ (n : ℝ) ^ (1 / (k : ℝ)) := by
      have h1 : ((2 ^ k : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have h2 : ((2 : ℝ) ^ k) ^ (1 / (k : ℝ)) ≤ (n : ℝ) ^ (1 / (k : ℝ)) :=
        Real.rpow_le_rpow (by positivity) (by simpa [Nat.cast_pow] using h1) (by positivity)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        mul_one_div_cancel (by exact_mod_cast (by omega : k ≠ 0)), Real.rpow_one] at h2
      exact h2
    exact Nat.le_floor hpow
  let m := F / 2
  have hm : 1 ≤ m := by dsimp [m]; omega
  have hLn : kServer231Len m k ≤ n :=
    le_trans (kServer231Len_le_pow hm k) (le_trans (Nat.pow_le_pow_left (by omega) k) hFk_le)
  have hlo_lt : 1 - 1 / (8 * (m : ℝ)) < 1 := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    linarith [show (0 : ℝ) < 1 / (8 * (m : ℝ)) by positivity]
  let X₀ := kServer231Seq m k
  let X := padSeqIncreasing X₀ n hLn (1 - 1 / (8 * (m : ℝ))) 1
  refine ⟨X, ?_, ?_, ?_, ?_⟩
  · intro i
    by_cases hi : i.val < kServer231Len m k
    · have hmem := kServer231Seq_mem_Ioo hm k ⟨i.val, hi⟩
      have hval : X i = X₀ ⟨i.val, hi⟩ := padSeqIncreasing_lt X₀ n hLn _ _ ⟨i.val, hi⟩
      rw [hval]; exact ⟨le_of_lt hmem.1, le_of_lt hmem.2⟩
    · have hmem := padSeqIncreasing_tail_mem_Ioo X₀ n hLn hlo_lt hi
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have hle1 : 1 / (8 * (m : ℝ)) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      exact ⟨by linarith [hmem.1], le_of_lt hmem.2⟩
  · exact padSeqIncreasing_inGeneralPosition n hLn hlo_lt
      (kServer231Seq_inGeneralPosition hm k) (kServer231Seq_le_bound hm hk)
  · exact seqAvoidsPattern_padSeqIncreasing_231 hLn hlo_lt
      (kServer231Seq_le_bound hm hk) (seqAvoidsPattern_kServer231Seq hm k)
  · intro init p hp
    rcases scheduleCost_prefix_le hLn (fun r ↦ padSeqIncreasing_lt X₀ n hLn _ _ r) hp with
      ⟨q, hq_valid, hq_le⟩
    have hlb := kServerScheduleCost_kServer231Seq_ge hm hk hk le_rfl hq_valid
    have hrpow_le_4m : (n : ℝ) ^ (1 / (k : ℝ)) ≤ 4 * (m : ℝ) := by
      have hnat : F + 1 ≤ 4 * m := by dsimp [m]; omega
      have hreal : (F : ℝ) + 1 ≤ 4 * (m : ℝ) := by exact_mod_cast hnat
      linarith
    have hstep : (1 / (4 * (4 : ℝ) ^ k)) * (n : ℝ) ^ (1 / (k : ℝ)) ≤ (m : ℝ) / ((4 : ℝ) ^ k) := by
      rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have h4k_pos : (0 : ℝ) < (4 : ℝ) ^ k := by positivity
      nlinarith
    exact le_trans hstep (le_trans hlb hq_le)

private theorem seqAvoidsPattern_compl {n m : ℕ} {X : Fin n → ℝ} {π : Equiv.Perm (Fin m)}
    (hav : SeqAvoidsPattern X π) : SeqAvoidsPattern (fun i ↦ 1 - X i) (permCompl π) := by
  rintro ⟨ι, hι⟩; apply hav; refine ⟨ι, fun a b ↦ ?_⟩
  have hswap := hι b a; simp only [permCompl_apply, Fin.rev_lt_rev] at hswap
  exact ⟨fun hlt ↦ hswap.mp (by linarith), fun hlt ↦ by linarith [hswap.mpr hlt]⟩

private theorem seqAvoidsPattern_rev {n m : ℕ} {X : Fin n → ℝ} {π : Equiv.Perm (Fin m)}
    (hav : SeqAvoidsPattern X π) : SeqAvoidsPattern (fun i ↦ X i.rev) (permRev π) := by
  rintro ⟨ι, hι⟩; apply hav
  have hmono : StrictMono (fun a : Fin m ↦ (ι a.rev).rev) := fun a b hab ↦
    Fin.rev_lt_rev.mpr (ι.lt_iff_lt.mpr (Fin.rev_lt_rev.mpr hab))
  refine ⟨OrderEmbedding.ofStrictMono _ hmono, fun a b ↦ ?_⟩
  simpa only [OrderEmbedding.coe_ofStrictMono, Fin.rev_rev, permRev_apply] using hι a.rev b.rev

private theorem kServerOpt_compl_of_scheduleCost {k n : ℕ} (hk : 1 ≤ k) {X : Fin n → ℝ}
    (hX : ∀ i : Fin n, X i ∈ Set.Icc (0 : ℝ) 1) {B : ℝ}
    (hB : ∀ (init : Fin k → ℝ) (p : Fin (n + 1) → Fin k → ℝ),
      ValidKServerScheduleOn k n 0 1 init X p → B ≤ kServerScheduleCost k n p) :
    B ≤ kServerOpt k n (fun i ↦ 1 - X i) := by
  refine le_kServerOpt hk (fun i ↦ ⟨by linarith [(hX i).2], by linarith [(hX i).1]⟩) fun p hp ↦ ?_
  let q : Fin (n + 1) → Fin k → ℝ := fun i j ↦ 1 - p i j
  have hq : ValidKServerScheduleOn k n 0 1 (fun j ↦ 1 - p 0 j) X q :=
    ⟨rfl, fun i j ↦ ⟨by linarith [(hp.2.1 i j).2], by linarith [(hp.2.1 i j).1]⟩,
      fun i ↦ let ⟨j, hj⟩ := hp.2.2 i; ⟨j, by dsimp [q]; linarith⟩⟩
  have hcost : kServerScheduleCost k n q = kServerScheduleCost k n p := by
    rw [kServerScheduleCost_def, kServerScheduleCost_def]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp [q]
    rw [show (1 - p i.succ j) - (1 - p i.castSucc j) = -(p i.succ j - p i.castSucc j) by ring,
      abs_neg]
  rw [← hcost]; exact hB _ q hq

private theorem scheduleCost_rev_ge {k n : ℕ} {X : Fin n → ℝ} {B : ℝ}
    (hB : ∀ (init : Fin k → ℝ) (p : Fin (n + 1) → Fin k → ℝ),
      ValidKServerScheduleOn k n 0 1 init X p → B ≤ kServerScheduleCost k n p)
    (init : Fin k → ℝ) (p : Fin (n + 1) → Fin k → ℝ)
    (hp : ValidKServerScheduleOn k n 0 1 init (fun i ↦ X i.rev) p) :
    B ≤ kServerScheduleCost k n p := by
  let q : Fin (n + 1) → Fin k → ℝ := fun i j ↦
    if hi : i.val = 0 then p (Fin.last n) j else p ⟨n + 1 - i.val, by omega⟩ j
  have hq : ValidKServerScheduleOn k n 0 1 (p (Fin.last n)) X q := by
    refine ⟨funext fun j ↦ by simp [q], fun i j ↦ ?_, fun i ↦ ?_⟩
    · dsimp [q]; split_ifs
      · exact hp.2.1 (Fin.last n) j
      · exact hp.2.1 _ j
    · rcases hp.2.2 i.rev with ⟨j, hj⟩
      refine ⟨j, ?_⟩
      simp only [q, Fin.val_succ, Nat.succ_ne_zero, ↓reduceDIte]
      have hidx : (⟨n + 1 - (i.val + 1), by omega⟩ : Fin (n + 1)) = i.rev.succ := by
        ext; simp [Fin.val_rev]; omega
      rw [hidx, hj]; exact congrArg X (Fin.rev_rev i)
  have hcost : kServerScheduleCost k n q ≤ kServerScheduleCost k n p := by
    rcases n with _ | m
    · simp [kServerScheduleCost_def]
    · rw [kServerScheduleCost_def, kServerScheduleCost_def, Fin.sum_univ_succ, Fin.sum_univ_succ]
      have h0 : ∑ j : Fin k, |q (0 : Fin (m + 1)).succ j - q (0 : Fin (m + 1)).castSucc j| = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by
          have hq1 : q (0 : Fin (m + 1)).succ j = p (Fin.last (m + 1)) j := by
            simp only [q, Fin.val_succ, Fin.val_zero, Nat.succ_ne_zero, ↓reduceDIte]; rfl
          have hq0 : q (0 : Fin (m + 1)).castSucc j = p (Fin.last (m + 1)) j := by simp [q]
          rw [hq1, hq0, sub_self, abs_zero]
      have htail : ∑ i : Fin m, ∑ j : Fin k, |q i.succ.succ j - q i.succ.castSucc j| =
          ∑ i : Fin m, ∑ j : Fin k, |p i.succ.succ j - p i.succ.castSucc j| := by
        refine Finset.sum_bij (fun i _ ↦ i.rev) (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ Fin.rev_injective h)
          (fun b _ ↦ ⟨b.rev, Finset.mem_univ _, Fin.rev_rev b⟩)
          (fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_)
        simp only [q, Fin.val_succ, Fin.val_castSucc, Nat.succ_ne_zero, ↓reduceDIte]
        have h1 : (⟨m + 1 + 1 - (i.val + 1 + 1), by omega⟩ : Fin (m + 1 + 1)) =
            i.rev.succ.castSucc := by ext; simp [Fin.val_rev]; omega
        have h2 : (⟨m + 1 + 1 - (i.val + 1), by omega⟩ : Fin (m + 1 + 1)) =
            i.rev.succ.succ := by ext; simp [Fin.val_rev]; omega
        rw [h1, h2, abs_sub_comm]
      have hnonneg : 0 ≤ ∑ j : Fin k,
          |p (0 : Fin (m + 1)).succ j - p (0 : Fin (m + 1)).castSucc j| :=
        Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      linarith
  exact le_trans (hB _ q hq) hcost

/-- **Theorem (`p:k-server-312-lb`, $231$-avoiding case)**: for `1 ≤ k` and `2 ^ k ≤ n`, there
exists a general-position $231$-avoiding input `X : Fin n → ℝ` inside `[0, 1]` with
`kServerOpt k n X ≥ (1 / (4 * 4 ^ k)) * n ^ (1 / k)`. -/
theorem exists_avoids231_kServerOpt_ge {k n : ℕ} (hk : 1 ≤ k) (hn : 2 ^ k ≤ n) :
    ∃ X : Fin n → ℝ,
      (∀ i : Fin n, X i ∈ Set.Icc (0 : ℝ) 1) ∧
      InGeneralPositionSeq X ∧
      SeqAvoidsPattern X pattern231 ∧
      (1 / (4 * (4 : ℝ) ^ k)) * (n : ℝ) ^ (1 / (k : ℝ)) ≤ kServerOpt k n X := by
  rcases exists_avoids231_scheduleCost_ge hk hn with ⟨X, hX01, hXgp, hav, hlb⟩
  exact ⟨X, hX01, hXgp, hav, le_kServerOpt hk hX01 fun p hp ↦
    hlb _ p ⟨funext hp.1, hp.2.1, hp.2.2⟩⟩

/-- **Theorem (`p:k-server-312-lb`, $213$-avoiding symmetry)**: complement of the $231$-avoiding
construction avoids `pattern213` and achieves the same lower bound. -/
theorem exists_avoids213_kServerOpt_ge {k n : ℕ} (hk : 1 ≤ k) (hn : 2 ^ k ≤ n) :
    ∃ X : Fin n → ℝ,
      (∀ i : Fin n, X i ∈ Set.Icc (0 : ℝ) 1) ∧
      InGeneralPositionSeq X ∧
      SeqAvoidsPattern X pattern213 ∧
      (1 / (4 * (4 : ℝ) ^ k)) * (n : ℝ) ^ (1 / (k : ℝ)) ≤ kServerOpt k n X := by
  rcases exists_avoids231_scheduleCost_ge hk hn with ⟨X, hX01, hXgp, hav, hlb⟩
  have hpat : permCompl pattern231 = pattern213 := by ext i; fin_cases i <;> decide
  refine ⟨fun i ↦ 1 - X i, fun i ↦ ⟨by linarith [(hX01 i).2], by linarith [(hX01 i).1]⟩,
    fun i j h ↦ hXgp (by linarith), hpat ▸ seqAvoidsPattern_compl hav,
    kServerOpt_compl_of_scheduleCost hk hX01 hlb⟩

/-- **Theorem (`p:k-server-312-lb`, $132$-avoiding symmetry)**: reversal of the $231$-avoiding
construction avoids `pattern132` and achieves the same lower bound. -/
theorem exists_avoids132_kServerOpt_ge {k n : ℕ} (hk : 1 ≤ k) (hn : 2 ^ k ≤ n) :
    ∃ X : Fin n → ℝ,
      (∀ i : Fin n, X i ∈ Set.Icc (0 : ℝ) 1) ∧
      InGeneralPositionSeq X ∧
      SeqAvoidsPattern X pattern132 ∧
      (1 / (4 * (4 : ℝ) ^ k)) * (n : ℝ) ^ (1 / (k : ℝ)) ≤ kServerOpt k n X := by
  rcases exists_avoids231_scheduleCost_ge hk hn with ⟨X, hX01, hXgp, hav, hlb⟩
  have hpat : permRev pattern231 = pattern132 := by ext i; fin_cases i <;> decide
  refine ⟨fun i ↦ X i.rev, fun i ↦ hX01 i.rev, fun i j h ↦ Fin.rev_injective (hXgp h),
    hpat ▸ seqAvoidsPattern_rev hav,
    le_kServerOpt hk (fun i ↦ hX01 i.rev) fun p hp ↦
      scheduleCost_rev_ge hlb _ p ⟨funext hp.1, hp.2.1, hp.2.2⟩⟩

/-- **Theorem (`p:k-server-312-lb`, $312$-avoiding symmetry)**: complement-reversal of the
$231$-avoiding construction avoids `pattern312` and achieves the same lower bound. -/
theorem exists_avoids312_kServerOpt_ge {k n : ℕ} (hk : 1 ≤ k) (hn : 2 ^ k ≤ n) :
    ∃ X : Fin n → ℝ,
      (∀ i : Fin n, X i ∈ Set.Icc (0 : ℝ) 1) ∧
      InGeneralPositionSeq X ∧
      SeqAvoidsPattern X pattern312 ∧
      (1 / (4 * (4 : ℝ) ^ k)) * (n : ℝ) ^ (1 / (k : ℝ)) ≤ kServerOpt k n X := by
  rcases exists_avoids231_scheduleCost_ge hk hn with ⟨X, hX01, hXgp, hav, hlb⟩
  have hpat : permCompl (permRev pattern231) = pattern312 := by ext i; fin_cases i <;> decide
  refine ⟨fun i ↦ 1 - X i.rev,
    fun i ↦ ⟨by linarith [(hX01 i.rev).2], by linarith [(hX01 i.rev).1]⟩,
    fun i j h ↦ Fin.rev_injective (hXgp (by linarith)),
    hpat ▸ seqAvoidsPattern_compl (seqAvoidsPattern_rev hav),
    kServerOpt_compl_of_scheduleCost hk (fun i ↦ hX01 i.rev) (scheduleCost_rev_ge hlb)⟩

end Papers.arxiv_2310_04236
