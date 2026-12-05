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

public import Papers.arxiv_2310_04236.KServerDefs
public import Papers.arxiv_2310_04236.CanonicalGrid
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Offline $k$-Server Lower Bounds for Bounded Twin-Width and Pattern-Avoiding Inputs

Formalization of Section 6.2 (`sec:k-server-tww-lb` and `sec:k-server-231-lb`) and Theorems
`p:k-server-tww-lb`, `p:k-server-tww-conseq`, and `p:k-server-312-lb` of Berendsohn, Kozma,
and Opler (`arXiv:2310.04236v1`), under standard Lean axioms.

## Main declarations

- `kServerTwwStep`: the recursive inflation operator $S_d(X, k)$ of Section 6.2.1.
- `pointSetTwinWidth_kServerTwwStep`: twin-width identity $\mathrm{tww}(S_d(X, k)) =
  \max(\mathrm{tww}(X), d)$ for $1 \le d \le k$.
- `kServerTwwSeq` and `kServerOpt_kServerTwwSeq_ge`: recursive sequence $X^d_t(m)$ and Lemma
  `p:k-server-tww-constr` showing $\mathrm{OPT}_k(X^d_t(m)) \ge m / (8d)^t$ for $k < (2d)^t$.
- `exists_twinWidth_kServerOpt_ge`: Theorem `p:k-server-tww-lb` establishing the lower bound
  $\Omega(d^{-2} k^{-3} n^{1/(\lfloor \log_{2d} k \rfloor + 1)})$ for twin-width $\le d$.
- `exists_avoidsCanonicalGrid_kServerOpt_ge`: Corollary `p:k-server-tww-conseq` for sequences
  avoiding the $(d + 1) \times (d + 1)$ canonical grid permutation.
- `kServer231Step`, `kServer231Seq`, `kServerOpt_kServer231Seq_ge`: the $231$-avoiding inflation
  $S'(X, m)$ and Lemma `p:k-server-231-constr` ($\mathrm{OPT}_k(X'_k(m)) \ge m / 4^k$).
- `exists_avoids231_kServerOpt_ge`, `exists_avoids213_kServerOpt_ge`,
  `exists_avoids132_kServerOpt_ge`, `exists_avoids312_kServerOpt_ge`: Theorem `p:k-server-312-lb`
  for $231$-avoiding inputs and its reversal/complement symmetries.

## Source correspondence

- Section 6.2.1 (`sec:k-server-tww-lb`), Lemma (L2109), Lemma `p:k-server-tww-constr` (L2133),
  Theorem `p:k-server-tww-lb` (L1133), and Corollary `p:k-server-tww-conseq` (L1144).
- Section 6.2.2 (`sec:k-server-231-lb`), Lemma `p:k-server-231-constr` (L2179), and Theorem
  `p:k-server-312-lb` (L1154).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2310_04236

/-! ### 1. Shared Path-Variation, Schedule-Restriction, and Merge-Chain Helpers -/

private theorem path_variation_le : ∀ {L : ℕ} (f : Fin (L + 1) → ℝ) {a b : Fin (L + 1)},
    a ≤ b → |f b - f a| ≤ ∑ t : Fin L, |f t.succ - f t.castSucc|
  | 0, f, a, b, _ => by fin_cases a; fin_cases b; simp
  | L + 1, f, a, b, hab => by
    rw [Fin.sum_univ_castSucc]
    rcases lt_or_eq_of_le (Fin.le_last b) with hblt | hbeq
    · let a' : Fin (L + 1) := ⟨a.val, lt_of_le_of_lt hab hblt⟩
      let b' : Fin (L + 1) := ⟨b.val, hblt⟩
      have hab' : a' ≤ b' := Fin.le_iff_val_le_val.mpr (Fin.le_iff_val_le_val.mp hab)
      have hih := path_variation_le (fun i : Fin (L + 1) ↦ f i.castSucc) hab'
      exact le_trans hih (le_add_of_nonneg_right (abs_nonneg _))
    · rw [hbeq]
      rcases eq_or_lt_of_le (Fin.le_last a) with haeq | halt
      · rw [haeq, sub_self, abs_zero]
        exact add_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (abs_nonneg _)
      · let a' : Fin (L + 1) := ⟨a.val, halt⟩
        have hih := path_variation_le (fun i : Fin (L + 1) ↦ f i.castSucc) (Fin.le_last a')
        change |f (Fin.last L).castSucc - f a| ≤
          ∑ t : Fin L, |f t.castSucc.succ - f t.castSucc.castSucc| at hih
        have htri : |f (Fin.last (L + 1)) - f a| ≤
            |f (Fin.last L).succ - f (Fin.last L).castSucc| +
            |f (Fin.last L).castSucc - f a| := by
          change |f (Fin.last L).succ - f a| ≤ _
          simpa only [sub_add_sub_cancel] using
            abs_add_le (f (Fin.last L).succ - f (Fin.last L).castSucc)
              (f (Fin.last L).castSucc - f a)
        linarith

private def clamp01 (x : ℝ) : ℝ := max 0 (min 1 x)

private theorem clamp01_mem_Icc (x : ℝ) : clamp01 x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private theorem clamp01_eq_of_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : clamp01 x = x := by
  dsimp [clamp01]; rw [min_eq_right hx.2, max_eq_right hx.1]

private theorem abs_clamp01_sub_le (x y : ℝ) : |clamp01 x - clamp01 y| ≤ |x - y| := by
  dsimp [clamp01]
  have h1 : ∀ a b : ℝ, min 1 b ≤ max 0 (min 1 a) + |a - b| := by
    intro a b
    rcases le_total 1 a with ha | ha
    · rw [min_eq_left ha]
      exact le_trans (min_le_left 1 b) (le_add_of_le_of_nonneg (le_max_right 0 1) (abs_nonneg _))
    · rw [min_eq_right ha]
      have hba : b - a ≤ |a - b| := by rw [abs_sub_comm]; exact le_abs_self (b - a)
      linarith [min_le_right 1 b, le_max_right (0 : ℝ) a]
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · linarith [h1 x y, max_le (add_nonneg (le_max_left 0 (min 1 x)) (abs_nonneg (x - y))) (h1 x y)]
  · have hxy : |y - x| = |x - y| := abs_sub_comm y x
    have h2 := h1 y x; rw [hxy] at h2
    linarith [max_le (add_nonneg (le_max_left 0 (min 1 y)) (abs_nonneg (x - y))) h2]

/-- Restricting a schedule `p` on a sub-segment `offset .. offset + L - 1` to the active server set
`S` and unscaling via an affine map `y ↦ c + s * y` yields a valid schedule on `[0, 1]` for `Y`. -/
theorem subsegment_rescaled_cost_ge {k n offset L : ℕ} (hoff : offset + L ≤ n)
    {X : Fin n → ℝ} {p : Fin (n + 1) → Fin k → ℝ}
    (S : Finset (Fin k))
    (hS : ∀ r : Fin L, ∃ j ∈ S,
      p ⟨offset + r.val + 1, by omega⟩ j = X ⟨offset + r.val, by omega⟩)
    {Y : Fin L → ℝ} (hY01 : ∀ r : Fin L, Y r ∈ Set.Icc (0 : ℝ) 1)
    (c s : ℝ) (hunmap : ∀ r : Fin L, c + s * X ⟨offset + r.val, by omega⟩ = Y r)
    {C : ℝ}
    (hlb : ∀ (init : Fin S.card → ℝ) (q : Fin (L + 1) → Fin S.card → ℝ),
      ValidKServerScheduleOn S.card L 0 1 init Y q → C ≤ kServerScheduleCost S.card L q) :
    C ≤ |s| * ∑ r : Fin L, ∑ j : Fin k,
      |p ⟨offset + r.val + 1, by omega⟩ j - p ⟨offset + r.val, by omega⟩ j| := by
  classical
  let e : Fin S.card ≃ S := S.equivFin.symm
  let q : Fin (L + 1) → Fin S.card → ℝ := fun u idx ↦
    clamp01 (c + s * p ⟨offset + u.val, by omega⟩ (e idx).val)
  have hq_valid : ValidKServerScheduleOn S.card L 0 1 (q 0) Y q := by
    refine ⟨rfl, fun u idx ↦ clamp01_mem_Icc _, fun r ↦ ?_⟩
    rcases hS r with ⟨j, hjS, hj_eq⟩
    refine ⟨e.symm ⟨j, hjS⟩, ?_⟩
    have he_val : (e (e.symm ⟨j, hjS⟩)).val = j :=
      congrArg Subtype.val (e.apply_symm_apply ⟨j, hjS⟩)
    dsimp only [q]
    rw [he_val]
    have hidx : (⟨offset + r.succ.val, by omega⟩ : Fin (n + 1)) =
        ⟨offset + r.val + 1, by omega⟩ := by ext; simp; omega
    rw [hidx, hj_eq, hunmap r, clamp01_eq_of_mem_Icc (hY01 r)]
  have hq_cost : kServerScheduleCost S.card L q ≤
      |s| * ∑ r : Fin L, ∑ j : Fin k,
        |p ⟨offset + r.val + 1, by omega⟩ j - p ⟨offset + r.val, by omega⟩ j| := by
    dsimp only [kServerScheduleCost_def]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ ↦ ?_
    rw [Finset.mul_sum]
    have hterm : ∑ idx : Fin S.card, |q r.succ idx - q r.castSucc idx| ≤
        ∑ j ∈ S, |s| * |p ⟨offset + r.val + 1, by omega⟩ j - p ⟨offset + r.val, by omega⟩ j| := by
      calc ∑ idx : Fin S.card, |q r.succ idx - q r.castSucc idx|
        _ ≤ ∑ idx : Fin S.card,
              |s| * |p ⟨offset + r.val + 1, by omega⟩ (e idx).val -
                p ⟨offset + r.val, by omega⟩ (e idx).val| := by
            refine Finset.sum_le_sum fun idx _ ↦ ?_
            dsimp only [q]
            have h1 : (⟨offset + r.succ.val, by omega⟩ : Fin (n + 1)) =
                ⟨offset + r.val + 1, by omega⟩ := by ext; simp; omega
            have h2 : (⟨offset + r.castSucc.val, by omega⟩ : Fin (n + 1)) =
                ⟨offset + r.val, by omega⟩ := by ext; simp
            rw [h1, h2]
            refine le_trans (abs_clamp01_sub_le _ _) ?_
            rw [show (c + s * p ⟨offset + r.val + 1, by omega⟩ (e idx).val) -
                  (c + s * p ⟨offset + r.val, by omega⟩ (e idx).val) =
                s * (p ⟨offset + r.val + 1, by omega⟩ (e idx).val -
                  p ⟨offset + r.val, by omega⟩ (e idx).val) by ring, abs_mul]
        _ = ∑ j ∈ S, |s| * |p ⟨offset + r.val + 1, by omega⟩ j -
              p ⟨offset + r.val, by omega⟩ j| := by
            rw [← Finset.sum_attach S]
            exact Fintype.sum_equiv e _ _ (fun _ ↦ rfl)
    exact le_trans hterm (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
      fun _ _ _ ↦ mul_nonneg (abs_nonneg s) (abs_nonneg _))
  exact le_trans (hlb (q 0) q hq_valid) hq_cost

theorem rpow_one_div_floor_bound {n t : ℕ} (ht : 1 ≤ t) :
    let F := Nat.floor ((n : ℝ) ^ (1 / (t : ℝ)))
    F ^ t ≤ n ∧ (n : ℝ) ^ (1 / (t : ℝ)) < (F : ℝ) + 1 := by
  intro F
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have ht_ne : (t : ℝ) ≠ 0 := by exact_mod_cast (by omega : t ≠ 0)
  have hrpow_nonneg : 0 ≤ (n : ℝ) ^ (1 / (t : ℝ)) := Real.rpow_nonneg hn0 _
  refine ⟨?_, Nat.lt_floor_add_one _⟩
  have hF_le : (F : ℝ) ≤ (n : ℝ) ^ (1 / (t : ℝ)) := Nat.floor_le hrpow_nonneg
  have hpow_le : ((F : ℝ)) ^ t ≤ ((n : ℝ) ^ (1 / (t : ℝ))) ^ t :=
    pow_le_pow_left₀ (Nat.cast_nonneg F) hF_le t
  rw [← Real.rpow_natCast ((n : ℝ) ^ (1 / (t : ℝ))) t, ← Real.rpow_mul hn0,
    one_div_mul_cancel ht_ne, Real.rpow_one] at hpow_le
  exact_mod_cast hpow_le

/-- A composable sequence of `M`-wide rectangle merges transforming `ℱ₁` into `ℱ₂`. -/
def MergeChain (M : ℕ) (ℱ₁ ℱ₂ : Finset AxisRect) : Prop :=
  ∃ (L : ℕ) (fam : Fin (L + 1) → Finset AxisRect),
    fam 0 = ℱ₁ ∧
    fam ⟨L, Nat.lt_succ_self L⟩ = ℱ₂ ∧
    (∀ (s : ℕ) (hs : s < L),
      ∃ R S, R ∈ fam ⟨s, Nat.lt_succ_of_lt hs⟩ ∧ S ∈ fam ⟨s, Nat.lt_succ_of_lt hs⟩ ∧ R ≠ S ∧
        fam ⟨s + 1, Nat.succ_lt_succ hs⟩ =
          insert (R.merge S) ((fam ⟨s, Nat.lt_succ_of_lt hs⟩ \ {R}) \ {S}) ∧
        (fam ⟨s + 1, Nat.succ_lt_succ hs⟩).card = (fam ⟨s, Nat.lt_succ_of_lt hs⟩).card - 1) ∧
    (∀ (s : Fin (L + 1)) (R : AxisRect) (hR : R ∈ fam s),
      (redGraph (fam s)).degree ⟨R, hR⟩ < M)

theorem MergeChain_def (M : ℕ) (ℱ₁ ℱ₂ : Finset AxisRect) :
    MergeChain M ℱ₁ ℱ₂ ↔
      ∃ (L : ℕ) (fam : Fin (L + 1) → Finset AxisRect),
        fam 0 = ℱ₁ ∧
        fam ⟨L, Nat.lt_succ_self L⟩ = ℱ₂ ∧
        (∀ (s : ℕ) (hs : s < L),
          ∃ R S, R ∈ fam ⟨s, Nat.lt_succ_of_lt hs⟩ ∧ S ∈ fam ⟨s, Nat.lt_succ_of_lt hs⟩ ∧ R ≠ S ∧
            fam ⟨s + 1, Nat.succ_lt_succ hs⟩ =
              insert (R.merge S) ((fam ⟨s, Nat.lt_succ_of_lt hs⟩ \ {R}) \ {S}) ∧
            (fam ⟨s + 1, Nat.succ_lt_succ hs⟩).card = (fam ⟨s, Nat.lt_succ_of_lt hs⟩).card - 1) ∧
        (∀ (s : Fin (L + 1)) (R : AxisRect) (hR : R ∈ fam s),
          (redGraph (fam s)).degree ⟨R, hR⟩ < M) := Iff.rfl

theorem MergeChain.refl {M : ℕ} {ℱ : Finset AxisRect}
    (hwide : ∀ R (hR : R ∈ ℱ), (redGraph ℱ).degree ⟨R, hR⟩ < M) :
    MergeChain M ℱ ℱ :=
  ⟨0, fun _ ↦ ℱ, rfl, rfl, fun _ hs ↦ by omega, fun _ R hR ↦ hwide R hR⟩

theorem MergeChain.single {M : ℕ} {ℱ : Finset AxisRect} {R S : AxisRect}
    (hR : R ∈ ℱ) (hS : S ∈ ℱ) (hRS : R ≠ S)
    (hcard : (insert (R.merge S) ((ℱ \ {R}) \ {S})).card = ℱ.card - 1)
    (hwide1 : ∀ T (hT : T ∈ ℱ), (redGraph ℱ).degree ⟨T, hT⟩ < M)
    (hwide2 : ∀ T (hT : T ∈ insert (R.merge S) ((ℱ \ {R}) \ {S})),
      (redGraph (insert (R.merge S) ((ℱ \ {R}) \ {S}))).degree ⟨T, hT⟩ < M) :
    MergeChain M ℱ (insert (R.merge S) ((ℱ \ {R}) \ {S})) := by
  let fam : Fin 2 → Finset AxisRect := fun i ↦
    if i.val = 0 then ℱ else insert (R.merge S) ((ℱ \ {R}) \ {S})
  refine ⟨1, fam, rfl, rfl, fun s hs ↦ ?_, fun i T hT ↦ ?_⟩
  · have hs0 : s = 0 := by omega
    subst hs0
    exact ⟨R, S, hR, hS, hRS, rfl, hcard⟩
  · fin_cases i
    · exact hwide1 T hT
    · exact hwide2 T hT

theorem MergeChain.trans {M : ℕ} {ℱ₁ ℱ₂ ℱ₃ : Finset AxisRect}
    (h12 : MergeChain M ℱ₁ ℱ₂) (h23 : MergeChain M ℱ₂ ℱ₃) :
    MergeChain M ℱ₁ ℱ₃ := by
  rcases h12 with ⟨L₁, fam₁, h1_0, h1_end, h1_step, h1_wide⟩
  rcases h23 with ⟨L₂, fam₂, h2_0, h2_end, h2_step, h2_wide⟩
  let fam : Fin (L₁ + L₂ + 1) → Finset AxisRect := fun i ↦
    if hi : i.val ≤ L₁ then fam₁ ⟨i.val, Nat.lt_succ_of_le hi⟩ else fam₂ ⟨i.val - L₁, by omega⟩
  have hfam_left : ∀ (s : ℕ) (hs : s ≤ L₁),
      fam ⟨s, by omega⟩ = fam₁ ⟨s, Nat.lt_succ_of_le hs⟩ := fun s hs ↦ by
    simp [fam, hs]
  have hfam_right : ∀ (s : ℕ) (hs : s ≤ L₂),
      fam ⟨L₁ + s, by omega⟩ = fam₂ ⟨s, Nat.lt_succ_of_le hs⟩ := by
    intro s hs
    rcases Nat.eq_zero_or_pos s with rfl | hspos
    · have heq : (⟨L₁ + 0, by omega⟩ : Fin (L₁ + L₂ + 1)) = ⟨L₁, by omega⟩ := by ext; simp
      rw [heq, hfam_left L₁ le_rfl, h1_end, ← h2_0]; rfl
    · have hnot : ¬ (L₁ + s ≤ L₁) := by omega
      simp only [fam, hnot, ↓reduceDIte]; congr 1; ext; simp
  refine ⟨L₁ + L₂, fam, (hfam_left 0 (Nat.zero_le _)).trans h1_0,
    (hfam_right L₂ le_rfl).trans h2_end, fun s hs ↦ ?_, fun i T hT ↦ ?_⟩
  · by_cases hs1 : s < L₁
    · rcases h1_step s hs1 with ⟨R, S, hR, hS, hRS, hnext, hcard⟩
      have h0 : fam ⟨s, Nat.lt_succ_of_lt hs⟩ = fam₁ ⟨s, Nat.lt_succ_of_lt hs1⟩ :=
        hfam_left s (by omega)
      have h1 : fam ⟨s + 1, Nat.succ_lt_succ hs⟩ = fam₁ ⟨s + 1, Nat.succ_lt_succ hs1⟩ :=
        hfam_left (s + 1) (by omega)
      rw [h0, h1]
      exact ⟨R, S, hR, hS, hRS, hnext, hcard⟩
    · have hs2 : s - L₁ < L₂ := by omega
      rcases h2_step (s - L₁) hs2 with ⟨R, S, hR, hS, hRS, hnext, hcard⟩
      have heq0 : (⟨s, Nat.lt_succ_of_lt hs⟩ : Fin (L₁ + L₂ + 1)) =
          ⟨L₁ + (s - L₁), by omega⟩ := by ext; simp; omega
      have heq1 : (⟨s + 1, Nat.succ_lt_succ hs⟩ : Fin (L₁ + L₂ + 1)) =
          ⟨L₁ + (s - L₁ + 1), by omega⟩ := by ext; simp; omega
      rw [heq0, hfam_right (s - L₁) (by omega), heq1, hfam_right (s - L₁ + 1) (by omega)]
      exact ⟨R, S, hR, hS, hRS, hnext, hcard⟩
  · by_cases hi : i.val ≤ L₁
    · have h0 : fam i = fam₁ ⟨i.val, Nat.lt_succ_of_le hi⟩ := hfam_left i.val hi
      have hT' : T ∈ fam₁ ⟨i.val, Nat.lt_succ_of_le hi⟩ := by rwa [← h0]
      have hw := h1_wide ⟨i.val, Nat.lt_succ_of_le hi⟩ T hT'
      rw [redGraph_degree_eq] at hw ⊢
      simpa [h0] using hw
    · have h0 : fam i = fam₂ ⟨i.val - L₁, by omega⟩ := by
        have heq : i = ⟨L₁ + (i.val - L₁), by omega⟩ := by ext; simp; omega
        exact (congrArg fam heq).trans (hfam_right (i.val - L₁) (by omega))
      have hT' : T ∈ fam₂ ⟨i.val - L₁, by omega⟩ := by rwa [← h0]
      have hw := h2_wide ⟨i.val - L₁, by omega⟩ T hT'
      rw [redGraph_degree_eq] at hw ⊢
      simpa [h0] using hw

theorem MergeChain.to_pointSetTwinWidth {P : Finset Point2} {M : ℕ} {Rlast : AxisRect}
    (hP : P.Nonempty) (hc : MergeChain M (P.image AxisRect.singleton) {Rlast}) :
    pointSetTwinWidth P ≤ M := by
  rcases hc with ⟨L, fam, hinit, hfinal, hstep, hwide⟩
  let sms : StutterMergeSeq (P.image AxisRect.singleton) M := {
    len := L
    families := fam
    init := hinit
    step := fun t ht ↦ Or.inr (hstep t ht)
    final_card := by rw [hfinal, Finset.card_singleton]
    wide := hwide
  }
  rcases mergeSequence_of_stutter sms with ⟨ms, hms⟩
  exact pointSetTwinWidth_le hP hms

theorem MergeChain.union_bounded_left {M : ℕ} {ℱ₁ ℱ₁' ℱ₂ : Finset AxisRect}
    {B₁ : AxisRect}
    (hsub₁ : ∀ R ∈ ℱ₁, R ≤ B₁)
    (hh1 : ∀ S ∈ ℱ₂, B₁.IsHomogeneous S)
    (hw2 : ∀ S (hS : S ∈ ℱ₂), (redGraph ℱ₂).degree ⟨S, hS⟩ < M)
    (hc : MergeChain M ℱ₁ ℱ₁') :
    MergeChain M (ℱ₁ ∪ ℱ₂) (ℱ₁' ∪ ℱ₂) := by
  classical
  rcases hc with ⟨L', fam, h0, hend, hstep, hw1⟩
  have hfam_le : ∀ (t : ℕ) (ht : t < L' + 1) (R : AxisRect), R ∈ fam ⟨t, ht⟩ → R ≤ B₁ := by
    intro t; induction t with
    | zero =>
      intro ht R hR
      have h0' : fam ⟨0, ht⟩ = ℱ₁ := h0
      rw [h0'] at hR; exact hsub₁ R hR
    | succ t iht =>
      intro ht R hR; rcases hstep t (by omega) with ⟨A, B, hA, hB, _, hnext, _⟩
      rw [hnext] at hR; rcases Finset.mem_insert.mp hR with rfl | hR'
      · exact AxisRect.merge_le (iht (by omega) A hA) (iht (by omega) B hB)
      · exact iht (by omega) R (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hR').1).1
  have hfam_hom : ∀ (t : ℕ) (ht : t < L' + 1) (R : AxisRect), R ∈ fam ⟨t, ht⟩ →
      ∀ U ∈ ℱ₂, R.IsHomogeneous U := fun t ht R hR U hU ↦
    AxisRect.isHomogeneous_of_subrect (hfam_le t ht R hR) (AxisRect.subrect_refl U) (hh1 U hU)
  have hdisj : ∀ s : Fin (L' + 1), Disjoint (fam s) ℱ₂ := by
    intro s; rw [Finset.disjoint_left]; intro R hR hS
    exact AxisRect.not_isHomogeneous_self R (hfam_hom s.val s.isLt R hR R hS)
  refine ⟨L', fun s ↦ fam s ∪ ℱ₂, by dsimp only; rw [h0], by dsimp only; rw [hend],
    fun s hs ↦ ?_, fun s T hT ↦ ?_⟩
  · rcases hstep s hs with ⟨R, S, hR, hS, hRS, hnext, hcard⟩
    have hd0 := hdisj ⟨s, Nat.lt_succ_of_lt hs⟩
    have hd1 := hdisj ⟨s + 1, Nat.succ_lt_succ hs⟩
    have hR2 : R ∉ ℱ₂ := Finset.disjoint_left.mp hd0 hR
    have hS2 : S ∉ ℱ₂ := Finset.disjoint_left.mp hd0 hS
    have hsdiff_eq : ((fam ⟨s, Nat.lt_succ_of_lt hs⟩ ∪ ℱ₂) \ {R}) \ {S} =
        ((fam ⟨s, Nat.lt_succ_of_lt hs⟩ \ {R}) \ {S}) ∪ ℱ₂ := by
      ext T; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hT | hT, hTR⟩, hTS⟩
        · exact Or.inl ⟨⟨hT, hTR⟩, hTS⟩
        · exact Or.inr hT
      · rintro (⟨⟨hT, hTR⟩, hTS⟩ | hT)
        · exact ⟨⟨Or.inl hT, hTR⟩, hTS⟩
        · exact ⟨⟨Or.inr hT, fun h ↦ hR2 (h ▸ hT)⟩, fun h ↦ hS2 (h ▸ hT)⟩
    refine ⟨R, S, Finset.mem_union_left _ hR, Finset.mem_union_left _ hS, hRS, ?_, ?_⟩
    · dsimp only; rw [hnext, hsdiff_eq, Finset.insert_union]
    · dsimp only
      rw [Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd0, hcard]
      have hpos : 1 ≤ (fam ⟨s, Nat.lt_succ_of_lt hs⟩).card := Finset.card_pos.mpr ⟨R, hR⟩
      omega
  · rw [redGraph_degree_eq]
    rcases Finset.mem_union.mp hT with hT1 | hT2
    · have hsub : ((fam s ∪ ℱ₂).filter fun U ↦ U ≠ T ∧ ¬ T.IsHomogeneous U) ⊆
          ((fam s).filter fun U ↦ U ≠ T ∧ ¬ T.IsHomogeneous U) := by
        intro U hU; rcases Finset.mem_filter.mp hU with ⟨hUm, hUne, hUnh⟩
        rcases Finset.mem_union.mp hUm with hU1 | hU2
        · exact Finset.mem_filter.mpr ⟨hU1, hUne, hUnh⟩
        · exact absurd (hfam_hom s.val s.isLt T hT1 U hU2) hUnh
      have hw := hw1 s T hT1; rw [redGraph_degree_eq] at hw
      exact lt_of_le_of_lt (Finset.card_le_card hsub) hw
    · have hsub : ((fam s ∪ ℱ₂).filter fun U ↦ U ≠ T ∧ ¬ T.IsHomogeneous U) ⊆
          (ℱ₂.filter fun U ↦ U ≠ T ∧ ¬ T.IsHomogeneous U) := by
        intro U hU; rcases Finset.mem_filter.mp hU with ⟨hUm, hUne, hUnh⟩
        rcases Finset.mem_union.mp hUm with hU1 | hU2
        · exact absurd (AxisRect.isHomogeneous_symm (hfam_hom s.val s.isLt U hU1 T hT2)) hUnh
        · exact Finset.mem_filter.mpr ⟨hU2, hUne, hUnh⟩
      have hw := hw2 T hT2; rw [redGraph_degree_eq] at hw
      exact lt_of_le_of_lt (Finset.card_le_card hsub) hw

theorem MergeChain.union_bounded_right {M : ℕ} {ℱ₁ ℱ₂ ℱ₂' : Finset AxisRect}
    {B₂ : AxisRect}
    (hsub₂ : ∀ S ∈ ℱ₂, S ≤ B₂)
    (hh1 : ∀ R ∈ ℱ₁, R.IsHomogeneous B₂)
    (hw1 : ∀ R (hR : R ∈ ℱ₁), (redGraph ℱ₁).degree ⟨R, hR⟩ < M)
    (hc : MergeChain M ℱ₂ ℱ₂') :
    MergeChain M (ℱ₁ ∪ ℱ₂) (ℱ₁ ∪ ℱ₂') := by
  rw [Finset.union_comm ℱ₁ ℱ₂, Finset.union_comm ℱ₁ ℱ₂']
  exact MergeChain.union_bounded_left hsub₂
    (fun R hR ↦ AxisRect.isHomogeneous_symm (hh1 R hR)) hw1 hc

theorem mergeChain_of_pointSet {P : Finset Point2} (hP : P.Nonempty) :
    ∃ Rlast : AxisRect, MergeChain (pointSetTwinWidth P) (P.image AxisRect.singleton) {Rlast} := by
  rcases pointSetTwinWidth_spec hP with ⟨ms, hms⟩
  have hpos : 0 < P.card := hP.card_pos
  let ilast : Fin P.card := ⟨P.card - 1, Nat.sub_lt hpos Nat.one_pos⟩
  rcases Finset.card_eq_one.mp (ms.final_card hpos) with ⟨Rlast, hRlast⟩
  refine ⟨Rlast, P.card - 1, fun s ↦ ms.families ⟨s.val, by omega⟩, ms.init hpos, ?_, ?_, ?_⟩
  · have heq : (⟨(P.card - 1 : ℕ), by omega⟩ : Fin P.card) = ilast := rfl
    dsimp only; rw [heq, hRlast]
  · intro s hs
    rcases ms.step s (by omega) with ⟨R, S, hR, hS, hRS, hnext⟩
    refine ⟨R, S, hR, hS, hRS, hnext, ?_⟩
    have hc0 := ms.card_families ⟨s, by omega⟩
    have hc1 := ms.card_families ⟨s + 1, by omega⟩
    dsimp only at hc0 hc1 ⊢
    omega
  · intro s R hR
    exact hms ⟨s.val, by omega⟩ R hR

theorem MergeChain.mono {M₁ M₂ : ℕ} (hM : M₁ ≤ M₂) {ℱ₁ ℱ₂ : Finset AxisRect}
    (hc : MergeChain M₁ ℱ₁ ℱ₂) : MergeChain M₂ ℱ₁ ℱ₂ := by
  rcases hc with ⟨L, fam, h0, hend, hstep, hwide⟩
  exact ⟨L, fam, h0, hend, hstep, fun s R hR ↦ lt_of_lt_of_le (hwide s R hR) hM⟩

private noncomputable def mergeChainPts (P : Finset Point2) {L : ℕ}
    (fam : Fin (L + 1) → Finset AxisRect)
    (hstep : ∀ (s : ℕ) (hs : s < L),
      ∃ R S, R ∈ fam ⟨s, Nat.lt_succ_of_lt hs⟩ ∧ S ∈ fam ⟨s, Nat.lt_succ_of_lt hs⟩ ∧ R ≠ S ∧
        fam ⟨s + 1, Nat.succ_lt_succ hs⟩ =
          insert (R.merge S) ((fam ⟨s, Nat.lt_succ_of_lt hs⟩ \ {R}) \ {S}) ∧
        (fam ⟨s + 1, Nat.succ_lt_succ hs⟩).card = (fam ⟨s, Nat.lt_succ_of_lt hs⟩).card - 1) :
    ∀ (s : ℕ), s < L + 1 → AxisRect → Finset Point2
  | 0, _, R => by
      classical
      exact if h : ∃ p ∈ P, AxisRect.singleton p = R then {h.choose} else ∅
  | s + 1, hs, R => by
      classical
      let A := Classical.choose (hstep s (by omega))
      let B := Classical.choose (Classical.choose_spec (hstep s (by omega)))
      exact if R = A.merge B then
        mergeChainPts P fam hstep s (by omega) A ∪ mergeChainPts P fam hstep s (by omega) B
      else mergeChainPts P fam hstep s (by omega) R

theorem mergeChain_bbox_of_pointSet {P : Finset Point2} (hP : P.Nonempty) :
    MergeChain (pointSetTwinWidth P) (P.image AxisRect.singleton) {AxisRect.bbox P hP} := by
  classical
  rcases mergeChain_of_pointSet hP with ⟨Rlast, L, fam, h0, hend, hstep, hwide⟩
  let pts := mergeChainPts P fam hstep
  have hinv : ∀ (s : ℕ) (hs : s < L + 1),
      (∀ R ∈ fam ⟨s, hs⟩, ∃ hne : (pts s hs R).Nonempty,
        pts s hs R ⊆ P ∧ R = AxisRect.bbox (pts s hs R) hne) ∧
      (∀ R S, R ∈ fam ⟨s, hs⟩ → S ∈ fam ⟨s, hs⟩ → R ≠ S → Disjoint (pts s hs R) (pts s hs S)) ∧
      ((fam ⟨s, hs⟩).biUnion (pts s hs) = P) := by
    intro s; induction s with
    | zero =>
      intro hs; refine ⟨?_, ?_, ?_⟩
      · intro R hR
        have h0' : fam ⟨0, hs⟩ = P.image AxisRect.singleton := h0
        rw [h0'] at hR; rcases Finset.mem_image.mp hR with ⟨p, hp, rfl⟩
        have hex : ∃ q ∈ P, AxisRect.singleton q = AxisRect.singleton p := ⟨p, hp, rfl⟩
        have hpt : pts 0 hs (AxisRect.singleton p) = {p} := by
          simp only [pts, mergeChainPts, hex, ↓reduceDIte, Finset.singleton_inj]
          exact AxisRect.singleton_inj.mp hex.choose_spec.2
        refine ⟨by rw [hpt]; exact Finset.singleton_nonempty p,
          by rw [hpt]; exact Finset.singleton_subset_iff.mpr hp, ?_⟩
        rw [AxisRect.bbox_congr hpt (by rw [hpt]; exact Finset.singleton_nonempty p)
          (Finset.singleton_nonempty p)]
        exact (AxisRect.bbox_singleton p).symm
      · intro R S hR hS hRS
        have h0' : fam ⟨0, hs⟩ = P.image AxisRect.singleton := h0
        rw [h0'] at hR hS; rcases Finset.mem_image.mp hR with ⟨p, hp, rfl⟩
        rcases Finset.mem_image.mp hS with ⟨q, hq, rfl⟩
        have hexp : ∃ u ∈ P, AxisRect.singleton u = AxisRect.singleton p := ⟨p, hp, rfl⟩
        have hexq : ∃ u ∈ P, AxisRect.singleton u = AxisRect.singleton q := ⟨q, hq, rfl⟩
        simp only [pts, mergeChainPts, hexp, hexq, ↓reduceDIte, Finset.disjoint_singleton]
        rw [AxisRect.singleton_inj.mp hexp.choose_spec.2,
          AxisRect.singleton_inj.mp hexq.choose_spec.2]
        exact fun h ↦ hRS (congrArg AxisRect.singleton h)
      · have h0' : fam ⟨0, hs⟩ = P.image AxisRect.singleton := h0
        rw [h0']; ext q; simp only [Finset.mem_biUnion, Finset.mem_image, pts, mergeChainPts]
        constructor
        · rintro ⟨_, ⟨p, hp, rfl⟩, hq⟩
          have hex : ∃ u ∈ P, AxisRect.singleton u = AxisRect.singleton p := ⟨p, hp, rfl⟩
          simp only [hex, ↓reduceDIte, Finset.mem_singleton] at hq
          rw [hq]; exact hex.choose_spec.1
        · intro hq
          have hex : ∃ u ∈ P, AxisRect.singleton u = AxisRect.singleton q := ⟨q, hq, rfl⟩
          refine ⟨AxisRect.singleton q, ⟨q, hq, rfl⟩, ?_⟩
          simp only [hex, ↓reduceDIte, Finset.mem_singleton]
          exact (AxisRect.singleton_inj.mp hex.choose_spec.2).symm
    | succ s ihs =>
      intro hs
      rcases ihs (by omega) with ⟨hbox, hdisj, hunion⟩
      let A := Classical.choose (hstep s (by omega))
      let B := Classical.choose (Classical.choose_spec (hstep s (by omega)))
      rcases Classical.choose_spec (Classical.choose_spec (hstep s (by omega))) with
        ⟨hA, hB, hAB, hnext, hcard⟩
      have hnot_mem : A.merge B ∉ (fam ⟨s, by omega⟩ \ {A}) \ {B} := by
        intro hmem
        have hsub : ((fam ⟨s, by omega⟩ \ {A}) \ {B}).card = (fam ⟨s, by omega⟩).card - 2 := by
          rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr
                (Finset.mem_sdiff.mpr ⟨hB, Finset.notMem_singleton.mpr hAB.symm⟩)),
            Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hA)]
          simp only [Finset.card_singleton]; omega
        have hc_eq : (fam ⟨s + 1, hs⟩).card = (fam ⟨s, by omega⟩).card - 2 := by
          rw [hnext, Finset.insert_eq_of_mem hmem, hsub]
        have h2 : 2 ≤ (fam ⟨s, by omega⟩).card :=
          Finset.one_lt_card.mpr ⟨A, hA, B, hB, hAB⟩
        omega
      have hpts_ab : pts (s + 1) hs (A.merge B) = pts s (by omega) A ∪ pts s (by omega) B := by
        simp only [pts, mergeChainPts, A, B, ↓reduceIte]
      have hpts_other : ∀ T ∈ (fam ⟨s, by omega⟩ \ {A}) \ {B},
          pts (s + 1) hs T = pts s (by omega) T := by
        intro T hT; have hne : T ≠ A.merge B := fun h ↦ hnot_mem (h ▸ hT)
        simp only [pts, mergeChainPts, A, B, hne, ↓reduceIte]
      rcases hbox A hA with ⟨hneA, hsubA, hAbox⟩
      rcases hbox B hB with ⟨hneB, hsubB, hBbox⟩
      have hneAB : (pts s (by omega) A ∪ pts s (by omega) B).Nonempty :=
        ⟨hneA.choose, Finset.mem_union_left _ hneA.choose_spec⟩
      refine ⟨?_, ?_, ?_⟩
      · intro R hR; rw [hnext] at hR; rcases Finset.mem_insert.mp hR with rfl | hR'
        · refine ⟨by rw [hpts_ab]; exact hneAB,
            by rw [hpts_ab]; exact Finset.union_subset hsubA hsubB, ?_⟩
          rw [AxisRect.bbox_congr hpts_ab (by rw [hpts_ab]; exact hneAB) hneAB,
            AxisRect.bbox_union hneA hneB, ← hAbox, ← hBbox]
        · rcases hbox R (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hR').1).1 with
            ⟨hneR, hsubR, hRbox⟩
          refine ⟨by rw [hpts_other R hR']; exact hneR,
            by rw [hpts_other R hR']; exact hsubR, ?_⟩
          rw [AxisRect.bbox_congr (hpts_other R hR') (by rw [hpts_other R hR']; exact hneR) hneR]
          exact hRbox
      · intro R S hR hS hRS; rw [hnext] at hR hS
        rcases Finset.mem_insert.mp hR with rfl | hR' <;>
          rcases Finset.mem_insert.mp hS with rfl | hS'
        · exact absurd rfl hRS
        · rw [hpts_ab, hpts_other S hS', Finset.disjoint_union_left]
          rcases Finset.mem_sdiff.mp hS' with ⟨hS1, hSB⟩
          rcases Finset.mem_sdiff.mp hS1 with ⟨hSf, hSA⟩
          exact ⟨hdisj _ _ hA hSf (fun h ↦ hSA (Finset.mem_singleton.mpr h.symm)),
            hdisj _ _ hB hSf (fun h ↦ hSB (Finset.mem_singleton.mpr h.symm))⟩
        · rw [hpts_ab, hpts_other R hR', Finset.disjoint_union_right]
          rcases Finset.mem_sdiff.mp hR' with ⟨hR1, hRB⟩
          rcases Finset.mem_sdiff.mp hR1 with ⟨hRf, hRA⟩
          exact ⟨hdisj _ _ hRf hA (fun h ↦ hRA (Finset.mem_singleton.mpr h)),
            hdisj _ _ hRf hB (fun h ↦ hRB (Finset.mem_singleton.mpr h))⟩
        · rw [hpts_other R hR', hpts_other S hS']
          exact hdisj R S (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hR').1).1
            (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hS').1).1 hRS
      · rw [← hunion]; ext q; rw [hnext]
        simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton]
        constructor
        · rintro ⟨T, rfl | ⟨⟨hTf, hTA⟩, hTB⟩, hq⟩
          · rw [hpts_ab, Finset.mem_union] at hq
            rcases hq with hq | hq
            · exact ⟨A, hA, hq⟩
            · exact ⟨B, hB, hq⟩
          · rw [hpts_other T (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr
              ⟨hTf, Finset.notMem_singleton.mpr hTA⟩, Finset.notMem_singleton.mpr hTB⟩)] at hq
            exact ⟨T, hTf, hq⟩
        · rintro ⟨T, hTf, hq⟩
          by_cases hTA : T = A
          · subst hTA; exact ⟨_, Or.inl rfl, by rw [hpts_ab]; exact Finset.mem_union_left _ hq⟩
          · by_cases hTB : T = B
            · subst hTB; exact ⟨_, Or.inl rfl, by rw [hpts_ab]; exact Finset.mem_union_right _ hq⟩
            · have hT' : T ∈ (fam ⟨s, by omega⟩ \ {A}) \ {B} :=
                Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr
                  ⟨hTf, Finset.notMem_singleton.mpr hTA⟩, Finset.notMem_singleton.mpr hTB⟩
              exact ⟨T, Or.inr ⟨⟨hTf, hTA⟩, hTB⟩, by rw [hpts_other T hT']; exact hq⟩
  rcases hinv L (Nat.lt_succ_self L) with ⟨hboxL, _, hunionL⟩
  have hmemL : Rlast ∈ fam ⟨L, Nat.lt_succ_self L⟩ := by
    rw [hend]; exact Finset.mem_singleton_self _
  rcases hboxL Rlast hmemL with ⟨hneL, _, hRlast_box⟩
  have hpts_eq : pts L (Nat.lt_succ_self L) Rlast = P := by
    rw [← hunionL, hend, Finset.singleton_biUnion]
  have hbox_eq : Rlast = AxisRect.bbox P hP :=
    hRlast_box.trans (AxisRect.bbox_congr hpts_eq hneL hP)
  rw [← hbox_eq]
  exact ⟨L, fam, h0, hend, hstep, hwide⟩

theorem pointSetTwinWidth_seq_le_of_strictMono_emb {L n : ℕ} (hL : 1 ≤ L)
    {Y : Fin L → ℝ} {X : Fin n → ℝ} (hX_gp : InGeneralPositionSeq X)
    (ι : Fin L → Fin n) (hι : StrictMono ι) (heq : ∀ r : Fin L, X (ι r) = Y r) :
    pointSetTwinWidth (seqToPointSet Y) ≤ pointSetTwinWidth (seqToPointSet X) := by
  classical
  let ptY : Fin L → Point2 := fun r ↦
    mkPoint2 (((r.val + 1 : ℕ) : ℝ) / ((L + 1 : ℕ) : ℝ)) (Y r)
  let ptX : Fin n → Point2 := fun i ↦
    mkPoint2 (((i.val + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) (X i)
  let subX : Finset Point2 := (Finset.univ : Finset (Fin L)).image fun r ↦ ptX (ι r)
  have hsubX_ne : subX.Nonempty := ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ ⟨0, hL⟩)⟩
  have hsubX_le : subX ⊆ seqToPointSet X := by
    intro q hq; rcases Finset.mem_image.mp hq with ⟨r, _, rfl⟩
    rw [seqToPointSet_def]; exact Finset.mem_image.mpr ⟨ι r, Finset.mem_univ _, rfl⟩
  let g : Point2 → Point2 := fun q ↦
    if h : ∃ r : Fin L, ptX (ι r) = q then ptY h.choose else q
  have hg_apply : ∀ r : Fin L, g (ptX (ι r)) = ptY r := by
    intro r; have hex : ∃ u : Fin L, ptX (ι u) = ptX (ι r) := ⟨r, rfl⟩
    simp only [g, hex, ↓reduceDIte]
    have hx := congrArg xCoord hex.choose_spec
    have hn1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    simp only [ptX, xCoord_mkPoint2, div_left_inj₀ (ne_of_gt hn1), Nat.cast_inj] at hx
    have hreq : hex.choose = r := hι.injective (Fin.ext (by omega)); rw [hreq]
  have himg : subX.image g = seqToPointSet Y := by
    rw [seqToPointSet_def]; ext q
    simp only [subX, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, ⟨r, rfl⟩, rfl⟩; exact ⟨r, (hg_apply r).symm⟩
    · rintro ⟨r, rfl⟩; exact ⟨ptX (ι r), ⟨r, rfl⟩, hg_apply r⟩
  rw [← himg]
  refine le_trans (pointSetTwinWidth_le_of_coordMono hsubX_ne ?_ ?_)
    (pointSetTwinWidth_le_of_subset (inGeneralPosition_seqToPointSet hX_gp) hsubX_le hsubX_ne)
  · intro p hp q hq
    rcases Finset.mem_image.mp hp with ⟨r₁, _, rfl⟩
    rcases Finset.mem_image.mp hq with ⟨r₂, _, rfl⟩
    rw [hg_apply r₁, hg_apply r₂]
    have hL1 : (0 : ℝ) < ((L + 1 : ℕ) : ℝ) := by positivity
    have hn1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    simp only [ptY, ptX, xCoord_mkPoint2, div_lt_div_iff_of_pos_right hL1,
      div_lt_div_iff_of_pos_right hn1, Nat.cast_lt]
    exact ⟨fun h ↦ Nat.add_lt_add_iff_right.mpr
        (Fin.lt_def.mp (hι.lt_iff_lt.mp (Fin.lt_def.mpr (Nat.add_lt_add_iff_right.mp h)))),
      fun h ↦ Nat.add_lt_add_iff_right.mpr
        (Fin.lt_def.mp (hι (Fin.lt_def.mpr (Nat.add_lt_add_iff_right.mp h))))⟩
  · intro p hp q hq
    rcases Finset.mem_image.mp hp with ⟨r₁, _, rfl⟩
    rcases Finset.mem_image.mp hq with ⟨r₂, _, rfl⟩
    rw [hg_apply r₁, hg_apply r₂]; simp only [ptY, ptX, yCoord_mkPoint2, heq]

/-- Direct sum of two point sets (`P₁` strictly left-of and below `P₂`) has twin-width at most
`max (pointSetTwinWidth P₁) (pointSetTwinWidth P₂)`. -/
theorem pointSetTwinWidth_union_le_of_directSum {P₁ P₂ : Finset Point2}
    (hP₁ : P₁.Nonempty) (hP₂ : P₂.Nonempty)
    (hdir : ∀ p ∈ P₁, ∀ q ∈ P₂, xCoord p < xCoord q ∧ yCoord p < yCoord q) :
    pointSetTwinWidth (P₁ ∪ P₂) ≤ max (pointSetTwinWidth P₁) (pointSetTwinWidth P₂) := by
  classical
  set M := max (pointSetTwinWidth P₁) (pointSetTwinWidth P₂)
  have hM_pos : 1 ≤ M := le_trans (one_le_pointSetTwinWidth hP₁) (le_max_left _ _)
  let B₁ := AxisRect.bbox P₁ hP₁; let B₂ := AxisRect.bbox P₂ hP₂
  have hhom12 : B₁.IsHomogeneous B₂ := by
    rcases Finset.exists_mem_eq_sup' hP₁ xCoord with ⟨p₁x, hp₁x, hxp₁⟩
    rcases Finset.exists_mem_eq_inf' hP₂ xCoord with ⟨p₂x, hp₂x, hxp₂⟩
    rcases Finset.exists_mem_eq_sup' hP₁ yCoord with ⟨p₁y, hp₁y, hyp₁⟩
    rcases Finset.exists_mem_eq_inf' hP₂ yCoord with ⟨p₂y, hp₂y, hyp₂⟩
    refine ⟨Or.inl ?_, Or.inl ?_⟩
    · change P₁.sup' hP₁ xCoord < P₂.inf' hP₂ xCoord
      rw [hxp₁, hxp₂]; exact (hdir p₁x hp₁x p₂x hp₂x).1
    · change P₁.sup' hP₁ yCoord < P₂.inf' hP₂ yCoord
      rw [hyp₁, hyp₂]; exact (hdir p₁y hp₁y p₂y hp₂y).2
  have hsub₁ : ∀ R ∈ P₁.image AxisRect.singleton, R ≤ B₁ := by
    intro R hR; rcases Finset.mem_image.mp hR with ⟨p, hp, rfl⟩; exact AxisRect.singleton_le_bbox hp
  have hsub₂ : ∀ S ∈ P₂.image AxisRect.singleton, S ≤ B₂ := by
    intro S hS; rcases Finset.mem_image.mp hS with ⟨q, hq, rfl⟩; exact AxisRect.singleton_le_bbox hq
  have hc₁M := (mergeChain_bbox_of_pointSet hP₁).mono (M₂ := M) (le_max_left _ _)
  have hc₂M := (mergeChain_bbox_of_pointSet hP₂).mono (M₂ := M) (le_max_right _ _)
  have hstep1 := MergeChain.union_bounded_left hsub₁
    (fun S hS ↦ AxisRect.isHomogeneous_of_subrect (AxisRect.subrect_refl B₁) (hsub₂ S hS) hhom12)
    (fun S hS ↦ by
      rcases hc₂M with ⟨_, fam2, h0, _, _, hwide⟩
      have hw := hwide 0 S (by rw [h0]; exact hS)
      rw [redGraph_degree_eq] at hw ⊢; simpa [h0] using hw) hc₁M
  have hstep2 := MergeChain.union_bounded_right hsub₂
    (fun R hR ↦ by rw [Finset.mem_singleton] at hR; exact hR ▸ hhom12)
    (fun R hR ↦ by
      have hlt := redGraph_degree_lt_card ({B₁} : Finset AxisRect) R hR
      rw [Finset.card_singleton] at hlt; omega) hc₂M
  have hB12_ne : B₁ ≠ B₂ := fun heq ↦ AxisRect.not_isHomogeneous_self B₁ (heq ▸ hhom12)
  have hunion12 : ({B₁} : Finset AxisRect) ∪ {B₂} = {B₁, B₂} := by ext x; simp
  have hsdiff12 : (({B₁, B₂} : Finset AxisRect) \ {B₁}) \ {B₂} = ∅ := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton,
      Finset.notMem_empty, iff_false]; tauto
  have hstep3 : MergeChain M ({B₁, B₂} : Finset AxisRect) {B₁.merge B₂} := by
    have hins : insert (B₁.merge B₂) ((({B₁, B₂} : Finset AxisRect) \ {B₁}) \ {B₂}) =
        {B₁.merge B₂} := by rw [hsdiff12]; ext x; simp
    rw [← hins]
    exact MergeChain.single (Finset.mem_insert_self B₁ _)
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self B₂)) hB12_ne
      (by rw [hins, Finset.card_singleton, Finset.card_pair hB12_ne])
      (fun T hT ↦ by
        rw [redGraph_degree_eq]
        have hemp :
            (({B₁, B₂} : Finset AxisRect).filter fun U ↦ U ≠ T ∧ ¬ T.IsHomogeneous U) = ∅ := by
          ext U; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
            Finset.notMem_empty, iff_false, not_and, not_not]
          rintro (rfl | rfl) hUT <;> rcases Finset.mem_insert.mp hT with rfl | hT'
          · exact absurd rfl hUT
          · rw [Finset.mem_singleton] at hT'; subst hT'; exact AxisRect.isHomogeneous_symm hhom12
          · exact hhom12
          · rw [Finset.mem_singleton] at hT'; subst hT'; exact absurd rfl hUT
        rw [hemp, Finset.card_empty]; exact hM_pos)
      (fun T hT ↦ by
        have hT' : T ∈ ({B₁.merge B₂} : Finset AxisRect) := hins ▸ hT
        have hlt := redGraph_degree_lt_card ({B₁.merge B₂} : Finset AxisRect) T hT'
        rw [Finset.card_singleton] at hlt
        rw [redGraph_degree_eq] at hlt ⊢; rw [hins]; omega)
  have hall : MergeChain M ((P₁ ∪ P₂).image AxisRect.singleton) {B₁.merge B₂} := by
    rw [Finset.image_union]; exact hstep1.trans ((hunion12 ▸ hstep2).trans hstep3)
  exact hall.to_pointSetTwinWidth (hP₁.mono Finset.subset_union_left)

/-- Any nonempty strictly increasing point set with distinct `x`-coordinates has twin-width
`≤ 1`. -/
theorem pointSetTwinWidth_le_one_of_strictMono {Q : Finset Point2} (hQ : Q.Nonempty)
    (hx_inj : ∀ p ∈ Q, ∀ q ∈ Q, xCoord p = xCoord q → p = q)
    (hmono : ∀ p ∈ Q, ∀ q ∈ Q, xCoord p < xCoord q → yCoord p < yCoord q) :
    pointSetTwinWidth Q ≤ 1 := by
  classical
  have hsing_le : ∀ p : Point2, pointSetTwinWidth ({p} : Finset Point2) ≤ 1 := by
    intro p; have hsing : ({p} : Finset Point2).Nonempty := Finset.singleton_nonempty p
    rcases exists_wide_mergeSequence hsing with ⟨_, ms, _⟩
    refine pointSetTwinWidth_le hsing (ms := ms) fun i R hR ↦ ?_
    have hlt := redGraph_degree_lt_card (ms.families i) R hR
    have hc := ms.card_families i; have hc1 : ({p} : Finset Point2).card = 1 := by simp
    omega
  suffices h : ∀ (n : ℕ) (S : Finset Point2), S.card = n → S.Nonempty →
      (∀ p ∈ S, ∀ q ∈ S, xCoord p = xCoord q → p = q) →
      (∀ p ∈ S, ∀ q ∈ S, xCoord p < xCoord q → yCoord p < yCoord q) →
      pointSetTwinWidth S ≤ 1 from h Q.card Q rfl hQ hx_inj hmono
  intro n; induction n with
  | zero => intro S hS hSne _ _; exfalso; exact Finset.card_ne_zero_of_mem hSne.choose_spec hS
  | succ n ih =>
    intro S hS hSne hSx hsmono
    rcases Nat.eq_zero_or_pos n with rfl | hnpos
    · rcases Finset.card_eq_one.mp hS with ⟨p, rfl⟩; exact hsing_le p
    · rcases Finset.exists_mem_eq_inf' hSne xCoord with ⟨p₀, hp₀, hxp₀⟩
      let S' := S.erase p₀
      have hS'card : S'.card = n := by rw [Finset.card_erase_of_mem hp₀, hS]; omega
      have hS'ne : S'.Nonempty := Finset.card_pos.mp (by omega)
      have hS_eq : {p₀} ∪ S' = S := by
        ext q; simp only [S', Finset.mem_union, Finset.mem_singleton, Finset.mem_erase]
        exact ⟨by rintro (rfl | ⟨_, hq⟩); exacts [hp₀, hq],
          fun hq ↦ by by_cases hqp : q = p₀; exacts [Or.inl hqp, Or.inr ⟨hqp, hq⟩]⟩
      have hdir : ∀ p ∈ ({p₀} : Finset Point2), ∀ q ∈ S',
          xCoord p < xCoord q ∧ yCoord p < yCoord q := by
        intro p hp q hq; rw [Finset.mem_singleton] at hp; subst hp
        have hqS : q ∈ S := Finset.mem_of_mem_erase hq
        have hxlt : xCoord p < xCoord q := lt_of_le_of_ne (hxp₀ ▸ Finset.inf'_le xCoord hqS)
          fun heq ↦ Finset.ne_of_mem_erase hq (hSx p hp₀ q hqS heq).symm
        exact ⟨hxlt, hsmono p hp₀ q hqS hxlt⟩
      rw [← hS_eq]
      exact le_trans (pointSetTwinWidth_union_le_of_directSum (Finset.singleton_nonempty p₀) hS'ne
        hdir) (max_le (hsing_le p₀) (ih S' hS'card hS'ne
          (fun p hp q hq ↦ hSx p (Finset.mem_of_mem_erase hp) q (Finset.mem_of_mem_erase hq))
          (fun p hp q hq ↦ hsmono p (Finset.mem_of_mem_erase hp) q (Finset.mem_of_mem_erase hq))))

/-- Pads `X₀` to length `n` with strictly increasing points in `(lo, hi)`. -/
noncomputable def padSeqIncreasing {L : ℕ} (X₀ : Fin L → ℝ) (n : ℕ) (_hLn : L ≤ n)
    (lo hi : ℝ) : Fin n → ℝ :=
  fun i ↦ if hiL : i.val < L then X₀ ⟨i.val, hiL⟩
    else lo + (hi - lo) * (((i.val - L + 1 : ℕ) : ℝ) / ((n - L + 1 : ℕ) : ℝ))

theorem padSeqIncreasing_def {L : ℕ} (X₀ : Fin L → ℝ) (n : ℕ) (hLn : L ≤ n) (lo hi : ℝ) :
    padSeqIncreasing X₀ n hLn lo hi = fun i ↦ if hiL : i.val < L then X₀ ⟨i.val, hiL⟩
      else lo + (hi - lo) * (((i.val - L + 1 : ℕ) : ℝ) / ((n - L + 1 : ℕ) : ℝ)) := rfl

theorem padSeqIncreasing_lt {L : ℕ} (X₀ : Fin L → ℝ) (n : ℕ) (hLn : L ≤ n)
    (lo hi : ℝ) (r : Fin L) :
    padSeqIncreasing X₀ n hLn lo hi ⟨r.val, lt_of_lt_of_le r.isLt hLn⟩ = X₀ r := by
  simp [padSeqIncreasing, r.isLt]

theorem padSeqIncreasing_tail_mem_Ioo {L : ℕ} (X₀ : Fin L → ℝ) (n : ℕ) (hLn : L ≤ n)
    {lo hi : ℝ} (hlohi : lo < hi) {i : Fin n} (hiL : ¬ i.val < L) :
    padSeqIncreasing X₀ n hLn lo hi i ∈ Set.Ioo lo hi := by
  simp only [padSeqIncreasing, hiL, ↓reduceDIte, Set.mem_Ioo]
  have hden_pos : (0 : ℝ) < ((n - L + 1 : ℕ) : ℝ) := by positivity
  have hnum_pos : (0 : ℝ) < ((i.val - L + 1 : ℕ) : ℝ) := by positivity
  have hnum_lt : ((i.val - L + 1 : ℕ) : ℝ) < ((n - L + 1 : ℕ) : ℝ) := by
    exact_mod_cast (by have := i.isLt; omega : i.val - L + 1 < n - L + 1)
  have hfrac_pos : 0 < ((i.val - L + 1 : ℕ) : ℝ) / ((n - L + 1 : ℕ) : ℝ) :=
    div_pos hnum_pos hden_pos
  have hfrac_lt : ((i.val - L + 1 : ℕ) : ℝ) / ((n - L + 1 : ℕ) : ℝ) < 1 :=
    (div_lt_one hden_pos).mpr hnum_lt
  exact ⟨by nlinarith, by nlinarith⟩

theorem padSeqIncreasing_inGeneralPosition {L : ℕ} {X₀ : Fin L → ℝ} (n : ℕ) (hLn : L ≤ n)
    {lo hi : ℝ} (hlohi : lo < hi) (hX₀_gp : InGeneralPositionSeq X₀)
    (hX₀_le : ∀ r : Fin L, X₀ r ≤ lo) :
    InGeneralPositionSeq (padSeqIncreasing X₀ n hLn lo hi) := by
  intro i j hij
  by_cases hiL : i.val < L <;> by_cases hjL : j.val < L
  · simp only [padSeqIncreasing, hiL, hjL, ↓reduceDIte] at hij
    have hidx : (⟨i.val, hiL⟩ : Fin L) = ⟨j.val, hjL⟩ := hX₀_gp hij
    exact Fin.ext (congrArg (Fin.val (n := L)) hidx)
  · have h1 : padSeqIncreasing X₀ n hLn lo hi i ≤ lo := by
      simpa [padSeqIncreasing, hiL] using hX₀_le ⟨i.val, hiL⟩
    have h2 := (padSeqIncreasing_tail_mem_Ioo X₀ n hLn hlohi hjL).1
    linarith
  · have h1 := (padSeqIncreasing_tail_mem_Ioo X₀ n hLn hlohi hiL).1
    have h2 : padSeqIncreasing X₀ n hLn lo hi j ≤ lo := by
      simpa [padSeqIncreasing, hjL] using hX₀_le ⟨j.val, hjL⟩
    linarith
  · simp only [padSeqIncreasing, hiL, hjL, ↓reduceDIte] at hij
    have hd_pos : (0 : ℝ) < hi - lo := sub_pos.mpr hlohi
    have hden_pos : (0 : ℝ) < ((n - L + 1 : ℕ) : ℝ) := by positivity
    have hmul := mul_left_cancel₀ (ne_of_gt hd_pos) (add_left_cancel hij)
    have hnum : ((i.val - L + 1 : ℕ) : ℝ) = ((j.val - L + 1 : ℕ) : ℝ) :=
      (div_left_inj₀ (ne_of_gt hden_pos)).mp hmul
    have hnat : i.val - L + 1 = j.val - L + 1 := Nat.cast_injective hnum
    exact Fin.ext (by omega)

theorem pointSetTwinWidth_padSeqIncreasing_le {L : ℕ} {X₀ : Fin L → ℝ} (n : ℕ)
    (hLn : L ≤ n) {lo hi : ℝ} (hlohi : lo < hi)
    (hX₀_le : ∀ r : Fin L, X₀ r ≤ lo)
    {d : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    (htww₀ : pointSetTwinWidth (seqToPointSet X₀) ≤ d) :
    pointSetTwinWidth (seqToPointSet (padSeqIncreasing X₀ n hLn lo hi)) ≤ d := by
  classical
  set X := padSeqIncreasing X₀ n hLn lo hi
  set P := seqToPointSet X
  have hPne : P.Nonempty := by rw [← Finset.card_pos, card_seqToPointSet]; omega
  let ptOf : Fin n → Point2 := fun i ↦
    mkPoint2 (((i.val + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) (X i)
  let P₁ : Finset Point2 := (Finset.univ : Finset (Fin L)).image fun r ↦
    ptOf ⟨r.val, lt_of_lt_of_le r.isLt hLn⟩
  let P₂ : Finset Point2 := (Finset.univ.filter fun i : Fin n ↦ L ≤ i.val).image ptOf
  have hP_union : P = P₁ ∪ P₂ := by
    ext q
    simp only [P, seqToPointSet_def, P₁, P₂, ptOf, Finset.mem_union, Finset.mem_image,
      Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨i, rfl⟩
      by_cases hiL : i.val < L
      · exact Or.inl ⟨⟨i.val, hiL⟩, rfl⟩
      · exact Or.inr ⟨i, by omega, rfl⟩
    · rintro (⟨r, rfl⟩ | ⟨i, _, rfl⟩)
      · exact ⟨⟨r.val, lt_of_lt_of_le r.isLt hLn⟩, rfl⟩
      · exact ⟨i, rfl⟩
  have hP₂_xinj : ∀ p ∈ P₂, ∀ q ∈ P₂, xCoord p = xCoord q → p = q := by
    intro p hp q hq hx
    rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hq with ⟨j, _, rfl⟩
    have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    simp only [ptOf, xCoord_mkPoint2, div_left_inj₀ (ne_of_gt hn_pos), Nat.cast_inj] at hx
    have hij : i = j := Fin.ext (by omega)
    subst hij; rfl
  have hP₂_mono : ∀ p ∈ P₂, ∀ q ∈ P₂, xCoord p < xCoord q → yCoord p < yCoord q := by
    intro p hp q hq hxy
    rcases Finset.mem_image.mp hp with ⟨i, hi_mem, rfl⟩
    rcases Finset.mem_image.mp hq with ⟨j, hj_mem, rfl⟩
    have hiL : L ≤ i.val := (Finset.mem_filter.mp hi_mem).2
    have hjL : L ≤ j.val := (Finset.mem_filter.mp hj_mem).2
    have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    simp only [ptOf, xCoord_mkPoint2, yCoord_mkPoint2,
      div_lt_div_iff_of_pos_right hn_pos, Nat.cast_lt] at hxy ⊢
    have hiL' : ¬ i.val < L := by omega
    have hjL' : ¬ j.val < L := by omega
    simp only [X, padSeqIncreasing, hiL', hjL', ↓reduceDIte]
    have hd_pos : (0 : ℝ) < hi - lo := sub_pos.mpr hlohi
    have hden_pos : (0 : ℝ) < ((n - L + 1 : ℕ) : ℝ) := by positivity
    have hfrac : ((i.val - L + 1 : ℕ) : ℝ) / ((n - L + 1 : ℕ) : ℝ) <
        ((j.val - L + 1 : ℕ) : ℝ) / ((n - L + 1 : ℕ) : ℝ) := by
      rw [div_lt_div_iff_of_pos_right hden_pos, Nat.cast_lt]; omega
    nlinarith
  rcases Nat.eq_zero_or_pos L with rfl | hLpos
  · have hP₂_eq : P = P₂ := by
      have hP₁_emp : P₁ = ∅ := by ext q; simp [P₁]
      rw [hP_union, hP₁_emp, Finset.empty_union]
    rw [hP₂_eq]
    exact le_trans (pointSetTwinWidth_le_one_of_strictMono (hP₂_eq ▸ hPne) hP₂_xinj hP₂_mono) hd
  · have hP₁_ne : P₁.Nonempty := ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ ⟨0, hLpos⟩)⟩
    let ptX₀ : Fin L → Point2 := fun r ↦
      mkPoint2 (((r.val + 1 : ℕ) : ℝ) / ((L + 1 : ℕ) : ℝ)) (X₀ r)
    let mapTo : Point2 → Point2 := fun q ↦
      if h : ∃ r : Fin L, ptX₀ r = q then
        ptOf ⟨h.choose.val, lt_of_lt_of_le h.choose.isLt hLn⟩
      else q
    have hmap_apply : ∀ r : Fin L,
        mapTo (ptX₀ r) = ptOf ⟨r.val, lt_of_lt_of_le r.isLt hLn⟩ := by
      intro r; have hex : ∃ u : Fin L, ptX₀ u = ptX₀ r := ⟨r, rfl⟩
      simp only [mapTo, hex, ↓reduceDIte]
      have hx := congrArg xCoord hex.choose_spec
      have hL1 : (0 : ℝ) < ((L + 1 : ℕ) : ℝ) := by positivity
      simp only [ptX₀, xCoord_mkPoint2, div_left_inj₀ (ne_of_gt hL1), Nat.cast_inj] at hx
      have hr_eq : hex.choose = r := Fin.ext (by omega); rw [hr_eq]
    have hP₁_eq : (seqToPointSet X₀).image mapTo = P₁ := by
      rw [seqToPointSet_def]; ext q
      simp only [P₁, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨_, ⟨r, rfl⟩, rfl⟩; exact ⟨r, (hmap_apply r).symm⟩
      · rintro ⟨r, rfl⟩; exact ⟨ptX₀ r, ⟨r, rfl⟩, hmap_apply r⟩
    have hPX₀_ne : (seqToPointSet X₀).Nonempty := by
      rw [← Finset.card_pos, card_seqToPointSet]; exact hLpos
    have htww_P₁ : pointSetTwinWidth P₁ ≤ d := by
      rw [← hP₁_eq]
      refine le_trans (pointSetTwinWidth_le_of_coordMono hPX₀_ne ?_ ?_) htww₀
      · intro p hp q hq
        rcases Finset.mem_image.mp hp with ⟨r₁, _, rfl⟩
        rcases Finset.mem_image.mp hq with ⟨r₂, _, rfl⟩
        rw [hmap_apply r₁, hmap_apply r₂]
        have hL1 : (0 : ℝ) < ((L + 1 : ℕ) : ℝ) := by positivity
        have hn1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
        simp only [ptOf, xCoord_mkPoint2, div_lt_div_iff_of_pos_right hL1,
          div_lt_div_iff_of_pos_right hn1, Nat.cast_lt]
      · intro p hp q hq
        rcases Finset.mem_image.mp hp with ⟨r₁, _, rfl⟩
        rcases Finset.mem_image.mp hq with ⟨r₂, _, rfl⟩
        rw [hmap_apply r₁, hmap_apply r₂]
        simp only [X, ptOf, yCoord_mkPoint2, padSeqIncreasing_lt]
    rcases eq_or_lt_of_le hLn with rfl | hLlt
    · have hP₂_emp : P₂ = ∅ := by ext q; simp only [P₂, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]; rintro ⟨i, hi_mem, _⟩; omega
      rw [hP_union, hP₂_emp, Finset.union_empty]
      exact htww_P₁
    · have hP₂_ne : P₂.Nonempty := by
        refine ⟨ptOf ⟨L, hLlt⟩, Finset.mem_image.mpr ⟨⟨L, hLlt⟩, ?_, rfl⟩⟩
        simp
      have hdir : ∀ p ∈ P₁, ∀ q ∈ P₂, xCoord p < xCoord q ∧ yCoord p < yCoord q := by
        intro p hp q hq
        rcases Finset.mem_image.mp hp with ⟨r, _, rfl⟩
        rcases Finset.mem_image.mp hq with ⟨i, hi_mem, rfl⟩
        have hiL : L ≤ i.val := (Finset.mem_filter.mp hi_mem).2
        have hn1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
        refine ⟨?_, ?_⟩
        · simp only [ptOf, xCoord_mkPoint2, div_lt_div_iff_of_pos_right hn1, Nat.cast_lt]
          have := r.isLt; omega
        · simp only [X, ptOf, yCoord_mkPoint2, padSeqIncreasing_lt]
          have h1 := hX₀_le r
          have h2 := (padSeqIncreasing_tail_mem_Ioo X₀ n hLn hlohi (by omega : ¬ i.val < L)).1
          linarith
      rw [hP_union]
      exact le_trans (pointSetTwinWidth_union_le_of_directSum hP₁_ne hP₂_ne hdir)
        (max_le htww_P₁
          (le_trans (pointSetTwinWidth_le_one_of_strictMono hP₂_ne hP₂_xinj hP₂_mono) hd))

/-! ### 2. Bounded Twin-Width Inflation $S_d(X, k)$ and Section 6.2.1 Lemma -/

/-- Flattened index into the `2 * d * k * L`-point step construction `S_d(X, k)`. -/
def twwIdx (d k L : ℕ) (i : Fin k) (j : Fin d) (b : Bool) (r : Fin L) :
    Fin (2 * d * k * L) :=
  ⟨((i.val * d + j.val) * 2 + if b then 1 else 0) * L + r.val, by
    have h1 : i.val * d + j.val < k * d := by have := i.isLt; have := j.isLt; nlinarith
    have h2 : (i.val * d + j.val) * 2 + (if b then 1 else 0) < 2 * d * k := by
      split_ifs <;> nlinarith
    have := r.isLt; nlinarith⟩

theorem twwIdx_def (d k L : ℕ) (i : Fin k) (j : Fin d) (b : Bool) (r : Fin L) :
    (twwIdx d k L i j b r).val = ((i.val * d + j.val) * 2 + if b then 1 else 0) * L + r.val := rfl

theorem twwIdx_surjective {d k L : ℕ} (idx : Fin (2 * d * k * L)) :
    ∃ (i : Fin k) (j : Fin d) (b : Bool) (r : Fin L), twwIdx d k L i j b r = idx := by
  have hpos : 0 < 2 * d * k * L := Nat.zero_lt_of_lt idx.isLt
  have hd : 0 < d := by
    by_contra h; push Not at h; simp [Nat.le_zero.mp h] at hpos
  have hk : 0 < k := by
    by_contra h; push Not at h; simp [Nat.le_zero.mp h] at hpos
  have hL : 0 < L := by
    by_contra h; push Not at h; simp [Nat.le_zero.mp h] at hpos
  let qBlock := idx.val / L
  have hqBlock : qBlock < 2 * d * k := by
    refine Nat.div_lt_of_lt_mul ?_
    simp [Nat.mul_comm L (2 * d * k)]
  let r : Fin L := ⟨idx.val % L, Nat.mod_lt _ hL⟩
  let b : Bool := decide (qBlock % 2 = 1)
  let qPair := qBlock / 2
  have hqPair : qPair < k * d := by
    refine Nat.div_lt_of_lt_mul ?_
    have : (k * d) * 2 = 2 * d * k := by ring
    omega
  let j : Fin d := ⟨qPair % d, Nat.mod_lt _ hd⟩
  let i : Fin k := ⟨qPair / d, Nat.div_lt_of_lt_mul (by nlinarith)⟩
  refine ⟨i, j, b, r, Fin.ext ?_⟩
  have hb : (if b then 1 else 0) = qBlock % 2 := by
    dsimp [b]; split_ifs with h
    · exact (decide_eq_true_eq.mp h).symm
    · have : qBlock % 2 ≠ 1 := fun h1 ↦ h (decide_eq_true_eq.mpr h1)
      omega
  change ((qPair / d * d + qPair % d) * 2 + (if b then 1 else 0)) * L + idx.val % L = idx.val
  rw [hb, Nat.mul_comm (qPair / d) d, Nat.div_add_mod qPair d,
    Nat.mul_comm (qBlock / 2) 2, Nat.div_add_mod qBlock 2,
    Nat.mul_comm (idx.val / L) L, Nat.div_add_mod idx.val L]

theorem twwIdx_lt_iff {d k L : ℕ} (i₁ i₂ : Fin k) (j₁ j₂ : Fin d)
    (b₁ b₂ : Bool) (r₁ r₂ : Fin L) :
    twwIdx d k L i₁ j₁ b₁ r₁ < twwIdx d k L i₂ j₂ b₂ r₂ ↔
      i₁ < i₂ ∨ (i₁ = i₂ ∧ (j₁ < j₂ ∨ (j₁ = j₂ ∧
        ((!b₁ && b₂) = true ∨ (b₁ = b₂ ∧ r₁ < r₂))))) := by
  simp only [twwIdx, Fin.lt_def]
  set c₁ := (i₁.val * d + j₁.val) * 2 + if b₁ then 1 else 0
  set c₂ := (i₂.val * d + j₂.val) * 2 + if b₂ then 1 else 0
  have hc_lt : c₁ < c₂ ↔ i₁ < i₂ ∨ (i₁ = i₂ ∧ (j₁ < j₂ ∨ (j₁ = j₂ ∧ (!b₁ && b₂) = true))) := by
    dsimp [c₁, c₂]
    constructor
    · intro h
      by_cases hi : i₁.val < i₂.val
      · exact Or.inl hi
      · by_cases hi' : i₂.val < i₁.val
        · have : (i₂.val + 1) * d ≤ i₁.val * d := Nat.mul_le_mul_right d hi'
          have := j₂.isLt; split_ifs at h <;> nlinarith
        · have hieq : i₁ = i₂ := Fin.ext (by omega)
          subst hieq
          right; refine ⟨rfl, ?_⟩
          by_cases hj : j₁.val < j₂.val
          · exact Or.inl hj
          · by_cases hj' : j₂.val < j₁.val
            · split_ifs at h <;> nlinarith
            · have hjeq : j₁ = j₂ := Fin.ext (by omega)
              subst hjeq
              right; refine ⟨rfl, ?_⟩
              cases b₁ <;> cases b₂ <;> simp at h ⊢
    · rintro (hi | ⟨rfl, hj | ⟨rfl, hb⟩⟩)
      · have : (i₁.val + 1) * d ≤ i₂.val * d := Nat.mul_le_mul_right d hi
        have := j₁.isLt; split_ifs <;> nlinarith
      · have : j₁.val + 1 ≤ j₂.val := hj
        split_ifs <;> nlinarith
      · cases b₁ <;> cases b₂ <;> simp at hb ⊢
  constructor
  · intro h
    by_cases hc : c₁ < c₂
    · rcases hc_lt.mp hc with h1 | ⟨h1, h2 | ⟨h2, h3⟩⟩
      · exact Or.inl h1
      · exact Or.inr ⟨h1, Or.inl h2⟩
      · exact Or.inr ⟨h1, Or.inr ⟨h2, Or.inl h3⟩⟩
    · have hce : c₁ = c₂ := by
        by_contra hne
        have hc2 : c₂ < c₁ := by omega
        have : (c₂ + 1) * L ≤ c₁ * L := Nat.mul_le_mul_right L hc2
        have := r₂.isLt; nlinarith
      have hre : r₁.val < r₂.val := by nlinarith
      have hceq_parts : i₁ = i₂ ∧ j₁ = j₂ ∧ b₁ = b₂ := by
        dsimp [c₁, c₂] at hce
        have hp_eq : i₁.val * d + j₁.val = i₂.val * d + j₂.val := by
          split_ifs at hce <;> omega
        have hb_eq : b₁ = b₂ := by
          cases b₁ <;> cases b₂ <;> simp at hce ⊢ <;> omega
        have hi_eq : i₁ = i₂ := by
          by_contra hne
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
          · have : (i₁.val + 1) * d ≤ i₂.val * d := Nat.mul_le_mul_right d hlt
            have := j₁.isLt; nlinarith
          · have : (i₂.val + 1) * d ≤ i₁.val * d := Nat.mul_le_mul_right d hgt
            have := j₂.isLt; nlinarith
        subst hi_eq
        exact ⟨rfl, Fin.ext (by omega), hb_eq⟩
      exact Or.inr ⟨hceq_parts.1, Or.inr ⟨hceq_parts.2.1, Or.inr ⟨hceq_parts.2.2, hre⟩⟩⟩
  · rintro (h1 | ⟨h1, h2 | ⟨h2, h3 | ⟨h3, h4⟩⟩⟩)
    · have hc := hc_lt.mpr (Or.inl h1)
      have : (c₁ + 1) * L ≤ c₂ * L := Nat.mul_le_mul_right L hc
      have := r₁.isLt; nlinarith
    · have hc := hc_lt.mpr (Or.inr ⟨h1, Or.inl h2⟩)
      have : (c₁ + 1) * L ≤ c₂ * L := Nat.mul_le_mul_right L hc
      have := r₁.isLt; nlinarith
    · have hc := hc_lt.mpr (Or.inr ⟨h1, Or.inr ⟨h2, h3⟩⟩)
      have : (c₁ + 1) * L ≤ c₂ * L := Nat.mul_le_mul_right L hc
      have := r₁.isLt; nlinarith
    · subst h1; subst h2; subst h3
      have : c₁ = c₂ := rfl
      nlinarith

/-- One recursive inflation step `S_d(X, k)` of Section 6.2.1: `k` epochs `W_0, ..., W_{k-1}`,
where `W_i = Y^0_i ∘ Z^0_i ∘ ... ∘ Y^{d-1}_i ∘ Z^{d-1}_i`, `Y^j_i = α(4kj + i + X)`,
`Z^j_i = α(4jk + 3k - i - X)`, and `α = 1 / (4dk)`. -/
noncomputable def kServerTwwStep (d k : ℕ) {L : ℕ} (X : Fin L → ℝ) :
    Fin (2 * d * k * L) → ℝ :=
  fun idx ↦
    let qBlock := idx.val / L
    let rVal := idx.val % L
    let qPair := qBlock / 2
    let jVal := qPair % d
    let iVal := qPair / d
    let α : ℝ := 1 / (4 * (d : ℝ) * (k : ℝ))
    if hr : rVal < L then
      if qBlock % 2 = 0 then
        α * (4 * (k : ℝ) * (jVal : ℝ) + (iVal : ℝ) + X ⟨rVal, hr⟩)
      else
        α * (4 * (jVal : ℝ) * (k : ℝ) + 3 * (k : ℝ) - (iVal : ℝ) - X ⟨rVal, hr⟩)
    else 0

theorem kServerTwwStep_def (d k : ℕ) {L : ℕ} (X : Fin L → ℝ) :
    kServerTwwStep d k X = fun idx ↦
      let qBlock := idx.val / L
      let rVal := idx.val % L
      let qPair := qBlock / 2
      let jVal := qPair % d
      let iVal := qPair / d
      let α : ℝ := 1 / (4 * (d : ℝ) * (k : ℝ))
      if hr : rVal < L then
        if qBlock % 2 = 0 then
          α * (4 * (k : ℝ) * (jVal : ℝ) + (iVal : ℝ) + X ⟨rVal, hr⟩)
        else
          α * (4 * (jVal : ℝ) * (k : ℝ) + 3 * (k : ℝ) - (iVal : ℝ) - X ⟨rVal, hr⟩)
      else 0 := rfl

theorem kServerTwwStep_apply_false (d k : ℕ) {L : ℕ} (X : Fin L → ℝ)
    (i : Fin k) (j : Fin d) (r : Fin L) :
    kServerTwwStep d k X (twwIdx d k L i j false r) =
      (1 / (4 * (d : ℝ) * (k : ℝ))) * (4 * (k : ℝ) * (j : ℝ) + (i : ℝ) + X r) := by
  have hL : 0 < L := Nat.zero_lt_of_lt r.isLt
  have hd : 0 < d := Nat.zero_lt_of_lt j.isLt
  have hqB : (twwIdx d k L i j false r).val / L = (i.val * d + j.val) * 2 := by
    simp only [twwIdx, Bool.false_eq_true, ↓reduceIte, add_zero]
    rw [Nat.mul_comm _ L, Nat.mul_add_div hL, Nat.div_eq_of_lt r.isLt, add_zero]
  have hrV : (twwIdx d k L i j false r).val % L = r.val := by
    simp only [twwIdx, Bool.false_eq_true, ↓reduceIte, add_zero]
    rw [Nat.mul_comm _ L, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
  have hqP : ((twwIdx d k L i j false r).val / L) / 2 = i.val * d + j.val := by
    rw [hqB]; omega
  have hjV : ((i.val * d + j.val) * 2) / 2 % d = j.val := by
    have h2 : ((i.val * d + j.val) * 2) / 2 = i.val * d + j.val := by omega
    rw [h2, Nat.mul_comm i.val d, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  have hiV : ((i.val * d + j.val) * 2) / 2 / d = i.val := by
    have h2 : ((i.val * d + j.val) * 2) / 2 = i.val * d + j.val := by omega
    rw [h2, Nat.mul_comm i.val d, Nat.mul_add_div hd, Nat.div_eq_of_lt j.isLt, add_zero]
  have hmod2 : ((i.val * d + j.val) * 2) % 2 = 0 := by omega
  simp only [kServerTwwStep, hrV, r.isLt, ↓reduceDIte, hqB, hmod2, ↓reduceIte]
  rw [hjV, hiV]

theorem kServerTwwStep_apply_true (d k : ℕ) {L : ℕ} (X : Fin L → ℝ)
    (i : Fin k) (j : Fin d) (r : Fin L) :
    kServerTwwStep d k X (twwIdx d k L i j true r) =
      (1 / (4 * (d : ℝ) * (k : ℝ))) * (4 * (j : ℝ) * (k : ℝ) + 3 * (k : ℝ) - (i : ℝ) - X r) := by
  have hL : 0 < L := Nat.zero_lt_of_lt r.isLt
  have hd : 0 < d := Nat.zero_lt_of_lt j.isLt
  have hqB : (twwIdx d k L i j true r).val / L = (i.val * d + j.val) * 2 + 1 := by
    simp only [twwIdx, ↓reduceIte]
    rw [Nat.mul_comm _ L, Nat.mul_add_div hL, Nat.div_eq_of_lt r.isLt, add_zero]
  have hrV : (twwIdx d k L i j true r).val % L = r.val := by
    simp only [twwIdx, ↓reduceIte]
    rw [Nat.mul_comm _ L, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
  have hjV : (((i.val * d + j.val) * 2 + 1) / 2) % d = j.val := by
    have h2 : ((i.val * d + j.val) * 2 + 1) / 2 = i.val * d + j.val := by omega
    rw [h2, Nat.mul_comm i.val d, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  have hiV : (((i.val * d + j.val) * 2 + 1) / 2) / d = i.val := by
    have h2 : ((i.val * d + j.val) * 2 + 1) / 2 = i.val * d + j.val := by omega
    rw [h2, Nat.mul_comm i.val d, Nat.mul_add_div hd, Nat.div_eq_of_lt j.isLt, add_zero]
  have hmod2 : ((i.val * d + j.val) * 2 + 1) % 2 ≠ 0 := by omega
  simp only [kServerTwwStep, hrV, r.isLt, ↓reduceDIte, hqB, hmod2, ↓reduceIte]
  rw [hjV, hiV]

theorem kServerTwwStep_block_bounds {d k L : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k)
    {X : Fin L → ℝ} (hX : ∀ r : Fin L, X r ∈ Set.Ioo (0 : ℝ) 1) (i : Fin k) (j : Fin d)
    (r : Fin L) :
    let α : ℝ := 1 / (4 * (d : ℝ) * (k : ℝ))
    kServerTwwStep d k X (twwIdx d k L i j false r) ∈
      Set.Ioo (α * (4 * (k : ℝ) * (j : ℝ) + (i : ℝ)))
              (α * (4 * (k : ℝ) * (j : ℝ) + (i : ℝ) + 1)) ∧
    kServerTwwStep d k X (twwIdx d k L i j true r) ∈
      Set.Ioo (α * (4 * (k : ℝ) * (j : ℝ) + 3 * (k : ℝ) - (i : ℝ) - 1))
              (α * (4 * (k : ℝ) * (j : ℝ) + 3 * (k : ℝ) - (i : ℝ))) := by
  intro α
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hα_pos : 0 < α := by dsimp [α]; positivity
  rw [kServerTwwStep_apply_false, kServerTwwStep_apply_true]
  rcases hX r with ⟨hx0, hx1⟩
  refine ⟨⟨mul_lt_mul_of_pos_left (by linarith) hα_pos,
      mul_lt_mul_of_pos_left (by linarith) hα_pos⟩,
    ⟨mul_lt_mul_of_pos_left (by linarith) hα_pos,
      mul_lt_mul_of_pos_left (by linarith) hα_pos⟩⟩

theorem kServerTwwStep_mem_Ioo_and_le {d k L : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k)
    {X : Fin L → ℝ} (hX : ∀ r : Fin L, X r ∈ Set.Ioo (0 : ℝ) 1) (idx : Fin (2 * d * k * L)) :
    kServerTwwStep d k X idx ∈ Set.Ioo (0 : ℝ) 1 ∧
    kServerTwwStep d k X idx ≤ 1 - 1 / (4 * (d : ℝ)) := by
  rcases twwIdx_surjective idx with ⟨i, j, b, r, rfl⟩
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hi_le : (i : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt i.isLt
  have hj_le : (j : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast Nat.succ_le_of_lt j.isLt
  have hi0 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg _
  have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg _
  have h4dk : (1 / (4 * (d : ℝ) * (k : ℝ))) * (4 * (d : ℝ) * (k : ℝ)) = 1 := by
    field_simp [ne_of_gt hd_pos, ne_of_gt hk_pos]
  have hsub_eq : 1 - 1 / (4 * (d : ℝ)) =
      (1 / (4 * (d : ℝ) * (k : ℝ))) * (4 * (d : ℝ) * (k : ℝ) - (k : ℝ)) := by
    field_simp [ne_of_gt hd_pos, ne_of_gt hk_pos]
  have hα_pos : (0 : ℝ) < 1 / (4 * (d : ℝ) * (k : ℝ)) := by positivity
  have hlt1 : (1 / (4 * (d : ℝ) * (k : ℝ))) * (4 * (d : ℝ) * (k : ℝ) - (k : ℝ)) < 1 := by
    rw [mul_sub, h4dk]
    have hpos_k : 0 < (1 / (4 * (d : ℝ) * (k : ℝ))) * (k : ℝ) := mul_pos hα_pos hk_pos
    linarith
  rcases kServerTwwStep_block_bounds hd hk hX i j r with ⟨hY, hZ⟩
  cases b
  · have hlo : 0 ≤ (1 / (4 * (d : ℝ) * (k : ℝ))) * (4 * (k : ℝ) * (j : ℝ) + (i : ℝ)) :=
      mul_nonneg (le_of_lt hα_pos) (by nlinarith)
    have hhi : (1 / (4 * (d : ℝ) * (k : ℝ))) * (4 * (k : ℝ) * (j : ℝ) + (i : ℝ) + 1) ≤
        (1 / (4 * (d : ℝ) * (k : ℝ))) * (4 * (d : ℝ) * (k : ℝ) - (k : ℝ)) :=
      mul_le_mul_of_nonneg_left (by nlinarith) (le_of_lt hα_pos)
    exact ⟨⟨lt_of_le_of_lt hlo hY.1, lt_of_lt_of_le hY.2 (le_trans hhi (le_of_lt hlt1))⟩,
      by rw [hsub_eq]; exact le_of_lt (lt_of_lt_of_le hY.2 hhi)⟩
  · have hlo : 0 ≤ (1 / (4 * (d : ℝ) * (k : ℝ))) *
        (4 * (k : ℝ) * (j : ℝ) + 3 * (k : ℝ) - (i : ℝ) - 1) :=
      mul_nonneg (le_of_lt hα_pos) (by nlinarith)
    have hhi : (1 / (4 * (d : ℝ) * (k : ℝ))) * (4 * (k : ℝ) * (j : ℝ) + 3 * (k : ℝ) - (i : ℝ)) ≤
        (1 / (4 * (d : ℝ) * (k : ℝ))) * (4 * (d : ℝ) * (k : ℝ) - (k : ℝ)) :=
      mul_le_mul_of_nonneg_left (by nlinarith) (le_of_lt hα_pos)
    exact ⟨⟨lt_of_le_of_lt hlo hZ.1, lt_of_lt_of_le hZ.2 (le_trans hhi (le_of_lt hlt1))⟩,
      by rw [hsub_eq]; exact le_of_lt (lt_of_lt_of_le hZ.2 hhi)⟩

theorem kServerTwwStep_inGeneralPosition {d k L : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k)
    {X : Fin L → ℝ} (hX_gp : InGeneralPositionSeq X)
    (hX : ∀ r : Fin L, X r ∈ Set.Ioo (0 : ℝ) 1) :
    InGeneralPositionSeq (kServerTwwStep d k X) := by
  intro idx₁ idx₂ heq
  rcases twwIdx_surjective idx₁ with ⟨i₁, j₁, b₁, r₁, rfl⟩
  rcases twwIdx_surjective idx₂ with ⟨i₂, j₂, b₂, r₂, rfl⟩
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hα_pos : (0 : ℝ) < 1 / (4 * (d : ℝ) * (k : ℝ)) := by positivity
  have hj_lt : ∀ (j₁' j₂' : Fin d) (b₁' b₂' : Bool) (i₁' i₂' : Fin k) (r₁' r₂' : Fin L),
      j₁' < j₂' →
      kServerTwwStep d k X (twwIdx d k L i₁' j₁' b₁' r₁') <
        kServerTwwStep d k X (twwIdx d k L i₂' j₂' b₂' r₂') := by
    intro j₁' j₂' b₁' b₂' i₁' i₂' r₁' r₂' hjj
    have hj_step : (j₁' : ℝ) + 1 ≤ (j₂' : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hjj
    have hupper : kServerTwwStep d k X (twwIdx d k L i₁' j₁' b₁' r₁') <
        (1 / (4 * (d : ℝ) * (k : ℝ))) * (4 * (k : ℝ) * (j₁' : ℝ) + 3 * (k : ℝ)) := by
      rcases kServerTwwStep_block_bounds hd hk hX i₁' j₁' r₁' with ⟨hY, hZ⟩
      have hi_le : (i₁' : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt i₁'.isLt
      have hi0 : (0 : ℝ) ≤ (i₁' : ℝ) := Nat.cast_nonneg _
      cases b₁'
      · exact lt_of_lt_of_le hY.2 (mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hα_pos))
      · exact lt_of_lt_of_le hZ.2 (mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hα_pos))
    have hlower : (1 / (4 * (d : ℝ) * (k : ℝ))) * (4 * (k : ℝ) * (j₂' : ℝ)) <
        kServerTwwStep d k X (twwIdx d k L i₂' j₂' b₂' r₂') := by
      rcases kServerTwwStep_block_bounds hd hk hX i₂' j₂' r₂' with ⟨hY, hZ⟩
      have hi_le : (i₂' : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt i₂'.isLt
      have hi0 : (0 : ℝ) ≤ (i₂' : ℝ) := Nat.cast_nonneg _
      cases b₂'
      · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hα_pos)) hY.1
      · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hα_pos)) hZ.1
    exact lt_trans hupper (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by nlinarith)
      (le_of_lt hα_pos)) hlower)
  have hj_eq : j₁ = j₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · linarith [hj_lt j₁ j₂ b₁ b₂ i₁ i₂ r₁ r₂ hlt]
    · linarith [hj_lt j₂ j₁ b₂ b₁ i₂ i₁ r₂ r₁ hgt]
  subst hj_eq
  have hb_eq : b₁ = b₂ := by
    by_contra hne
    have hYZ : ∀ (ia ib : Fin k) (ra rb : Fin L),
        kServerTwwStep d k X (twwIdx d k L ia j₁ false ra) <
          kServerTwwStep d k X (twwIdx d k L ib j₁ true rb) := by
      intro ia ib ra rb
      rcases kServerTwwStep_block_bounds hd hk hX ia j₁ ra with ⟨hY, _⟩
      rcases kServerTwwStep_block_bounds hd hk hX ib j₁ rb with ⟨_, hZ⟩
      have hia : (ia : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt ia.isLt
      have hib : (ib : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt ib.isLt
      exact lt_trans hY.2 (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by linarith)
        (le_of_lt hα_pos)) hZ.1)
    cases b₁ <;> cases b₂ <;> simp at hne
    · linarith [hYZ i₁ i₂ r₁ r₂]
    · linarith [hYZ i₂ i₁ r₂ r₁]
  subst hb_eq
  cases b₁
  · have hi_eq : i₁ = i₂ := by
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have hstep : (i₁ : ℝ) + 1 ≤ (i₂ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        rcases kServerTwwStep_block_bounds hd hk hX i₁ j₁ r₁ with ⟨hY₁, _⟩
        rcases kServerTwwStep_block_bounds hd hk hX i₂ j₁ r₂ with ⟨hY₂, _⟩
        have hgap := mul_le_mul_of_nonneg_left (by linarith :
          4 * (k : ℝ) * (j₁ : ℝ) + (i₁ : ℝ) + 1 ≤ 4 * (k : ℝ) * (j₁ : ℝ) + (i₂ : ℝ))
          (le_of_lt hα_pos)
        linarith [hY₁.2, hY₂.1]
      · have hstep : (i₂ : ℝ) + 1 ≤ (i₁ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
        rcases kServerTwwStep_block_bounds hd hk hX i₁ j₁ r₁ with ⟨hY₁, _⟩
        rcases kServerTwwStep_block_bounds hd hk hX i₂ j₁ r₂ with ⟨hY₂, _⟩
        have hgap := mul_le_mul_of_nonneg_left (by linarith :
          4 * (k : ℝ) * (j₁ : ℝ) + (i₂ : ℝ) + 1 ≤ 4 * (k : ℝ) * (j₁ : ℝ) + (i₁ : ℝ))
          (le_of_lt hα_pos)
        linarith [hY₁.1, hY₂.2]
    subst hi_eq
    rw [kServerTwwStep_apply_false, kServerTwwStep_apply_false] at heq
    have hr_eq : r₁ = r₂ := hX_gp (by linarith [mul_left_cancel₀ (ne_of_gt hα_pos) heq])
    subst hr_eq; rfl
  · have hi_eq : i₁ = i₂ := by
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have hstep : (i₁ : ℝ) + 1 ≤ (i₂ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        rcases kServerTwwStep_block_bounds hd hk hX i₁ j₁ r₁ with ⟨_, hZ₁⟩
        rcases kServerTwwStep_block_bounds hd hk hX i₂ j₁ r₂ with ⟨_, hZ₂⟩
        have hgap := mul_le_mul_of_nonneg_left (by linarith :
          4 * (k : ℝ) * (j₁ : ℝ) + 3 * (k : ℝ) - (i₂ : ℝ) ≤
            4 * (k : ℝ) * (j₁ : ℝ) + 3 * (k : ℝ) - (i₁ : ℝ) - 1)
          (le_of_lt hα_pos)
        linarith [hZ₁.1, hZ₂.2]
      · have hstep : (i₂ : ℝ) + 1 ≤ (i₁ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
        rcases kServerTwwStep_block_bounds hd hk hX i₁ j₁ r₁ with ⟨_, hZ₁⟩
        rcases kServerTwwStep_block_bounds hd hk hX i₂ j₁ r₂ with ⟨_, hZ₂⟩
        have hgap := mul_le_mul_of_nonneg_left (by linarith :
          4 * (k : ℝ) * (j₁ : ℝ) + 3 * (k : ℝ) - (i₁ : ℝ) ≤
            4 * (k : ℝ) * (j₁ : ℝ) + 3 * (k : ℝ) - (i₂ : ℝ) - 1)
          (le_of_lt hα_pos)
        linarith [hZ₁.2, hZ₂.1]
    subst hi_eq
    rw [kServerTwwStep_apply_true, kServerTwwStep_apply_true] at heq
    have hr_eq : r₁ = r₂ := hX_gp (by linarith [mul_left_cancel₀ (ne_of_gt hα_pos) heq])
    subst hr_eq; rfl

theorem kServerTwwStep_block_sep {d k L : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k)
    {X : Fin L → ℝ} (hX : ∀ r : Fin L, X r ∈ Set.Ioo (0 : ℝ) 1) (i : Fin k)
    {j₁ j₂ : Fin d} {b₁ b₂ : Bool} (hne : (j₁, b₁) ≠ (j₂, b₂)) (r₁ r₂ : Fin L) :
    1 / (4 * (d : ℝ)) ≤
      |kServerTwwStep d k X (twwIdx d k L i j₁ b₁ r₁) -
        kServerTwwStep d k X (twwIdx d k L i j₂ b₂ r₂)| := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hα_pos : (0 : ℝ) < 1 / (4 * (d : ℝ) * (k : ℝ)) := by positivity
  have hαk : (1 / (4 * (d : ℝ) * (k : ℝ))) * (k : ℝ) = 1 / (4 * (d : ℝ)) := by
    field_simp [ne_of_gt hd_pos, ne_of_gt hk_pos]
  have hsep_pair : ∀ (ja jb : Fin d) (ba bb : Bool) (ra rb : Fin L),
      (ja < jb ∨ (ja = jb ∧ ba = false ∧ bb = true)) →
      1 / (4 * (d : ℝ)) ≤
        kServerTwwStep d k X (twwIdx d k L i jb bb rb) -
          kServerTwwStep d k X (twwIdx d k L i ja ba ra) := by
    intro ja jb ba bb ra rb hord
    rcases kServerTwwStep_block_bounds hd hk hX i ja ra with ⟨hYa, hZa⟩
    rcases kServerTwwStep_block_bounds hd hk hX i jb rb with ⟨hYb, hZb⟩
    have hi_le : (i : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt i.isLt
    have hi0 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg _
    rw [← hαk]
    rcases hord with hlt | ⟨rfl, rfl, rfl⟩
    · have hj_step : (ja : ℝ) + 1 ≤ (jb : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      have hup : kServerTwwStep d k X (twwIdx d k L i ja ba ra) ≤
          (1 / (4 * (d : ℝ) * (k : ℝ))) * (4 * (k : ℝ) * (ja : ℝ) + 3 * (k : ℝ)) := by
        cases ba
        · exact le_of_lt (lt_of_lt_of_le hYa.2 (mul_le_mul_of_nonneg_left (by linarith)
            (le_of_lt hα_pos)))
        · exact le_of_lt (lt_of_lt_of_le hZa.2 (mul_le_mul_of_nonneg_left (by linarith)
            (le_of_lt hα_pos)))
      have hlo : (1 / (4 * (d : ℝ) * (k : ℝ))) * (4 * (k : ℝ) * (jb : ℝ)) ≤
          kServerTwwStep d k X (twwIdx d k L i jb bb rb) := by
        cases bb
        · exact le_of_lt (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by linarith)
            (le_of_lt hα_pos)) hYb.1)
        · exact le_of_lt (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by linarith)
            (le_of_lt hα_pos)) hZb.1)
      have hgap : (1 / (4 * (d : ℝ) * (k : ℝ))) * (k : ℝ) ≤
          (1 / (4 * (d : ℝ) * (k : ℝ))) * (4 * (k : ℝ) * (jb : ℝ)) -
            (1 / (4 * (d : ℝ) * (k : ℝ))) * (4 * (k : ℝ) * (ja : ℝ) + 3 * (k : ℝ)) := by
        have : (1 / (4 * (d : ℝ) * (k : ℝ))) * (4 * (k : ℝ) * (jb : ℝ)) -
              (1 / (4 * (d : ℝ) * (k : ℝ))) * (4 * (k : ℝ) * (ja : ℝ) + 3 * (k : ℝ)) =
            (1 / (4 * (d : ℝ) * (k : ℝ))) * (k : ℝ) * (4 * ((jb : ℝ) - (ja : ℝ)) - 3) := by ring
        rw [this]; nlinarith [mul_pos hα_pos hk_pos]
      linarith
    · have hgap : (1 / (4 * (d : ℝ) * (k : ℝ))) * (k : ℝ) ≤
          (1 / (4 * (d : ℝ) * (k : ℝ))) * (4 * (k : ℝ) * (ja : ℝ) + 3 * (k : ℝ) - (i : ℝ) - 1) -
            (1 / (4 * (d : ℝ) * (k : ℝ))) * (4 * (k : ℝ) * (ja : ℝ) + (i : ℝ) + 1) := by
        have : (1 / (4 * (d : ℝ) * (k : ℝ))) *
              (4 * (k : ℝ) * (ja : ℝ) + 3 * (k : ℝ) - (i : ℝ) - 1) -
              (1 / (4 * (d : ℝ) * (k : ℝ))) * (4 * (k : ℝ) * (ja : ℝ) + (i : ℝ) + 1) =
            (1 / (4 * (d : ℝ) * (k : ℝ))) * (k : ℝ) +
              2 * (1 / (4 * (d : ℝ) * (k : ℝ))) * ((k : ℝ) - ((i : ℝ) + 1)) := by ring
        rw [this]; nlinarith
      linarith [hYa.2, hZb.1]
  by_cases hj : j₁ = j₂
  · subst hj
    cases b₁ <;> cases b₂
    · exact absurd rfl hne
    · rw [abs_sub_comm]
      exact le_trans (hsep_pair j₁ j₁ false true r₁ r₂ (Or.inr ⟨rfl, rfl, rfl⟩)) (le_abs_self _)
    · exact le_trans (hsep_pair j₁ j₁ false true r₂ r₁ (Or.inr ⟨rfl, rfl, rfl⟩)) (le_abs_self _)
    · exact absurd rfl hne
  · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hj) with hlt | hgt
    · rw [abs_sub_comm]
      exact le_trans (hsep_pair j₁ j₂ b₁ b₂ r₁ r₂ (Or.inl hlt)) (le_abs_self _)
    · exact le_trans (hsep_pair j₂ j₁ b₂ b₁ r₂ r₁ (Or.inl hgt)) (le_abs_self _)

theorem MergeChain.fold_ordered {M : ℕ} (hM : 1 ≤ M) (lo hi : AxisRect → ℝ)
    (hlohi : ∀ R : AxisRect, lo R ≤ hi R)
    (hlom : ∀ R S : AxisRect, lo (R.merge S) = min (lo R) (lo S))
    (hhim : ∀ R S : AxisRect, hi (R.merge S) = max (hi R) (hi S)) :
    ∀ (m : ℕ) (R : Fin (m + 1) → AxisRect),
      m + 1 ≤ M →
      (∀ a b : Fin (m + 1), a < b → hi (R a) < lo (R b)) →
      ∃ Rlast : AxisRect, MergeChain M (Finset.univ.image R) {Rlast}
  | 0, R, _, _ => by
    have huniv : (Finset.univ.image R : Finset AxisRect) = {R 0} := by ext x; simp [Fin.eq_zero]
    rw [huniv]; exact ⟨R 0, MergeChain.refl fun T hT ↦ by
      have hlt := redGraph_degree_lt_card ({R 0} : Finset AxisRect) T hT
      rw [Finset.card_singleton] at hlt; omega⟩
  | m + 1, R, hmM, hord => by
    classical
    have hinj : Function.Injective R := fun a b hab ↦ by
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · have := hord a b hlt; rw [hab] at this; linarith [hlohi (R b)]
      · rfl
      · have := hord b a hgt; rw [← hab] at this; linarith [hlohi (R a)]
    let R01 := (R 0).merge (R 1)
    let R' : Fin (m + 1) → AxisRect := fun i ↦ if i.val = 0 then R01 else R ⟨i.val + 1, by omega⟩
    have h01 : (0 : Fin (m + 1 + 1)) ≠ 1 := Fin.ne_of_val_ne (by simp)
    have hR01_ne : R 0 ≠ R 1 := fun h ↦ h01 (hinj h)
    have hord' : ∀ a b : Fin (m + 1), a < b → hi (R' a) < lo (R' b) := by
      intro a b hab
      have habv : a.val < b.val := Fin.lt_def.mp hab
      have hb0 : b.val ≠ 0 := by omega
      simp only [R', hb0, ↓reduceIte]
      by_cases ha0 : a.val = 0
      · simp only [ha0, ↓reduceIte, R01, hhim, max_lt_iff]
        have h1b : (1 : Fin (m + 1 + 1)) < ⟨b.val + 1, by omega⟩ := by
          change (1 : Fin (m + 1 + 1)).val < b.val + 1
          have h1v : (1 : Fin (m + 1 + 1)).val = 1 := rfl
          omega
        have h01' : (0 : Fin (m + 1 + 1)) < 1 := Fin.lt_def.mpr Nat.zero_lt_one
        exact ⟨lt_trans (hord 0 1 h01') (lt_of_le_of_lt (hlohi (R 1)) (hord 1 _ h1b)), hord 1 _ h1b⟩
      · simp only [ha0, ↓reduceIte]; exact hord _ _ (Fin.lt_def.mpr (by simp; omega))
    have hinj' : Function.Injective R' := fun a b hab ↦ by
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · have := hord' a b hlt; rw [hab] at this; linarith [hlohi (R' b)]
      · rfl
      · have := hord' b a hgt; rw [← hab] at this; linarith [hlohi (R' a)]
    have himg_eq : Finset.univ.image R' =
        insert R01 (((Finset.univ.image R) \ {R 0}) \ {R 1}) := by
      ext T; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_sdiff, Finset.mem_singleton]
      constructor
      · rintro ⟨i, rfl⟩
        by_cases hi0 : i.val = 0
        · simp only [R', hi0, ↓reduceIte, true_or]
        · right; simp only [R', hi0, ↓reduceIte]
          refine ⟨⟨⟨⟨i.val + 1, by omega⟩, rfl⟩, ?_⟩, ?_⟩
          · intro h; have h1 := congrArg Fin.val (hinj h); simp only [Fin.val_zero] at h1; omega
          · intro h; have h1 := congrArg Fin.val (hinj h); simp only [Fin.val_one] at h1; omega
      · rintro (rfl | ⟨⟨⟨j, rfl⟩, hj0⟩, hj1⟩)
        · exact ⟨0, by simp [R']⟩
        · have hjv0 : j.val ≠ 0 := fun h ↦ hj0 (congrArg R (Fin.ext (by simp [h])))
          have hjv1 : j.val ≠ 1 := fun h ↦ hj1 (congrArg R (Fin.ext (by simp [h])))
          refine ⟨⟨j.val - 1, by omega⟩, ?_⟩
          have hne0 : j.val - 1 ≠ 0 := by omega
          simp only [R', hne0, ↓reduceIte]; congr 1; ext; simp; omega
    have hnot_mem : R01 ∉ ((Finset.univ.image R) \ {R 0}) \ {R 1} := by
      simp only [Finset.mem_sdiff, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      rintro ⟨⟨⟨j, heq⟩, hj0⟩, hj1⟩
      have hjv0 : j.val ≠ 0 := fun h ↦ hj0 (by
        have hjz : j = 0 := Fin.ext h
        simpa [hjz] using heq.symm)
      have hjv1 : j.val ≠ 1 := fun h ↦ hj1 (by
        have hjo : j = 1 := Fin.ext h
        simpa [hjo] using heq.symm)
      have h1j : (1 : Fin (m + 1 + 1)) < j := by
        change (1 : Fin (m + 1 + 1)).val < j.val
        have h1v : (1 : Fin (m + 1 + 1)).val = 1 := rfl
        omega
      have hlt := hord 1 j h1j
      rw [heq] at hlt; dsimp only [R01] at hlt; rw [hlom] at hlt
      linarith [min_le_right (lo (R 0)) (lo (R 1)), hlohi (R 1)]
    have hcard_sdiff : (((Finset.univ.image R) \ {R 0}) \ {R 1}).card = m := by
      rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr
            (Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ 1),
              Finset.notMem_singleton.mpr hR01_ne.symm⟩)),
        Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr
          (Finset.mem_image_of_mem _ (Finset.mem_univ 0))),
        Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
      simp only [Finset.card_singleton]; omega
    have hstep : MergeChain M (Finset.univ.image R) (Finset.univ.image R') := by
      rw [himg_eq]
      refine MergeChain.single (Finset.mem_image_of_mem _ (Finset.mem_univ 0))
        (Finset.mem_image_of_mem _ (Finset.mem_univ 1)) hR01_ne ?_ ?_ ?_
      · rw [← himg_eq, Finset.card_image_of_injective _ hinj',
          Finset.card_image_of_injective _ hinj, Finset.card_univ, Finset.card_univ,
          Fintype.card_fin, Fintype.card_fin]; omega
      · intro T hT; have hlt := redGraph_degree_lt_card (Finset.univ.image R) T hT
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at hlt; omega
      · intro T hT; have hT' : T ∈ Finset.univ.image R' := himg_eq ▸ hT
        have hlt := redGraph_degree_lt_card (Finset.univ.image R') T hT'
        rw [Finset.card_image_of_injective _ hinj', Finset.card_univ, Fintype.card_fin] at hlt
        rw [redGraph_degree_eq] at hlt ⊢; rw [himg_eq] at hlt; dsimp only [R01] at hlt; omega
    rcases MergeChain.fold_ordered hM lo hi hlohi hlom hhim m R' (by omega) hord' with
      ⟨Rlast, hchain⟩
    exact ⟨Rlast, hstep.trans hchain⟩

theorem sum_Ico_epochs (f : ℕ → ℝ) (m B : ℕ) :
    ∑ i : Fin m, ∑ r ∈ Finset.Ico (i.val * B) ((i.val + 1) * B), f r =
      ∑ r ∈ Finset.range (m * B), f r := by
  induction m with
  | zero => simp
  | succ m ihm =>
    rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
    have hmul : (m + 1) * B = m * B + B := Nat.succ_mul m B
    rw [ihm, hmul, Finset.sum_range_add, Finset.sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel_left]

/-- Recursive sequence `X_{d, t, m}` of Section 6.2.1: `X_{d, 0, m} = (1 / 2)` and
`X_{d, t + 1, m} = S_d(X_{d, t, m}, m)`. -/
noncomputable def kServerTwwSeq (d : ℕ) : (t m : ℕ) → Fin ((2 * d * m) ^ t) → ℝ
  | 0, _, _ => 1 / 2
  | t + 1, m, idx =>
    kServerTwwStep d m (kServerTwwSeq d t m) (idx.cast (by rw [pow_succ, Nat.mul_comm]))

theorem kServerTwwSeq_zero_def (d m : ℕ) :
    kServerTwwSeq d 0 m = fun _ ↦ 1 / 2 := rfl

theorem kServerTwwSeq_succ_def (d t m : ℕ) :
    kServerTwwSeq d (t + 1) m = fun idx ↦
      kServerTwwStep d m (kServerTwwSeq d t m)
        (idx.cast (by rw [pow_succ, Nat.mul_comm])) := rfl

theorem kServerTwwSeq_mem_Ioo {d t m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m)
    (idx : Fin ((2 * d * m) ^ t)) :
    kServerTwwSeq d t m idx ∈ Set.Ioo (0 : ℝ) 1 := by
  induction t with
  | zero => simp only [kServerTwwSeq_zero_def, Set.mem_Ioo]; norm_num
  | succ t iht =>
    rw [kServerTwwSeq_succ_def]
    exact (kServerTwwStep_mem_Ioo_and_le hd hm iht _).1

theorem kServerTwwSeq_le_bound {d t m : ℕ} (hd : 1 ≤ d) (ht : 1 ≤ t) (hm : 1 ≤ m)
    (idx : Fin ((2 * d * m) ^ t)) :
    kServerTwwSeq d t m idx ≤ 1 - 1 / (4 * (d : ℝ)) := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0) with ⟨s, rfl⟩
  rw [kServerTwwSeq_succ_def]
  exact (kServerTwwStep_mem_Ioo_and_le hd hm (kServerTwwSeq_mem_Ioo hd hm) _).2

theorem kServerTwwSeq_inGeneralPosition {d t m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) :
    InGeneralPositionSeq (kServerTwwSeq d t m) := by
  induction t with
  | zero => intro i j _; exact Fin.ext (by have := i.isLt; have := j.isLt; simp at *; omega)
  | succ t iht =>
    intro i j heq; rw [kServerTwwSeq_succ_def] at heq
    have hcast := kServerTwwStep_inGeneralPosition hd hm iht (kServerTwwSeq_mem_Ioo hd hm) heq
    exact Fin.ext (by simpa using congrArg Fin.val hcast)

end Papers.arxiv_2310_04236
